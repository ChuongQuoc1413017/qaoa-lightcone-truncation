# -*- coding: utf-8 -*-
"""
Created on Wednesday Dec 16, 2026

Tests of registers.py: the late schedule against a search over all orders, and the p = 2 and p = 3 schedules run gate by gate
with a state vector that only holds the open qubits (every gate and measurement in the order of the schedule).
run with: python test_registers.py
"""
import itertools
import numpy as np
import networkx as nx
from registers import register, register_p3
from verify_theorems import value

def all_orders(G, edge):
    """smallest register of the late schedule over both ends and all orders of the neighbours"""
    N1, best = sorted((set(G[edge[0]]) | set(G[edge[1]])) - set(edge)), 99
    for late in edge:
        for order in itertools.permutations(N1):
            peak, done = 2, set()
            for w in order:
                done.add(w)
                border = {b for a in done for b in G[a] if b in N1 or b == late} - done
                peak = max(peak, 2 + len(border))
            best = min(best, peak)
    return best

class Sampler:
    """state vector of the open qubits; measured nodes become bits"""
    def __init__(self, rng):
        self.rng, self.nodes, self.psi, self.bit, self.peak = rng, [], np.ones(1, complex), {}, 0
    def open(self, a):
        if a not in self.nodes and a not in self.bit:
            self.nodes.append(a)
            self.psi = np.kron(self.psi, np.ones(2)/np.sqrt(2))
            self.peak = max(self.peak, len(self.nodes))
    def values(self, a):
        if a in self.bit:
            return self.bit[a]
        return np.arange(len(self.psi)) >> (len(self.nodes) - 1 - self.nodes.index(a)) & 1
    def phase(self, a, b, g):
        self.psi = self.psi*np.exp(1j*g*(self.values(a) != self.values(b)))
    def mixer(self, a, beta):
        t, q = self.psi.reshape((2,)*len(self.nodes)), self.nodes.index(a)
        self.psi = (np.cos(beta)*t - 1j*np.sin(beta)*np.flip(t, q)).reshape(-1)
    def measure(self, a):
        x = self.values(a)
        bit = int(self.rng.random() < np.sum(np.abs(self.psi[x == 1])**2))
        self.psi = self.psi[x == bit]/np.linalg.norm(self.psi[x == bit])
        self.nodes.remove(a)
        self.bit[a] = bit

def sample_p3(G, edge, order, g, b, rng):
    """one shot of the p = 3 schedule: returns the probability of a cut in the last state, and the largest register"""
    dist = nx.multi_source_dijkstra_path_length(G, set(edge))
    q, L2 = Sampler(rng), {a for a in dist if dist[a] <= 2}
    q.bit.update({a: int(rng.integers(2)) for a in dist if dist[a] == 3})
    had1, done = set(), set()
    for w in order:
        for a in [w] + [a for a in G[w] if a in L2 and a not in had1]:
            q.open(a)
        for a in G[w]:
            if a not in had1:
                q.phase(w, a, g[0])
        q.mixer(w, b[0])
        had1.add(w)
        if dist[w] == 2:
            q.measure(w)
        for a in sorted(x for x in {w, *G[w]} if dist[x] == 1 and x not in done):
            if a in had1 and set(G[a]) <= had1:
                for c in G[a]:
                    if c not in done:                               # links to nodes after mixer 2 were applied before that mixer
                        q.phase(a, c, g[1])
                q.mixer(a, b[1])
                q.measure(a)
                done.add(a)
    u, v = edge
    q.phase(u, v, g[1])
    q.mixer(u, b[1])
    q.mixer(v, b[1])
    for a, c in [(u, v)] + [(u, c) for c in G[u] if c != v] + [(v, c) for c in G[v] if c != u]:
        q.phase(a, c, g[2])
    q.mixer(u, b[2])
    q.mixer(v, b[2])
    return float(np.abs(q.psi)**2 @ (q.values(u) != q.values(v))), q.peak

if __name__ == '__main__':
    rng, same = np.random.default_rng(5), 0
    for seed in range(150):
        G = nx.gnp_random_graph(8, rng.uniform(0.2, 0.7), seed=seed)
        for e in list(G.edges())[:3]:
            up, low = register(G, e)
            best = all_orders(G, e)
            assert low <= best <= up, (seed, e, low, best, up)
            same += up == best
    print(f'late schedule: bounds correct against all orders on 8-node graphs; size found is the best one on {same} edges')
    for seed in range(6):
        G = nx.gnp_random_graph(9, 0.3, seed=seed)
        G = G.subgraph(max(nx.connected_components(G), key=len))
        G = nx.convert_node_labels_to_integers(G)
        e = list(G.edges())[0]
        g, b = rng.uniform(-1, 1, 3), rng.uniform(-1, 1, 3)
        size, low, _, order = register_p3(G, e)
        shots = [sample_p3(G, e, order, g, b, rng) for _ in range(3000)]
        mean, err = np.mean([x for x, _ in shots]), np.std([x for x, _ in shots])/np.sqrt(len(shots))
        exact = value(len(G), [tuple(l) for l in G.edges()], e, g, b)
        assert max(p for _, p in shots) == size and low <= size and abs(mean - exact) < 5*err + 1e-9, (seed, mean, exact, err, size)
        print(f'p = 3 schedule on a graph with {len(G)} nodes, {size} qubits: average {mean:.4f} +- {err:.4f}, full circuit {exact:.4f}')
