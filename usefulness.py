# -*- coding: utf-8 -*-
"""
Created on Wednesday Dec 16, 2026

When are the bounds useful? (Section 8 of the paper)
    tree_angles_p3 : optimal p = 3 angles of the D-regular tree
    benchmark_p3   : actual error, bound and qubits at p = 3 on three graph families with 14 nodes
    budget_p3      : certified error when hub graphs are cut down to 24 qubits at p = 3
    ranking        : does a bound find the safest neighbour? compared with the degree and with guessing
    two_links      : largest Markov error / bound at fixed small gamma_2 for a node with two links to the edge (Section 6)
    readout        : effect of wrongly read bits at p = 2 against the bound q * sum(kappa)
run with: python usefulness.py   (about 5 minutes)
"""
import functools, itertools
import numpy as np
import networkx as nx
from scipy.optimize import minimize
from scipy.stats import kendalltau
from registers import register, register_p3, tree_angles
from verify_theorems import chain_bound, drop_bound, node_bounds, distances, edge_cone, value, markov_value

@functools.lru_cache(None)
def tree_angles_p3(D):
    """messages from the leaves, as in verify_theorems.check_realistic, for any degree D"""
    p = 3
    paths = np.array(list(itertools.product([0, 1], repeat=2*p + 1)))
    ket, final, bra = paths[:, :p], paths[:, p], paths[:, :p:-1]
    scale = np.array([np.sqrt(2/(D - 1))]*p + [1]*p)
    def tree(theta):
        g, b = theta[:p], theta[p:]
        W, phase = np.full(len(paths), 0.5, complex), 0
        for k in range(p):
            for side, sign in ((ket, 1), (bra, -1)):
                after = side[:, k + 1] if k < p - 1 else final
                W = W*np.where(after == side[:, k], np.cos(b[k]), -1j*sign*np.sin(b[k]))
                phase = phase + sign*g[k]*(side[:, None, k] != side[None, :, k])
        E = np.exp(1j*phase)
        m = np.ones(len(paths))
        for _ in range(p):
            m = (E @ (W*m))**(D - 1)
        return float(np.real((W*m) @ (E*(final[:, None] != final[None, :])) @ (W*m)))
    res = minimize(lambda t: -tree(t*scale), [0.42, 0.80, 0.94, -0.61, -0.46, -0.24], method='BFGS')
    return res.x*scale, -res.fun

class Cone:
    """fast state-vector values for one edge"""
    def __init__(self, n, links, g, b):
        self.n, self.links, self.g, self.b = n, links, g, b
        self.bits = (np.arange(2**n)[:, None] >> np.arange(n)[::-1]) & 1
        self.cut = np.array([self.bits[:, a] != self.bits[:, c] for a, c in links], float)
    def value(self, flips={}, drop=()):
        """flips[k] = nodes with a Z between cost k and mixer k; links of drop are deleted after cost layer 1"""
        psi = np.full(2**self.n, 2**(-self.n/2), complex)
        keep = np.array([a not in drop and c not in drop for a, c in self.links], float)
        for k in range(1, len(self.g) + 1):
            psi = psi*np.exp(1j*self.g[k - 1]*((keep if k > 1 else 1 + 0*keep) @ self.cut))
            for w in flips.get(k, ()):
                psi = psi*(1 - 2*self.bits[:, w])
            t = psi.reshape((2,)*self.n)
            for q in range(self.n):
                t = np.cos(self.b[k - 1])*t - 1j*np.sin(self.b[k - 1])*np.flip(t, q)
            psi = t.reshape(-1)
        return float(np.abs(psi)**2 @ (self.bits[:, 0] != self.bits[:, 1]))
    def markov(self, w, m):
        """one node measured between cost k and mixer k for k = 1 .. m"""
        return np.mean([self.value({k + 1: [w] for k in range(m) if z >> k & 1}) for z in range(2**m)])

def benchmark_p3():
    families = {'random 3-regular': lambda s: nx.random_regular_graph(3, 14, seed=s), 'Barabasi-Albert': lambda s: nx.barabasi_albert_graph(14, 2, seed=s),
                'clustered (Holme-Kim)': lambda s: nx.powerlaw_cluster_graph(14, 2, 0.9, seed=s)}
    print('p = 3, graphs with 14 nodes, two per family, one truncated node, angles of the tree with the matched degree')
    for name, make in families.items():
        rows = []
        for seed in (1, 2):
            G = make(seed)
            D = max(3, round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges())))
            theta, _ = tree_angles_p3(D)
            for e in G.edges():
                n, links, _ = edge_cone(G, e, 3)
                dist, J, cone = distances(n, links, (0, 1)), np.ones(len(links)), Cone(n, links, theta[:3], theta[3:])
                H = nx.Graph(links)
                full, f = register_p3(H, (0, 1))[0], cone.value()
                for w in (w for w in range(n) if dist[w] in (1, 2)):
                    cut = register_p3(H, (0, 1), without=(w,))[0]
                    rows.append((dist[w], abs(cone.markov(w, 3 - dist[w]) - f), chain_bound(links, J, dist, theta[:3], theta[3:], w),
                                 abs(cone.value(drop=(w,)) - f), drop_bound(links, J, dist, theta[:3], w, 1), full - cut, full))
        rows = np.array(rows)
        for r in (1, 2):
            x = rows[rows[:, 0] == r]
            print(f'    {name}, distance {r}: {len(x)} cases; Markov error median {np.median(x[:, 1]):.4f} max {x[:, 1].max():.3f}, bound median {np.median(x[:, 2]):.3f}, '
                  f'below 0.1 on {np.mean(x[:, 2] < 0.1):.0%}; deletion error median {np.median(x[:, 3]):.4f} max {x[:, 3].max():.3f}, bound median {np.median(np.minimum(1, x[:, 4])):.3f}, '
                  f'below 0.1 on {np.mean(x[:, 4] < 0.1):.0%}; qubits {x[:, 6].mean():.1f}, saved {x[:, 5].mean():.2f}', flush=True)

def budget_p3(budget=24, cases=40):
    """hub graph: nodes at distance 2 are truncated, smallest bound first, until the greedy schedule fits into the budget"""
    G = nx.barabasi_albert_graph(1000, 2, seed=5)
    D = round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges()))
    theta, f = tree_angles_p3(D)
    rng, rows, edges = np.random.default_rng(4), [], list(G.edges())
    for i in rng.permutation(len(edges)):
        if len(rows) == cases:
            break
        e = edges[i]
        size = register_p3(G, e)[0]
        if size <= budget:
            continue
        n, links, _ = edge_cone(G, e, 3)
        dist, H = distances(n, links, (0, 1)), nx.Graph(links)
        near = {w: [l for l in links if w in l] for w in range(n)}
        bound = {}
        for w in (w for w in range(n) if dist[w] == 2):             # distance 2 at p = 3: Eq. (5) with kappa from layer 2
            c = sum(dist[a] <= 1 for l in near[w] for a in l if a != w)
            private = sum(dist[a] == 3 and all(dist[b] == 3 or b == w for l in near[a] for b in l if b != a) for l in near[w] for a in l if a != w)
            kappa = np.sin(min(np.pi/2, c*abs(theta[1] - np.pi*np.round(theta[1]/np.pi))))
            bound[w] = abs(np.sin(2*theta[3]))/2*kappa*abs(np.cos(theta[0]))**private*np.sqrt(1 - np.cos(theta[0])**(2*(len(near[w]) - private)))
        order = sorted(bound, key=bound.get)
        low, high = 0, len(order)
        if register_p3(H, (0, 1), without=order)[0] > budget:
            rows.append((size, np.nan, np.nan))
            continue
        while low < high:                                           # smallest number of truncated nodes that fits (bisection)
            mid = (low + high)//2
            low, high = (low, mid) if register_p3(H, (0, 1), without=order[:mid])[0] <= budget else (mid + 1, high)
        rows.append((size, low, sum(bound[w] for w in order[:low])))
    rows = np.array(rows)
    print(f'p = 3, Barabasi-Albert graph with 1000 nodes, angles of the {D}-regular tree (f = {f:.4f}), {len(rows)} edges above {budget} qubits: '
          f'register median {np.median(rows[:, 0]):.0f}; nodes truncated median {np.nanmedian(rows[:, 1]):.0f}; certified error min {np.nanmin(rows[:, 2]):.2f} '
          f'median {np.nanmedian(rows[:, 2]):.2f}, below 0.1 on {np.mean(rows[:, 2] < 0.1):.0%}; not possible on {np.isnan(rows[:, 1]).sum()}')

def ranking(graphs=20):
    """edges with at least three neighbours: is the node with the smallest predictor the one with the smallest error?"""
    names = ('Markov bound', 'norm only (no state factor)', 'degree, large is safe', 'private neighbours, many is safe')
    hits, taus, guess, loss = [[] for _ in names], [[] for _ in names], [], [[] for _ in names]
    drops, drop_tau = [], []
    for seed in range(graphs):
        G = nx.barabasi_albert_graph(11, 2, seed=seed)
        t = tree_angles(round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges())))
        for e in G.edges():
            n, links, edge = edge_cone(G, e)
            dist, f = distances(n, links, edge), value(n, links, edge, t[:2], t[2:])
            near = [w for w in range(n) if dist[w] == 1]
            if len(near) < 3:
                continue
            err = np.array([abs(markov_value(n, links, edge, t[:2], t[2:], [w]) - f) for w in near])
            d = np.array([sum(w in l for l in links) for w in near])
            tau = np.array([node_bounds(n, links, edge, t[:2], t[2:], w, mixer=True)[0] for w in near])
            c = np.array([sum(w in l and (0 in l or 1 in l) for l in links) for w in near])
            to = abs(t[1] - np.pi*np.round(t[1]/np.pi))
            norm = np.where(c == 1, abs(np.sin(2*t[3])*np.sin(t[1])), np.sin(min(np.pi/2, 2*to)))
            from verify_theorems import private_nodes
            priv = np.array([len(private_nodes(links, dist, 2, w)) for w in near])
            guess.append(1/len(near))
            for i, x in enumerate((tau, norm, -d, -priv)):
                best = np.flatnonzero(x < x.min() + 1e-12)          # ties: average over the tied nodes
                hits[i].append(np.mean(err[best] < err.min() + 1e-12))
                loss[i].append(np.mean(err[best]))
                k = kendalltau(x, err).statistic if np.ptp(x) > 1e-12 else 0
                taus[i].append(0 if np.isnan(k) else k)
    print(f'ranking, p = 2, {len(guess)} edges with at least three neighbours on {graphs} Barabasi-Albert graphs with 11 nodes:')
    print(f'    guessing: safest node found on {np.mean(guess):.0%}')
    for i, name in enumerate(names):
        print(f'    {name}: safest node found on {np.mean(hits[i]):.0%}, mean error of the chosen node {np.mean(loss[i]):.4f}, mean Kendall tau {np.mean(taus[i]):.2f}')

def two_links(rng, starts=12):
    graphs = {'triangle': (3, [(0, 1), (0, 2), (1, 2)]), 'complete graph K4': (4, list(itertools.combinations(range(4), 2))),
              'triangle with three further links': (5, [(0, 1), (0, 2), (1, 2), (2, 3), (0, 3), (1, 4), (2, 4)])}
    for name, (n, links) in graphs.items():
        out = []
        for g2 in (0.01, 0.03, 0.1, 0.3):
            def ratio(t):
                g, b = np.array([t[0], g2]), t[1:]
                bound = node_bounds(n, links, (0, 1), g, b, 2)[0]
                return -abs(markov_value(n, links, (0, 1), g, b, [2]) - value(n, links, (0, 1), g, b))/bound if bound > 1e-5 else 0
            out.append(max(-minimize(ratio, rng.uniform(-np.pi, np.pi, 3), method='Nelder-Mead').fun for _ in range(starts)))
        print(f'two links to the edge, {name}: largest error/bound found at gamma_2 = 0.01, 0.03, 0.1, 0.3: ' + ', '.join(f'{x:.3f}' for x in out))

def readout(rng, cases=2000):
    """every neighbour of the edge is read wrongly with probability q, p = 2"""
    from verify_theorems import random_case
    worst = done = wrong = 0
    while done < cases:
        n, links, edge, g, b = random_case(rng, 2, 7)
        dist = distances(n, links, edge)
        near = [w for w in range(n) if dist[w] == 1]
        if not near or len(near) > 5:
            continue
        q = rng.uniform(0, 0.3)
        bits = np.array(list(itertools.product([0, 1], repeat=n)))
        phase = lambda: sum((bits[:, a] != bits[:, c]).astype(float) for a, c in links)
        def mix(psi, beta):
            t = psi.reshape((2,)*n)
            for i in range(n):
                t = np.cos(beta)*t - 1j*np.sin(beta)*np.flip(t, i)
            return t
        first = mix(np.full(2**n, 2**(-n/2), complex)*np.exp(1j*g[0]*phase()), b[0])
        f, total = value(n, links, edge, g, b), 0
        for z in itertools.product([0, 1], repeat=len(near)):
            axes = [w for w, i in zip(near, z) if i]
            psi = mix((np.flip(first, axes) if axes else first).reshape(-1)*np.exp(1j*g[1]*phase()), b[1]).reshape(-1)
            total += np.prod([q if i else 1 - q for i in z])*(np.abs(psi)**2 @ (bits[:, edge[0]] != bits[:, edge[1]]))
        c = {w: sum(w in l and (edge[0] in l or edge[1] in l) for l in links) for w in near}
        to = abs(g[1] - np.pi*np.round(g[1]/np.pi))
        bound = q*sum(abs(np.sin(2*b[1])*np.sin(g[1])) if c[w] == 1 else np.sin(min(np.pi/2, 2*to)) for w in near)
        wrong += abs(total - f) > bound + 1e-12
        worst = max(worst, abs(total - f)/bound if bound > 1e-3 else 0)
        done += 1
    t = tree_angles(3)
    print(f'readout errors: {done} random cases, violations of q * sum(kappa) {wrong}, largest error/bound {worst:.2f}; '
          f'3-regular tree at optimal angles: at most {4*abs(np.sin(2*t[3])*np.sin(t[1])):.2f} * q')

if __name__ == '__main__':
    ranking()
    two_links(np.random.default_rng(9))
    readout(np.random.default_rng(6))
    benchmark_p3()
    budget_p3()
