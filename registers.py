# -*- coding: utf-8 -*-
"""
Created on Wednesday Dec 16, 2026

Register sizes of the sequential schedule at p = 2 (Table 1), tree scaling (Table 2) and the truncation budget
test (Section 8) of the paper.
Needs NumPy, SciPy and networkx; the two real networks are read from data/ (see data/README.md);
if a file is missing, that network is skipped.
    vertex_separation : exact pathwidth of a small connected graph (dynamic programming over subsets)
    search_order      : upper bound for larger graphs (minimum-boundary greedy order, best start node)
    lower_bound       : contraction degeneracy (a lower bound on treewidth, hence on pathwidth)
    register          : 3 + pathwidth, each connected component of the neighbour graph treated on its own
    tree_angles       : optimal p = 2 angles of the D-regular tree
run with: python registers.py   (under a minute)
"""
import functools, itertools, os, zipfile
import numpy as np
import networkx as nx
from scipy.optimize import minimize

FOLDER = os.path.dirname(os.path.abspath(__file__))

def load(name):
    path = os.path.join(FOLDER, 'data', name + '.csv.zip')
    if not os.path.exists(path):
        print(f'{name}: {path} not found, skipped (see data/README.md)')
        return None
    with zipfile.ZipFile(path) as archive:
        links = np.loadtxt(archive.open('edges.csv'), delimiter=',', comments='#', usecols=(0, 1), dtype=int)
    return nx.Graph([(int(a), int(b)) for a, b in links if a != b])

def vertex_separation(H):
    nodes = sorted(H)
    near = [sum(1 << j for j, b in enumerate(nodes) if H.has_edge(a, b)) for a in nodes]
    full = (1 << len(nodes)) - 1
    @functools.lru_cache(None)
    def best(done, around):
        """smallest possible largest border over the orders that start with the set done"""
        if done == full:
            return 0
        values = []
        for i in range(len(nodes)):
            if not done >> i & 1:
                new, reach = done | 1 << i, around | near[i]
                values.append(max(bin(reach & ~new).count('1'), best(new, reach)))
        return min(values)
    return best(0, 0)

def search_order(H):
    best = len(H)
    for start in H:
        done, border, left, peak, w = set(), set(), set(H), 0, start
        while left:
            left.discard(w)
            done.add(w)
            border.discard(w)
            border |= set(H[w]) - done
            peak = max(peak, len(border))
            if peak >= best:
                break
            if left:
                w = min(left, key=lambda a: (len((border | set(H[a])) - done - {a}), a not in border, a))
        best = min(best, peak) if not left else best
    return best

def lower_bound(H):
    H, best = nx.Graph(H), 0
    while len(H) > 1:
        w = min(H, key=lambda a: (H.degree(a), a))
        best = max(best, H.degree(w))
        if H.degree(w) == 0:
            H.remove_node(w)
            continue
        a = min(H[w], key=lambda x: (len(set(H[w]) & set(H[x])), x))
        H.add_edges_from((a, x) for x in list(H[w]) if x != a)
        H.remove_node(w)
    return best

def register(G, edge, without=()):
    """upper bound and lower bound on 3 + pathwidth of the neighbour graph (without the truncated nodes)"""
    N1 = (set(G[edge[0]]) | set(G[edge[1]])) - set(edge) - set(without)
    if not N1:
        return 2, 2
    up = low = 0
    for part in nx.connected_components(G.subgraph(N1)):
        H = G.subgraph(part)
        if len(H) == 1:
            continue
        if len(H) <= 11:
            a = b = vertex_separation(H)
        else:
            b = lower_bound(H)
            a = b if 2*H.number_of_edges() == len(H)*(len(H) - 1) else search_order(H)
        up, low = max(up, a), max(low, b)
    return 3 + up, 3 + low

def tree_value(theta, D, rule=None):
    """f_uv on the D-regular tree at p = 2; rule = 'markov' or 'drop' for all 2(D - 1) neighbours of the edge"""
    g, b = theta[:2], theta[2:]
    paths = np.array(list(itertools.product([0, 1], repeat=5)))
    ket, final, bra = paths[:, :2], paths[:, 2], paths[:, :2:-1]
    W, phase, first = np.full(32, 0.5, complex), 0, 0
    for k in range(2):
        for side, sign in ((ket, 1), (bra, -1)):
            after = side[:, 1] if k == 0 else final
            W = W*np.where(after == side[:, k], np.cos(b[k]), -1j*sign*np.sin(b[k]))
            phase = phase + sign*g[k]*(side[:, None, k] != side[None, :, k])
            first = phase if k == 0 else first
    E = np.exp(1j*phase)
    V = W*(E @ W)**(D - 1)
    if rule == 'markov':
        V = V*(ket[:, 0] == bra[:, 0])
    v = W*((np.exp(1j*first) if rule == 'drop' else E) @ V)**(D - 1)
    return float(np.real(v @ (E*(final[:, None] != final[None, :])) @ v))

@functools.lru_cache(None)
def tree_angles(D):
    scale = np.array([1/np.sqrt(D)]*2 + [1, 1])
    start = np.array([0.69*np.sqrt(D/(D - 1)), 1.27*np.sqrt(D/(D - 1)), -0.555, -0.292])
    res = minimize(lambda t: -tree_value(t*scale, D), start, method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13, maxiter=5000))
    return res.x*scale

def node_bounds(G, edge, w, theta):
    """Markov and drop bounds of one neighbour w of the edge at p = 2 (Theorem 8 with Corollary 11)"""
    g1, g2, b1, b2 = theta
    inner = set(G[edge[0]]) | set(G[edge[1]])
    links = [a for a in G[w]]
    c = sum(a in edge for a in links)
    private = sum(a not in inner and not (set(G[a]) & inner - {w}) for a in links)
    dist = lambda x, period: abs(x - period*np.round(x/period))
    if c == 1:
        kappa, drop = abs(np.sin(2*b2)*np.sin(g2)), abs(np.sin(2*b2)*np.sin(g2/2))
    else:
        kappa, drop = np.sin(min(np.pi/2, 2*dist(g2, np.pi))), np.sin(min(np.pi/2, dist(g2, 2*np.pi)))
    tau = abs(np.cos(g1))**private*np.sqrt(1 - np.cos(g1)**(2*(len(links) - private)))
    return abs(np.sin(2*b1))/2*kappa*tau, drop

if __name__ == '__main__':
    print('Regular trees, p = 2, all 2(D - 1) neighbours truncated')
    for D in (3, 10, 30, 100, 1000):
        t = tree_angles(D)
        f, N = tree_value(t, D), 2*(D - 1)
        s = abs(np.sin(2*t[2]))/2
        old = N*s*abs(np.sin(t[1]))*np.sqrt(1 - np.cos(t[0])**(2*D))
        shell = N*s*abs(np.sin(t[1]))*np.cos(t[0])**(D - 1)*abs(np.sin(t[0]))
        print(f'    D = {D:4d}: f = {f:.4f}  Markov error {abs(tree_value(t, D, "markov") - f):.4f}, bound without shell factor {old:.2f}, '
              f'with it {shell:.3f}, with last mixer {shell*abs(np.sin(2*t[3])):.3f};  drop error {abs(tree_value(t, D, "drop") - f):.4f}, '
              f'bound {N*abs(np.sin(t[1]/2)):.2f}, with last mixer {N*abs(np.sin(t[1]/2)*np.sin(2*t[3])):.2f}')
    graphs = {'random 3-regular, 1000 nodes': nx.random_regular_graph(3, 1000, seed=7), 'Barabasi-Albert, 300 nodes': nx.barabasi_albert_graph(300, 2, seed=5),
              'Barabasi-Albert, 1000 nodes': nx.barabasi_albert_graph(1000, 2, seed=5), 'US power grid': load('power'), 'co-authorship': load('netscience')}
    graphs = {name: G for name, G in graphs.items() if G is not None}
    sizes = {}
    for name, G in graphs.items():
        inner = np.array([len(set(G[u]) | set(G[v])) for u, v in G.edges()])
        both = np.array([register(G, e) for e in G.edges()])
        sizes[name] = both
        print(f'{name}: {len(G)} nodes, {len(both)} edges; inner ball mean {inner.mean():.1f} max {inner.max()}; register mean {both[:, 0].mean():.1f} '
              f'max {both[:, 0].max()}; proved optimal on {np.mean(both[:, 0] == both[:, 1]):.1%}; largest lower bound {both[:, 1].max()}', flush=True)
    if 'co-authorship' not in graphs:
        raise SystemExit
    G = graphs['co-authorship']
    D = round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges()))
    theta = tree_angles(D)
    clique = set(max(nx.find_cliques(G), key=len))
    print('average clustering: ' + ', '.join(f'{name} {nx.average_clustering(g):.2f}' for name, g in graphs.items()))
    print(f'co-authorship, angles of the {D}-regular tree:', np.round(theta, 4))
    for budget in (8, 12, 16):
        rows, inside = [], 0
        for e, (size, _) in zip(G.edges(), sizes['co-authorship']):
            if size <= budget:
                continue
            inside += e[0] in clique and e[1] in clique
            N1 = (set(G[e[0]]) | set(G[e[1]])) - set(e)
            bound = {w: node_bounds(G, e, w, theta) for w in N1}
            best = []
            for rule in (0, 1):
                out, total = [], 0
                while register(G, e, out)[0] > budget:              # remove the node with the smallest bound that lies in a largest part
                    rest = G.subgraph(N1 - set(out))
                    part = max(nx.connected_components(rest), key=len)
                    w = min(part, key=lambda a: (bound[a][rule], a))
                    out.append(w)
                    total += bound[w][rule]
                best.append((total, len(out)))
            rows.append((size - budget, best[0][1], best[0][0], best[1][0]))
        rows = np.array(rows)
        if len(rows):
            print(f'    budget {budget}: {len(rows)} edges too large ({inside} inside one clique of {len(clique)} nodes); median nodes truncated {np.median(rows[:, 1]):.0f}; certified error Markov: '
                  f'min {rows[:, 2].min():.2f}, median {np.median(rows[:, 2]):.2f}, below 0.1 on {np.mean(rows[:, 2] < 0.1):.1%}; drop: min {rows[:, 3].min():.2f}, median {np.median(rows[:, 3]):.2f}', flush=True)
