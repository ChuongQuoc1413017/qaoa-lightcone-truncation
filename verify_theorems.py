# -*- coding: utf-8 -*-
"""
Created on Wednesday Dec 16, 2026
Updated on Wednesday Dec 16, 2026 (revision): shell factor and last-mixer factor, uncapped ratios, p = 4 search, mutation
test, ranking test; no longer needs lightcone_tools.py
Updated on Wednesday Dec 16, 2026 (second revision): check_attained, check_active, 4-cycle for any gamma_2, small angles by links

Updated on Wednesday Dec 16, 2026 (third revision): check_small_sharp, check_reduction, 'deletion rule' instead of 'drop rule' in Figure 2

Updated on Wednesday Dec 16, 2026 (fourth revision): check_realistic prints the worked example of Section 7

Numerical and symbolic checks of the statements in the paper, with a plain NumPy state-vector simulator.
    check_shell       : Theorem 3 (early measurement) and Corollary 4 (classical shell), p = 1 .. 4
    check_split       : Theorem 6 (exact decomposition), p = 2, 3
    check_bounds      : Theorem 8 (truncation error, with shell factor) and Corollary 11 (last mixer)
    check_general     : Theorems 14 and 15 (nodes at any distance, weighted links), p = 2, 3, 4
    check_adversarial : the same bounds, angles optimised to break them, p = 3, 4, and altered bounds that must fail
    check_active      : the same search when the new sum of Theorem 14 must matter, and a search against altered bounds
    check_realistic   : size of the general bounds at optimal angles on the 3-regular tree, p = 3
    check_small_angles: order of the actual errors for small angles
    check_ranking     : do the bounds order the nodes of an edge by risk?
    check_sharp       : Proposition 13 (both bounds are attained), exact arithmetic
    check_small_sharp : Proposition 13 (iii), the Markov bound is sharp for small beta_1 and gamma_2
    check_reduction   : the bounds of Theorems 14 and 15 reduce to Theorem 8 for nodes at distance p - 1
    check_attained    : private neighbours and extra trivial layers keep the bounds attained
    figure, schematic : Figures 2 and 1
register sizes (Tables 2 and 3) and tree scaling (Table 4): registers.py
run with: python verify_theorems.py   (about 15 minutes); needs NumPy, SciPy, SymPy, networkx, Matplotlib
"""
import itertools, os
import numpy as np

FOLDER = os.path.dirname(os.path.abspath(__file__))

def distances(n, links, edge):
    """distance of every node to the edge"""
    dist, front = {edge[0]: 0, edge[1]: 0}, list(edge)
    while front:
        new = []
        for a in front:
            for link in links:
                if a in link:
                    b = link[0] if link[1] == a else link[1]
                    if b not in dist:
                        dist[b] = dist[a] + 1
                        new.append(b)
        front = new
    return dist

def random_case(rng, p, n_max):
    """random connected graph, one of its edges, and angles (uniform, near multiples of pi/4, or small gammas)"""
    n = int(rng.integers(p + 1, n_max + 1))
    links = [(0, 1)] + [(int(rng.integers(max(0, i - 3), i)), i) for i in range(2, n)]
    extra = rng.choice([0, 0.15, 0.35])
    links += [l for l in itertools.combinations(range(n), 2) if l not in links and rng.random() < extra]
    g, b = rng.uniform(-np.pi, np.pi, p), rng.uniform(-np.pi, np.pi, p)
    mode = rng.integers(3)
    if mode == 1:
        g, b = [np.round(a/(np.pi/4))*np.pi/4 + rng.normal(0, 0.05, p) for a in (g, b)]
    if mode == 2:
        g[:2] *= 0.1
    return n, links, links[int(rng.integers(len(links)))], g, b

def value(n, links, edge, g, b, flips={}, drop=()):
    """f_uv; flips[k] = nodes that get a Z right after mixer k (k = 0: on the initial state);
    flips['c'] = nodes that get a Z between cost 1 and mixer 1; drop = nodes without links after layer 1"""
    bits = np.array(list(itertools.product([0, 1], repeat=n)))
    sign = lambda nodes: np.prod(1 - 2*bits[:, list(nodes)], axis=1) if len(nodes) else 1
    psi = np.full(2**n, 2**(-n/2), complex)*sign(flips.get(0, ()))
    for k in range(len(g)):
        cut = np.zeros(2**n)
        for a, c in links:
            if k == 0 or (a not in drop and c not in drop):
                cut += bits[:, a] != bits[:, c]
        psi = psi*np.exp(1j*g[k]*cut)
        if k == 0:
            psi = psi*sign(flips.get('c', ()))
        t = psi.reshape((2,)*n)
        for q in range(n):
            t = np.cos(b[k])*t - 1j*np.sin(b[k])*np.flip(t, q)
        psi = t.reshape(-1)*sign(flips.get(k + 1, ()))
    return float(np.abs(psi)**2 @ (bits[:, edge[0]] != bits[:, edge[1]]))

def subsets(nodes):
    return [[w for w, z in zip(nodes, zs) if z] for zs in itertools.product([0, 1], repeat=len(nodes))]

def markov_value(n, links, edge, g, b, R):
    """Markov rule = Z measurement of R between cost 1 and mixer 1 (average over Z insertions)"""
    return np.mean([value(n, links, edge, g, b, flips={'c': z}) for z in subsets(R)])

def private_nodes(links, dist, p, w):
    """shell neighbours of w (distance p) that have no other neighbour at distance < p"""
    if dist[w] != p - 1:
        return []
    near = lambda a: [l[0] if l[1] == a else l[1] for l in links if a in l]
    return [a for a in near(w) if dist[a] == p and [x for x in near(a) if dist[x] < p] == [w]]

def node_bounds(n, links, edge, g, b, w, shell=True, mixer=False):
    """bounds of one node at distance p - 1: Markov rule, drop rule. shell: with the factor of the private shell
    neighbours; mixer: with the last-mixer factor of Corollary 11 (p = 2, one link to the edge)"""
    dist, p = distances(n, links, edge), len(g)
    to = lambda x, period: abs(x - period*np.round(x/period))
    nb = [l[0] if l[1] == w else l[1] for l in links if w in l]
    c, d = sum(dist[a] <= p - 2 for a in nb), len(nb)
    kappa, drop = np.sin(min(np.pi/2, c*to(g[1], np.pi))), np.sin(min(np.pi/2, c*to(g[1], 2*np.pi)/2))
    if mixer and p == 2 and c == 1:
        kappa, drop = kappa*abs(np.sin(2*b[1])), drop*abs(np.sin(2*b[1]))
    k = len(private_nodes(links, dist, p, w)) if shell else 0
    tau = abs(np.cos(g[0]))**k*np.sqrt(max(0, 1 - np.cos(g[0])**(2*(d - k))))
    return abs(np.sin(2*b[0]))/2*kappa*tau, drop

def bound_values(n, links, edge, g, b, R, **options):
    """right-hand sides of Theorem 8 for a set R"""
    return tuple(np.sum([node_bounds(n, links, edge, g, b, w, **options) for w in R], axis=0))

def check_shell(rng, cases=150):
    worst = 0
    for _ in range(cases):
        p = int(rng.integers(1, 5))
        n, links, edge, g, b = random_case(rng, p, 7)
        dist = distances(n, links, edge)
        nodes = [w for w in range(n) if 1 <= dist[w] <= p]
        mean = 0
        for z in subsets(nodes):
            flips = {}
            for w in z:
                flips.setdefault(p - dist[w], []).append(w)
            mean += value(n, links, edge, g, b, flips)/2**len(nodes)
        worst = max(worst, abs(mean - value(n, links, edge, g, b)))
    print(f'shell + early measurement: {cases} cases, p = 1..4, largest difference {worst:.1e}')

def split_value(n, links, edge, g, b, R):
    """right-hand side of Theorem 6, with the circuit on the kept nodes K only"""
    dist, p = distances(n, links, edge), len(g)
    S = [w for w in range(n) if dist[w] == p]
    K = [w for w in range(n) if dist[w] < p and w not in R]
    bits = np.array(list(itertools.product([0, 1], repeat=len(K))))
    inside = [l for l in links if dist[l[0]] <= p and dist[l[1]] <= p]
    def cut(values, chosen):
        col = lambda w: bits[:, K.index(w)] if w in K else np.full(len(bits), values[w])
        return sum(((col(a) != col(c)).astype(float) for a, c in chosen), np.zeros(len(bits)))
    def mixer(psi, beta):
        t = psi.reshape((2,)*len(K))
        for q in range(len(K)):
            t = np.cos(beta)*t - 1j*np.sin(beta)*np.flip(t, q)
        return t.reshape(-1)
    amp = lambda x, y: (np.cos(b[0]) if x == y else -1j*np.sin(b[0]))/np.sqrt(2)
    P = bits[:, K.index(edge[0])] != bits[:, K.index(edge[1])]
    strings = list(itertools.product([0, 1], repeat=len(R)))
    total = 0
    for s in itertools.product([0, 1], repeat=len(S)):
        for x in strings:
            chi = 0
            for y in strings:
                psi = np.full(len(bits), len(bits)**-0.5, complex)
                psi = mixer(psi*np.exp(1j*g[0]*cut({**dict(zip(S, s)), **dict(zip(R, y))}, inside)), b[0])
                for k in range(1, p):
                    chosen = [l for l in inside if all(w in K or (k == 1 and w in R) for w in l)]
                    psi = mixer(psi*np.exp(1j*g[k]*cut(dict(zip(R, x)), chosen)), b[k])
                chi = chi + np.prod([amp(i, j) for i, j in zip(x, y)])*psi
            total += np.abs(chi)**2 @ P
    return total/2**len(S)

def check_split(rng, cases=150):
    worst = done = 0
    while done < cases:
        p = int(rng.integers(2, 4))
        n, links, edge, g, b = random_case(rng, p, 7)
        dist = distances(n, links, edge)
        near = [w for w in range(n) if dist[w] == p - 1]
        if not near:
            continue
        R = [int(w) for w in rng.permutation(near)[:rng.integers(1, 4)]]
        worst = max(worst, abs(split_value(n, links, edge, g, b, R) - value(n, links, edge, g, b)))
        done += 1
    print(f'exact decomposition: {cases} cases, p = 2, 3, largest difference {worst:.1e}')

def check_bounds(rng, cases=10000):
    """Theorem 8 and Corollary 11; up to two extra leaves on a truncated node make private shell neighbours frequent"""
    done, wrong, wrong_mixer, count, ratio = 0, 0, 0, {2: 0, 3: 0, 4: 0}, {2: [0, 0], 3: [0, 0], 4: [0, 0]}
    with_private = 0
    while done < cases:
        p = int(rng.integers(2, 5))
        n, links, edge, g, b = random_case(rng, p, 7)
        dist = distances(n, links, edge)
        near = [w for w in range(n) if dist[w] == p - 1]
        if not near:
            continue
        R = [int(w) for w in rng.permutation(near)[:rng.integers(1, 4)]]
        extra = int(rng.integers(0, 3))
        links, n = links + [(R[0], n + i) for i in range(extra)], n + extra
        dist = distances(n, links, edge)
        with_private += any(private_nodes(links, dist, p, w) for w in R)
        f = value(n, links, edge, g, b)
        errors = abs(markov_value(n, links, edge, g, b, R) - f), abs(value(n, links, edge, g, b, drop=R) - f)
        bounds, sharper = bound_values(n, links, edge, g, b, R), bound_values(n, links, edge, g, b, R, mixer=True)
        for i in range(2):
            wrong += errors[i] > bounds[i] + 1e-12
            wrong_mixer += errors[i] > sharper[i] + 1e-12
            if bounds[i] > 1e-3:
                ratio[p][i] = max(ratio[p][i], float(errors[i]/bounds[i]))
        done, count[p] = done + 1, count[p] + 1
    print(f'Theorem 8: {done} cases (by p: {count}; {with_private} with private shell neighbours), violations {wrong}; '
          f'with Corollary 11: violations {wrong_mixer}')
    for p in ratio:
        print(f'    p = {p}: largest error/bound (not capped)  Markov {ratio[p][0]:.3f}   drop {ratio[p][1]:.3f}')

def general_value(n, links, J, edge, g, b, flips={}, last={}):
    """f_uv with link weights J; flips[k] = nodes that get a Z between cost k and mixer k;
    last[w] = s: the links of w are deleted from all cost layers after layer s"""
    bits = np.array(list(itertools.product([0, 1], repeat=n)))
    psi = np.full(2**n, 2**(-n/2), complex)
    for k in range(1, len(g) + 1):
        cut = np.zeros(2**n)
        for (a, c), weight in zip(links, J):
            if k <= min(last.get(a, len(g)), last.get(c, len(g))):
                cut += weight*(bits[:, a] != bits[:, c])
        psi = psi*np.exp(1j*g[k - 1]*cut)
        for w in flips.get(k, ()):
            psi = psi*(1 - 2*bits[:, w])
        t = psi.reshape((2,)*n)
        for q in range(n):
            t = np.cos(b[k - 1])*t - 1j*np.sin(b[k - 1])*np.flip(t, q)
        psi = t.reshape(-1)
    return float(np.abs(psi)**2 @ (bits[:, edge[0]] != bits[:, edge[1]]))

def chain_value(n, links, J, edge, g, b, dist, R):
    """full Markov rule: every w in R is measured between cost k and mixer k for k = 1 .. p - dist(w)"""
    steps = [(w, k) for w in R for k in range(1, len(g) - dist[w] + 1)]
    total = 0
    for chosen in subsets(steps):
        flips = {}
        for w, k in chosen:
            flips.setdefault(k, []).append(w)
        total += general_value(n, links, J, edge, g, b, flips)/2**len(steps)
    return total

def active_weights(links, J, dist, p, w, k):
    """weights of the links of w in cost layer k of the reduced circuit"""
    other = lambda l: l[0] if l[1] == w else l[1]
    return [x for l, x in zip(links, J) if w in l and (dist[w] <= p - k or dist[other(l)] <= p - k)]

def chain_bound(links, J, dist, g, b, w, change=None, show=False):
    """bound of Theorem 14 for one node (full Markov rule); change = name of a deliberate error (mutation test);
    show: print all constants"""
    p, m = len(g), len(g) - dist[w]
    to = lambda x: abs(x - np.pi*np.round(x/np.pi))
    S, C = [0] + [abs(np.sin(2*x)) for x in b], [0] + [abs(np.cos(2*x)) for x in b]
    kappa = [0, 0] + [np.sin(min(np.pi/2, sum(to(x*g[k - 1]) for x in active_weights(links, J, dist, p, w, k)))) for k in range(2, m + 2)]
    zeta, omega, tau = [0]*(m + 2), [0]*(m + 3), [0]*(m + 1)
    for k in range(m, 0, -1):
        inner = C[k + 1]*zeta[k + 1] + (0 if change == 'no S omega in zeta' else S[k + 1]*omega[k + 2]) if k < m else 0
        zeta[k] = min(0.5, kappa[k + 1]/2 + inner)
        omega[k] = min(0.5, omega[k + 1] + S[k]*zeta[k])
    private = private_nodes(links, dist, p, w)
    weight = [(l[0] if l[1] == w else l[1], x) for l, x in zip(links, J) if w in l]
    tau[1] = np.prod([abs(np.cos(x*g[0])) for a, x in weight if a in private])*np.sqrt(
        max(0, 1 - np.prod([np.cos(x*g[0]) for a, x in weight if a not in private])**2))
    for k in range(2, m + 1):
        tau[k] = min(1, C[k - 1]*tau[k - 1] + (0 if change == 'no kappa in tau' else kappa[k]))
    later = sum(S[k - 1]*tau[k - 1]*omega[k] for k in range(2, m + 1))
    if show:
        row = lambda name, x, ks: '  '.join(f'{name}_{k} = {x[k]:.3f}' for k in ks)
        layers = range(1, m + 1)
        print('       ', row('S', S, layers), ' ', row('C', C, layers), ' ', row('kappa', kappa, range(2, m + 2)))
        print('       ', row('zeta', zeta, layers), ' ', row('omega', omega, layers), ' ', row('tau', tau, layers))
        print('        before mixer 1:', f'{min(0.5, omega[2] + S[1]*tau[1]*zeta[1]):.3f}',
              ' before later mixers:', [f'{S[k - 1]*tau[k - 1]*omega[k]:.3f}' for k in range(2, m + 1)])
    return min(0.5, omega[2] + S[1]*tau[1]*zeta[1]) + {'no sum': 0, 'half sum': 0.5}.get(change, 1)*later

def drop_bound(links, J, dist, g, w, s):
    """bound of Theorem 15 for one node (links of w deleted after cost layer s)"""
    p = len(g)
    to = lambda x: abs(x - 2*np.pi*np.round(x/(2*np.pi)))
    return sum(np.sin(min(np.pi/2, sum(to(x*g[k - 1]) for x in active_weights(links, J, dist, p, w, k))/2)) for k in range(s + 1, p - dist[w] + 2))

def check_general(rng, cases=6000):
    done, wrong, ratio = 0, 0, {}
    while done < cases:
        p = int(rng.integers(2, 5))
        n, links, edge, g, b = random_case(rng, p, 7)
        dist = distances(n, links, edge)
        J = np.ones(len(links)) if rng.random() < 0.5 else rng.uniform(-2, 2, len(links))
        near = [w for w in range(n) if 1 <= dist[w] <= p - 1]
        if not near:
            continue
        R = [int(w) for w in rng.permutation(near)[:rng.integers(1, 4)]]
        if sum(p - dist[w] for w in R) > 6:
            R = R[:1]
        last = {w: int(rng.integers(1, p - dist[w] + 1)) for w in R}
        f = general_value(n, links, J, edge, g, b)
        errors = abs(chain_value(n, links, J, edge, g, b, dist, R) - f), abs(general_value(n, links, J, edge, g, b, last=last) - f)
        bounds = sum(chain_bound(links, J, dist, g, b, w) for w in R), sum(drop_bound(links, J, dist, g, w, last[w]) for w in R)
        best = ratio.setdefault(p, [0, 0])
        for i in range(2):
            wrong += errors[i] > bounds[i] + 1e-11
            if bounds[i] > 1e-3:
                best[i] = max(best[i], float(errors[i]/bounds[i]))
        done += 1
    print(f'general bounds: {done} cases (all distances, half of them weighted), violations {wrong}')
    for p in sorted(ratio):
        print(f'    p = {p}: largest error/bound (not capped)  Markov {ratio[p][0]:.3f}   drop {ratio[p][1]:.3f}')

def check_adversarial(rng, starts=5):
    """maximise error/bound (not capped) over the angles for one truncated node; the Markov errors are also compared
    with altered bounds (mutation test): an alteration that is never violated cannot be detected by this search"""
    from scipy.optimize import minimize
    graphs = {'triangle': (3, [(0, 1), (0, 2), (1, 2)]), 'star': (4, [(0, 1), (0, 2), (0, 3)]), 'path': (4, [(0, 1), (0, 2), (2, 3)]),
              '4-cycle': (4, [(0, 1), (0, 2), (1, 3), (2, 3)]), 'triangle + tail': (4, [(0, 1), (0, 2), (1, 2), (2, 3)])}
    changes = ('no sum', 'half sum', 'no S omega in zeta', 'no kappa in tau')
    for p in (3, 4):
        wrong, evaluations, top, caught = 0, 0, {}, dict.fromkeys(changes, 0)
        for name, (n, links) in graphs.items():
            dist = distances(n, links, (0, 1))
            for w in range(2, n):
                if not 1 <= dist[w] <= p - 1:
                    continue
                for weighted in (False, True):
                    J = rng.uniform(0.5, 1.5, len(links)) if weighted else np.ones(len(links))
                    for rule in ('Markov', 'deletion'):
                        def ratio(theta):
                            nonlocal wrong, evaluations
                            g, b = theta[:p], theta[p:]
                            f = general_value(n, links, J, (0, 1), g, b)
                            if rule == 'Markov':
                                e, bound = abs(chain_value(n, links, J, (0, 1), g, b, dist, [w]) - f), chain_bound(links, J, dist, g, b, w)
                                for c in changes:
                                    caught[c] += e > chain_bound(links, J, dist, g, b, w, c) + 1e-9
                            else:
                                e, bound = abs(general_value(n, links, J, (0, 1), g, b, last={w: 1}) - f), drop_bound(links, J, dist, g, w, 1)
                            wrong += e > bound + 1e-11
                            evaluations += 1
                            return -e/bound if bound > 1e-2 else 0
                        for _ in range(starts):
                            res = minimize(ratio, rng.uniform(-np.pi, np.pi, 2*p), method='Nelder-Mead', options=dict(maxiter=600))
                            top[rule, dist[w]] = max(top.get((rule, dist[w]), 0), float(-res.fun))
        print(f'adversarial search at p = {p}: {evaluations} evaluations, violations {wrong}')
        print('    largest error/bound (not capped): ' + ', '.join(f'{k[0]} at distance {k[1]}: {x:.3f}' for k, x in sorted(top.items())))
        print('    violations of altered Markov bounds: ' + ', '.join(f'{c}: {x}' for c, x in caught.items()))

def check_active(rng, starts=20):
    """one node at distance <= p - 2, unit weights: largest error/bound when the sum in the bound of Theorem 14 supplies at
    least a quarter of it, and when the bound is altered (here the search maximises the ratio to the altered bound)"""
    from scipy.optimize import minimize
    cases = {'triangle': (3, [(0, 1), (0, 2), (1, 2)], (2,)), 'star': (4, [(0, 1), (0, 2), (0, 3)], (2,)), 'path': (4, [(0, 1), (0, 2), (2, 3)], (2, 3)),
             '4-cycle': (4, [(0, 1), (0, 2), (1, 3), (2, 3)], (2,)), 'triangle + tail': (4, [(0, 1), (0, 2), (1, 2), (2, 3)], (2, 3))}
    for p in (3, 4):
        top = {}
        for name, (n, links, nodes) in cases.items():
            dist, J = distances(n, links, (0, 1)), np.ones(len(links))
            for w in nodes:
                if dist[w] > p - 2:
                    continue
                for mode in ('sum active', 'half sum', 'no S omega in zeta'):
                    def ratio(theta, penalty=True):
                        g, b = theta[:p], theta[p:]
                        bound = chain_bound(links, J, dist, g, b, w, None if mode == 'sum active' else mode)
                        if bound < 1e-2:
                            return 0
                        e = abs(chain_value(n, links, J, (0, 1), g, b, dist, [w]) - general_value(n, links, J, (0, 1), g, b))
                        share = 1 - chain_bound(links, J, dist, g, b, w, 'no sum')/bound if mode == 'sum active' else 1
                        return -e/bound + (5*max(0, 0.25 - share) if penalty else (share < 0.249))
                    for _ in range(starts):
                        res = minimize(ratio, rng.uniform(-np.pi, np.pi, 2*p), method='Nelder-Mead', options=dict(maxiter=2000, xatol=1e-7, fatol=1e-9))
                        top[mode] = max(top.get(mode, 0), -float(ratio(res.x, False)))
        print(f'search at p = {p}, one node at distance at most {p - 2}: largest error/bound ' + ', '.join(f'{k}: {x:.3f}' for k, x in top.items()))

def check_realistic():
    """p = 3, 3-regular tree, optimal angles: bounds of Theorems 14 and 15 for one node, and the actual Markov error.
    Exact value by messages from the leaves; a node is described by its ket bits, final bit and bra bits."""
    from scipy.optimize import minimize
    p = 3
    paths = np.array(list(itertools.product([0, 1], repeat=2*p + 1)))
    ket, final, bra = paths[:, :p], paths[:, p], paths[:, :p:-1]
    def tree(theta, r=None):
        """f_uv; r = 1 or 2: one node at distance r follows the Markov rule; r = 0: only the first measurement for r = 1"""
        g, b = theta[:p], theta[p:]
        W, phase = np.full(len(paths), 0.5, complex), 0
        for k in range(p):
            for side, sign in ((ket, 1), (bra, -1)):
                after = side[:, k + 1] if k < p - 1 else final
                W = W*np.where(after == side[:, k], np.cos(b[k]), -1j*sign*np.sin(b[k]))
                phase = phase + sign*g[k]*(side[:, None, k] != side[None, :, k])
        E = np.exp(1j*phase)
        chain = lambda m: W*np.all(ket[:, :m] == bra[:, :m], axis=1)
        m3 = E @ W                                                  # message of a node at distance 3
        m2 = E @ (W*m3**2)
        m1 = E @ (W*m2**2)
        first = m1
        if r in (0, 1):
            first = E @ (chain(r + 1)*m2**2)
        if r == 2:
            first = E @ (W*m2*(E @ (chain(1)*m3**2)))
        return float(np.real((W*first*m1) @ (E*(final[:, None] != final[None, :])) @ (W*m1**2)))
    res = minimize(lambda t: -tree(t), [0.42, 0.80, 0.94, -0.61, -0.46, -0.24], method='BFGS')
    links, dist, front = [(0, 1)], {0: 0, 1: 0}, [0, 1]
    for r in (1, 2, 3):
        new = []
        for a in front:
            for _ in range(2):
                w = len(dist)
                links.append((a, w))
                dist[w] = r
                new.append(w)
        front = new
    J, g, b = np.ones(len(links)), res.x[:p], res.x[p:]
    print(f'3-regular tree, p = 3: f = {-res.fun:.4f} at angles {np.round(res.x, 4)}')
    for r, w in ((1, 2), (2, 6)):
        print(f'    one node at distance {r}: Markov error {abs(tree(res.x, r) + res.fun):.4f}, Markov bound '
              f'{chain_bound(links, J, dist, g, b, w):.3f}, deletion bound after layer 1: {drop_bound(links, J, dist, g, w, 1):.3f}, '
              f'after layer 2: {drop_bound(links, J, dist, g, w, 2):.3f}')
    print('    worked example, node at distance 1:')
    chain_bound(links, J, dist, g, b, 2, show=True)
    print(f'        actual change: measurement before mixer 1 {abs(tree(res.x, 0) + res.fun):.4f}, '
          f'then before mixer 2 {abs(tree(res.x, 1) - tree(res.x, 0)):.4f}')

def check_sharp():
    """amplitudes as polynomials in exact cosines and sines"""
    import sympy as sp
    def exact(n, links, trig, flips=(), drop=()):
        X = list(itertools.product([0, 1], repeat=n))
        psi = {x: sp.Integer(1) for x in X}
        for k, (phase, (c, s)) in enumerate(trig):
            chosen = [l for l in links if k == 0 or not any(w in l for w in drop)]
            psi = {x: sp.expand(psi[x]*phase**sum(x[a] != x[d] for a, d in chosen)) for x in X}
            if k == 0:
                psi = {x: psi[x]*(-1)**sum(x[w] for w in flips) for x in X}
            for q in range(n):
                turn = lambda x: x[:q] + (1 - x[q],) + x[q + 1:]
                psi = {x: sp.expand(c*psi[x] - sp.I*s*psi[turn(x)]) for x in X}
        return sp.expand(sum(psi[x]*sp.conjugate(psi[x]) for x in X if x[0] != x[1])/2**n)
    # triangle: P = (sqrt 5 - 1)/2, cos g1 = -sqrt P, cos 2 g2 = -P, b1 = pi/2 - g2, b2 = pi/2 + g2
    P = (sp.sqrt(5) - 1)/2
    c2, s2 = sp.sqrt((1 - P)/2), sp.sqrt((1 + P)/2)
    trig = [(-sp.sqrt(P) + sp.I*P, (s2, c2)), (c2 + sp.I*s2, (-s2, c2))]          # sin g1 = sqrt(1 - P) = P
    tri = [(0, 1), (0, 2), (1, 2)]
    f, z = exact(3, tri, trig), exact(3, tri, trig, flips=(2,))
    same = lambda a, b: sp.minimal_polynomial(a - b, sp.Symbol('t')) == sp.Symbol('t')
    print('triangle: f = (3 - sqrt 5)/4:', same(f, (3 - sp.sqrt(5))/4), '  Markov value = 1/2:', same((f + z)/2, sp.Rational(1, 2)))
    # 4-cycle: g1 = pi/2, g2 = 2 pi/3, b1 = pi/8, b2 = pi/4
    c1, s1, r = sp.sqrt(2 + sp.sqrt(2))/2, sp.sqrt(2 - sp.sqrt(2))/2, 1/sp.sqrt(2)
    trig = [(sp.I, (c1, s1)), (-sp.Rational(1, 2) + sp.I*sp.sqrt(3)/2, (r, r))]
    cycle = [(0, 1), (0, 2), (1, 3), (2, 3)]
    f, d = exact(4, cycle, trig), exact(4, cycle, trig, drop=(2,))
    print('4-cycle: f = (2 + sqrt 3)/4:', same(f, (2 + sp.sqrt(3))/4), '  drop value = (2 - sqrt 3)/4:', same(d, (2 - sp.sqrt(3))/4))
    x, y = sp.symbols('x y', real=True)                                          # cos g2, sin g2
    trig[1] = (x + sp.I*y, (r, r))
    zero = lambda a: all(sp.nsimplify(sp.radsimp(sp.sqrtdenest(sp.simplify(q)))) == 0 for q in sp.Poly(sp.rem(sp.expand(a), x**2 + y**2 - 1, x), x, y).coeffs())
    print('4-cycle, any g2: f = (1 - sin 2 g2)/2:', zero(exact(4, cycle, trig) - (1 - 2*x*y)/2), '  drop value = (1 - sin g2)/2:',
          zero(exact(4, cycle, trig, drop=(2,)) - (1 - y)/2))

def check_small_sharp():
    """4-cycle, g1 = pi/2, b2 = pi/4: Markov error = sin(4 b1) sin(2 g2)/8, exact; its ratio to the bound is |cos 2b1 cos g2|"""
    import sympy as sp
    b, g = sp.symbols('b g', real=True)
    X, cycle = list(itertools.product([0, 1], repeat=4)), [(0, 1), (0, 2), (1, 3), (2, 3)]
    values = []
    for z in (0, 1):
        psi = {x: sp.Integer(1) for x in X}
        for k, (phase, c, s) in enumerate(((sp.I, sp.cos(b), sp.sin(b)), (sp.cos(g) + sp.I*sp.sin(g), 1/sp.sqrt(2), 1/sp.sqrt(2)))):
            psi = {x: sp.expand(psi[x]*phase**sum(x[a] != x[d] for a, d in cycle)*((-1)**(x[2]*z) if k == 0 else 1)) for x in X}
            for q in range(4):
                psi = {x: sp.expand(c*psi[x] - sp.I*s*psi[x[:q] + (1 - x[q],) + x[q + 1:]]) for x in X}
        values.append(sp.expand(sum(psi[x]*sp.conjugate(psi[x]) for x in X if x[0] != x[1])/16))
    difference = (values[1] - values[0])/2 - sp.sin(4*b)*sp.sin(2*g)/8
    print('4-cycle, g1 = pi/2, b2 = pi/4: Markov value - f = sin(4 b1) sin(2 g2)/8:', sp.simplify(sp.expand(difference.rewrite(sp.exp))) == 0)
    for b1, g2 in ((0.3, 0.3), (0.1, 0.1), (0.01, 0.01)):
        ga, be = np.array([np.pi/2, g2]), np.array([b1, np.pi/4])
        error = abs(markov_value(4, cycle, (0, 1), ga, be, [2]) - value(4, cycle, (0, 1), ga, be))
        print(f'    b1 = {b1}, g2 = {g2}: error/bound {error/node_bounds(4, cycle, (0, 1), ga, be, 2, mixer=True)[0]:.4f}, |cos 2b1 cos g2| = {abs(np.cos(2*b1)*np.cos(g2)):.4f}')

def check_reduction(rng, cases=2000):
    """nodes at distance p - 1 with unit weights: Theorem 14 gives Eq. (5), Theorem 15 with s = 1 gives Eq. (6)"""
    worst = done = 0
    while done < cases:
        p = int(rng.integers(2, 5))
        n, links, edge, g, b = random_case(rng, p, 8)
        dist = distances(n, links, edge)
        for w in (w for w in range(n) if dist[w] == p - 1):
            J = np.ones(len(links))
            a, c = node_bounds(n, links, edge, g, b, w)
            worst = max(worst, abs(a - chain_bound(links, J, dist, g, b, w)), abs(c - drop_bound(links, J, dist, g, w, 1)))
            done += 1
    print(f'reduction to Theorem 8: {done} nodes, largest difference {worst:.1e}')

def check_attained():
    """the examples of Proposition 13 with private neighbours added (Markov rule), and with layers of zero angles added"""
    t = (np.sqrt(5) - 1)/2
    g2 = np.arccos(-t)/2
    tri, cycle = [(0, 1), (0, 2), (1, 2)], [(0, 1), (0, 2), (1, 3), (2, 3)]
    g, b = np.array([np.arccos(-np.sqrt(t)), g2]), np.array([np.pi/2 - g2, np.pi/2 + g2])
    for k in range(4):
        n, links = 3 + k, tri + [(2, 3 + i) for i in range(k)]
        error = abs(markov_value(n, links, (0, 1), g, b, [2]) - value(n, links, (0, 1), g, b))
        print(f'triangle with {k} private neighbours: Markov error {error:.4f}, bound {node_bounds(n, links, (0, 1), g, b, 2)[0]:.4f}')
    h, c = np.array([np.pi/2, 2*np.pi/3]), np.array([np.pi/8, np.pi/4])
    for p in (2, 3, 4, 5):
        pad = lambda a: np.r_[a[0], np.zeros(p - 2), a[1]]
        d1, d2 = distances(3, tri, (0, 1)), distances(4, cycle, (0, 1))
        em = abs(chain_value(3, tri, np.ones(3), (0, 1), pad(g), pad(b), d1, [2]) - general_value(3, tri, np.ones(3), (0, 1), pad(g), pad(b)))
        ed = abs(general_value(4, cycle, np.ones(4), (0, 1), pad(h), pad(c), last={2: 1}) - general_value(4, cycle, np.ones(4), (0, 1), pad(h), pad(c)))
        print(f'p = {p}, zero angles in between: Markov error {em:.4f}, bound {chain_bound(tri, np.ones(3), d1, pad(g), pad(b), 2):.4f}; '
              f'deletion error {ed:.4f}, bound {drop_bound(cycle, np.ones(4), d2, pad(h), 2, 1):.4f}')

def edge_cone(G, edge, p=2):
    """light cone of an edge of a networkx graph as (n, links, (0, 1)); links inside the shell are left out"""
    dist = {edge[0]: 0, edge[1]: 0}
    front = list(edge)
    for r in range(1, p + 1):
        front = sorted({b for a in front for b in G[a]} - set(dist))
        dist.update(dict.fromkeys(front, r))
    number = {a: i for i, a in enumerate(dist)}
    links = [(number[a], number[b]) for a, b in G.subgraph(dist).edges() if min(dist[a], dist[b]) < p]
    return len(dist), links, (0, 1)

def check_small_angles(rng, cases=60):
    """order of the actual errors when all angles are scaled together (one node at distance 1)"""
    orders, smaller = {}, {1: [], 2: []}
    for p in (2, 3):
        for _ in range(cases):
            n, links, edge, _, _ = random_case(rng, p, 6)
            g, b = rng.uniform(0.3, 1, p), rng.uniform(0.3, 1, p)
            dist, J = distances(n, links, edge), np.ones(len(links))
            near = [w for w in range(n) if dist[w] == 1]
            if not near:
                continue
            w, errors = near[0], []
            for s in (0.08, 0.04):
                f = general_value(n, links, J, edge, s*g, s*b)
                errors.append((abs(chain_value(n, links, J, edge, s*g, s*b, dist, [w]) - f),
                               abs(general_value(n, links, J, edge, s*g, s*b, last={w: 1}) - f)))
            c = sum(w in l and (edge[0] in l or edge[1] in l) for l in links)
            smaller[c].append(errors[1][0] < errors[1][1])
            for i, rule in enumerate(('Markov', 'drop')):
                if errors[1][i] > 1e-12:
                    key = c, rule, int(round(np.log2(errors[0][i]/errors[1][i])))
                    orders[key] = orders.get(key, 0) + 1
    print('small angles, p = 2 and 3, number of cases by (links to the edge, rule, order of the error):', dict(sorted(orders.items())))
    print('    Markov error smaller than drop error: ' + ', '.join(f'{sum(x)} of {len(x)} with {c} link(s)' for c, x in smaller.items()))

def check_ranking(graphs=20):
    """single-node truncations at p = 2 on 11-node Barabasi-Albert graphs, angles of the tree with the matched degree"""
    import networkx as nx
    from registers import tree_angles
    names = ('Markov, degree only', 'Markov, Theorem 8', 'Markov, Corollary 11', 'drop, Theorem 8', 'drop, Corollary 11')
    good, total = np.zeros(5), np.zeros(5)
    tied = np.zeros(5)
    for seed in range(graphs):
        G = nx.barabasi_albert_graph(11, 2, seed=seed)
        t = tree_angles(round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges())))
        for e in G.edges():
            n, links, edge = edge_cone(G, e)
            dist, f = distances(n, links, edge), value(n, links, edge, t[:2], t[2:])
            rows = []
            for w in (a for a in range(n) if dist[a] == 1):
                em, ed = abs(markov_value(n, links, edge, t[:2], t[2:], [w]) - f), abs(value(n, links, edge, t[:2], t[2:], drop=[w]) - f)
                old, new, mix = [node_bounds(n, links, edge, t[:2], t[2:], w, shell=s, mixer=m) for s, m in ((False, False), (True, False), (True, True))]
                rows.append((em, em, em, ed, ed, old[0], new[0], mix[0], new[1], mix[1]))
            for x, y in itertools.combinations(np.array(rows), 2):
                for i in range(5):
                    if abs(x[i] - y[i]) > 1e-9:
                        if abs(x[i + 5] - y[i + 5]) < 1e-9:
                            tied[i] += 1
                        else:
                            total[i] += 1
                            good[i] += (x[i] > y[i]) == (x[i + 5] > y[i + 5])
    print(f'ranking of node pairs of the same edge by the bound ({graphs} graphs with 11 nodes):')
    for i, name in enumerate(names):
        print(f'    {name:22s}: correct order {good[i]/total[i]:.1%} of {int(total[i])} pairs with different bounds; {int(tied[i])} pairs tied')

def figure():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import networkx as nx
    from registers import tree_angles
    rng = np.random.default_rng(1)
    rows, used, better = [], 0, {'tree': [], 'random': []}
    for G in (nx.barabasi_albert_graph(14, 2, seed=4), nx.random_regular_graph(3, 14, seed=1)):
        good = tree_angles(round(sum(d*d for _, d in G.degree())/(2*G.number_of_edges())))
        for e in G.edges():
            n, links, edge = edge_cone(G, e)
            used += 1
            dist = distances(n, links, edge)
            near = [w for w in range(n) if dist[w] == 1]
            for t in (good, np.r_[rng.uniform(0, 1.2, 2), rng.uniform(-0.8, 0.8, 2)]):
                f = value(n, links, edge, t[:2], t[2:])
                for r in range(1, min(3, len(near)) + 1):
                    R = [int(w) for w in rng.permutation(near)[:r]]
                    bounds = bound_values(n, links, edge, t[:2], t[2:], R, mixer=True)
                    old = bound_values(n, links, edge, t[:2], t[2:], R, shell=False)
                    rows.append(('markov', abs(markov_value(n, links, edge, t[:2], t[2:], R) - f), min(1, bounds[0]), min(1, old[0])))
                    rows.append(('drop', abs(value(n, links, edge, t[:2], t[2:], drop=R) - f), min(1, bounds[1]), min(1, old[1])))
                    better['tree' if t is good else 'random'].append(rows[-1][1] < rows[-2][1])
    print(f'figure: all {used} edges of the two graphs; drop error smaller than Markov error in '
          + ', '.join(f'{np.mean(x):.0%} of {len(x)} cases at {k} angles' for k, x in better.items()))
    fig, ax = plt.subplots(figsize=(4.6, 3.2))
    for rule, color, mark in (('markov', '#0072B2', 'o'), ('drop', '#D55E00', '^')):
        err, bnd, old = np.array([r[1:] for r in rows if r[0] == rule]).T
        ratio = np.median(bnd/np.maximum(err, 1e-6)), np.median(old/np.maximum(err, 1e-6))
        print(f'    {rule}: {len(err)} cases, mean error {err.mean():.4f}, max {err.max():.4f}, mean bound {bnd.mean():.3f}, '
              f'median bound/error {ratio[0]:.1f} (without shell and mixer factors {ratio[1]:.1f}), largest error/bound {np.max(err/bnd):.2f}')
        ax.loglog(np.maximum(err, 1e-5), bnd, mark, ms=4, alpha=0.6, color=color, label=f'{"Markov" if rule == "markov" else "deletion"} rule')
    ax.plot([1e-5, 1.5], [1e-5, 1.5], 'k--', lw=1, label='bound = error')
    ax.set(xlabel='actual error', ylabel='bound (at most 1)', xlim=(1e-5, 1.5), ylim=(1e-4, 1.5))
    ax.legend(fontsize=8, loc='lower right')
    plt.tight_layout()
    plt.savefig(os.path.join(FOLDER, 'figures', 'bound_vs_error.pdf'))
    plt.savefig(os.path.join(FOLDER, 'figures', 'bound_vs_error.png'), dpi=120)

def schematic():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    color = ['#0072B2', '#E69F00', '#BBBBBB']
    pos = {'u': (-0.6, 0), 'v': (0.6, 0), 'a': (-1.5, 1), 'b': (-1.5, -1), 'c': (1.5, 1), 'd': (1.5, -1)}
    dist = {'u': 0, 'v': 0, 'a': 1, 'b': 1, 'c': 1, 'd': 1}
    links = [('u', 'v'), ('u', 'a'), ('u', 'b'), ('v', 'c'), ('v', 'd')]
    for parent, spots in {'a': [(-2.5, 1.5), (-2.5, 0.6)], 'b': [(-2.5, -0.6), (-2.5, -1.5)],
                          'c': [(2.5, 1.5), (2.5, 0.6)], 'd': [(2.5, -0.6), (2.5, -1.5)]}.items():
        for i, spot in enumerate(spots):
            pos[parent + str(i)], dist[parent + str(i)] = spot, 2
            links.append((parent, parent + str(i)))
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9, 2.9), gridspec_kw={'width_ratios': [1, 1.45]})
    for a, b in links:
        ax.plot(*zip(pos[a], pos[b]), color='0.4', lw=1.2, zorder=1)
    for w, (x, y) in pos.items():
        ax.scatter(x, y, s=260, color=color[dist[w]], edgecolor='k', zorder=2)
        ax.text(x, y, f'${w}$' if w in 'uv' else str(dist[w]), ha='center', va='center', fontsize=10,
                color='w' if dist[w] == 0 else 'k', zorder=3)
    ax.set(xlim=(-3, 3), ylim=(-2, 2))
    ax.axis('off')
    ax.set_title('light cone, numbers = distance', fontsize=10)
    steps = ['init', 'cost 1', 'mixer 1', 'cost 2', 'mixer 2', 'measure']
    for i, step in enumerate(steps):
        bx.text(i + 0.5, 3.15, step, ha='center', fontsize=9)
        bx.axvline(i, color='0.9', lw=0.8, zorder=0, ymax=0.88)
    for row, (name, end) in enumerate([('$u, v$', 6), ('distance 1', 3), ('distance 2', 0)]):
        y = 2.5 - row
        bx.text(-0.15, y, name, ha='right', va='center', fontsize=10)
        if end:
            bx.barh(y, end, left=0, height=0.45, color=color[row], edgecolor='k')
            bx.text(end/2, y, 'qubit', ha='center', va='center', color='w' if row == 0 else 'k', fontsize=9)
        if end < 6:
            stop = 4 if row == 1 else 2
            bx.barh(y, stop - end, left=end, height=0.45, color='w', edgecolor='k', hatch='///', alpha=0.5)
            bx.text(stop + 0.1, y, 'classical bit', ha='left', va='center', fontsize=9)
    bx.annotate('truncation measures here', xy=(2, 1.27), xytext=(2, 0.93), ha='center', fontsize=8, color='#D55E00',
                arrowprops=dict(arrowstyle='->', color='#D55E00'))
    bx.set(xlim=(-1.5, 6.05), ylim=(0, 3.5))
    bx.axis('off')
    plt.tight_layout()
    plt.savefig(os.path.join(FOLDER, 'figures', 'lightcone.pdf'))
    plt.savefig(os.path.join(FOLDER, 'figures', 'lightcone.png'), dpi=120)

if __name__ == '__main__':
    rng = np.random.default_rng(2026)
    check_shell(rng)
    check_split(rng)
    check_bounds(rng)
    check_general(rng)
    check_adversarial(rng)
    check_realistic()
    check_sharp()
    check_small_sharp()
    check_reduction(np.random.default_rng(8))
    check_attained()
    check_active(np.random.default_rng(7))
    check_small_angles(rng)
    check_ranking()
    figure()
    schematic()
