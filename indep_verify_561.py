#!/usr/bin/env python3
"""
Completely independent adversarial verifier for Erdős Problem #561
(work/obscure/solution_561.md): Theorems 1, 2, 3, and 4.
Uses networkx independently for max-matching, Eulerian circuits, and
Gallai-Edmonds Tutte-Berge decomposition, plus exact backtracking to
verify no red F1 and no blue F2 in every colored graph.
"""
import random
import networkx as nx
from collections import defaultdict

def L_value(F1, F2):
    s, t = len(F1), len(F2)
    total = 0
    for k in range(2, s + t + 1):
        best = 0
        for i in range(1, s + 1):
            j = k - i
            if 1 <= j <= t:
                best = max(best, F1[i - 1] + F2[j - 1] - 1)
        total += best
    return total

def is_petersen_good(F1, F2):
    s, t = len(F1), len(F2)
    for k in range(2, s + t + 1):
        best = max(F1[i - 1] + F2[k - i - 1] - 1
                   for i in range(1, s + 1) if 1 <= k - i <= t)
        ok = False
        for i in range(1, s + 1):
            j = k - i
            if 1 <= j <= t and F1[i - 1] + F2[j - 1] - 1 == best:
                if F1[i - 1] == 1 or F2[j - 1] == 1 or (F1[i - 1] % 2 == 1 and F2[j - 1] % 2 == 1):
                    ok = True
                    break
        if not ok:
            return False
    return True

def contains_star_forest(G, stars):
    """Exact backtracking check: does simple graph G contain vertex-disjoint stars K_{1, d}?"""
    stars = sorted(stars, reverse=True)
    nodes = [v for v in G.nodes() if G.degree(v) > 0]
    adj = {v: list(G.neighbors(v)) for v in nodes}
    used = set()

    def backtrack(idx):
        if idx == len(stars):
            return True
        need = stars[idx]
        for center in nodes:
            if center in used:
                continue
            avail_nbrs = [u for u in adj[center] if u not in used]
            if len(avail_nbrs) < need:
                continue
            used.add(center)
            # Pick `need` leaves from avail_nbrs
            # Optimization: if need == 1 and remaining stars are all 1, just pick any? No, exact!
            def pick_leaves(start, chosen):
                if len(chosen) == need:
                    if backtrack(idx + 1):
                        return True
                    return False
                if len(avail_nbrs) - start < need - len(chosen):
                    return False
                for pos in range(start, len(avail_nbrs)):
                    u = avail_nbrs[pos]
                    used.add(u)
                    chosen.append(u)
                    if pick_leaves(pos + 1, chosen):
                        return True
                    chosen.pop()
                    used.remove(u)
                return False
            if pick_leaves(0, []):
                return True
            used.remove(center)
        return False

    return backtrack(0)

def gallai_edmonds_S(G):
    """Exact canonical Gallai-Edmonds Tutte-Berge barrier set S = A(G) = N(D(G)) \\ D(G)."""
    M = nx.max_weight_matching(G, maxcardinality=True)
    nu = len(M)
    D = set()
    for v in G.nodes():
        Gsub = G.subgraph([u for u in G.nodes() if u != v])
        if len(nx.max_weight_matching(Gsub, maxcardinality=True)) == nu:
            D.add(v)
    S = set()
    for v in D:
        for u in G.neighbors(v):
            if u not in D:
                S.add(u)
    # Verify Tutte-Berge equality: |S| + sum floor(|C|/2) == |M|
    H_rem = G.subgraph([v for v in G.nodes() if v not in S])
    tb = len(S) + sum(len(c) // 2 for c in nx.connected_components(H_rem))
    assert tb == nu, f"Tutte-Berge mismatch: {tb} != {nu}"
    return S, M

def lemma1_color(G, a, b):
    """Constructive Lemma 1: even a, b >= 0, Delta(G) <= a + b -> R, B with Delta(R)<=a, Delta(B)<=b."""
    assert a % 2 == 0 and b % 2 == 0
    r = (a + b) // 2
    if r == 0 or G.number_of_edges() == 0:
        return {}, {}
    # Build 2r-regular multigraph G* on copies (v, 0) and (v, 1)
    Gstar = nx.MultiGraph()
    for v in G.nodes():
        Gstar.add_node((v, 0))
        Gstar.add_node((v, 1))
    for u, v in G.edges():
        Gstar.add_edge((u, 0), (v, 0), orig=(u, v))
        Gstar.add_edge((u, 1), (v, 1), orig=None)
    for v in G.nodes():
        pad = 2 * r - G.degree(v)
        for _ in range(pad):
            Gstar.add_edge((v, 0), (v, 1), orig=None)
    # Eulerian orientation on each component
    Bip = nx.MultiGraph()
    edge_info = []
    for comp in nx.connected_components(Gstar):
        sub = Gstar.subgraph(comp)
        if sub.number_of_edges() == 0:
            continue
        for u, v, key in nx.eulerian_circuit(sub, keys=True):
            orig = sub[u][v][key]['orig']
            eid = len(edge_info)
            edge_info.append((u, v, orig))
            Bip.add_edge(('+', u), ('-', v), eid=eid)
    # Decompose r-regular bipartite multigraph into r perfect matchings
    # Simple iterative max matching on bipartite graph (collapse multi-edges per step)
    remaining = set(range(len(edge_info)))
    factors = []
    for _ in range(r):
        simple_bip = nx.Graph()
        for eid in remaining:
            u, v, _ = edge_info[eid]
            a_node, b_node = ('+', u), ('-', v)
            if not simple_bip.has_edge(a_node, b_node):
                simple_bip.add_edge(a_node, b_node, eid=eid)
        matching = nx.bipartite.maximum_matching(simple_bip, top_nodes=[n for n in simple_bip if n[0] == '+'])
        used_eids = set()
        for node, nbr in matching.items():
            if node[0] == '+':
                used_eids.add(simple_bip[node][nbr]['eid'])
        assert len(used_eids) == len(Gstar.nodes())
        factors.append(used_eids)
        remaining -= used_eids
    colors = {}
    for idx, fac in enumerate(factors):
        col = 'R' if idx < a // 2 else 'B'
        for eid in fac:
            _, _, orig = edge_info[eid]
            if orig is not None:
                u, v = orig
                colors[(min(u, v), max(u, v))] = col
    return colors

def lemma2_color(H, F1, F2):
    s, t = len(F1), len(F2)
    Hcur = H.copy()
    peeled = []
    chosen_k = None
    for k in range(2, s + t + 1):
        ell_k = max(F1[i - 1] + F2[k - i - 1] - 1 for i in range(1, s + 1) if 1 <= k - i <= t)
        if Hcur.number_of_nodes() == 0:
            d = 0
        else:
            v_max = max(Hcur.nodes(), key=lambda v: Hcur.degree(v))
            d = Hcur.degree(v_max)
        if d <= ell_k - 1:
            chosen_k = k
            break
        peeled.append(v_max)
        Hcur.remove_node(v_max)
    assert chosen_k is not None
    ell_k = max(F1[i - 1] + F2[chosen_k - i - 1] - 1 for i in range(1, s + 1) if 1 <= chosen_k - i <= t)
    i_star = j_star = None
    for i in range(1, s + 1):
        j = chosen_k - i
        if 1 <= j <= t and F1[i - 1] + F2[j - 1] - 1 == ell_k:
            if F1[i - 1] == 1 or F2[j - 1] == 1 or (F1[i - 1] % 2 == 1 and F2[j - 1] % 2 == 1):
                i_star, j_star = i, j
                break
    assert i_star is not None
    A = set(peeled[:i_star - 1])
    B = set(peeled[i_star - 1:])
    assert len(A) <= i_star - 1 and len(B) <= j_star - 1
    colors = {}
    for u, v in H.edges():
        e = (min(u, v), max(u, v))
        if u in A or v in A:
            colors[e] = 'R'
        elif u in B or v in B:
            colors[e] = 'B'
    if F1[i_star - 1] == 1:
        for u, v in Hcur.edges():
            colors[(min(u, v), max(u, v))] = 'B'
    elif F2[j_star - 1] == 1:
        for u, v in Hcur.edges():
            colors[(min(u, v), max(u, v))] = 'R'
    else:
        sub_cols = lemma1_color(Hcur, F1[i_star - 1] - 1, F2[j_star - 1] - 1)
        colors.update(sub_cols)
    return colors

def color_general(H, F1, F2):
    """Constructive coloring implementing Lemmas 2, 3, 4 (Theorems 1, 2, 3)."""
    if is_petersen_good(F1, F2):
        return lemma2_color(H, F1, F2)
    s, t = len(F1), len(F2)
    S, M = gallai_edmonds_S(H)
    # Try symmetric shift (Lemma 3) if n_s >= 2 and m_t >= 2
    if F1[-1] >= 2 and F2[-1] >= 2:
        if s <= t:
            # Shift F1 -> F1^{(-1)}
            if len(M) >= s + t - 1:
                M_edges = list(M)[:s + t - 1]
                H2 = H.copy()
                H2.remove_edges_from(M_edges)
                cols = color_general(H2, [x - 1 for x in F1], F2)
                for u, v in M_edges:
                    cols[(min(u, v), max(u, v))] = 'R'
                return cols
            else:
                return _tutte_berge_sym(H, S, s, t)
        else:
            # Swap roles
            cols_swapped = color_general(H, F2, F1)
            return {e: ('B' if c == 'R' else 'R') for e, c in cols_swapped.items()}
    # Asymmetric shift (Lemma 4): n_s == 1, m_t >= 2, s <= (m_t - 1) * t + 1
    if F1[-1] == 1 and F2[-1] >= 2 and s <= (F2[-1] - 1) * t + 1:
        if len(M) >= s + t - 1:
            M_edges = list(M)[:s + t - 1]
            H2 = H.copy()
            H2.remove_edges_from(M_edges)
            cols = color_general(H2, F1, [y - 1 for y in F2])
            for u, v in M_edges:
                cols[(min(u, v), max(u, v))] = 'B'
            return cols
        else:
            return _tutte_berge_asym(H, S, s, t, F2[-1])
    # Symmetric swap of Lemma 4
    if F2[-1] == 1 and F1[-1] >= 2 and t <= (F1[-1] - 1) * s + 1:
        cols_swapped = color_general(H, F2, F1)
        return {e: ('B' if c == 'R' else 'R') for e, c in cols_swapped.items()}
    raise ValueError(f"Pair {(F1, F2)} not covered by Theorems 1-3")

def _tutte_berge_sym(H, S, s, t):
    R_rem, B_rem = s - 1, t - 1
    S_list = list(S)
    take_A = min(len(S_list), R_rem)
    A = set(S_list[:take_A])
    B = set(S_list[take_A:])
    R_rem -= len(A)
    B_rem -= len(B)
    colors = {}
    for u, v in H.edges():
        e = (min(u, v), max(u, v))
        if u in A or v in A:
            colors[e] = 'R'
        elif u in B or v in B:
            colors[e] = 'B'
    H_rem = H.subgraph([v for v in H.nodes() if v not in S])
    for comp in nx.connected_components(H_rem):
        c = len(comp) // 2
        rC = min(c, R_rem)
        bC = c - rC
        R_rem -= rC
        B_rem -= bC
        comp_list = list(comp)
        sub = H.subgraph(comp)
        if rC <= bC:
            X = set(comp_list[:rC])
            for u, v in sub.edges():
                colors[(min(u, v), max(u, v))] = 'R' if (u in X or v in X) else 'B'
        else:
            Y = set(comp_list[:bC])
            for u, v in sub.edges():
                colors[(min(u, v), max(u, v))] = 'B' if (u in Y or v in Y) else 'R'
    return colors

def _tutte_berge_asym(H, S, s, t, mt):
    R, B = s - 1, t - 1
    S_list = list(S)
    colors = {}
    if len(S_list) >= R:
        A = set(S_list[:R])
        for u, v in H.edges():
            e = (min(u, v), max(u, v))
            colors[e] = 'R' if (u in A or v in A) else 'B'
        return colors
    A = set(S_list)
    R_prime = R - len(A)
    for u, v in H.edges():
        if u in A or v in A:
            colors[(min(u, v), max(u, v))] = 'R'
    H_rem = H.subgraph([v for v in H.nodes() if v not in S])
    comps = [list(c) for c in nx.connected_components(H_rem)]
    b_vals = [(len(c) // 2) // mt for c in comps]
    r_vals = [(len(c) // 2) - b_vals[idx] for idx, c in enumerate(comps)]
    excess = sum(r_vals) - R_prime
    idx = 0
    while excess > 0:
        shift = min(r_vals[idx], excess)
        r_vals[idx] -= shift
        b_vals[idx] += shift
        excess -= shift
        idx += 1
    assert sum(r_vals) <= R_prime and sum(b_vals) <= B
    for comp, rC in zip(comps, r_vals):
        X = set(comp[:rC])
        sub = H.subgraph(comp)
        for u, v in sub.edges():
            colors[(min(u, v), max(u, v))] = 'R' if (u in X or v in X) else 'B'
    return colors

def color_thm4(H, a, p, b):
    """Constructive coloring implementing Theorem 4: a K_{1,2} + p K_{1,1} vs b K_{1,2}."""
    if a == 0:
        return lemma2_color(H, [1] * p, [2] * b)
    if a == 1 and b == 1:
        M = nx.max_weight_matching(H, maxcardinality=True)
        if len(M) <= p:
            return {(min(u, v), max(u, v)): 'R' for u, v in H.edges()}
        M_edges = {(min(u, v), max(u, v)) for u, v in list(M)[:p + 1]}
        return {(min(u, v), max(u, v)): ('B' if (min(u, v), max(u, v)) in M_edges else 'R')
                for u, v in H.edges()}
    # Case 1: Delta(H) >= 3
    if H.number_of_nodes() > 0:
        vmax = max(H.nodes(), key=lambda v: H.degree(v))
        if H.degree(vmax) >= 3:
            H2 = H.copy()
            H2.remove_node(vmax)
            if a >= 2:
                cols = color_thm4(H2, a - 1, p, b)
                for u in H.neighbors(vmax):
                    cols[(min(u, vmax), max(u, vmax))] = 'R'
                return cols
            else:
                cols = color_thm4(H2, a, p, b - 1)
                for u in H.neighbors(vmax):
                    cols[(min(u, vmax), max(u, vmax))] = 'B'
                return cols
    # Case 2: Delta(H) <= 2 and K_3 component
    for comp in nx.connected_components(H):
        if len(comp) == 3 and H.subgraph(comp).number_of_edges() == 3:
            H2 = H.copy()
            H2.remove_nodes_from(comp)
            sub = H.subgraph(comp)
            if a >= 2:
                cols = color_thm4(H2, a - 1, p, b)
                for u, v in sub.edges():
                    cols[(min(u, v), max(u, v))] = 'R'
                return cols
            else:
                cols = color_thm4(H2, a, p, b - 1)
                for u, v in sub.edges():
                    cols[(min(u, v), max(u, v))] = 'B'
                return cols
    # Case 3: Delta(H) <= 2 and K_3-free
    odd_cycles, even_cycles, paths = [], [], []
    for comp in nx.connected_components(H):
        sub = H.subgraph(comp)
        if sub.number_of_edges() == 0:
            continue
        if all(sub.degree(v) == 2 for v in comp):
            # Walk cycle in order
            start = next(iter(comp))
            nbrs = list(sub.neighbors(start))
            cyc = [start, nbrs[0]]
            while len(cyc) < len(comp):
                cur, prev = cyc[-1], cyc[-2]
                nxt = [x for x in sub.neighbors(cur) if x != prev][0]
                cyc.append(nxt)
            edges = [(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
            if len(edges) % 2 == 1:
                odd_cycles.append(edges)
            else:
                even_cycles.append(edges)
        else:
            ends = [v for v in comp if sub.degree(v) == 1]
            cur, prev = ends[0], None
            edges = []
            while True:
                nxts = [x for x in sub.neighbors(cur) if x != prev]
                if not nxts:
                    break
                edges.append((cur, nxts[0]))
                prev, cur = cur, nxts[0]
            paths.append(edges)

    cols = {}
    m = len(odd_cycles)
    if m <= a + b - 2:
        mR = min(m, a - 1)
        for idx, edges in enumerate(odd_cycles):
            first_col = 'R' if idx < mR else 'B'
            other_col = 'B' if first_col == 'R' else 'R'
            for k, (u, v) in enumerate(edges):
                e = (min(u, v), max(u, v))
                if k in (0, 1):
                    cols[e] = first_col
                else:
                    cols[e] = other_col if (k % 2 == 0) else first_col
        for edges in even_cycles + paths:
            for k, (u, v) in enumerate(edges):
                cols[(min(u, v), max(u, v))] = 'B' if (k % 2 == 0) else 'R'
    else:
        for idx, edges in enumerate(odd_cycles):
            if idx < b - 1:
                for k, (u, v) in enumerate(edges):
                    e = (min(u, v), max(u, v))
                    if k in (0, 1, 2):
                        cols[e] = 'B'
                    else:
                        cols[e] = 'R' if (k % 2 == 1) else 'B'
            else:
                for k, (u, v) in enumerate(edges):
                    e = (min(u, v), max(u, v))
                    if k in (0, 1):
                        cols[e] = 'R'
                    else:
                        cols[e] = 'B' if (k % 2 == 0) else 'R'
        for edges in even_cycles + paths:
            for k, (u, v) in enumerate(edges):
                cols[(min(u, v), max(u, v))] = 'B' if (k % 2 == 0) else 'R'
    return cols

def check_coloring(H, cols, F1, F2):
    assert len(cols) == H.number_of_edges()
    R = nx.Graph()
    B = nx.Graph()
    R.add_nodes_from(H.nodes())
    B.add_nodes_from(H.nodes())
    for u, v in H.edges():
        c = cols[(min(u, v), max(u, v))]
        if c == 'R':
            R.add_edge(u, v)
        else:
            B.add_edge(u, v)
    assert not contains_star_forest(R, F1), f"RED F1={F1} FOUND!"
    assert not contains_star_forest(B, F2), f"BLUE F2={F2} FOUND!"

def make_adversarial_graph(m, mode, rng):
    G = nx.Graph()
    if mode == 'cliques':
        v = 0
        while G.number_of_edges() < m:
            rem = m - G.number_of_edges()
            k = 2
            while k * (k - 1) // 2 <= rem and k <= 7:
                k += 1
            k -= 1
            if k < 2:
                G.add_edge(v, v + 1)
                v += 2
            else:
                for i in range(k):
                    for j in range(i + 1, k):
                        G.add_edge(v + i, v + j)
                v += k
    elif mode == 'cycles':
        v = 0
        while G.number_of_edges() < m:
            rem = m - G.number_of_edges()
            sz = rng.choice([3, 5, 7])
            if rem >= sz:
                for i in range(sz):
                    G.add_edge(v + i, v + (i + 1) % sz)
                v += sz
            else:
                for i in range(rem):
                    G.add_edge(v + i, v + i + 1)
                v += rem + 1
    else:
        n = max(4, int((2 * m) ** 0.5) + rng.randint(2, 6))
        G.add_nodes_from(range(n))
        all_edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(all_edges)
        G.add_edges_from(all_edges[:m])
    return G

def main():
    rng = random.Random(42)
    # 1. Test Theorems 1, 2, 3
    thm123_cases = [
        ([4, 2, 2], [4, 2, 2]),         # Thm 1: All-Even vs All-Even
        ([4, 4, 2], [2, 2, 2]),         # Thm 1: s == t
        ([2, 2, 2], [4, 4, 2, 2]),      # Thm 1: s < t
        ([3, 3, 1], [2, 2, 2]),         # Thm 2: All-Odd vs All-Even, s <= (mt-1)t+1
        ([3, 1, 1, 1], [2, 2, 2]),      # Thm 2: tight boundary s = (2-1)*3 + 1 = 4
        ([3, 3, 3], [4, 2, 2]),         # Thm 2: ns >= 3
        ([3, 2, 2], [2, 2, 2]),         # Thm 3: mixed-parity shifted Petersen-good
        ([5, 4, 3], [2, 2, 2]),         # Thm 3: mixed-parity shifted Petersen-good
    ]
    total = 0
    for F1, F2 in thm123_cases:
        L = L_value(F1, F2)
        for mode in ('cliques', 'cycles', 'random'):
            for _ in range(8):
                H = make_adversarial_graph(L - 1, mode, rng)
                cols = color_general(H, F1, F2)
                check_coloring(H, cols, F1, F2)
                total += 1
    print(f"[PASS] Theorems 1-3 independent constructive verification: {total}/{total} tight e(H)=L-1 tests passed (0 violations)")

    # 2. Test Theorem 4 (including p >> b, which violates Lemma 4's s <= (mt-1)t+1!)
    thm4_cases = [
        (0, 4, 2),
        (1, 0, 1),
        (1, 3, 1),
        (1, 4, 2),  # s = 5 > 2 + 1 = 3!
        (2, 3, 2),  # s = 5 > 3!
        (2, 4, 3),  # s = 6 > 4!
        (3, 2, 2),
    ]
    total4 = 0
    for a, p, b in thm4_cases:
        F1 = [2] * a + [1] * p
        F2 = [2] * b
        L = L_value(F1, F2)
        expected_L = (2 * p + 2 * b - 2) if a == 0 else (3 * a + 3 * b + 2 * p - 3)
        assert L == expected_L, f"L mismatch: {L} != {expected_L}"
        for mode in ('cycles', 'cliques', 'random'):
            for _ in range(10):
                H = make_adversarial_graph(L - 1, mode, rng)
                cols = color_thm4(H, a, p, b)
                check_coloring(H, cols, F1, F2)
                total4 += 1
    print(f"[PASS] Theorem 4 independent constructive verification: {total4}/{total4} tight e(H)=L-1 tests passed (0 violations)")
    print("ALL INDEPENDENT #561 VERIFICATION CHECKS PASSED!")

if __name__ == "__main__":
    main()
