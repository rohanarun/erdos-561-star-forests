"""
End-to-end constructive verifier for Lemmas 1-4 and Theorems 1-3 in solution_561.md.
Implements:
  - Lemma 1: Even-Even (a, b)-edge-coloring via 2r-regular doubling + Eulerian orientation + Hopcroft-Karp/max-matching decomposition.
  - Lemma 2: Greedy vertex peeling for Petersen-good pairs.
  - Lemma 3: Matching-deletion + Tutte-Berge reduction (n_s >= 2, m_t >= 2).
  - Lemma 4: Asymmetric Tutte-Berge reduction (n_s = 1, m_t >= 2, s <= (m_t - 1)t + 1).
Tests the resulting coloring on random & adversarial graphs with e(H) = L(F1, F2) - 1,
and verifies via exact backtracking that NO red F1 and NO blue F2 exist!
"""
import random
import networkx as nx
from collections import defaultdict


def L_val(n, m):
    s, t = len(n), len(m)
    return sum(
        max(n[i] + m[j] - 1 for i in range(s) for j in range(t) if i + j + 2 == k)
        for k in range(2, s + t + 1)
    )


def ell_k(n, m, k):
    s, t = len(n), len(m)
    best = -1
    best_pair = None
    for i in range(s):
        j = k - 2 - i
        if 0 <= j < t:
            val = n[i] + m[j] - 1
            if val > best:
                best = val
                best_pair = (i, j)
            elif val == best:
                # Prefer Petersen-good maximizer
                ni, mj = n[i], m[j]
                if ni == 1 or mj == 1 or (ni % 2 == 1 and mj % 2 == 1):
                    best_pair = (i, j)
    return best, best_pair


def is_petersen_good(n, m):
    s, t = len(n), len(m)
    for k in range(2, s + t + 1):
        val, (i, j) = ell_k(n, m, k)
        if not (n[i] == 1 or m[j] == 1 or (n[i] % 2 == 1 and m[j] % 2 == 1)):
            return False
    return True


def lemma1_even_even_color(G, a, b):
    """Partition edges of simple graph G (Delta <= a+b, a,b even) into R (Delta <= a) and B (Delta <= b)."""
    assert a % 2 == 0 and b % 2 == 0
    r = (a + b) // 2
    if r == 0 or G.number_of_edges() == 0:
        return set(), set()

    # Build 2r-regular loopless multigraph G* by doubling G
    nodes = list(G.nodes())
    MG = nx.MultiGraph()
    for v in nodes:
        MG.add_node((0, v))
        MG.add_node((1, v))
    for u, v in G.edges():
        MG.add_edge((0, u), (0, v), orig=(u, v))
        MG.add_edge((1, u), (1, v), orig=None)
    for v in nodes:
        deficit = 2 * r - G.degree(v)
        assert deficit >= 0
        for _ in range(deficit):
            MG.add_edge((0, v), (1, v), orig=None)

    # Orient each component along an Eulerian circuit
    # Track directed edges as (u_node, v_node, orig)
    bip = nx.MultiGraph()
    edge_id = 0
    orig_map = {}
    for comp in nx.connected_components(MG):
        sub = MG.subgraph(comp)
        if sub.number_of_edges() == 0:
            continue
        for u, v, key in nx.eulerian_circuit(sub, keys=True):
            orig = sub[u][v][key].get("orig")
            # Directed edge u -> v becomes bipartite edge ('L', u) -- ('R', v)
            bip.add_edge(("L", u), ("R", v), key=edge_id)
            orig_map[edge_id] = orig
            edge_id += 1

    # Decompose r-regular bipartite multigraph into r perfect matchings
    R_edges = set()
    B_edges = set()
    remaining_bip = bip.copy()
    for step in range(r):
        # Convert remaining multigraph to simple graph for matching (keeping one key per pair)
        simple = nx.Graph()
        pair_to_key = {}
        for u, v, k in remaining_bip.edges(keys=True):
            if not simple.has_edge(u, v):
                simple.add_edge(u, v)
                pair_to_key[(u, v)] = k
                pair_to_key[(v, u)] = k
        left_nodes = [x for x in simple.nodes() if x[0] == "L"]
        matching = nx.bipartite.maximum_matching(simple, top_nodes=left_nodes)
        # Extract matched edges
        matched_keys = []
        for u in left_nodes:
            if u in matching:
                v = matching[u]
                k = pair_to_key[(u, v)]
                matched_keys.append((u, v, k))
        assert len(matched_keys) == len(nodes) * 2
        for u, v, k in matched_keys:
            remaining_bip.remove_edge(u, v, key=k)
            orig = orig_map[k]
            if orig is not None:
                e = tuple(sorted(orig))
                if step < a // 2:
                    R_edges.add(e)
                else:
                    B_edges.add(e)

    assert len(R_edges) + len(B_edges) == G.number_of_edges()
    # Verify degree bounds
    degR = defaultdict(int)
    degB = defaultdict(int)
    for u, v in R_edges:
        degR[u] += 1; degR[v] += 1
    for u, v in B_edges:
        degB[u] += 1; degB[v] += 1
    assert all(d <= a for d in degR.values())
    assert all(d <= b for d in degB.values())
    return R_edges, B_edges


def lemma2_petersen_good_color(H, n, m):
    """Constructive coloring for Petersen-good (n, m) when e(H) < L(n, m)."""
    s, t = len(n), len(m)
    H_cur = H.copy()
    peeled = []
    chosen_k = None
    for k in range(2, s + t + 1):
        lk, (i_star, j_star) = ell_k(n, m, k)
        if H_cur.number_of_nodes() == 0:
            delta = 0
        else:
            v_max, delta = max(H_cur.degree(), key=lambda x: x[1])
        if delta <= lk - 1:
            chosen_k = (k, i_star, j_star, list(peeled), H_cur.copy())
            break
        peeled.append(v_max)
        H_cur.remove_node(v_max)
    assert chosen_k is not None, "Failed to find peeling step!"
    k, i_star, j_star, W, H_rem = chosen_k
    # i_star, j_star are 0-indexed, so |A| <= i_star, |B| <= j_star
    A = set(W[:i_star])
    B = set(W[i_star:])
    assert len(A) <= i_star and len(B) <= j_star

    R_edges = set()
    B_edges = set()
    for u, v in H.edges():
        e = tuple(sorted((u, v)))
        if u in A or v in A:
            R_edges.add(e)
        elif u in B or v in B:
            B_edges.add(e)

    ni, mj = n[i_star], m[j_star]
    if ni == 1:
        for u, v in H_rem.edges():
            B_edges.add(tuple(sorted((u, v))))
    elif mj == 1:
        for u, v in H_rem.edges():
            R_edges.add(tuple(sorted((u, v))))
    else:
        r_sub, b_sub = lemma1_even_even_color(H_rem, ni - 1, mj - 1)
        R_edges |= r_sub
        B_edges |= b_sub
    return R_edges, B_edges


def tutte_berge_witness(G):
    """
    Find Tutte-Berge witness S via Gallai-Edmonds decomposition:
    D = vertices missed by at least one maximum matching
    A = neighbors of D outside D
    C = remaining vertices
    Then S = A satisfies |S| + sum_{comp of G-S} floor(|V(comp)|/2) = nu(G).
    """
    M = nx.max_weight_matching(G, maxcardinality=True)
    nu = len(M)
    # Find D: vertices that can be left unmatched by some maximum matching
    # Standard BFS of even alternating paths from exposed vertices
    mate = {}
    for u, v in M:
        mate[u] = v
        mate[v] = u
    exposed = [v for v in G.nodes() if v not in mate]
    # More directly (for small graphs): check nu(G - v) == nu!
    D = set()
    for v in G.nodes():
        if v not in mate:
            D.add(v)
        else:
            Gv = G.copy()
            Gv.remove_node(v)
            if len(nx.max_weight_matching(Gv, maxcardinality=True)) == nu:
                D.add(v)
    S = set()
    for u in D:
        for v in G.neighbors(u):
            if v not in D:
                S.add(v)
    H_minus_S = G.copy()
    H_minus_S.remove_nodes_from(S)
    comps = [list(c) for c in nx.connected_components(H_minus_S)]
    val = len(S) + sum(len(c) // 2 for c in comps)
    assert val == nu, f"Gallai-Edmonds failed: {val} != {nu}"
    return S, comps, nu, M


def color_561(H, n, m):
    """Full constructive coloring for Theorems 1-3."""
    s, t = len(n), len(m)
    if is_petersen_good(n, m):
        return lemma2_petersen_good_color(H, n, m)

    # Check if Lemma 3 (n_s >= 2 and m_t >= 2) applies
    if n[-1] >= 2 and m[-1] >= 2:
        # Decide which side to shift (for all-even vs all-even, shift smaller s side first)
        if s > t:
            b, r = color_561(H, m, n)
            return r, b
        S, comps, nu, M = tutte_berge_witness(H)
        if nu >= s + t - 1:
            M_list = list(M)[: s + t - 1]
            H_sub = H.copy()
            H_sub.remove_edges_from(M_list)
            R_sub, B_sub = color_561(H_sub, [x - 1 for x in n], m)
            for u, v in M_list:
                R_sub.add(tuple(sorted((u, v))))
            return R_sub, B_sub
        else:
            # Lemma 3 Case 2
            R_rem = s - 1
            B_rem = t - 1
            S_list = list(S)
            a_cnt = min(len(S_list), R_rem)
            A = set(S_list[:a_cnt])
            B_set = set(S_list[a_cnt:])
            R_rem -= len(A)
            B_rem -= len(B_set)
            R_edges, B_edges = set(), set()
            for u, v in H.edges():
                e = tuple(sorted((u, v)))
                if u in A or v in A:
                    R_edges.add(e)
                elif u in B_set or v in B_set:
                    B_edges.add(e)
            for comp in comps:
                c = len(comp) // 2
                r_c = min(c, R_rem)
                b_c = c - r_c
                R_rem -= r_c
                B_rem -= b_c
                sub = H.subgraph(comp)
                if r_c <= b_c:
                    X = set(comp[:r_c])
                    for u, v in sub.edges():
                        e = tuple(sorted((u, v)))
                        if u in X or v in X:
                            R_edges.add(e)
                        else:
                            B_edges.add(e)
                else:
                    Y = set(comp[:b_c])
                    for u, v in sub.edges():
                        e = tuple(sorted((u, v)))
                        if u in Y or v in Y:
                            B_edges.add(e)
                        else:
                            R_edges.add(e)
            return R_edges, B_edges

    # Check if Lemma 4 (n_s == 1, m_t >= 2, s <= (m_t - 1)*t + 1) applies
    if n[-1] == 1 and m[-1] >= 2 and s <= (m[-1] - 1) * t + 1:
        mt = m[-1]
        S, comps, nu, M = tutte_berge_witness(H)
        if nu >= s + t - 1:
            M_list = list(M)[: s + t - 1]
            H_sub = H.copy()
            H_sub.remove_edges_from(M_list)
            R_sub, B_sub = color_561(H_sub, n, [x - 1 for x in m])
            for u, v in M_list:
                B_sub.add(tuple(sorted((u, v))))
            return R_sub, B_sub
        else:
            R_tot, B_tot = s - 1, t - 1
            S_list = list(S)
            R_edges, B_edges = set(), set()
            if len(S_list) >= R_tot:
                A = set(S_list[:R_tot])
                for u, v in H.edges():
                    e = tuple(sorted((u, v)))
                    if u in A or v in A:
                        R_edges.add(e)
                    else:
                        B_edges.add(e)
                return R_edges, B_edges
            else:
                A = set(S_list)
                R_prime = R_tot - len(A)
                r_c = []
                b_c = []
                for comp in comps:
                    c = len(comp) // 2
                    bmin = c // mt
                    rmax = c - bmin
                    r_c.append(rmax)
                    b_c.append(bmin)
                excess = sum(r_c) - R_prime
                idx = 0
                while excess > 0:
                    take = min(excess, r_c[idx])
                    r_c[idx] -= take
                    b_c[idx] += take
                    excess -= take
                    idx += 1
                assert sum(r_c) <= R_prime and sum(b_c) <= B_tot
                for u, v in H.edges():
                    e = tuple(sorted((u, v)))
                    if u in A or v in A:
                        R_edges.add(e)
                for comp, rc in zip(comps, r_c):
                    X = set(comp[:rc])
                    sub = H.subgraph(comp)
                    for u, v in sub.edges():
                        e = tuple(sorted((u, v)))
                        if u in X or v in X:
                            R_edges.add(e)
                        else:
                            B_edges.add(e)
                return R_edges, B_edges

    # Symmetric Lemma 4
    if m[-1] == 1 and n[-1] >= 2 and t <= (n[-1] - 1) * s + 1:
        b, r = color_561(H, m, n)
        return r, b

    raise ValueError(f"Case ({n}, {m}) not covered by Theorems 1-3")


def contains_star_forest(edges, stars):
    """Exact backtracking check whether graph (given by edge set) contains vertex-disjoint stars."""
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    nodes = list(adj.keys())
    used = set()

    def dfs(idx):
        if idx == len(stars):
            return True
        k = stars[idx]
        # Need a center c not in used with >= k neighbors not in used
        for c in nodes:
            if c in used:
                continue
            avail = [w for w in adj[c] if w not in used]
            if len(avail) < k:
                continue
            # Try subsets of size k? For small graphs, choose k leaves
            # Optimization: if remaining stars need few vertices, just backtrack subsets
            used.add(c)
            from itertools import combinations
            for leaves in combinations(avail, k):
                for w in leaves:
                    used.add(w)
                if dfs(idx + 1):
                    return True
                for w in leaves:
                    used.remove(w)
            used.remove(c)
        return False

    return dfs(0)


def random_graph_with_edges(num_nodes, num_edges):
    G = nx.Graph()
    G.add_nodes_from(range(num_nodes))
    all_pairs = [(i, j) for i in range(num_nodes) for j in range(i + 1, num_nodes)]
    chosen = random.sample(all_pairs, min(num_edges, len(all_pairs)))
    G.add_edges_from(chosen)
    return G


if __name__ == "__main__":
    random.seed(42)
    test_cases = [
        # All-even vs All-even (Theorem 1, including n_s = m_t = 2!)
        ([2, 2, 2], [2, 2, 2]),
        ([4, 2, 2], [2, 2, 2]),
        ([4, 2, 2], [4, 2, 2]),
        ([2, 2, 2], [4, 4, 2, 2]),
        # All-odd vs All-even (Theorem 2, both n_s >= 3 and n_s = 1 with s <= (m_t-1)t+1)
        ([3, 3, 3], [2, 2, 2]),
        ([3, 1, 1], [2, 2, 2]),
        ([3, 3, 1, 1], [2, 2, 2]),  # tight boundary s = 4 = (2-1)*3 + 1
        ([5, 3, 1, 1, 1], [4, 4]),  # s = 5 <= (4-1)*2 + 1 = 7
        # All-odd vs All-odd
        ([3, 3, 1], [3, 3, 1]),
    ]
    total_passed = 0
    for n, m in test_cases:
        L = L_val(n, m)
        target_e = L - 1
        passed = 0
        for trial in range(30):
            # Mix dense (small V, low nu) and sparse (large V, high nu) graphs
            if trial % 3 == 0:
                # Dense / clique-like (low matching number!)
                nv = max(len(n) + len(m), int((2 * target_e) ** 0.5) + 2)
            elif trial % 3 == 1:
                nv = 2 * (len(n) + len(m))
            else:
                nv = 3 * (len(n) + len(m))
            H = random_graph_with_edges(nv, target_e)
            R, B = color_561(H, n, m)
            assert len(R) + len(B) == H.number_of_edges()
            assert len(R & B) == 0
            assert not contains_star_forest(R, n), f"RED {n} found for ({n},{m})!"
            assert not contains_star_forest(B, m), f"BLUE {m} found for ({n},{m})!"
            passed += 1
            total_passed += 1
        print(f"PASS ({n} vs {m}, L={L}, e={target_e}): {passed}/30 exact-verified")
    print(f"\nALL {total_passed}/{total_passed} END-TO-END CONSTRUCTIVE TESTS PASSED (0 VIOLATIONS)!")
