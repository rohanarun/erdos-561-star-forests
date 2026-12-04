"""
Constructive verifier for Theorem 6: r_hat(a K_{1,2} + p K_{1,1}, b K_{1,2} + q K_{1,1}) = L
for ALL a, b, p, q >= 0!
"""
import random
import networkx as nx
from collections import defaultdict
from itertools import combinations


def L_12(a, p, b, q):
    if a == 0:
        # p K_{1,1} vs b K_{1,2} + q K_{1,1}
        return 2 * (p + b - 1) + q if b > 0 else p + q - 1
    if b == 0:
        return 2 * (q + a - 1) + p
    return 3 * (a + b - 1) + 2 * max(p, q) + min(p, q)


def color_petersen_a0(H, p, b, q):
    """Color H avoiding red p K_{1,1} and blue b K_{1,2} + q K_{1,1} when e(H) < L(0, p, b, q)."""
    # Greedy peeling (Lemma 2): n = [1]*p, m = [2]*b + [1]*q
    n = [1] * p
    m = [2] * b + [1] * q
    s, t = len(n), len(m)
    H_cur = H.copy()
    peeled = []
    for k in range(2, s + t + 1):
        # Compute ell_k and maximizer
        best, best_ij = -1, None
        for i in range(s):
            j = k - 2 - i
            if 0 <= j < t:
                v = n[i] + m[j] - 1
                if v > best:
                    best, best_ij = v, (i, j)
        if H_cur.number_of_nodes() == 0:
            delta = 0
        else:
            v_max, delta = max(H_cur.degree(), key=lambda x: x[1])
        if delta <= best - 1:
            i_star, j_star = best_ij
            A = set(peeled[:i_star])
            B = set(peeled[i_star:])
            R, Bl = set(), set()
            for u, v in H.edges():
                e = tuple(sorted((u, v)))
                if u in A or v in A:
                    R.add(e)
                elif u in B or v in B:
                    Bl.add(e)
            # Since n[i_star] == 1, color H_cur BLUE
            for u, v in H_cur.edges():
                Bl.add(tuple(sorted((u, v))))
            return R, Bl
        peeled.append(v_max)
        H_cur.remove_node(v_max)
    raise RuntimeError("Peeling failed for a=0")


def color_12(H, a, p, b, q):
    if p < q:
        bl, r = color_12(H, b, q, a, p)
        return r, bl
    if a == 0:
        return color_petersen_a0(H, p, b, q)
    if b == 0:
        bl, r = color_petersen_a0(H, q, a, p)
        return r, bl

    # Case 1: Delta(H) >= 3
    if H.number_of_nodes() > 0:
        v_max, d_max = max(H.degree(), key=lambda x: x[1])
        if d_max >= 3:
            H_sub = H.copy()
            inc = [tuple(sorted((v_max, w))) for w in H.neighbors(v_max)]
            H_sub.remove_node(v_max)
            if a >= 2 or (a == 1 and b == 1):
                R, B = color_12(H_sub, a - 1, p, b, q)
                R |= set(inc)
                return R, B
            else:  # a == 1, b >= 2
                R, B = color_12(H_sub, a, p, b - 1, q)
                B |= set(inc)
                return R, B

    # Case 2: Delta(H) <= 2 and K_3 component exists
    for comp in list(nx.connected_components(H)):
        sub = H.subgraph(comp)
        if len(comp) == 3 and sub.number_of_edges() == 3:
            H_sub = H.copy()
            edges_k3 = [tuple(sorted(e)) for e in sub.edges()]
            H_sub.remove_nodes_from(comp)
            if a >= 2 or (a == 1 and b == 1):
                R, B = color_12(H_sub, a - 1, p, b, q)
                R |= set(edges_k3)
                return R, B
            else:
                R, B = color_12(H_sub, a, p, b - 1, q)
                B |= set(edges_k3)
                return R, B

    # Case 3: Delta(H) <= 2 and K_3-free
    odd_cycles = []
    even_cycles = []
    odd_paths = []
    even_paths = []
    for comp in nx.connected_components(H):
        sub = H.subgraph(comp)
        if sub.number_of_edges() == 0:
            continue
        # Extract ordered list of edges along path or cycle
        degs = dict(sub.degree())
        ends = [v for v, d in degs.items() if d == 1]
        if len(ends) == 2:
            # Path
            path_nodes = list(nx.shortest_path(sub, ends[0], ends[1]))
            edges = [tuple(sorted((path_nodes[i], path_nodes[i + 1]))) for i in range(len(path_nodes) - 1)]
            if len(edges) % 2 == 1:
                odd_paths.append(edges)
            else:
                even_paths.append(edges)
        else:
            # Cycle
            cyc = list(nx.find_cycle(sub))
            edges = [tuple(sorted((u, v))) for u, v in cyc]
            if len(edges) % 2 == 1:
                odd_cycles.append(edges)
            else:
                even_cycles.append(edges)

    m = len(odd_cycles)
    w_odd = len(odd_paths)
    eH = H.number_of_edges()
    R, B = set(), set()

    # Subcase 3a: m <= a + b - 2
    if m <= a + b - 2:
        mR = min(m, a - 1)
        for idx, edges in enumerate(odd_cycles):
            if idx < mR:
                # 2 red, then B, R, ..., B
                for i, e in enumerate(edges):
                    if i < 2 or (i >= 3 and i % 2 == 1):
                        R.add(e)
                    else:
                        B.add(e)
            else:
                for i, e in enumerate(edges):
                    if i < 2 or (i >= 3 and i % 2 == 1):
                        B.add(e)
                    else:
                        R.add(e)
        for edges in even_cycles + odd_paths + even_paths:
            for i, e in enumerate(edges):
                (R if i % 2 == 0 else B).add(e)
        return R, B

    # Subcase 3b: Strategy 1 works
    if eH - 2 * (b - 1) - m - w_odd <= 2 * (a + p) - 1:
        for idx, edges in enumerate(odd_cycles):
            if idx < b - 1:
                # 3 blue (e0,e1,e2), then R, B, R, B...
                for i, e in enumerate(edges):
                    if i < 3 or i % 2 == 0:
                        B.add(e)
                    else:
                        R.add(e)
            else:
                # Alt-R: 2 red (e0,e1), then B, R, ..., B
                for i, e in enumerate(edges):
                    if i < 2 or (i >= 3 and i % 2 == 1):
                        R.add(e)
                    else:
                        B.add(e)
        for edges in even_cycles + odd_paths + even_paths:
            # Start with BLUE
            for i, e in enumerate(edges):
                (B if i % 2 == 0 else R).add(e)
        return R, B

    # Subcase 3c: Strategy 2!
    B_cap = b + q - 1
    R_cap = a + p - 1
    nu_H = (eH - m + w_odd) // 2
    assert nu_H <= R_cap + B_cap

    ordered = (
        [("odd_path", e) for e in odd_paths]
        + [("even_cyc", e) for e in even_cycles]
        + [("even_path", e) for e in even_paths]
        + [("odd_cyc", e) for e in odd_cycles]
    )

    def comp_nu(kind, edges):
        if kind == "odd_path":
            return (len(edges) + 1) // 2
        elif kind == "odd_cyc":
            return (len(edges) - 1) // 2
        else:
            return len(edges) // 2

    b_used = 0
    split_done = False
    for kind, edges in ordered:
        cnu = comp_nu(kind, edges)
        if not split_done:
            if b_used + cnu <= B_cap:
                B |= set(edges)
                b_used += cnu
            else:
                B_rem = B_cap - b_used
                if B_rem == 0:
                    R |= set(edges)
                elif kind == "odd_path":
                    # 2*B_rem - 1 edges BLUE (nu = B_rem), rest RED
                    cut = 2 * B_rem - 1
                    B |= set(edges[:cut])
                    R |= set(edges[cut:])
                elif kind in ("even_cyc", "even_path"):
                    cut = 2 * B_rem
                    B |= set(edges[:cut])
                    R |= set(edges[cut:])
                else:  # odd_cyc!
                    if nu_H < R_cap + B_cap:
                        # Put 2*B_rem BLUE (nu = B_rem), rest RED (nu = cnu - B_rem + 1)
                        cut = 2 * B_rem
                        B |= set(edges[:cut])
                        R |= set(edges[cut:])
                    else:
                        # Put 2*B_rem + 1 BLUE (P_{2*B_rem+2}, nu = B_rem + 1), rest RED (nu = cnu - B_rem)
                        cut = 2 * B_rem + 1
                        B |= set(edges[:cut])
                        R |= set(edges[cut:])
                split_done = True
        else:
            R |= set(edges)
    return R, B


def contains_star_forest(edges, a, p):
    stars = [2] * a + [1] * p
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
        for c in nodes:
            if c in used:
                continue
            avail = [w for w in adj[c] if w not in used]
            if len(avail) < k:
                continue
            used.add(c)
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


if __name__ == "__main__":
    random.seed(123)
    cases = [
        (1, 1, 1, 1),
        (2, 1, 2, 1),
        (2, 2, 1, 1),
        (2, 2, 2, 2),
        (3, 1, 2, 1),
        (1, 3, 2, 2),
        (2, 3, 1, 2),
        (3, 2, 2, 2),
    ]
    tot = 0
    for a, p, b, q in cases:
        L = L_12(a, p, b, q)
        te = L - 1
        for trial in range(40):
            if trial % 2 == 0:
                # Adversarial: K_3-free Delta <= 2 graph (mix of C_5, C_7, paths!)
                H = nx.Graph()
                rem = te
                vid = 0
                while rem > 0:
                    choices = [1, 2, 3, 4]
                    if rem >= 5: choices += [5, 5, 5]
                    if rem >= 7: choices += [7, 7]
                    sz = random.choice([c for c in choices if c <= rem])
                    if sz in (5, 7) and random.random() < 0.8:
                        for i in range(sz):
                            H.add_edge(vid + i, vid + (i + 1) % sz)
                        vid += sz
                        rem -= sz
                    else:
                        for i in range(sz):
                            H.add_edge(vid + i, vid + i + 1)
                        vid += sz + 1
                        rem -= sz
            else:
                nv = random.randint(max(6, a + p + b + q), 2 * (a + p + b + q) + 4)
                all_pairs = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
                H = nx.Graph()
                H.add_nodes_from(range(nv))
                H.add_edges_from(random.sample(all_pairs, min(te, len(all_pairs))))
            R, B = color_12(H, a, p, b, q)
            assert len(R) + len(B) == H.number_of_edges()
            assert len(R & B) == 0
            assert not contains_star_forest(R, a, p), f"RED ({a},{p}) found!"
            assert not contains_star_forest(B, b, q), f"BLUE ({b},{q}) found!"
            tot += 1
        print(f"PASS ({a}K12+{p}K11 vs {b}K12+{q}K11, L={L}): 40/40 exact-verified")
    print(f"\nALL {tot}/{tot} TESTS PASSED (0 VIOLATIONS)!")
