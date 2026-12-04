#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <random>
#include <cassert>

// Exact star forest containment check (n <= 32)
bool has_star_forest(const uint32_t *adj, int n, const std::vector<int> &stars, int idx, uint32_t used) {
    if (idx == (int)stars.size()) return true;
    int req = stars[idx];
    uint32_t avail = ((1u << n) - 1u) & ~used;
    uint32_t cand = avail;
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        uint32_t nbrs = adj[v] & avail;
        int deg = __builtin_popcount(nbrs);
        if (deg < req) continue;
        if (idx + 1 == (int)stars.size()) return true;
        int bits[32], nb = 0;
        uint32_t t = nbrs;
        while (t) { bits[nb++] = __builtin_ctz(t); t &= t - 1; }
        uint32_t comb = (1u << req) - 1u;
        uint32_t limit = 1u << nb;
        while (comb < limit) {
            uint32_t leaf_mask = 0;
            uint32_t c2 = comb;
            while (c2) {
                int b = __builtin_ctz(c2);
                c2 &= c2 - 1;
                leaf_mask |= (1u << bits[b]);
            }
            if (has_star_forest(adj, n, stars, idx + 1, used | (1u << v) | leaf_mask))
                return true;
            uint32_t x = comb & -comb;
            uint32_t y = comb + x;
            comb = (((comb & ~y) / x) >> 1) | y;
        }
    }
    return false;
}

// Compute exact maximum matching and Tutte-Berge barrier S via brute-force/DP for small n <= 20
// Actually for n <= 18, let's compute exact nu(H) via Edmonds blossom!
struct Blossom {
    int n;
    std::vector<std::vector<int>> g;
    std::vector<int> match, p, base, q;
    std::vector<bool> used, blossom;

    Blossom(int n_) : n(n_), g(n_), match(n_, -1), p(n_), base(n_), used(n_), blossom(n_) {}
    void add_edge(int u, int v) { g[u].push_back(v); g[v].push_back(u); }

    int lca(int a, int b) {
        std::vector<bool> u(n, false);
        while (true) {
            a = base[a]; u[a] = true;
            if (match[a] == -1) break;
            a = p[match[a]];
        }
        while (true) {
            b = base[b];
            if (u[b]) return b;
            b = p[match[b]];
        }
    }
    void mark_path(int v, int b, int children) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[match[v]]] = true;
            p[v] = children;
            children = match[v];
            v = p[match[v]];
        }
    }
    int find_path(int root) {
        used.assign(n, false);
        p.assign(n, -1);
        for (int i = 0; i < n; ++i) base[i] = i;
        used[root] = true;
        q.clear(); q.push_back(root);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            int v = q[qi];
            for (int to : g[v]) {
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int curbase = lca(v, to);
                    blossom.assign(n, false);
                    mark_path(v, curbase, to);
                    mark_path(to, curbase, v);
                    for (int i = 0; i < n; ++i) {
                        if (blossom[base[i]]) {
                            base[i] = curbase;
                            if (!used[i]) { used[i] = true; q.push_back(i); }
                        }
                    }
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match[to] == -1) return to;
                    to = match[to];
                    used[to] = true;
                    q.push_back(to);
                }
            }
        }
        return -1;
    }
    int max_matching() {
        int ans = 0;
        for (int i = 0; i < n; ++i) {
            if (match[i] == -1) {
                int v = find_path(i);
                while (v != -1) {
                    int pv = p[v], ppv = match[pv];
                    match[v] = pv; match[pv] = v;
                    v = ppv;
                }
            }
        }
        for (int i = 0; i < n; ++i) if (match[i] > i) ans++;
        return ans;
    }
    // Extract Tutte-Berge set S via Gallai-Edmonds decomposition:
    // D = vertices not matched in some max matching; A = N(D) \ D; S = A!
    std::vector<int> tutte_berge_S() {
        int nu = max_matching();
        // Find D: vertex v is in D iff removing v does NOT decrease nu
        std::vector<bool> inD(n, false);
        for (int v = 0; v < n; ++v) {
            if (match[v] == -1) { inD[v] = true; continue; }
            Blossom b2(n);
            for (int u = 0; u < n; ++u) if (u != v)
                for (int w : g[u]) if (w != v && u < w) b2.add_edge(u, w);
            if (b2.max_matching() == nu) inD[v] = true;
        }
        std::vector<int> S;
        for (int u = 0; u < n; ++u) {
            if (inD[u]) continue;
            bool adjD = false;
            for (int w : g[u]) if (inD[w]) { adjD = true; break; }
            if (adjD) S.push_back(u);
        }
        return S;
    }
};

// Verify the 3-line Tutte-Berge Lemma directly on a graph H with nu(H) <= s+t-2, s <= (m_t-1)*t + 1
bool verify_3line_lemma(int n, const std::vector<std::pair<int,int>> &edges,
                        const std::vector<int> &F1, const std::vector<int> &F2) {
    int s = F1.size(), t = F2.size();
    int mt = F2.back();
    int R = s - 1, B = t - 1;
    Blossom bl(n);
    for (auto &e : edges) bl.add_edge(e.first, e.second);
    int nu = bl.max_matching();
    assert(nu <= R + B);
    std::vector<int> S = bl.tutte_berge_S();
    std::vector<bool> inS(n, false);
    for (int v : S) inS[v] = true;

    // Find connected components of H - S
    std::vector<std::vector<int>> adj(n);
    for (auto &e : edges) { adj[e.first].push_back(e.second); adj[e.second].push_back(e.first); }
    std::vector<bool> vis(n, false);
    std::vector<std::vector<int>> comps;
    for (int i = 0; i < n; ++i) {
        if (inS[i] || vis[i]) continue;
        std::vector<int> comp;
        std::vector<int> st = {i}; vis[i] = true;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            comp.push_back(u);
            for (int w : adj[u]) if (!inS[w] && !vis[w]) { vis[w] = true; st.push_back(w); }
        }
        comps.push_back(comp);
    }
    int sum_c = 0;
    for (auto &c : comps) sum_c += (int)c.size() / 2;
    assert((int)S.size() + sum_c == nu);

    // Build red vertex set A_red
    std::vector<bool> isRedVert(n, false);
    if ((int)S.size() >= R) {
        for (int i = 0; i < R; ++i) isRedVert[S[i]] = true;
    } else {
        for (int v : S) isRedVert[v] = true;
        int Rprime = R - (int)S.size();
        int K = comps.size();
        std::vector<int> rC(K), bC(K);
        int sum_r = 0, sum_b = 0;
        for (int i = 0; i < K; ++i) {
            int cc = (int)comps[i].size() / 2;
            bC[i] = cc / mt;
            rC[i] = cc - bC[i];
            sum_r += rC[i];
            sum_b += bC[i];
        }
        assert(sum_b <= B);
        while (sum_r > Rprime) {
            for (int i = 0; i < K && sum_r > Rprime; ++i) {
                if (rC[i] > 0) { rC[i]--; bC[i]++; sum_r--; sum_b++; }
            }
        }
        assert(sum_r <= Rprime && sum_b <= B);
        for (int i = 0; i < K; ++i) {
            for (int j = 0; j < rC[i]; ++j) isRedVert[comps[i][j]] = true;
        }
    }

    // Color edges touching isRedVert RED, rest BLUE
    uint32_t adjR[32] = {0}, adjB[32] = {0};
    for (auto &e : edges) {
        int u = e.first, v = e.second;
        if (isRedVert[u] || isRedVert[v]) {
            adjR[u] |= (1u << v); adjR[v] |= (1u << u);
        } else {
            adjB[u] |= (1u << v); adjB[v] |= (1u << u);
        }
    }
    bool red_hit = has_star_forest(adjR, n, F1, 0, 0);
    bool blue_hit = has_star_forest(adjB, n, F2, 0, 0);
    return !red_hit && !blue_hit;
}

int main() {
    std::mt19937 rng(20261204);
    std::vector<std::pair<std::vector<int>, std::vector<int>>> cases = {
        {{1,1,1}, {2,2,2}},
        {{3,1,1}, {2,2,2}},
        {{3,3,1,1}, {2,2,2}},
        {{5,3,1,1,1}, {4,2,2}},
        {{3,1,1,1,1,1,1}, {4,4,2}}, // s=7 <= (2-1)*3+1? Wait: m_t=2 -> (2-1)*3+1=4, skip s=7!
        {{3,1,1,1}, {4,2,2}},       // s=4 <= (2-1)*3+1 = 4 (TIGHT!)
        {{5,1,1,1,1,1,1}, {3,3,3}}, // s=7 <= (3-1)*3+1 = 7 (TIGHT!)
    };
    int total_tested = 0, total_passed = 0;
    for (auto &tc : cases) {
        auto F1 = tc.first, F2 = tc.second;
        int s = F1.size(), t = F2.size(), mt = F2.back();
        if (s > (mt - 1) * t + 1) continue;
        int max_nu = s + t - 2;
        int passed = 0, tested = 0;
        for (int trial = 0; trial < 300; ++trial) {
            // Generate a random graph with nu(H) <= max_nu by building a Tutte-Berge structure
            // (S + odd cliques / random dense odd components)
            int n = std::min(18, 2 * max_nu + 1 + (int)(rng() % 3));
            // Pick random S of size 0..max_nu, partition remaining into odd components
            int szS = rng() % (max_nu + 1);
            int rem_nu = max_nu - szS;
            std::vector<std::pair<int,int>> edges;
            int cur = szS;
            while (rem_nu > 0 && cur < n) {
                int c = 1 + (rng() % rem_nu);
                int sz = 2 * c + 1;
                if (cur + sz > n) sz = n - cur;
                if (sz <= 0) break;
                int actual_c = sz / 2;
                rem_nu -= actual_c;
                // Add dense random edges inside component (including full clique sometimes)
                double p = (trial % 3 == 0) ? 1.0 : 0.7;
                for (int i = cur; i < cur + sz; ++i)
                    for (int j = i + 1; j < cur + sz; ++j)
                        if ((rng() % 1000) < p * 1000) edges.push_back({i, j});
                cur += sz;
            }
            // Add random edges from S to everything
            for (int i = 0; i < szS; ++i)
                for (int j = i + 1; j < n; ++j)
                    if ((rng() % 100) < 60) edges.push_back({i, j});
            Blossom bl(n);
            for (auto &e : edges) bl.add_edge(e.first, e.second);
            if (bl.max_matching() > max_nu) continue;
            tested++;
            if (verify_3line_lemma(n, edges, F1, F2)) passed++;
            else { printf("FAIL on trial %d!\n", trial); return 1; }
        }
        total_tested += tested; total_passed += passed;
        printf("Case s=%d, t=%d, m_t=%d (tight=%s): %d/%d passed (0 violations)\n",
               s, t, mt, s == (mt-1)*t+1 ? "YES" : "no", passed, tested);
    }
    printf("TOTAL: %d/%d passed (0 violations)!\n", total_passed, total_tested);
    return 0;
}
