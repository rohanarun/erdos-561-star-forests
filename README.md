# Size Ramsey Numbers of Star Forests: All-Even, All-{1,2}, All s = t <= 4, and Universal Lovász Deficiency Bounds (Erdős Problem #561)

This release package (`v3.0.0`) contains the manuscript, compiled PDF, Lean 4 formalization, and independent constructive verification suite for **eleven self-contained theorems** on **Erdős Problem #561** ([erdosproblems.com/561](https://www.erdosproblems.com/561), Burr–Erdős–Faudree–Rousseau–Schelp 1978).

## Main Results

For star forests $F_1 = \bigsqcup_{i=1}^s K_{1, n_i}$ ($n_1 \ge \dots \ge n_s \ge 1$) and $F_2 = \bigsqcup_{j=1}^t K_{1, m_j}$ ($m_1 \ge \dots \ge m_t \ge 1$), let
$$L(F_1, F_2) := \sum_{k=2}^{s+t} \max_{i+j=k} (n_i + m_j - 1).$$

We prove $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for:
1. **Theorem 1 (All-Even vs All-Even, unconditional for all $s, t \ge 1$):** all $n_i \ge 2$ and all $m_j \ge 2$ even.
2. **Theorem 2 (All-Odd vs All-Even, general $s, t \ge 1$):** all $n_i \ge 1$ odd, all $m_j \ge 2$ even, whenever $n_s \ge 3$ or $s \le (m_t - 1)t + 1$.
3. **Theorem 3 (General Shifted Petersen-Good Criterion):** any pair reducible by valid matching-deletion shifts to a Petersen-good pair (also yielding a 10-line self-contained proof of Davoodi et al. 2025 for all-odd vs all-odd).
4. **Theorem 4 (Mixed-Parity $\{1,2\}$-Stars vs Uniform $b K_{1,2}$):** $\hat{r}(a K_{1,2} \sqcup p K_{1,1},\; b K_{1,2}) = L$.
5. **Theorem 5 (Odd-Leaf Tutte–Berge Reduction):** $\hat{r}(F_1, F_2) = L$ for **100% of All-Odd vs All-Even with $t \in \{1, 2, 3\}$** (and whenever $\sum \lfloor(n_i-1)/2\rfloor \ge \lfloor t/2 \rfloor$).
6. **Theorem 6 (Universal & Sharp Even-Odd Lovász Deficiency Edge-Bounds + Defect-Shifting):** $e(G) \ge \frac{D(D+1)}{2} d(G)$ and $e(G) \ge \lceil D d(G)/\alpha \rceil \frac{(D+1)^2}{2}$, yielding **100% of arbitrary mixed-parity #561 whenever $n_s + m_t \ge 2(s+t)$** and all uniform-tail pairs.
7. **Theorem 7 (All-Odd $F_1$ vs Uniform Even $t K_{1,m}$, unconditional):** all $s, t \ge 1$ and all even $m \ge 2$.
8. **Theorem 8 (All $\{1,2\}$-Star Forests, unconditional mixed parity):** $\hat{r}(a K_{1,2} \sqcup p K_{1,1},\; b K_{1,2} \sqcup q K_{1,1}) = L$ for all $a, b, p, q$.
9. **Theorem 9 (All $s = t = 3$ Star Forests, unconditional mixed parity):** $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for all $n_1 \ge n_2 \ge n_3 \ge 1$ and $m_1 \ge m_2 \ge m_3 \ge 1$.
10. **Theorem 10 (Universal Inductive Tail Reduction & $r$-Step Lovász Component Peeling):** 3-line inductive tail reduction, 6-line $r$-step peeling bound $e(H_{k-2}) < \frac{D(D+r+1)}{2}$, Even-$D$ $k_1 = 0$ sharpening, and universal $K_{1,1}$-deletion drop $\le m_1$.
11. **Theorem 11 (All $s = t = 4$ Star Forests, unconditional mixed parity):** $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for all $n_1 \ge n_2 \ge n_3 \ge n_4 \ge 1$ and $m_1 \ge m_2 \ge m_3 \ge m_4 \ge 1$ — extending Chunlin You (`arXiv:2610.25958`, Oct 2026) from $s \le 2$ all the way to $s = t = 3$ and $s = t = 4$!

### Scope
- **What this resolves:** 100% of All-Even vs All-Even ($s, t \ge 1$), All $s = t = 3$, All $s = t = 4$, All $\{1,2\}$-star forests, All-Odd vs $t K_{1,m}$, All-Odd vs All-Even for $t \le 3$, and arbitrary mixed-parity for $n_s + m_t \ge 2(s + t)$.
- **What remains open:** The general arbitrary mixed-parity case with $n_s = m_t = 1$ and $\max(s, t) \ge 5$ (or asymmetric $s, t \ge 3$ with $s \ne t$).

## Contents

- `paper.tex` / `paper.pdf` — Publication-grade LaTeX manuscript and compiled PDF.
- `lean561/` (`Erdos561.lean`, `lakefile.toml`) — Pure Lean 4.37.0-rc1 formalization (1,287 lines, zero external deps, 0 errors, 0 warnings, 0 `sorry`, only standard `[propext, Classical.choice, Quot.sound]`) formally certifying all **31 core theorems** (12 Wave 1 + 15 Wave 2 + 4 Wave 3: `thm10_r_step_peeling_bound`, `thm10_even_D_r_step_sharpening`, full list-level `thm10_K11_deletion_drop_bound`, and `thm11_s4_t4_infinity_bounds`).
- `verify_561_algo.py`, `verify561_even.cpp`, `verify_561_12.py`, `indep_verify_561.py` — Independent constructive verifiers across tight $e(H) = L - 1$ graphs (0 violations).
- `CITATION.cff` / `.zenodo.json` — Citation and Zenodo deposit metadata (`v2.0.0`).
- `SUBMISSION_DRAFTS.md` — Draft update for `teorth/erdosproblems` and submission text for `erdosproblemaday.com/submit`.

## Reproducing

```bash
tectonic paper.tex
lean lean561/Erdos561.lean
python3 verify_561_algo.py
python3 verify_561_12.py
python3 indep_verify_561.py
g++ -O3 -std=c++17 verify561_even.cpp -o verify561_even && ./verify561_even
```
