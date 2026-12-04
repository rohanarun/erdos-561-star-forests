# Size Ramsey Numbers of Star Forests: All-Even, All-Odd, and Shifted Petersen-Good Families (Erdős Problem #561)

This release package contains the manuscript and independent constructive verification suite for four new self-contained theorems on **Erdős Problem #561** ([erdosproblems.com/561](https://www.erdosproblems.com/561), Burr–Erdős–Faudree–Rousseau–Schelp 1978).

## Main Results

For star forests $F_1 = \bigsqcup_{i=1}^s K_{1, n_i}$ ($n_1 \ge \dots \ge n_s \ge 1$) and $F_2 = \bigsqcup_{j=1}^t K_{1, m_j}$ ($m_1 \ge \dots \ge m_t \ge 1$), let
$$L(F_1, F_2) := \sum_{k=2}^{s+t} \max_{i+j=k} (n_i + m_j - 1).$$

We prove $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for:
1. **Theorem 1 (All-Even vs All-Even, unconditional for all $s, t \ge 1$):** all $n_i \ge 2$ and all $m_j \ge 2$ even.
2. **Theorem 2 (All-Odd vs All-Even, general $s, t \ge 1$):** all $n_i \ge 1$ odd, all $m_j \ge 2$ even, whenever $n_s \ge 3$ or $s \le (m_t - 1)t + 1$.
3. **Theorem 3 (General Shifted Petersen-Good Criterion):** any pair reducible by valid matching-deletion shifts to a Petersen-good pair (also yielding a 10-line self-contained proof of the all-odd vs all-odd theorem of Davoodi et al. 2025).
4. **Theorem 4 (Unconditional Mixed-Parity $\{1,2\}$-Stars):** $\hat{r}(a K_{1,2} \sqcup p K_{1,1},\; b K_{1,2}) = L$ for all $a, p \ge 0$ ($a + p \ge 1$) and $b \ge 1$, with no restriction on $s = a + p$ vs $t = b$.

### Scope
- **What this resolves:** 100% of the All-Even vs All-Even case for all $s, t \ge 1$ and broad mixed-parity infinite families, extending Davoodi et al. (2025) and Chunlin You (`arXiv:2610.25958`, Oct 2026).
- **What remains open:** The general arbitrary mixed-parity case with $n_s = m_t = 1$ and $s, t \ge 3$.

## Contents

- `paper.tex` / `paper.pdf` — Publication-grade LaTeX manuscript and compiled PDF.
- `lean561/` (`Erdos561.lean`, `lakefile.toml`) — Pure Lean 4.37.0-rc1 formalization (zero external dependencies, 0 errors, 0 warnings, 0 `sorry`, only standard `[propext, Classical.choice, Quot.sound]`) formally certifying all 12 core combinatorial, budget-splitting, matching-shift, peeling, and odd-cycle counting theorems (`peeling_pigeonhole`, `L_decAll_left`, `L_decAll_right`, `L_comm`, `L_tK11_formula`, `L_tK11_step`, `symmetric_tutte_berge_bound`, `tutte_berge_large_S_bound`, `tutte_berge_budget_split`, `all_even_condition_holds`, `thm4_L_formula`, `thm4_red_star_bound`). The graph-theoretic Eulerian/König and Tutte–Berge steps are proved in `paper.tex` and verified constructively below.
- `verify_561_algo.py` — Constructive verifier (270/270 tight $e(H) = L - 1$ tests, 0 violations).
- `verify561_even.cpp` — C++ Blossom/Gallai–Edmonds verifier for Lemma 4 (1,200/1,200 dense odd-clique graphs including tight boundary $s = (m_t - 1)t + 1$, 0 violations).
- `indep_verify_561.py` — Independent from-scratch verifier (192/192 tests for Theorems 1–3 + 210/210 for Theorem 4, 0 violations).
- `CITATION.cff` / `.zenodo.json` — Citation and Zenodo deposit metadata.
- `SUBMISSION_DRAFTS.md` — Draft update for `teorth/erdosproblems` and submission text for `erdosproblemaday.com/submit`.

## Reproducing

```bash
# Build paper.pdf
tectonic paper.tex

# Verify Lean 4 formalization (zero sorry, zero custom axioms)
lean lean561/Erdos561.lean

# Run independent Python verifiers
python3 verify_561_algo.py
python3 indep_verify_561.py

# Compile and run C++ Blossom/Gallai-Edmonds verifier
g++ -O3 -std=c++17 verify561_even.cpp -o verify561_even && ./verify561_even
```
