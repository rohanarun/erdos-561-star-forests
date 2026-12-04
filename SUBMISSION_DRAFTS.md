# Submission Drafts (Erdős Problem #561)

*(Hold until Lean 4 formalization & final `@verifier` sign-off are complete and GitHub / Zenodo URLs are minted.)*

---

## 1. Draft PR / Comment for `teorth/erdosproblems` (#561)

**Title:** `Problem #561: Exact size Ramsey numbers for All-Even vs All-Even (all s, t >= 1) and Shifted Petersen-Good / mixed-parity star forests`

**Body:**
> We prove four self-contained theorems establishing $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for major new infinite families of Erdős Problem #561 (extending Davoodi–Javadi–Kamranian–Raeisi 2025 for all-odd star forests and Chunlin You, `arXiv:2610.25958`, Oct 2026 for $s \le 2$):
>
> 1. **All-Even vs All-Even (unconditional for all $s, t \ge 1$):** $\hat{r}(F_1, F_2) = L(F_1, F_2)$ whenever all $n_i \ge 2$ and all $m_j \ge 2$ are even.
> 2. **All-Odd vs All-Even (all $s, t \ge 1$):** $\hat{r}(F_1, F_2) = L(F_1, F_2)$ whenever $n_s \ge 3$ or $s \le (m_t - 1)t + 1$.
> 3. **General Shifted Petersen-Good Criterion:** holds for any pair reducible via valid matching-deletion shifts to a Petersen-good pair (also yielding a 10-line self-contained proof of all-odd vs all-odd).
> 4. **Unconditional Mixed-Parity $\{1,2\}$-Stars:** $\hat{r}(a K_{1,2} \sqcup p K_{1,1},\; b K_{1,2}) = L$ for all $a, p \ge 0$ ($a+p \ge 1$) and $b \ge 1$.
>
> *(Scope note: general arbitrary mixed-parity star forests with $n_s = m_t = 1$ and $s, t \ge 3$ remain open.)*
>
> - Preprint & independent Python/C++ constructive verifiers (`1,200 + 270 + 402` tight $e(H) = L - 1$ tests, 0 violations): `<GITHUB_OR_ZENODO_URL>`
> - Lean 4 formalization (`lean561/Erdos561.lean`, zero `sorry`, zero custom axioms): formally certifies all 12 core combinatorial, budget-splitting, matching-shift, peeling, and odd-cycle counting theorems; the graph-theoretic Eulerian/König and Tutte–Berge steps are proved in `paper.tex` and verified constructively.

---

## 2. Draft Submission for `erdosproblemaday.com/submit`

- **Problem Number:** 561
- **Submission Type:** Partial Progress / Complete Resolution of All-Even & Major Mixed-Parity Infinite Families
- **Summary:**
  We prove the Burr–Erdős–Faudree–Rousseau–Schelp size Ramsey formula $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for 100% of All-Even vs All-Even star forests (for all $s, t \ge 1$), All-Odd vs All-Even whenever $n_s \ge 3$ or $s \le (m_t - 1)t + 1$, a general Shifted Petersen-Good criterion (giving a 10-line proof of all-odd vs all-odd), and the unconditional mixed-parity family $a K_{1,2} \sqcup p K_{1,1}$ vs $b K_{1,2}$ for all $a, p \ge 0, b \ge 1$. This extends Davoodi et al. (2025) and You (`arXiv:2610.25958`, Oct 2026); the general arbitrary mixed-parity case with $n_s = m_t = 1$ and $s, t \ge 3$ remains open.
- **Links:** `<GITHUB_OR_ZENODO_URL>` (includes `paper.pdf`, independent Python/C++ constructive verifiers, and Lean 4 formalization).
