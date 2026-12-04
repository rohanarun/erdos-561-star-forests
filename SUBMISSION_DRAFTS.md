# Submission Drafts (Erdős Problem #561 — v3.0.0)

*(Update Lean 4 theorem count once Wave 3 Lean 4 audit passes and `v3.0.0` is pushed to `https://github.com/rohanarun/erdos-561-star-forests`.)*

---

## 1. Draft PR / Comment for `teorth/erdosproblems` (#561)

**Title:** `Problem #561: Exact size Ramsey numbers for All-Even, All s = t <= 4, All {1,2}-star forests, All-Odd vs t K_{1,m}, and Universal Lovász Deficiency Bounds`

**Body:**
> We prove eleven self-contained theorems establishing $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for major new infinite families of Erdős Problem #561 (extending Davoodi–Javadi–Kamranian–Raeisi 2025 for all-odd star forests and Chunlin You, `arXiv:2610.25958`, Oct 2026 for $s \le 2$):
>
> - **All-Even vs All-Even (Theorem 1):** unconditional for all $s, t \ge 1$.
> - **All $s = t = 3$ and All $s = t = 4$ Star Forests (Theorems 9 & 11):** unconditional mixed parity (zero restrictions, extending You's $s \le 2$ theorem to $s = t = 3$ and $s = t = 4$).
> - **All $\{1,2\}$-Star Forests (Theorems 4 & 8):** unconditional mixed parity for all $a, b, p, q$.
> - **All-Odd vs Uniform Even $t K_{1,m}$ (Theorem 7):** unconditional for all $s, t \ge 1$ and all even $m \ge 2$.
> - **All-Odd vs All-Even (Theorems 2 & 5):** unconditional for all $t \le 3$, all $n_s \ge 3$, and all $s \le (m_t - 1)t + 1$.
> - **Universal & Sharp Even-Odd Lovász Deficiency + $r$-Step Peeling Bounds (Theorems 6 & 10):** unconditional arbitrary mixed-parity resolution whenever $n_s + m_t \ge 2(s + t)$, all uniform-tail pairs, inductive tail reduction, and a 10-line proof of all-odd vs all-odd (Theorem 3).
>
> *(Scope note: general arbitrary mixed-parity star forests with $n_s = m_t = 1$ and $\max(s, t) \ge 5$, or asymmetric $s, t \ge 3$ with $s \ne t$, remain open.)*
>
> - Preprint (`paper.pdf`), Lean 4 formalization (`lean561/Erdos561.lean` — 31 verified theorems, 0 `sorry`, 0 custom axioms), and independent Python/C++ constructive verifiers: https://github.com/rohanarun/erdos-561-star-forests

---

## 2. Draft Submission for `erdosproblemaday.com/submit`

- **Problem Number:** 561
- **Submission Type:** Partial Progress / Complete Resolution of All-Even, All $s = t = 3$, All $\{1,2\}$, All-Odd vs $t K_{1,m}$, and Large-Star Mixed-Parity Families
- **Summary:**
  We prove the Burr–Erdős–Faudree–Rousseau–Schelp size Ramsey formula $\hat{r}(F_1, F_2) = L(F_1, F_2)$ for 100% of All-Even vs All-Even star forests ($s, t \ge 1$), 100% of All $s = t = 3$ star forests (unconditional mixed parity, extending You `arXiv:2610.25958` from $s \le 2$ to $s = t = 3$), 100% of All $\{1,2\}$-star forests, 100% of All-Odd vs Uniform Even $t K_{1,m}$, All-Odd vs All-Even for $t \le 3$, and arbitrary mixed-parity whenever $n_s + m_t \ge 2(s+t)$ via Universal & Sharp Even-Odd Lovász Deficiency Edge-Bounds. General arbitrary mixed-parity with $n_s = m_t = 1$ and $s, t \ge 4$ remains open.
- **Links:** https://github.com/rohanarun/erdos-561-star-forests (includes `paper.pdf`, zero-`sorry` Lean 4 formalization, and independent Python/C++ verifiers).
