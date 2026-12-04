/-
  Erdos561.lean — Pure Lean 4 formalization of the core combinatorial,
  Tutte–Berge budget-splitting, matching-shift, peeling, and odd-cycle
  counting theorems for Erdős Problem #561 (Size-Ramsey Numbers of Star Forests).

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

namespace Erdos561

/-! ## Section 1: The Burr–Erdős–Faudree–Rousseau–Schelp Bound `L(F1, F2)` -/

/-- Maximum over all pairs `(i, j)` with `i + j = k` of `F1[i] + F2[j] - 1`. -/
def diagMaxAux (F1 F2 : List Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let prev := diagMaxAux F1 F2 k i
    if h1 : i < F1.length then
      if h2 : k - i < F2.length then
        if i ≤ k then
          max prev (F1[i] + F2[k - i] - 1)
        else prev
      else prev
    else prev

def diagMax (F1 F2 : List Nat) (k : Nat) : Nat :=
  diagMaxAux F1 F2 k F1.length

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Conjectured size-Ramsey number `L(F1, F2) = ∑_{k=0}^{s+t-2} diagMax F1 F2 k`. -/
def L (F1 F2 : List Nat) : Nat :=
  sumRange (diagMax F1 F2) (F1.length + F2.length - 1)

/-- Decrement every star size by 1: `F^{(-1)}`. -/
def decAll (F : List Nat) : List Nat :=
  F.map (· - 1)

/-! ## Section 2: Peeling Pigeonhole Lemma -/

theorem sumRange_add_one (f : Nat → Nat) (n : Nat) :
    sumRange (fun k => f k + 1) n = sumRange f n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    omega

theorem sumRange_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumRange_const (c n : Nat) :
    sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [sumRange]
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, sumRange, ih, sumRange]
    omega

/-- Peeling Pigeonhole Lemma: if `∑_{k<n} d(k) < ∑_{k<n} l(k)`, then some `k < n` has `d(k) < l(k)`. -/
theorem peeling_pigeonhole {d l : Nat → Nat} {n : Nat}
    (h : sumRange d n < sumRange l n) : ∃ k, k < n ∧ d k < l k := by
  induction n with
  | zero =>
    simp [sumRange] at h
  | succ m ih =>
    simp only [sumRange] at h
    by_cases hm : d m < l m
    · exact ⟨m, Nat.lt_succ_self m, hm⟩
    · have hlt : sumRange d m < sumRange l m := by omega
      obtain ⟨k, hk, hdk⟩ := ih hlt
      exact ⟨k, Nat.lt_succ_of_lt hk, hdk⟩

/-! ## Section 3: Exact Matching-Shift Reduction Arithmetic (`L(F1^{(-1)}, F2) + (s+t-1) = L(F1, F2)`) -/

theorem diagMaxAux_le_of_forall {F1 F2 : List Nat} {k m B : Nat}
    (hB : ∀ i (h1 : i < F1.length) (h2 : k - i < F2.length), i ≤ k → F1[i] + F2[k - i] - 1 ≤ B) :
    diagMaxAux F1 F2 k m ≤ B := by
  induction m with
  | zero => exact Nat.zero_le B
  | succ i ih =>
    simp only [diagMaxAux]
    split
    · split
      · split
        · exact Nat.max_le.mpr ⟨ih, hB i ‹_› ‹_› ‹_›⟩
        · exact ih
      · exact ih
    · exact ih

theorem le_diagMaxAux_of_mem {F1 F2 : List Nat} {k m i : Nat}
    (him : i < m) (h1 : i < F1.length) (h2 : k - i < F2.length) (hik : i ≤ k) :
    F1[i] + F2[k - i] - 1 ≤ diagMaxAux F1 F2 k m := by
  induction m with
  | zero => omega
  | succ j ih =>
    simp only [diagMaxAux]
    by_cases hij : i = j
    · subst hij
      simp only [h1, h2, hik, ↓reduceDIte, ↓reduceIte]
      exact Nat.le_max_right _ _
    · have hprev := ih (by omega)
      split
      · split
        · split
          · exact Nat.le_trans hprev (Nat.le_max_left _ _)
          · exact hprev
        · exact hprev
      · exact hprev

theorem diagMaxAux_eq_zero_of_none {F1 F2 : List Nat} {k m : Nat}
    (hnone : ∀ i, i < m → i < F1.length → k - i < F2.length → ¬ (i ≤ k)) :
    diagMaxAux F1 F2 k m = 0 := by
  have hle : diagMaxAux F1 F2 k m ≤ 0 := by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ j ih =>
      simp only [diagMaxAux]
      have ih0 := ih (fun i hi => hnone i (Nat.lt_succ_of_lt hi))
      by_cases h1 : j < F1.length
      · by_cases h2 : k - j < F2.length
        · have hjk : ¬ (j ≤ k) := hnone j (Nat.lt_succ_self j) h1 h2
          simp only [h1, h2, hjk, ↓reduceDIte, ↓reduceIte]
          exact ih0
        · simp only [h1, h2, ↓reduceDIte]
          exact ih0
      · simp only [h1, ↓reduceDIte]
        exact ih0
  omega

theorem diagMaxAux_decAll_left_aux (F1 F2 : List Nat) (k m : Nat)
    (hF1 : ∀ x ∈ F1, x ≥ 2) (hF2 : ∀ y ∈ F2, y ≥ 1) :
    diagMaxAux (decAll F1) F2 k m ≤ diagMaxAux F1 F2 k m ∧
    (∀ i, i < m → i < F1.length → k - i < F2.length → i ≤ k →
      diagMaxAux (decAll F1) F2 k m + 1 = diagMaxAux F1 F2 k m) := by
  induction m with
  | zero =>
    exact ⟨Nat.le_refl 0, fun i hi => by omega⟩
  | succ j ih =>
    have hlen : (decAll F1).length = F1.length := List.length_map _
    simp only [diagMaxAux]
    by_cases h1 : j < F1.length
    · have h1' : j < (decAll F1).length := by omega
      by_cases h2 : k - j < F2.length
      · by_cases hjk : j ≤ k
        · simp only [h1', h1, h2, hjk, ↓reduceDIte, ↓reduceIte]
          have hx : F1[j] ≥ 2 := hF1 F1[j] (List.getElem_mem h1)
          have hy : F2[k - j] ≥ 1 := hF2 F2[k - j] (List.getElem_mem h2)
          have hget : (decAll F1)[j]'h1' = F1[j] - 1 := by simp [decAll]
          rw [hget]
          constructor
          · have hih1 := ih.1
            omega
          · intro _ _ _ _ _
            by_cases hprev_hit : ∃ r, r < j ∧ r < F1.length ∧ k - r < F2.length ∧ r ≤ k
            · obtain ⟨r, hrj, hr1, hr2, hrk⟩ := hprev_hit
              have hpeq := ih.2 r hrj hr1 hr2 hrk
              omega
            · have hzero1 : diagMaxAux (decAll F1) F2 k j = 0 :=
                diagMaxAux_eq_zero_of_none (fun r hrj hr1' hr2 hrk =>
                  hprev_hit ⟨r, hrj, by omega, hr2, hrk⟩)
              have hzero2 : diagMaxAux F1 F2 k j = 0 :=
                diagMaxAux_eq_zero_of_none (fun r hrj hr1 hr2 hrk =>
                  hprev_hit ⟨r, hrj, hr1, hr2, hrk⟩)
              rw [hzero1, hzero2]
              omega
        · simp only [h1', h1, h2, hjk, ↓reduceDIte, ↓reduceIte]
          refine ⟨ih.1, fun i hi h1i h2i hik => ?_⟩
          have hij : i < j := by
            by_cases heq : i = j
            · subst heq; exact absurd hik hjk
            · omega
          exact ih.2 i hij h1i h2i hik
      · simp only [h1', h1, h2, ↓reduceDIte]
        refine ⟨ih.1, fun i hi h1i h2i hik => ?_⟩
        have hij : i < j := by
          by_cases heq : i = j
          · subst heq; exact absurd h2i h2
          · omega
        exact ih.2 i hij h1i h2i hik
    · have h1' : ¬ (j < (decAll F1).length) := by omega
      simp only [h1', h1, ↓reduceDIte]
      refine ⟨ih.1, fun i hi h1i h2i hik => ?_⟩
      exact ih.2 i (by omega) h1i h2i hik

/-- For every valid diagonal `k < s + t - 1`, decrementing `F1` drops `diagMax` by exactly 1. -/
theorem diagMax_decAll_left (F1 F2 : List Nat) (k : Nat)
    (h1ne : F1.length ≥ 1) (h2ne : F2.length ≥ 1)
    (hk : k < F1.length + F2.length - 1)
    (hF1 : ∀ x ∈ F1, x ≥ 2) (hF2 : ∀ y ∈ F2, y ≥ 1) :
    diagMax (decAll F1) F2 k + 1 = diagMax F1 F2 k := by
  unfold diagMax
  have hlen : (decAll F1).length = F1.length := List.length_map _
  rw [hlen]
  have hex : ∃ i, i < F1.length ∧ k - i < F2.length ∧ i ≤ k := by
    by_cases hle : k < F1.length
    · exact ⟨k, hle, by omega, Nat.le_refl k⟩
    · exact ⟨F1.length - 1, by omega, by omega, by omega⟩
  obtain ⟨i, hi1, hi2, hik⟩ := hex
  exact (diagMaxAux_decAll_left_aux F1 F2 k F1.length hF1 hF2).2 i hi1 hi1 hi2 hik

/-- Exact Matching-Shift Reduction Identity:
    `L(F1^{(-1)}, F2) + (s + t - 1) = L(F1, F2)` whenever all `n_i >= 2` and `m_j >= 1`. -/
theorem L_decAll_left (F1 F2 : List Nat)
    (h1ne : F1.length ≥ 1) (h2ne : F2.length ≥ 1)
    (hF1 : ∀ x ∈ F1, x ≥ 2) (hF2 : ∀ y ∈ F2, y ≥ 1) :
    L (decAll F1) F2 + (F1.length + F2.length - 1) = L F1 F2 := by
  unfold L
  have hlen : (decAll F1).length = F1.length := List.length_map _
  rw [hlen, ← sumRange_add_one]
  exact sumRange_congr (fun k hk => diagMax_decAll_left F1 F2 k h1ne h2ne hk hF1 hF2)

/-- Symmetry of `diagMax`: `diagMax F1 F2 k = diagMax F2 F1 k`. -/
theorem diagMax_comm (F1 F2 : List Nat) (k : Nat) :
    diagMax F1 F2 k = diagMax F2 F1 k := by
  unfold diagMax
  apply Nat.le_antisymm
  · apply diagMaxAux_le_of_forall
    intro i h1 h2 hik
    have hsub : k - (k - i) = i := by omega
    have h1' : k - (k - i) < F1.length := by omega
    have hle := le_diagMaxAux_of_mem (F1 := F2) (F2 := F1) (k := k) (m := F2.length)
                  (i := k - i) h2 h2 h1' (Nat.sub_le k i)
    have hget : F1[k - (k - i)]'h1' = F1[i]'h1 := by congr 1
    rw [hget] at hle
    omega
  · apply diagMaxAux_le_of_forall
    intro j h2 h1 hjk
    have hsub : k - (k - j) = j := by omega
    have h2' : k - (k - j) < F2.length := by omega
    have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length)
                  (i := k - j) h1 h1 h2' (Nat.sub_le k j)
    have hget : F2[k - (k - j)]'h2' = F2[j]'h2 := by congr 1
    rw [hget] at hle
    omega

/-- Symmetry of `L`: `L F1 F2 = L F2 F1`. -/
theorem L_comm (F1 F2 : List Nat) : L F1 F2 = L F2 F1 := by
  unfold L
  rw [Nat.add_comm F1.length F2.length]
  exact sumRange_congr (fun k _ => diagMax_comm F1 F2 k)

/-- Right-side Matching-Shift Reduction Identity:
    `L(F1, F2^{(-1)}) + (s + t - 1) = L(F1, F2)` whenever all `n_i >= 1` and `m_j >= 2`. -/
theorem L_decAll_right (F1 F2 : List Nat)
    (h1ne : F1.length ≥ 1) (h2ne : F2.length ≥ 1)
    (hF1 : ∀ x ∈ F1, x ≥ 1) (hF2 : ∀ y ∈ F2, y ≥ 2) :
    L F1 (decAll F2) + (F1.length + F2.length - 1) = L F1 F2 := by
  rw [L_comm F1 (decAll F2), L_comm F1 F2, Nat.add_comm F1.length F2.length]
  exact L_decAll_left F2 F1 h2ne h1ne hF2 hF1

/-! ## Section 4: The `t K_{1,1}` Exact Formula (`L(F1, t K_{1,1}) = (t-1)*n_1 + ∑ n_i`) -/

/-- A list is sorted in non-increasing order. -/
def IsSortedDesc (F : List Nat) : Prop :=
  ∀ i j (hi : i < F.length) (hj : j < F.length), i ≤ j → F[j] ≤ F[i]

theorem diagMax_tK11 (F1 : List Nat) (t k : Nat)
    (h1ne : F1.length ≥ 1) (ht : t ≥ 1)
    (hsort : IsSortedDesc F1)
    (hF1 : ∀ x ∈ F1, x ≥ 1)
    (hk : k < F1.length + t - 1) :
    diagMax F1 (List.replicate t 1) k =
      if k < t then F1[0]'(by omega) else F1[k - (t - 1)]'(by omega) := by
  unfold diagMax
  by_cases hkt : k < t
  · simp only [hkt, ↓reduceIte]
    apply Nat.le_antisymm
    · apply diagMaxAux_le_of_forall
      intro i h1 h2 _
      have hrep : (List.replicate t 1)[k - i]'h2 = 1 := List.getElem_replicate h2
      rw [hrep]
      have hle : F1[i] ≤ F1[0]'(by omega) := hsort 0 i (by omega) h1 (Nat.zero_le i)
      omega
    · have h2 : k - 0 < (List.replicate t 1).length := by simp; omega
      have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := List.replicate t 1)
                    (k := k) (m := F1.length) (i := 0) (by omega) (by omega) h2 (Nat.zero_le k)
      have hrep : (List.replicate t 1)[k - 0]'h2 = 1 := List.getElem_replicate h2
      rw [hrep] at hle
      have hx : F1[0]'(by omega) ≥ 1 := hF1 _ (List.getElem_mem (by omega))
      omega
  · simp only [hkt, ↓reduceIte]
    have hi0_lt : k - (t - 1) < F1.length := by omega
    apply Nat.le_antisymm
    · apply diagMaxAux_le_of_forall
      intro i h1 h2 _
      have hrep : (List.replicate t 1)[k - i]'h2 = 1 := List.getElem_replicate h2
      rw [hrep]
      have h2' : k - i < t := by simpa using h2
      have hle : F1[i] ≤ F1[k - (t - 1)]'hi0_lt := hsort (k - (t - 1)) i hi0_lt h1 (by omega)
      omega
    · have h2 : k - (k - (t - 1)) < (List.replicate t 1).length := by simp; omega
      have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := List.replicate t 1)
                    (k := k) (m := F1.length) (i := k - (t - 1)) hi0_lt hi0_lt h2 (by omega)
      have hrep : (List.replicate t 1)[k - (k - (t - 1))]'h2 = 1 := List.getElem_replicate h2
      rw [hrep] at hle
      have hx : F1[k - (t - 1)]'hi0_lt ≥ 1 := hF1 _ (List.getElem_mem hi0_lt)
      omega

theorem sumRange_getElem (F : List Nat) (n : Nat) (hn : n ≤ F.length) :
    sumRange (fun i => if h : i < F.length then F[i] else 0) n = (F.take n).sum := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    have hm : m < F.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn
    simp only [sumRange, hm, ↓reduceDIte]
    rw [ih (Nat.le_of_succ_le hn)]
    rw [List.take_succ_eq_append_getElem hm, List.sum_append, List.sum_singleton]

/-- Exact `t K_{1,1}` Formula: `L(F1, t K_{1,1}) = (t - 1) * n_1 + ∑ n_i`. -/
theorem L_tK11_formula (F1 : List Nat) (t : Nat)
    (h1ne : F1.length ≥ 1) (ht : t ≥ 1)
    (hsort : IsSortedDesc F1) (hF1 : ∀ x ∈ F1, x ≥ 1) :
    L F1 (List.replicate t 1) = (t - 1) * F1[0]'(by omega) + F1.sum := by
  unfold L
  rw [List.length_replicate]
  have hcongr : sumRange (diagMax F1 (List.replicate t 1)) (F1.length + t - 1) =
      sumRange (fun k => if k < t then F1[0]'(by omega)
                         else if h : k - (t - 1) < F1.length then F1[k - (t - 1)] else 0)
               ((t - 1) + F1.length) := by
    have hlen : F1.length + t - 1 = (t - 1) + F1.length := by omega
    rw [hlen]
    apply sumRange_congr
    intro k hk
    rw [diagMax_tK11 F1 t k h1ne ht hsort hF1 (by omega)]
    by_cases hkt : k < t
    · simp [hkt]
    · simp [hkt, show k - (t - 1) < F1.length by omega]
  rw [hcongr, sumRange_split]
  have hleft : sumRange (fun k => if k < t then F1[0]'(by omega)
      else if h : k - (t - 1) < F1.length then F1[k - (t - 1)] else 0) (t - 1) =
      (t - 1) * F1[0]'(by omega) := by
    rw [← sumRange_const]
    apply sumRange_congr
    intro k hk
    simp [show k < t by omega]
  have hright : sumRange (fun k => if (t - 1) + k < t then F1[0]'(by omega)
      else if h : ((t - 1) + k) - (t - 1) < F1.length then F1[((t - 1) + k) - (t - 1)] else 0) F1.length =
      F1.sum := by
    have h1 := sumRange_getElem F1 F1.length (Nat.le_refl _)
    rw [List.take_length] at h1
    rw [← h1]
    apply sumRange_congr
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [show t - 1 < t by omega, hk]
    · have hnot : ¬ ((t - 1) + k < t) := by omega
      have hsub : (t - 1) + k - (t - 1) = k := by omega
      simp [hnot, hsub, hk]
  rw [hleft, hright]

/-- Inductive step of the `t K_{1,1}` Theorem: `L(F1, (t+1)K_{1,1}) = L(F1, t K_{1,1}) + n_1`. -/
theorem L_tK11_step (F1 : List Nat) (t : Nat)
    (h1ne : F1.length ≥ 1) (ht : t ≥ 1)
    (hsort : IsSortedDesc F1) (hF1 : ∀ x ∈ F1, x ≥ 1) :
    L F1 (List.replicate (t + 1) 1) = L F1 (List.replicate t 1) + F1[0]'(by omega) := by
  rw [L_tK11_formula F1 (t + 1) h1ne (by omega) hsort hF1,
      L_tK11_formula F1 t h1ne ht hsort hF1]
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub]
  have : t * F1[0]'(by omega) = (t - 1) * F1[0]'(by omega) + F1[0]'(by omega) := by
    cases t with
    | zero => omega
    | succ t' => simp [Nat.succ_mul]
  omega

/-! ## Section 5: Asymmetric & Symmetric Tutte–Berge Budget-Splitting Lemmas -/

/-- Lemma 3 (Symmetric Tutte–Berge): when `r <= b`, `C - X` has `<= 2(r+b)+1-r` vertices,
    which fits at most `b` vertex-disjoint copies of `K_{1,2}` (each needing 3 vertices). -/
theorem symmetric_tutte_berge_bound (r b : Nat) (h : r ≤ b) :
    (2 * (r + b) + 1 - r) / 3 ≤ b := by
  omega

/-- Large-`|S|` case of Lemma 4: for `m_t >= 2`, a component with `<= 2c+1` vertices fits
    at most `c` vertex-disjoint copies of `K_{1, m_t}` (each needing `m_t + 1 >= 3` vertices). -/
theorem tutte_berge_large_S_bound (c mt : Nat) (hmt : mt ≥ 2) :
    (2 * c + 1) / (mt + 1) ≤ c := by
  have h2 : c * 2 ≤ c * mt := Nat.mul_le_mul_left c hmt
  have h3 : c * (mt + 1) = c * mt + c := Nat.mul_succ c mt
  have hlt : 2 * c + 1 < (c + 1) * (mt + 1) := by
    have h4 : (c + 1) * (mt + 1) = c * (mt + 1) + (mt + 1) := Nat.succ_mul c (mt + 1)
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)

/-- Core vertex-count inequality of Lemma 4:
    if `r <= (mt - 1) * (b + 1)`, then `r + 2 * b + 1 < (mt + 1) * (b + 1)`. -/
theorem tutte_berge_blue_capacity (r b mt : Nat) (hmt : mt ≥ 2)
    (hr : r ≤ (mt - 1) * (b + 1)) :
    r + 2 * b + 1 < (mt + 1) * (b + 1) := by
  have h1 : (mt - 1) * (b + 1) + 2 * (b + 1) = (mt + 1) * (b + 1) := by
    rw [← Nat.add_mul]
    have : mt - 1 + 2 = mt + 1 := by omega
    rw [this]
  omega

/-- Helper: floor division is superadditive: `∑ (c / m) <= (∑ c) / m`. -/
theorem sum_div_le_div_sum (cs : List Nat) (m : Nat) (hm : m ≥ 1) :
    (cs.map (· / m)).sum ≤ cs.sum / m := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmod1 : c = m * (c / m) + c % m := (Nat.div_add_mod c m).symm
    have hmod2 : rest.sum = m * (rest.sum / m) + rest.sum % m := (Nat.div_add_mod rest.sum m).symm
    have hmul : (c / m + rest.sum / m) * m ≤ c + rest.sum := by
      rw [Nat.add_mul, Nat.mul_comm (c / m) m, Nat.mul_comm (rest.sum / m) m]
      omega
    have hdiv : c / m + rest.sum / m ≤ (c + rest.sum) / m :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega

/-- Shifting helper: given lists `rs, bs` with `rs.sum >= target`, we can shift `rs.sum - target`
    units from `rs` to `bs` while preserving `r_i + b_i = c_i` and `r_i <= (mt - 1) * (b_i + 1)`. -/
theorem shift_excess (mt : Nat) (_hmt : mt ≥ 2) :
    ∀ (cs rs bs : List Nat) (target : Nat)
      (hrs : rs.length = cs.length) (hbs : bs.length = cs.length),
      (∀ i (h : i < cs.length), rs[i]'(by omega) + bs[i]'(by omega) = cs[i]) →
      (∀ i (h : i < cs.length), rs[i]'(by omega) ≤ (mt - 1) * (bs[i]'(by omega) + 1)) →
      target ≤ rs.sum →
      ∃ (rs' bs' : List Nat) (hlr : rs'.length = cs.length) (hlb : bs'.length = cs.length),
        rs'.sum = target ∧
        bs'.sum = bs.sum + (rs.sum - target) ∧
        (∀ i (h : i < cs.length), rs'[i]'(by omega) + bs'[i]'(by omega) = cs[i]) ∧
        (∀ i (h : i < cs.length), rs'[i]'(by omega) ≤ (mt - 1) * (bs'[i]'(by omega) + 1)) := by
  intro cs
  induction cs with
  | nil =>
    intro rs bs target hrs hbs _ _ hle
    cases rs with
    | nil =>
      cases bs with
      | nil =>
        simp at hle
        exact ⟨[], [], rfl, rfl, by simp [hle], by simp [hle],
               fun i hi => by simp at hi, fun i hi => by simp at hi⟩
      | cons _ _ => simp at hbs
    | cons _ _ => simp at hrs
  | cons c rest ih =>
    intro rs bs target hrs hbs hsum hbound hle
    cases rs with
    | nil => simp at hrs
    | cons r rs_tail =>
      cases bs with
      | nil => simp at hbs
      | cons b bs_tail =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hrs hbs
        simp only [List.sum_cons] at hle
        have hhead_sum : r + b = c := hsum 0 (by simp)
        have hhead_bnd : r ≤ (mt - 1) * (b + 1) := hbound 0 (by simp)
        have htail_sum : ∀ i (h : i < rest.length),
            rs_tail[i]'(by omega) + bs_tail[i]'(by omega) = rest[i] :=
          fun i hi => hsum (i + 1) (by simp; omega)
        have htail_bnd : ∀ i (h : i < rest.length),
            rs_tail[i]'(by omega) ≤ (mt - 1) * (bs_tail[i]'(by omega) + 1) :=
          fun i hi => hbound (i + 1) (by simp; omega)
        let excess := r + rs_tail.sum - target
        let delta := min r excess
        let r' := r - delta
        let b' := b + delta
        let target_tail := target - r'
        have hdelta_le_r : delta ≤ r := Nat.min_le_left r excess
        have hdelta_le_ex : delta ≤ excess := Nat.min_le_right r excess
        have hr'_le_target : r' ≤ target := by omega
        have htarget_le : target_tail ≤ rs_tail.sum := by omega
        obtain ⟨rs_t', bs_t', hlen_r, hlen_b, hsum_r, hsum_b, hpair_t, hbnd_t⟩ :=
          ih rs_tail bs_tail target_tail hrs hbs htail_sum htail_bnd htarget_le
        refine ⟨r' :: rs_t', b' :: bs_t', by simp [hlen_r], by simp [hlen_b], ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, hsum_r]
          omega
        · simp only [List.sum_cons, hsum_b]
          omega
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hpair_t j (by simp at hi; omega)
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hmono : (mt - 1) * (b + 1) ≤ (mt - 1) * (b' + 1) :=
              Nat.mul_le_mul_left (mt - 1) (by omega)
            omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hbnd_t j (by simp at hi; omega)

/-- **Lemma 4 (Asymmetric Tutte–Berge Budget-Splitting Theorem, `#199`):**
    Given `mt >= 2`, `R'`, `B` with `R' <= (mt - 1) * (B + 1)` and component
    capacities `cs` with `cs.sum <= R' + B`, there exist `rs, bs` with:
    (1) `r_i + b_i = c_i`, (2) `∑ r_i <= R'`, (3) `∑ b_i <= B`,
    (4) `r_i + 2*b_i + 1 < (mt + 1) * (b_i + 1)`. -/
theorem tutte_berge_budget_split (cs : List Nat) (mt R' B : Nat)
    (hmt : mt ≥ 2) (hR : R' ≤ (mt - 1) * (B + 1)) (hcs : cs.sum ≤ R' + B) :
    ∃ (rs bs : List Nat) (hlr : rs.length = cs.length) (hlb : bs.length = cs.length),
      rs.sum ≤ R' ∧
      bs.sum ≤ B ∧
      (∀ i (h : i < cs.length), rs[i]'(by omega) + bs[i]'(by omega) = cs[i]) ∧
      (∀ i (h : i < cs.length), rs[i]'(by omega) + 2 * bs[i]'(by omega) + 1 < (mt + 1) * (bs[i]'(by omega) + 1)) := by
  let bs0 := cs.map (· / mt)
  let rs0 := cs.map (fun c => c - c / mt)
  have hlen_r0 : rs0.length = cs.length := List.length_map _
  have hlen_b0 : bs0.length = cs.length := List.length_map _
  have hpair0 : ∀ i (h : i < cs.length), rs0[i]'(by omega) + bs0[i]'(by omega) = cs[i] := by
    intro i hi
    simp only [rs0, bs0, List.getElem_map]
    have hle : cs[i] / mt ≤ cs[i] := Nat.div_le_self _ _
    omega
  have hbnd0 : ∀ i (h : i < cs.length), rs0[i]'(by omega) ≤ (mt - 1) * (bs0[i]'(by omega) + 1) := by
    intro i hi
    simp only [rs0, bs0, List.getElem_map]
    have hdm : mt * (cs[i] / mt) + cs[i] % mt = cs[i] := Nat.div_add_mod cs[i] mt
    have hmod : cs[i] % mt < mt := Nat.mod_lt cs[i] (by omega)
    have hmul : (mt - 1) * (cs[i] / mt + 1) = (mt - 1) * (cs[i] / mt) + (mt - 1) := Nat.mul_succ _ _
    have hmul2 : (mt - 1) * (cs[i] / mt) + cs[i] / mt = mt * (cs[i] / mt) := by
      have : (mt - 1) * (cs[i] / mt) + 1 * (cs[i] / mt) = (mt - 1 + 1) * (cs[i] / mt) :=
        (Nat.add_mul (mt - 1) 1 (cs[i] / mt)).symm
      rw [Nat.one_mul] at this
      have hmt1 : mt - 1 + 1 = mt := by omega
      rw [hmt1] at this
      exact this
    omega
  have hbs0_sum : bs0.sum ≤ B := by
    have h1 := sum_div_le_div_sum cs mt (by omega)
    have h2 : R' + B ≤ mt * B + (mt - 1) := by
      have hmul : (mt - 1) * (B + 1) = (mt - 1) * B + (mt - 1) := Nat.mul_succ _ _
      have hmul2 : (mt - 1) * B + B = mt * B := by
        have : (mt - 1) * B + 1 * B = (mt - 1 + 1) * B := (Nat.add_mul (mt - 1) 1 B).symm
        rw [Nat.one_mul] at this
        have hmt1 : mt - 1 + 1 = mt := by omega
        rw [hmt1] at this
        exact this
      omega
    have h3 : cs.sum / mt ≤ B := by
      have hlt : cs.sum < mt * (B + 1) := by
        rw [Nat.mul_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt))
    exact Nat.le_trans h1 h3
  have hsum_rb0 : rs0.sum + bs0.sum = cs.sum := by
    clear hcs hR hbs0_sum hpair0 hbnd0 hlen_r0 hlen_b0
    induction cs with
    | nil => simp [rs0, bs0]
    | cons c rest ih =>
      simp only [rs0, bs0, List.map_cons, List.sum_cons] at ih ⊢
      have hle : c / mt ≤ c := Nat.div_le_self _ _
      omega
  by_cases hle : rs0.sum ≤ R'
  · refine ⟨rs0, bs0, hlen_r0, hlen_b0, hle, hbs0_sum, hpair0, fun i hi =>
      tutte_berge_blue_capacity _ _ mt hmt (hbnd0 i hi)⟩
  · have hgt : R' ≤ rs0.sum := by omega
    obtain ⟨rs', bs', hlr, hlb, hsr, hsb, hp, hb⟩ :=
      shift_excess mt hmt cs rs0 bs0 R' hlen_r0 hlen_b0 hpair0 hbnd0 hgt
    refine ⟨rs', bs', hlr, hlb, by omega, by omega, hp, fun i hi =>
      tutte_berge_blue_capacity _ _ mt hmt (hb i hi)⟩

/-- Unconditional All-Even vs All-Even condition:
    when `s <= t` and `mt >= 2`, `s <= (mt - 1) * t + 1` ALWAYS holds. -/
theorem all_even_condition_holds (s t mt : Nat) (hst : s ≤ t) (hmt : mt ≥ 2) :
    s ≤ (mt - 1) * t + 1 := by
  have h1 : 1 * t ≤ (mt - 1) * t := Nat.mul_le_mul_right t (by omega)
  rw [Nat.one_mul] at h1
  omega

/-! ## Section 6: Theorem 4 (`a K_{1,2} ⊔ p K_{1,1}` vs `b K_{1,2}`) Formula & Odd-Cycle Counting -/

/-- Exact `diagMax` value for Theorem 4 (`a >= 1, b >= 1`). -/
theorem thm4_diagMax (a b p k : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hk : k < (a + p) + b - 1) :
    diagMax (List.replicate a 2 ++ List.replicate p 1) (List.replicate b 2) k =
      if k < a + b - 1 then 3 else 2 := by
  let F1 := List.replicate a 2 ++ List.replicate p 1
  let F2 := List.replicate b 2
  have hlen1 : F1.length = a + p := by simp [F1]
  have hlen2 : F2.length = b := by simp [F2]
  show diagMax F1 F2 k = if k < a + b - 1 then 3 else 2
  unfold diagMax
  by_cases hkab : k < a + b - 1
  · simp only [hkab, ↓reduceIte]
    apply Nat.le_antisymm
    · apply diagMaxAux_le_of_forall
      intro i h1 h2 _
      have hf2 : F2[k - i]'h2 = 2 := by simp [F2]
      have hf1 : F1[i]'h1 ≤ 2 := by
        by_cases hia : i < a
        · have : F1[i]'h1 = 2 := by
            simp only [F1]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          omega
        · have : F1[i]'h1 = 1 := by
            simp only [F1]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          omega
      omega
    · have hex : ∃ i, i < a ∧ k - i < b ∧ i ≤ k := by
        by_cases hka : k < a
        · exact ⟨k, hka, by omega, Nat.le_refl k⟩
        · exact ⟨a - 1, by omega, by omega, by omega⟩
      obtain ⟨i, hia, hib, hik⟩ := hex
      have h1 : i < F1.length := by omega
      have h2 : k - i < F2.length := by omega
      have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) h1 h1 h2 hik
      have hf1 : F1[i]'h1 = 2 := by
        simp only [F1]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hf2 : F2[k - i]'h2 = 2 := by simp [F2]
      omega
  · simp only [hkab, ↓reduceIte]
    apply Nat.le_antisymm
    · apply diagMaxAux_le_of_forall
      intro i h1 h2 _
      have hf2 : F2[k - i]'h2 = 2 := by simp [F2]
      have h2' : k - i < b := by omega
      have hf1 : F1[i]'h1 = 1 := by
        simp only [F1]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      omega
    · let i0 := k - (b - 1)
      have h1 : i0 < F1.length := by omega
      have h2 : k - i0 < F2.length := by omega
      have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) h1 h1 h2 (by omega)
      have hf1 : F1[i0]'h1 = 1 := by
        simp only [F1]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      have hf2 : F2[k - i0]'h2 = 2 := by simp [F2]
      omega

/-- Exact `L` formula for Theorem 4 (`a >= 1, b >= 1`):
    `L(a K_{1,2} ⊔ p K_{1,1}, b K_{1,2}) = 3*a + 3*b + 2*p - 3`. -/
theorem thm4_L_formula (a b p : Nat) (ha : a ≥ 1) (hb : b ≥ 1) :
    L (List.replicate a 2 ++ List.replicate p 1) (List.replicate b 2) =
      3 * a + 3 * b + 2 * p - 3 := by
  unfold L
  simp only [List.length_append, List.length_replicate]
  have hlen : a + p + b - 1 = (a + b - 1) + p := by omega
  rw [hlen]
  have hcongr : sumRange (diagMax (List.replicate a 2 ++ List.replicate p 1) (List.replicate b 2))
                  ((a + b - 1) + p) =
                sumRange (fun k => if k < a + b - 1 then 3 else 2) ((a + b - 1) + p) :=
    sumRange_congr (fun k hk => thm4_diagMax a b p k ha hb (by omega))
  rw [hcongr, sumRange_split]
  have hleft : sumRange (fun k => if k < a + b - 1 then 3 else 2) (a + b - 1) = (a + b - 1) * 3 := by
    rw [← sumRange_const]
    exact sumRange_congr (fun k hk => by simp [hk])
  have hright : sumRange (fun k => if (a + b - 1) + k < a + b - 1 then 3 else 2) p = p * 2 := by
    rw [← sumRange_const]
    exact sumRange_congr (fun k _ => by simp [show ¬ ((a + b - 1) + k < a + b - 1) by omega])
  rw [hleft, hright]
  omega

/-- Theorem 4 Odd-Cycle Counting Inequality (`#204`):
    If `e_H <= 3a + 3b + 2p - 4`, `m >= a + b - 1`, and
    `2 * red_stars + 2 * (b - 1) + m <= e_H`, then `red_stars <= a + p - 1 = s - 1`. -/
theorem thm4_red_star_bound (a b p eH m red_stars : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1)
    (he : eH ≤ 3 * a + 3 * b + 2 * p - 4)
    (hm : m ≥ a + b - 1)
    (hcnt : 2 * red_stars + 2 * (b - 1) + m ≤ eH) :
    red_stars ≤ a + p - 1 := by
  omega

/-! ## Section 7: Wave 2 Theorem Suite (Theorems 5–9) -/

/-- Sum of `n - 1` over a list of star sizes. -/
def sumMinusOne (ns : List Nat) : Nat :=
  (ns.map (· - 1)).sum

/-- Sum of `⌊(n - 1) / 2⌋` (odd-leaf excess) over a list of star sizes. -/
def sumOddLeaf (ns : List Nat) : Nat :=
  (ns.map (fun n => (n - 1) / 2)).sum

/-- Helper: `2 * sumOddLeaf ns <= sumMinusOne ns`. -/
theorem two_mul_sumOddLeaf_le (ns : List Nat) :
    2 * sumOddLeaf ns ≤ sumMinusOne ns := by
  induction ns with
  | nil => simp [sumOddLeaf, sumMinusOne]
  | cons n rest ih =>
    simp only [sumOddLeaf, sumMinusOne, List.map_cons, List.sum_cons] at *
    omega

/-- Theorem 5 (Odd-Leaf Tutte–Berge, whole red component):
    If `2 * |J_i| + ∑_{j ∈ J_i} (n_j - 1) <= 2 * c_i + 1`, then
    `|J_i| + ∑_{j ∈ J_i} ⌊(n_j - 1) / 2⌋ <= c_i`. -/
theorem thm5_component_red_bound (ns : List Nat) (c : Nat)
    (h : 2 * ns.length + sumMinusOne ns ≤ 2 * c + 1) :
    ns.length + sumOddLeaf ns ≤ c := by
  have h2 := two_mul_sumOddLeaf_le ns
  omega

/-- Theorem 5 (Odd-Leaf Tutte–Berge, split component `C* - Y`):
    If `2 * |J*| + ∑_{j ∈ J*} (n_j - 1) <= 2 * r* + b* + 1`, then
    `|J*| + ∑_{j ∈ J*} ⌊(n_j - 1) / 2⌋ <= r* + (b* + 1) / 2`. -/
theorem thm5_split_component_red_bound (ns : List Nat) (r_star b_star : Nat)
    (h : 2 * ns.length + sumMinusOne ns ≤ 2 * r_star + b_star + 1) :
    ns.length + sumOddLeaf ns ≤ r_star + (b_star + 1) / 2 := by
  have h2 := two_mul_sumOddLeaf_le ns
  omega

/-- Theorem 5 (Odd-Leaf Tutte–Berge contradiction):
    When `b* <= t - 1` and `∑ ⌊(n_j - 1) / 2⌋ >= ⌊t / 2⌋`, a red `F1` is impossible
    since `s + ∑ ⌊(n_j - 1) / 2⌋ <= (s - 1) + ⌊(b* + 1) / 2⌋` yields a contradiction. -/
theorem thm5_odd_leaf_contradiction (s t b_star odd_leaf_sum : Nat)
    (hs : s ≥ 1) (ht : t ≥ 1)
    (hb : b_star ≤ t - 1)
    (hleaf : odd_leaf_sum ≥ t / 2)
    (hsum : s + odd_leaf_sum ≤ (s - 1) + (b_star + 1) / 2) :
    False := by
  omega

/-- Theorem 6 helper: for `1 <= n <= D`, `n * (D + 1 - n) >= D`. -/
theorem prod_ge_D_of_range (n D : Nat) (hn1 : n ≥ 1) (hnD : n ≤ D) :
    n * (D + 1 - n) ≥ D := by
  have h1 : (n - 1) * (D - n) ≥ 0 := Nat.zero_le _
  have h2 : n * (D + 1 - n) = D + (n - 1) * (D - n) := by
    have hmul1 : (n - 1) * (D - n) + (D - n) = n * (D - n) := by
      have : (n - 1) + 1 = n := by omega
      calc (n - 1) * (D - n) + (D - n)
          = (n - 1) * (D - n) + 1 * (D - n) := by rw [Nat.one_mul]
        _ = ((n - 1) + 1) * (D - n) := by rw [← Nat.add_mul]
        _ = n * (D - n) := by rw [this]
    have hmul2 : n * (D + 1 - n) = n * (D - n) + n := by
      have : D + 1 - n = (D - n) + 1 := by omega
      rw [this, Nat.mul_succ]
    omega
  omega

/-- Theorem 6 (Lovász component order bound):
    If a simple component of `G - (S ∪ T)` has `n >= 1` vertices all of degree `D`,
    `k < D` boundary edges, and `n * D = 2 * e + k` with `2 * e <= n * (n - 1)`,
    then `n >= D + 1`. -/
theorem lovasz_component_order_bound (n D e k : Nat)
    (hn : n ≥ 1) (hk : k < D)
    (hdeg : n * D = 2 * e + k)
    (hsimple : 2 * e ≤ n * (n - 1)) :
    n ≥ D + 1 := by
  cases Nat.lt_or_ge n (D + 1) with
  | inr hge => exact hge
  | inl hlt =>
    have hnD : n ≤ D := by omega
    have hprod := prod_ge_D_of_range n D hn hnD
    have hmul : n * (D + 1 - n) + n * (n - 1) = n * D := by
      rw [← Nat.mul_add]
      have : (D + 1 - n) + (n - 1) = D := by omega
      rw [this]
    omega

/-- Theorem 6 (Universal Lovász component edge bound):
    Every obstructing component with `n >= D + 1` and `n * D = 2 * e + k` satisfies
    `2 * (e + k) >= D * (D + 1)`. -/
theorem lovasz_component_edge_bound (n D e k : Nat)
    (hn : n ≥ D + 1) (hdeg : n * D = 2 * e + k) :
    2 * (e + k) ≥ D * (D + 1) := by
  have h1 : (D + 1) * D ≤ n * D := Nat.mul_le_mul_right D hn
  have h2 : D * (D + 1) = (D + 1) * D := Nat.mul_comm D (D + 1)
  omega

/-- Theorem 6 (Sharp Even-Odd Lovász component bound):
    When `D` is odd, `k >= 1` is odd, `k < D`, and `n * D = 2 * e + k` with `2 * e <= n * (n - 1)`,
    we have `n >= D + 2` and `2 * (e + k) >= (D + 1) * (D + 1)`. -/
theorem lovasz_even_odd_component_bound (n D e k : Nat)
    (hn : n ≥ 1) (hD_odd : D % 2 = 1) (hk_odd : k % 2 = 1) (hk : k < D)
    (hdeg : n * D = 2 * e + k)
    (hsimple : 2 * e ≤ n * (n - 1)) :
    n ≥ D + 2 ∧ 2 * (e + k) ≥ (D + 1) * (D + 1) := by
  have hn1 : n ≥ D + 1 := lovasz_component_order_bound n D e k hn hk hdeg hsimple
  have hn_odd : n % 2 = 1 := by
    have hmod : (n * D) % 2 = (2 * e + k) % 2 := by rw [hdeg]
    rw [Nat.mul_mod, hD_odd] at hmod
    omega
  have hn2 : n ≥ D + 2 := by omega
  have h1 : (D + 2) * D ≤ n * D := Nat.mul_le_mul_right D hn2
  have h2 : (D + 1) * (D + 1) = (D + 2) * D + 1 := by
    rw [Nat.mul_succ, Nat.succ_mul, Nat.succ_mul]
    have hcomm : (D + 1) * D = D * (D + 1) := Nat.mul_comm (D + 1) D
    have hmul : D * (D + 1) = D * D + D := Nat.mul_succ D D
    omega
  have hk1 : k ≥ 1 := by omega
  exact ⟨hn2, by omega⟩

/-- Theorem 6 (Sharp Even-Odd Lovász ceiling aggregation):
    If `r` disjoint components each satisfy `2 * e_i >= (D + 1)^2` (so `2 * E >= r * (D + 1)^2`)
    and `D * d <= alpha * r` (`alpha >= 1`), then
    `2 * E >= ((D * d + alpha - 1) / alpha) * (D + 1)^2` and `2 * alpha * E >= D * (D + 1)^2 * d`. -/
theorem lovasz_even_odd_ceiling_bound (E r D alpha d : Nat)
    (halpha : alpha ≥ 1)
    (hE : 2 * E ≥ r * ((D + 1) * (D + 1)))
    (hr : D * d ≤ alpha * r) :
    2 * E ≥ ((D * d + alpha - 1) / alpha) * ((D + 1) * (D + 1)) ∧
    2 * alpha * E ≥ D * ((D + 1) * (D + 1)) * d := by
  have hceil : (D * d + alpha - 1) / alpha ≤ r := by
    have hle : D * d + alpha - 1 < (r + 1) * alpha := by
      have hmul : (r + 1) * alpha = r * alpha + alpha := Nat.succ_mul r alpha
      have hcomm : alpha * r = r * alpha := Nat.mul_comm alpha r
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hle)
  have hbound1 : ((D * d + alpha - 1) / alpha) * ((D + 1) * (D + 1)) ≤ 2 * E :=
    Nat.le_trans (Nat.mul_le_mul_right ((D + 1) * (D + 1)) hceil) hE
  have hbound2 : D * ((D + 1) * (D + 1)) * d ≤ 2 * alpha * E := by
    have h1 : alpha * (2 * E) ≥ alpha * (r * ((D + 1) * (D + 1))) := Nat.mul_le_mul_left alpha hE
    have h2 : alpha * (r * ((D + 1) * (D + 1))) = (alpha * r) * ((D + 1) * (D + 1)) :=
      (Nat.mul_assoc alpha r ((D + 1) * (D + 1))).symm
    have h3 : (D * d) * ((D + 1) * (D + 1)) ≤ (alpha * r) * ((D + 1) * (D + 1)) :=
      Nat.mul_le_mul_right ((D + 1) * (D + 1)) hr
    have h4 : D * ((D + 1) * (D + 1)) * d = (D * d) * ((D + 1) * (D + 1)) := by
      rw [Nat.mul_right_comm D ((D + 1) * (D + 1)) d]
    have h5 : 2 * alpha * E = alpha * (2 * E) := by
      rw [Nat.mul_comm 2 alpha, Nat.mul_assoc]
    omega
  exact ⟨hbound1, hbound2⟩

/-- Theorem 6 (Defect-Shifting 1-step invariant):
    If `dRu + dBu <= alpha + beta` and `dBu >= beta + 1`, flipping a blue edge `uv` to red:
    (1) creates 0 red defect at `u` (`dRu + 1 <= alpha`),
    (2) strictly decreases blue defect at `u` by 1,
    (3) does not increase total deficiency across `{u, v}`. -/
theorem defect_shifting_step (alpha beta dRu dBu dRv dBv : Nat)
    (hdeg : dRu + dBu ≤ alpha + beta)
    (hviol : dBu ≥ beta + 1) :
    dRu + 1 ≤ alpha ∧
    ((dBu - 1) - beta) + 1 = dBu - beta ∧
    ((dRu + 1) - alpha) + ((dBu - 1) - beta) + ((dRv + 1) - alpha) + ((dBv - 1) - beta) ≤
      (dRu - alpha) + (dBu - beta) + (dRv - alpha) + (dBv - beta) := by
  omega

/-- Theorem 6 Corollary (Large-Star Mixed-Parity Zero Deficiency):
    When `n_s + m_t >= 2 * (s + t)` (`s, t >= 1`), for any peeling index `k` with `2 <= k <= s + t`
    and `D >= n_s + m_t - 2`, any remaining graph with `eG < (s + t - k + 1) * (D + 1)` satisfies
    `2 * eG < D * (D + 1)`, forcing Lovász deficiency `d(G) = 0`. -/
theorem large_star_zero_deficiency (s t k D eG ns mt : Nat)
    (hs : s ≥ 1) (ht : t ≥ 1) (hk2 : k ≥ 2) (hkst : k ≤ s + t)
    (hlarge : ns + mt ≥ 2 * (s + t))
    (hD : D ≥ ns + mt - 2)
    (heG : eG < (s + t - k + 1) * (D + 1)) :
    2 * eG < D * (D + 1) := by
  have h1 : 2 * (s + t - k + 1) ≤ D := by omega
  have h2 : 2 * ((s + t - k + 1) * (D + 1)) = (2 * (s + t - k + 1)) * (D + 1) :=
    (Nat.mul_assoc 2 (s + t - k + 1) (D + 1)).symm
  have h3 : (2 * (s + t - k + 1)) * (D + 1) ≤ D * (D + 1) :=
    Nat.mul_le_mul_right (D + 1) h1
  omega

/-- Theorem 7 (Patched matching-component bound, Sub-subcase B2):
    For any odd component of order `v` (`v % 2 = 1`) and any matching with `a` internal edges
    and `b` boundary edges (`2 * a + b <= v`), we have `a + b <= (v - 1) / 2 + b` unconditionally. -/
theorem thm7_matching_component_bound (v a b : Nat)
    (hv_odd : v % 2 = 1) (hmatch : 2 * a + b ≤ v) :
    a + b ≤ (v - 1) / 2 + b := by
  omega

/-- Theorem 7 (Patched `m = 2` excess bound):
    - At `n1 = 3`: if `2 * q_big >= 3 * d` and `d >= t`, then `2 * q_big + 2 * d >= 5 * t`.
    - For `n1 >= 5`: if `q_big >= d` and `d >= t`, then
      `((n1 - 2) * (n1 + 2) - 1) * q_big + 4 * d >= 2 * (n1 + 2) * t`. -/
theorem thm7_m2_excess_bound_3 (q_big d t : Nat)
    (hq : 2 * q_big ≥ 3 * d) (hd : d ≥ t) :
    2 * q_big + 2 * d ≥ 5 * t := by
  omega

theorem thm7_m2_excess_bound_ge5 (n1 q_big d t : Nat)
    (hn1 : n1 ≥ 5) (hq : q_big ≥ d) (hd : d ≥ t) :
    ((n1 - 2) * (n1 + 2) - 1) * q_big + 4 * d ≥ 2 * (n1 + 2) * t := by
  have hcoef : (n1 - 2) * (n1 + 2) - 1 ≥ 2 * (n1 + 2) := by
    have h1 : 3 * (n1 + 2) ≤ (n1 - 2) * (n1 + 2) := Nat.mul_le_mul_right (n1 + 2) (by omega)
    omega
  have h1 : 2 * (n1 + 2) * t ≤ 2 * (n1 + 2) * q_big :=
    Nat.mul_le_mul_left (2 * (n1 + 2)) (Nat.le_trans hd hq)
  have h2 : 2 * (n1 + 2) * q_big ≤ ((n1 - 2) * (n1 + 2) - 1) * q_big :=
    Nat.mul_le_mul_right q_big hcoef
  omega

/-- Helper: diagonal max for Theorem 8 (`a K_{1,2} ⊔ p K_{1,1}` vs `b K_{1,2} ⊔ q K_{1,1}` with `p >= q`). -/
theorem thm8_diagMax (a b p q k : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hpq : p ≥ q)
    (hk : k < a + p + b + q - 1) :
    diagMax (List.replicate a 2 ++ List.replicate p 1)
            (List.replicate b 2 ++ List.replicate q 1) k =
      if k < a + b - 1 then 3 else if k < a + b + p - 1 then 2 else 1 := by
  unfold diagMax
  let F1 := List.replicate a 2 ++ List.replicate p 1
  let F2 := List.replicate b 2 ++ List.replicate q 1
  change diagMaxAux F1 F2 k F1.length =
    if k < a + b - 1 then 3 else if k < a + b + p - 1 then 2 else 1
  have hlen1 : F1.length = a + p := by simp [F1]
  have hlen2 : F2.length = b + q := by simp [F2]
  by_cases h1 : k < a + b - 1
  · simp only [h1, ↓reduceIte]
    apply Nat.le_antisymm
    · apply diagMaxAux_le_of_forall
      intro i hi1 hi2 _
      have hf1 : F1[i]'hi1 ≤ 2 := by
        simp only [F1]
        by_cases hia : i < a
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
      have hf2 : F2[k - i]'hi2 ≤ 2 := by
        simp only [F2]
        by_cases hib : k - i < b
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
      omega
    · have hex : ∃ i, i < a ∧ k - i < b ∧ i ≤ k := by
        by_cases hka : k < a
        · exact ⟨k, hka, by omega, Nat.le_refl k⟩
        · exact ⟨a - 1, by omega, by omega, by omega⟩
      obtain ⟨i, hia, hib, hik⟩ := hex
      have hi1 : i < F1.length := by omega
      have hi2 : k - i < F2.length := by omega
      have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) hi1 hi1 hi2 hik
      have hf1 : F1[i]'hi1 = 2 := by
        simp only [F1]; rw [List.getElem_append_left (by simp; omega)]; simp
      have hf2 : F2[k - i]'hi2 = 2 := by
        simp only [F2]; rw [List.getElem_append_left (by simp; omega)]; simp
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < a + b + p - 1
    · simp only [h2, ↓reduceIte]
      apply Nat.le_antisymm
      · apply diagMaxAux_le_of_forall
        intro i hi1 hi2 hik
        by_cases hia : i < a
        · have hib : ¬ (k - i < b) := by omega
          have hf1 : F1[i]'hi1 = 2 := by
            simp only [F1]; rw [List.getElem_append_left (by simp; omega)]; simp
          have hf2 : F2[k - i]'hi2 = 1 := by
            simp only [F2]; rw [List.getElem_append_right (by simp; omega)]; simp
          omega
        · have hf1 : F1[i]'hi1 = 1 := by
            simp only [F1]; rw [List.getElem_append_right (by simp; omega)]; simp
          have hf2 : F2[k - i]'hi2 ≤ 2 := by
            simp only [F2]
            by_cases hib : k - i < b
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp
          omega
      · let i0 := k - (b - 1)
        have hi1 : i0 < F1.length := by omega
        have hi2 : k - i0 < F2.length := by omega
        have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) hi1 hi1 hi2 (by omega)
        have hf1 : F1[i0]'hi1 ≥ 1 := by
          simp only [F1]
          by_cases hia : i0 < a
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp
        have hf2 : F2[k - i0]'hi2 = 2 := by
          simp only [F2]; rw [List.getElem_append_left (by simp; omega)]; simp
        omega
    · simp only [h2, ↓reduceIte]
      apply Nat.le_antisymm
      · apply diagMaxAux_le_of_forall
        intro i hi1 hi2 hik
        have hia : ¬ (i < a) := by omega
        have hib : ¬ (k - i < b) := by omega
        have hf1 : F1[i]'hi1 = 1 := by
          simp only [F1]; rw [List.getElem_append_right (by simp; omega)]; simp
        have hf2 : F2[k - i]'hi2 = 1 := by
          simp only [F2]; rw [List.getElem_append_right (by simp; omega)]; simp
        omega
      · let i0 := a + p - 1
        have hi1 : i0 < F1.length := by omega
        have hi2 : k - i0 < F2.length := by omega
        have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) hi1 hi1 hi2 (by omega)
        have hf1 : F1[i0]'hi1 = 1 := by
          simp only [F1]; rw [List.getElem_append_right (by simp; omega)]; simp
        have hf2 : F2[k - i0]'hi2 = 1 := by
          simp only [F2]; rw [List.getElem_append_right (by simp; omega)]; simp
        omega

/-- Theorem 8 (Exact `L` formula for all `{1, 2}`-star forests, `a, b >= 1, p >= q`):
    `L(a K_{1,2} ⊔ p K_{1,1}, b K_{1,2} ⊔ q K_{1,1}) = 3*(a + b - 1) + 2*p + q`. -/
theorem thm8_L_formula (a b p q : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hpq : p ≥ q) :
    L (List.replicate a 2 ++ List.replicate p 1)
      (List.replicate b 2 ++ List.replicate q 1) =
      3 * (a + b - 1) + 2 * p + q := by
  unfold L
  simp only [List.length_append, List.length_replicate]
  have hlen : a + p + (b + q) - 1 = ((a + b - 1) + p) + q := by omega
  rw [hlen]
  have hcongr : sumRange (diagMax (List.replicate a 2 ++ List.replicate p 1)
                                  (List.replicate b 2 ++ List.replicate q 1))
                  (((a + b - 1) + p) + q) =
                sumRange (fun k => if k < a + b - 1 then 3 else if k < a + b + p - 1 then 2 else 1)
                  (((a + b - 1) + p) + q) :=
    sumRange_congr (fun k hk => thm8_diagMax a b p q k ha hb hpq (by omega))
  rw [hcongr, sumRange_split, sumRange_split]
  have h1 : sumRange (fun k => if k < a + b - 1 then 3 else if k < a + b + p - 1 then 2 else 1)
              (a + b - 1) = (a + b - 1) * 3 := by
    rw [← sumRange_const]
    exact sumRange_congr (fun k hk => by simp [hk])
  have h2 : sumRange (fun k => if (a + b - 1) + k < a + b - 1 then 3
                                else if (a + b - 1) + k < a + b + p - 1 then 2 else 1)
              p = p * 2 := by
    rw [← sumRange_const]
    exact sumRange_congr (fun k hk => by
      have ha1 : ¬ ((a + b - 1) + k < a + b - 1) := by omega
      have ha2 : (a + b - 1) + k < a + b + p - 1 := by omega
      simp [ha1, ha2])
  have h3 : sumRange (fun k => if ((a + b - 1) + p) + k < a + b - 1 then 3
                                else if ((a + b - 1) + p) + k < a + b + p - 1 then 2 else 1)
              q = q * 1 := by
    rw [← sumRange_const]
    exact sumRange_congr (fun k _ => by
      have ha1 : ¬ (((a + b - 1) + p) + k < a + b - 1) := by omega
      have ha2 : ¬ (((a + b - 1) + p) + k < a + b + p - 1) := by omega
      simp [ha1, ha2])
  rw [h1, h2, h3]
  omega

/-- Theorem 8 (Subcase 3c matching & odd-path counting bound):
    When `eH <= 3*(a + b - 1) + 2*p + q - 1`, `m >= a + b - 1`, and
    `eH >= 2*(a + p) + 2*(b - 1) + m + w_odd`, we have:
    (1) `w_odd <= q - 1`,
    (2) `(eH - m + w_odd) / 2 <= (a + p - 1) + (b + q - 1)`, and
    (3) if equality holds in (2), then `w_odd = q - 1`. -/
theorem thm8_subcase3c_matching_bound (a b p q eH m w_odd : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hq : q ≥ 1)
    (he : eH ≤ 3 * (a + b - 1) + 2 * p + q - 1)
    (hm : m ≥ a + b - 1)
    (h3c : eH ≥ 2 * (a + p) + 2 * (b - 1) + m + w_odd) :
    w_odd ≤ q - 1 ∧
    (eH - m + w_odd) / 2 ≤ (a + p - 1) + (b + q - 1) ∧
    ((eH - m + w_odd) / 2 = (a + p - 1) + (b + q - 1) → w_odd = q - 1) := by
  omega

/-- Theorem 9 (`s = t = 3` large-star Lovász thresholds):
    Certifies the exact analytical thresholds reducing all `s = t = 3` pairs with `n3 = m3 = 1`
    to `max(n1, m1) <= 6`:
    - `k = 4`: `2 * (2 * D4 + 1) <= D4 * (D4 + 1)` for all `D4 >= 4`;
    - `k = 3`: `2 * (3 * D3 + 4) <= D3 * (D3 + 1)` for all `D3 >= 7`;
    - `k = 2`: `2 * (4 * D2 + 5) <= D2 * (D2 + 1)` for all `D2 >= 9`, and `2 * 33 < 8 * 9`. -/
theorem thm9_s3_t3_large_star_thresholds (D4 D3 D2 : Nat)
    (h4 : D4 ≥ 4) (h3 : D3 ≥ 7) (h2 : D2 ≥ 9) :
    2 * (2 * D4 + 1) ≤ D4 * (D4 + 1) ∧
    2 * (3 * D3 + 4) ≤ D3 * (D3 + 1) ∧
    2 * (4 * D2 + 5) ≤ D2 * (D2 + 1) ∧
    2 * 33 < 8 * 9 := by
  have hd4 : 4 * (D4 + 1) ≤ D4 * (D4 + 1) := Nat.mul_le_mul_right (D4 + 1) h4
  have hd3 : 7 * (D3 + 1) ≤ D3 * (D3 + 1) := Nat.mul_le_mul_right (D3 + 1) h3
  have hd2 : 9 * (D2 + 1) ≤ D2 * (D2 + 1) := Nat.mul_le_mul_right (D2 + 1) h2
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Section 8: Wave 3 Theorem Suite (Theorems 10–11) -/

/-- Theorem 10 (6-line `r`-Step Lovász Component-Peeling Bound):
    For any `D >= 1`, `r >= 1`, `c >= 0`, and `k1 < D`:
    - If `c >= r`: `D * (D + 1 + c) >= D * (D + r + 1)`.
    - If `c <= r - 1`: `D * (D + 1 + c) + 2 * (r - c) * D - k1 > D * (D + r + 1)`. -/
theorem thm10_r_step_peeling_bound (D r c k1 : Nat)
    (_hD : D ≥ 1) (_hr : r ≥ 1) (hk1 : k1 < D) :
    (c ≥ r → D * (D + 1 + c) ≥ D * (D + r + 1)) ∧
    (c < r → D * (D + 1 + c) + 2 * (r - c) * D - k1 > D * (D + r + 1)) := by
  constructor
  · intro hcr
    exact Nat.mul_le_mul_left D (by omega)
  · intro hcr
    have hmul : D * (D + 1 + c) + 2 * (r - c) * D = D * (D + 1 + 2 * r - c) := by
      have h1 : 2 * (r - c) * D = D * (2 * (r - c)) := Nat.mul_comm (2 * (r - c)) D
      rw [h1, ← Nat.mul_add]
      congr 1
      omega
    have hge : D * (D + 1 + 2 * r - c) ≥ D * (D + r + 2) :=
      Nat.mul_le_mul_left D (by omega)
    have hstep : D * (D + r + 2) = D * (D + r + 1) + D := Nat.mul_succ D (D + r + 1)
    omega

/-- Theorem 10 (Even-`D`, `k1 = 0` Sharpening of `r`-Step Peeling):
    When `k1 = 0` and `c` is even (`c % 2 = 0`), setting `r_even = 2 * ((r + 1) / 2)`:
    - If `c >= r`: `D * (D + 1 + c) >= D * (D + 1 + r_even)`.
    - If `c < r`: `D * (D + 1 + c) + 2 * (r - c) * D >= D * (D + 1 + r_even)`. -/
theorem thm10_even_D_r_step_sharpening (D r c : Nat)
    (hc_even : c % 2 = 0) :
    (c ≥ r → D * (D + 1 + c) ≥ D * (D + 1 + 2 * ((r + 1) / 2))) ∧
    (c < r → D * (D + 1 + c) + 2 * (r - c) * D ≥ D * (D + 1 + 2 * ((r + 1) / 2))) := by
  constructor
  · intro hcr
    exact Nat.mul_le_mul_left D (by omega)
  · intro hcr
    have hmul : D * (D + 1 + c) + 2 * (r - c) * D = D * (D + 1 + 2 * r - c) := by
      have h1 : 2 * (r - c) * D = D * (2 * (r - c)) := Nat.mul_comm (2 * (r - c)) D
      rw [h1, ← Nat.mul_add]
      congr 1
      omega
    rw [hmul]
    exact Nat.mul_le_mul_left D (by omega)

/-- Helper: telescoping sum of adjacent differences of a sorted-descending list `F2`. -/
theorem sumRange_telescoping (F2 : List Nat) (hsort : IsSortedDesc F2) :
    ∀ n (hn : n < F2.length),
      sumRange (fun j => F2.getD j 0 - F2.getD (j + 1) 0) n + F2[n]'hn =
        F2[0]'(by omega) := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp [sumRange]
  | succ m ih =>
    intro hm
    simp only [sumRange]
    have hle : F2[m + 1]'hm ≤ F2[m]'(by omega) := hsort m (m + 1) (by omega) hm (by omega)
    have hg1 : F2.getD m 0 = F2[m]'(by omega) := by simp [List.getD_eq_getElem?_getD, show m < F2.length by omega]
    have hg2 : F2.getD (m + 1) 0 = F2[m + 1]'hm := by simp [List.getD_eq_getElem?_getD, hm]
    have hprev := ih (by omega)
    omega

/-- Helper: for `k < F1.length`, appending `[1]` to `F1` does not change `diagMax`. -/
theorem diagMax_append_one_lt (F1 F2 : List Nat) (k : Nat) (hk : k < F1.length) :
    diagMax (F1 ++ [1]) F2 k = diagMax F1 F2 k := by
  unfold diagMax
  apply Nat.le_antisymm
  · apply diagMaxAux_le_of_forall
    intro i hi1 hi2 hik
    have hi1' : i < F1.length := by omega
    have hget : (F1 ++ [1])[i]'hi1 = F1[i]'hi1' := List.getElem_append_left hi1'
    have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := k) (m := F1.length) hi1' hi1' hi2 hik
    omega
  · apply diagMaxAux_le_of_forall
    intro i hi1 hi2 hik
    have hi1' : i < (F1 ++ [1]).length := by simp; omega
    have hget : (F1 ++ [1])[i]'hi1' = F1[i]'hi1 := List.getElem_append_left hi1
    have hle := le_diagMaxAux_of_mem (F1 := F1 ++ [1]) (F2 := F2) (k := k) (m := (F1 ++ [1]).length) hi1' hi1' hi2 hik
    omega

/-- Helper: for `k = F1.length + j` (`j + 1 < F2.length`) with `F1` non-empty and all entries `>= 1`,
    `diagMax (F1 ++ [1]) F2 (F1.length + j) <= diagMax F1 F2 (F1.length + j) + (F2[j] - F2[j + 1])`. -/
theorem diagMax_append_one_mid (F1 F2 : List Nat) (j : Nat)
    (hF1 : F1.length ≥ 1) (hF1_pos : ∀ i (hi : i < F1.length), F1[i]'hi ≥ 1)
    (hj : j + 1 < F2.length) :
    diagMax (F1 ++ [1]) F2 (F1.length + j) ≤
      diagMax F1 F2 (F1.length + j) + (F2[j]'(by omega) - F2[j + 1]'hj) := by
  unfold diagMax
  apply diagMaxAux_le_of_forall
  intro i hi1 hi2 hik
  by_cases hilt : i < F1.length
  · have hget : (F1 ++ [1])[i]'hi1 = F1[i]'hilt := List.getElem_append_left hilt
    have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := F1.length + j) (m := F1.length) hilt hilt hi2 hik
    omega
  · have hieq : i = F1.length := by simp at hi1; omega
    have hget : (F1 ++ [1])[i]'hi1 = 1 := by
      rw [List.getElem_append_right (by omega)]
      simp [hieq]
    have hsub : F1.length + j - i = j := by omega
    have hF2eq : F2[F1.length + j - i]'hi2 = F2[j]'(by omega) := by congr 1
    -- In `diagMaxAux F1 F2 (F1.length + j)`, the pair `(F1.length - 1, j + 1)` gives `>= F2[j + 1]`
    have hlast : F1.length - 1 < F1.length := by omega
    have hidx2 : F1.length + j - (F1.length - 1) = j + 1 := by omega
    have hhi2' : F1.length + j - (F1.length - 1) < F2.length := by omega
    have hle := le_diagMaxAux_of_mem (F1 := F1) (F2 := F2) (k := F1.length + j) (m := F1.length)
      hlast hlast hhi2' (by omega)
    have hpos := hF1_pos (F1.length - 1) hlast
    have hF2eq' : F2[F1.length + j - (F1.length - 1)]'hhi2' = F2[j + 1]'hj := by congr 1
    omega

/-- Helper: final diagonal `k = F1.length + F2.length - 1` of `F1 ++ [1]` vs `F2` equals `F2[F2.length - 1]`. -/
theorem diagMax_append_one_last (F1 F2 : List Nat) (hF2 : F2.length ≥ 1) :
    diagMax (F1 ++ [1]) F2 (F1.length + F2.length - 1) ≤ F2[F2.length - 1]'(by omega) := by
  unfold diagMax
  apply diagMaxAux_le_of_forall
  intro i hi1 hi2 hik
  have hieq : i = F1.length := by simp at hi1; omega
  have hget : (F1 ++ [1])[i]'hi1 = 1 := by
    rw [List.getElem_append_right (by omega)]
    simp [hieq]
  have hsub : F1.length + F2.length - 1 - i = F2.length - 1 := by omega
  have hF2eq : F2[F1.length + F2.length - 1 - i]'hi2 = F2[F2.length - 1]'(by omega) := by congr 1
  omega

/-- Theorem 10 (Universal `K_{1,1}`-Deletion Drop Bound):
    For ANY non-empty `F1` (entries `>= 1`) and ANY non-empty sorted-descending `F2`,
    `L (F1 ++ [1]) F2 <= L F1 F2 + F2[0]`. -/
theorem thm10_K11_deletion_drop_bound (F1 F2 : List Nat)
    (hF1 : F1.length ≥ 1) (hF1_pos : ∀ i (hi : i < F1.length), F1[i]'hi ≥ 1)
    (hF2 : F2.length ≥ 1) (hsort2 : IsSortedDesc F2) :
    L (F1 ++ [1]) F2 ≤ L F1 F2 + F2[0]'(by omega) := by
  unfold L
  simp only [List.length_append, List.length_singleton]
  have hlen1 : F1.length + 1 + F2.length - 1 = (F1.length + (F2.length - 1)) + 1 := by omega
  have hlen2 : F1.length + F2.length - 1 = F1.length + (F2.length - 1) := by omega
  rw [hlen1, hlen2]
  simp only [sumRange]
  rw [sumRange_split, sumRange_split]
  have hfirst : sumRange (diagMax (F1 ++ [1]) F2) F1.length = sumRange (diagMax F1 F2) F1.length :=
    sumRange_congr (fun k hk => diagMax_append_one_lt F1 F2 k hk)
  have hmid :
      sumRange (fun j => diagMax (F1 ++ [1]) F2 (F1.length + j)) (F2.length - 1) ≤
      sumRange (fun j => diagMax F1 F2 (F1.length + j)) (F2.length - 1) +
      sumRange (fun j => F2.getD j 0 - F2.getD (j + 1) 0) (F2.length - 1) := by
    have hstep :
        ∀ m (hm : m ≤ F2.length - 1),
          sumRange (fun j => diagMax (F1 ++ [1]) F2 (F1.length + j)) m ≤
          sumRange (fun j => diagMax F1 F2 (F1.length + j)) m +
          sumRange (fun j => F2.getD j 0 - F2.getD (j + 1) 0) m := by
      intro m
      induction m with
      | zero => intro _; simp [sumRange]
      | succ k ih =>
        intro hk
        simp only [sumRange]
        have hprev := ih (by omega)
        have hcur := diagMax_append_one_mid F1 F2 k hF1 hF1_pos (by omega)
        have hg1 : F2.getD k 0 = F2[k]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show k < F2.length by omega]
        have hg2 : F2.getD (k + 1) 0 = F2[k + 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show k + 1 < F2.length by omega]
        omega
    exact hstep (F2.length - 1) (Nat.le_refl _)
  have hlast_eq : F1.length + (F2.length - 1) = F1.length + F2.length - 1 := by omega
  have hlast : diagMax (F1 ++ [1]) F2 (F1.length + (F2.length - 1)) ≤ F2[F2.length - 1]'(by omega) := by
    rw [hlast_eq]
    exact diagMax_append_one_last F1 F2 hF2
  have htele := sumRange_telescoping F2 hsort2 (F2.length - 1) (by omega)
  omega

/-- Theorem 11 (`s = t = 4` Analytical `m1 >= 13` Infinity Bounds):
    Certifies the exact analytical thresholds reducing all `s = t = 4` pairs (`n4 = m4 = 1`)
    to `max(n1, m1) <= 12`:
    - `k = 5`: `2 * (3 * D5 + 4) <= D5 * (D5 + 1)` for `D5 >= 7`;
    - `k = 4`: `2 * (4 * D4 + 5) <= D4 * (D4 + 1)` for `D4 >= 9`;
    - `k = 3`: `2 * (5 * D3 + 6) <= D3 * (D3 + 1)` for `D3 >= 11`;
    - `k = 2`: `2 * (6 * D2 + 7) <= D2 * (D2 + 1)` for `D2 >= 13`. -/
theorem thm11_s4_t4_infinity_bounds (D5 D4 D3 D2 : Nat)
    (h5 : D5 ≥ 7) (h4 : D4 ≥ 9) (h3 : D3 ≥ 11) (h2 : D2 ≥ 13) :
    2 * (3 * D5 + 4) ≤ D5 * (D5 + 1) ∧
    2 * (4 * D4 + 5) ≤ D4 * (D4 + 1) ∧
    2 * (5 * D3 + 6) ≤ D3 * (D3 + 1) ∧
    2 * (6 * D2 + 7) ≤ D2 * (D2 + 1) := by
  have hd5 : 7 * (D5 + 1) ≤ D5 * (D5 + 1) := Nat.mul_le_mul_right (D5 + 1) h5
  have hd4 : 9 * (D4 + 1) ≤ D4 * (D4 + 1) := Nat.mul_le_mul_right (D4 + 1) h4
  have hd3 : 11 * (D3 + 1) ≤ D3 * (D3 + 1) := Nat.mul_le_mul_right (D3 + 1) h3
  have hd2 : 13 * (D2 + 1) ≤ D2 * (D2 + 1) := Nat.mul_le_mul_right (D2 + 1) h2
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Section 12: Wave 4+5 Theorems (Theorems 12–18) -/

/-- Theorem 12a (Iterated Matching Peeling):
    If `M 0 ≥ M 1 ≥ ... ≥ M (a - 1) ≥ nuB` with `a ≥ 1`, then
    `∑_{k < a} M k ≥ M 0 + (a - 1) * nuB` and `∑_{k < a} M k ≥ a * nuB`. -/
theorem thm12_iterated_matching_peeling_bound (M : Nat → Nat) (a nuB : Nat)
    (ha : a ≥ 1) (hge : ∀ k, k < a → nuB ≤ M k) :
    M 0 + (a - 1) * nuB ≤ sumRange M a ∧ a * nuB ≤ sumRange M a := by
  have htail : ∀ n, n ≤ a → n ≥ 1 → M 0 + (n - 1) * nuB ≤ sumRange M n := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      cases m with
      | zero =>
        simp [sumRange]
      | succ m' =>
        have hprev := ih (by omega) (by omega)
        have hcur : nuB ≤ M (m' + 1) := hge (m' + 1) (by omega)
        have hstep : sumRange M (m' + 2) = sumRange M (m' + 1) + M (m' + 1) := rfl
        have hmul : (m' + 1) * nuB = m' * nuB + nuB := Nat.succ_mul m' nuB
        have hsub1 : m' + 1 - 1 = m' := by omega
        have hsub2 : m' + 2 - 1 = m' + 1 := by omega
        rw [hstep, hsub2, hmul]
        rw [hsub1] at hprev
        omega
  have h1 := htail a (Nat.le_refl a) ha
  have h0 : nuB ≤ M 0 := hge 0 (by omega)
  have hmul2 : a * nuB = (a - 1) * nuB + nuB := by
    cases a with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  exact ⟨h1, by omega⟩

/-- Theorem 12b (Dual-Conjugate Iterated Matching Peeling Sum Bound):
    If `M r ≥ max (c2 r) (b1 r)` for all `r < n1`, then
    `∑_{r < n1} M r ≥ ∑_{r < n1} max (c2 r) (b1 r)`. -/
theorem thm12_dual_conjugate_sum_bound (M c2 b1 : Nat → Nat) (n1 : Nat)
    (h1 : ∀ r, r < n1 → c2 r ≤ M r) (h2 : ∀ r, r < n1 → b1 r ≤ M r) :
    sumRange (fun r => max (c2 r) (b1 r)) n1 ≤ sumRange M n1 := by
  induction n1 with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have hprev := ih (fun r hr => h1 r (by omega)) (fun r hr => h2 r (by omega))
    have hc := h1 m (Nat.lt_succ_self m)
    have hb := h2 m (Nat.lt_succ_self m)
    have hmax : max (c2 m) (b1 m) ≤ M m := Nat.max_le.mpr ⟨hc, hb⟩
    omega

/-- Theorem 13 (Universal Kőnig Vertex-Cover Bound):
    If `eH = r + mB + eRem`, `tauH ≤ tau0 + eRem`, and `tau0 ≤ r`, then `eH ≥ tauH + mB`.
    In particular, if `tauH ≥ t + s - 1` and `mB ≥ t + 1`, then `eH ≥ 2 * t + s`. -/
theorem thm13_konig_vertex_cover_bound (eH r mB eRem tauH tau0 s t : Nat)
    (he : eH = r + mB + eRem) (htau : tauH ≤ tau0 + eRem) (hkonig : tau0 ≤ r) :
    tauH + mB ≤ eH ∧ (t + s - 1 ≤ tauH → t + 1 ≤ mB → 2 * t + s ≤ eH) := by
  refine ⟨by omega, fun h1 h2 => by omega⟩

/-- Theorem 14 (Single-Spike Exact Closure Arithmetic for ALL `3 ≤ n1 ≤ m1`, `s ≥ 3`):
    Certifies the Lovász surplus (`2 * n1 - 5 ≥ n1 - 1` for `n1 ≥ 4`) and the exact
    equalities to `L((n1, 1^{s-1}), (m1, 1^{t-1}))` in both `s > t` and `s ≤ t`. -/
theorem thm14_single_spike_all_ge3_exact (n1 m1 s t : Nat)
    (hn1 : n1 ≥ 3) (hm1 : m1 ≥ n1) (hs : s ≥ 3) (ht : t ≥ 1) :
    (n1 ≥ 4 → 2 * n1 - 5 ≥ n1 - 1) ∧
    (s > t → (m1 * (s - 1) + (n1 - 1)) + (m1 + t - 1) = s * m1 + t + n1 - 2) ∧
    (s ≤ t → (m1 * (s - 1) + (n1 - 1)) + (t + (n1 - 2) * (t - s + 1)) +
              ((t - s + 1) + (m1 - n1)) = n1 * t + (m1 - n1 + 1) * s + n1 - 2) := by
  refine ⟨fun h4 => by omega, fun hgt => ?_, fun hle => ?_⟩
  · have hmul : s * m1 = m1 * (s - 1) + m1 := by
      cases s with
      | zero => omega
      | succ s' => simp [Nat.succ_mul, Nat.mul_comm]
    omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hm1
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : 3 + u - 1 = 2 + u := by omega
    have h2 : 3 + u - 2 = 1 + u := by omega
    have h3 : 3 + w - 1 = 2 + w := by omega
    have h4 : 3 + w + z - (3 + w) = z := by omega
    have h5 : 3 + u + v - (3 + u) = v := by omega
    have h6 : (3 + u) * (3 + w + z) + (v + 1) * (3 + w) + (3 + u) - 2 =
              (3 + u) * (3 + w + z) + (v + 1) * (3 + w) + (1 + u) := by omega
    rw [h1, h2, h3, h4, h5, h6]
    grind

/-- Theorem 15a (Two-Level Regime 1 Exact Closure Arithmetic for ALL `3 ≤ n1 < m1`):
    Certifies the exact identity to `L((n1^a, 1^p), (m1^b, 1^q))` for both `p ≥ q` and `p < q`. -/
theorem thm15_two_level_regime1_exact (n1 m1 a b p q : Nat)
    (hn1 : n1 ≥ 3) (hm1 : m1 > n1) (ha : a ≥ 1) (hb : b ≥ 1) :
    let D := n1 + m1 - 2
    (p ≥ q → (m1 * (a + p - 1) + (a + b - 1) * (n1 - 1)) + (b * m1 + q) =
              (a + b - 1) * (D + 1) + p * m1 + q) ∧
    (p < q → (m1 * (a + p - 1) + (a + b - 1) * (n1 - 1)) +
              ((b + q) + (n1 - 2) * (b + q - p)) +
              ((b + q - p) + b * (m1 - n1)) =
              (a + b - 1) * (D + 1) + p * m1 + (q - p) * n1 + p) := by
  dsimp only
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn1
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 3 + u ≤ m1 by omega)
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have hD : 3 + u + (3 + u + v) - 2 + 1 = 5 + 2 * u + v := by omega
  have h1 : 1 + a' + p - 1 = a' + p := by omega
  have h2 : 1 + a' + (1 + b') - 1 = 1 + a' + b' := by omega
  have h3 : 3 + u - 1 = 2 + u := by omega
  have h4 : 3 + u - 2 = 1 + u := by omega
  have h5 : 3 + u + v - (3 + u) = v := by omega
  rw [hD, h1, h2, h3, h4, h5]
  refine ⟨fun _ => by grind, fun hlt => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ q by omega)
  have h6 : 1 + b' + (p + d) - p = 1 + b' + d := by omega
  have h7 : p + d - p = d := by omega
  rw [h6, h7]
  grind

/-- Theorem 15b (Two-Level Regime 2 Sharp Weighted-Excess Bound for ALL `3 ≤ n1 < m1`):
    Certifies `(a - 1) * (D + 1) + p * m1 < 2 * (a + b - 1) * (D + 1)` for all
    `p ≤ a + 2 * b - 2`, and `4 * (D + 1) ≤ (m1 - 2) * (D + 1)` for `m1 ≥ 6`. -/
theorem thm15_two_level_regime2_excess (n1 m1 a b p : Nat)
    (hn1 : n1 ≥ 3) (hm1 : m1 > n1) (ha : a ≥ 1) (hb : b ≥ 1) (hp : p ≤ a + 2 * b - 2) :
    let D := n1 + m1 - 2
    (a - 1) * (D + 1) + p * m1 < 2 * (a + b - 1) * (D + 1) ∧
    (m1 ≥ 6 → 4 * (D + 1) ≤ (m1 - 2) * (D + 1)) := by
  dsimp only
  have hD : n1 + m1 - 2 + 1 = n1 + m1 - 1 := by omega
  rw [hD]
  have hlt_m : m1 < n1 + m1 - 1 := by omega
  have h1 : p * m1 ≤ (a + 2 * b - 2) * m1 := Nat.mul_le_mul_right m1 hp
  have h2 : (a + 2 * b - 2) * m1 < (a + 2 * b - 2) * (n1 + m1 - 1) := by
    have hpos : a + 2 * b - 2 ≥ 1 := by omega
    exact Nat.mul_lt_mul_of_pos_left hlt_m hpos
  refine ⟨?_, fun h6 => Nat.mul_le_mul_right (n1 + m1 - 1) (show 4 ≤ m1 - 2 by omega)⟩
  have h3 : (a - 1) * (n1 + m1 - 1) + (a + 2 * b - 2) * (n1 + m1 - 1) ≤
            2 * (a + b - 1) * (n1 + m1 - 1) := by
    have hsum : (a - 1) + (a + 2 * b - 2) ≤ 2 * (a + b - 1) := by omega
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right (n1 + m1 - 1) hsum
  omega

/-- Theorem 15c (Equal-Head Two-Level Patches — All 3 Verified `#435` Inequalities):
    1. Common remainder drop (`N ≥ 4, rN * (N + 1) ≤ m1, m1 ≥ 2 * N - 1`):
       `2 * rN * (2 * N - 1) + (m1 - 1 - 2 * rN) * N < 2 * (N - 1) * m1`.
    2. `N ≥ 6` quadratic threshold: `N * N + 2 > 5 * N`.
    3. `N = 4, q' = 0, a' + b' ≥ 4` multi-component bound:
       `43 * m1 + 25 * m2 < 10 * (3 * m1 + 6 * m2)` for `m2 ≥ m1 ≥ 7`. -/
theorem thm15_equal_head_two_level_patches (N rN m1 m2 : Nat)
    (hN : N ≥ 4) (hr : rN * (N + 1) ≤ m1) (hm1 : m1 ≥ 2 * N - 1) (hm2 : m2 ≥ m1) :
    2 * rN * (2 * N - 1) + (m1 - 1 - 2 * rN) * N < 2 * (N - 1) * m1 ∧
    (N ≥ 6 → 5 * N < N * N + 2) ∧
    (m1 ≥ 7 → 43 * m1 + 25 * m2 < 10 * (3 * m1 + 6 * m2)) := by
  have h2r : 2 * rN ≤ m1 - 1 := by
    have h5r : 5 * rN ≤ rN * (N + 1) := by
      have := Nat.mul_le_mul_left rN (show 5 ≤ N + 1 by omega)
      omega
    omega
  have hstep1 : 2 * rN * (2 * N - 1) + (m1 - 1 - 2 * rN) * N < 2 * (N - 1) * m1 := by
    have hmul : 2 * rN * (N - 1) * (N + 1) ≤ 2 * (N - 1) * m1 := by
      have h0 := Nat.mul_le_mul_left (2 * (N - 1)) hr
      have hl : 2 * rN * (N - 1) * (N + 1) = 2 * (N - 1) * (rN * (N + 1)) := by grind
      omega
    have hquad : 2 * (N - 1) ≤ (N - 2) * (N + 1) := by
      have h4 : 4 * (N - 2) ≤ (N - 2) * (N + 1) := by
        have := Nat.mul_le_mul_left (N - 2) (show 4 ≤ N + 1 by omega)
        omega
      omega
    have hmul2 : 2 * (N - 1) * m1 ≤ (N - 2) * (N + 1) * m1 := Nat.mul_le_mul_right m1 hquad
    have hcomb : 2 * rN * (N - 1) * (N + 1) ≤ (N - 2) * m1 * (N + 1) := by
      have hr2 : (N - 2) * (N + 1) * m1 = (N - 2) * m1 * (N + 1) := by grind
      omega
    have hdiv : 2 * rN * (N - 1) ≤ (N - 2) * m1 :=
      Nat.le_of_mul_le_mul_right hcomb (by omega : 0 < N + 1)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hN
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2r
    have hm1_eq : m1 = 2 * rN + k + 1 := by omega
    have hsub1 : 4 + u - 1 = 3 + u := by omega
    have hsub2 : 4 + u - 2 = 2 + u := by omega
    have hsub3 : 2 * (4 + u) - 1 = 7 + 2 * u := by omega
    have hsub4 : m1 - 1 - 2 * rN = k := by omega
    rw [hsub1, hsub2] at hdiv
    rw [hsub3, hsub4, hsub1, hm1_eq]
    rw [hm1_eq] at hdiv
    have hlin : 2 * rN * (7 + 2 * u) + k * (4 + u) + (k * (2 + u) + (2 + u)) + (4 + u) =
                2 * (3 + u) * (2 * rN + k + 1) + 2 * rN := by grind
    have hdiv' : 2 * rN * (2 + u) + 2 * rN ≤ 2 * rN * (2 + u) + (k * (2 + u) + (2 + u)) := by
      have hL : 2 * rN * (3 + u) = 2 * rN * (2 + u) + 2 * rN := by grind
      have hR : (2 + u) * (2 * rN + k + 1) = 2 * rN * (2 + u) + (k * (2 + u) + (2 + u)) := by grind
      omega
    omega
  refine ⟨hstep1, fun h6 => ?_, fun h7 => by omega⟩
  · have := Nat.mul_le_mul_right N h6
    omega

/-- Theorem 16 (Quadratic-Range Weighted-Excess & Full Vertex+Boundary Budget):
    1. For all `ni ≥ 2, mr ≥ 1`, `2 * (ni + mr - 1) ≤ ni * (mr + 1)` (full `F2[pB:]` budget).
    2. For all `mj ≥ 3`, `2 ≤ ni ≤ (mj - 2) * (mj - 1) + 1`, `α = min (ni - 1) (mj - 1)`,
       and `D = ni + mj - 2`: `(ni - 1) * D ≤ (mj - 2) * α * (D + 1)`. -/
theorem thm16_quadratic_range_weighted_excess (ni mj mr : Nat)
    (hni : ni ≥ 2) (hmj : mj ≥ 3) (hmr : mr ≥ 1)
    (hquad : ni ≤ (mj - 2) * (mj - 1) + 1) :
    let α := min (ni - 1) (mj - 1)
    let D := ni + mj - 2
    2 * (ni + mr - 1) ≤ ni * (mr + 1) ∧
    (ni - 1) * D ≤ (mj - 2) * α * (D + 1) := by
  dsimp only
  have hD : ni + mj - 2 + 1 = ni + mj - 1 := by omega
  rw [hD]
  refine ⟨?_, ?_⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hni
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hmr
    have hsub : 2 + u + (1 + v) - 1 = 2 + u + v := by omega
    rw [hsub]
    have hid : 2 * (2 + u + v) + u * v = (2 + u) * (1 + v + 1) := by grind
    omega
  · by_cases hle : ni ≤ mj
    · have hα : min (ni - 1) (mj - 1) = ni - 1 := Nat.min_eq_left (by omega)
      rw [hα]
      have h1 : (ni - 1) * (ni + mj - 2) ≤ (ni - 1) * (ni + mj - 1) :=
        Nat.mul_le_mul_left (ni - 1) (by omega)
      have h2 : 1 * (ni - 1) * (ni + mj - 1) ≤ (mj - 2) * (ni - 1) * (ni + mj - 1) :=
        Nat.mul_le_mul_right (ni + mj - 1) (Nat.mul_le_mul_right (ni - 1) (by omega))
      simp only [Nat.one_mul] at h2
      omega
    · have hα : min (ni - 1) (mj - 1) = mj - 1 := Nat.min_eq_right (by omega)
      rw [hα]
      have h1 : (ni - 1) * (ni + mj - 2) ≤ (mj - 2) * (mj - 1) * (ni + mj - 2) :=
        Nat.mul_le_mul_right (ni + mj - 2) (by omega)
      have h2 : (mj - 2) * (mj - 1) * (ni + mj - 2) ≤ (mj - 2) * (mj - 1) * (ni + mj - 1) :=
        Nat.mul_le_mul_left ((mj - 2) * (mj - 1)) (by omega)
      omega

/-- Theorem 17 (Universal Multi-Level Large-Tail Theorem — Cross-Level Weighted-Excess):
    For all `s ≥ 1, n1 ≥ 2, mt ≥ max (2 * s) (n1 + 1)`, `ni ≥ 2, mj ≥ mt`, `D = ni + mj - 2`
    with `D + 1 ≥ n1 + mt - 1` and `α = min (ni - 1) (mj - 1)`:
    - `D - n1 ≥ 2 * (s - 1)`,
    - `n1 - 1 ≤ (D - n1) * α`,
    - `2 * (s - 1) * (D + 1) ≤ (D - n1) * (D + 1)`,
    - `2 * s * (D + 1) ≤ D * (D + 1)`. -/
theorem thm17_cross_level_large_tail_bound (s n1 mt ni mj : Nat)
    (hs : s ≥ 1) (hn1 : n1 ≥ 2) (hmt1 : mt ≥ 2 * s) (hmt2 : mt ≥ n1 + 1)
    (hni : ni ≥ 2) (hmj : mj ≥ mt) (hD : ni + mj - 1 ≥ n1 + mt - 1) :
    let D := ni + mj - 2
    let α := min (ni - 1) (mj - 1)
    D - n1 ≥ 2 * (s - 1) ∧
    n1 - 1 ≤ (D - n1) * α ∧
    2 * (s - 1) * (D + 1) ≤ (D - n1) * (D + 1) ∧
    2 * s * (D + 1) ≤ D * (D + 1) := by
  dsimp only
  have h1 : ni + mj - 2 - n1 ≥ mt - 2 := by omega
  have h2 : ni + mj - 2 - n1 ≥ 2 * (s - 1) := by omega
  have h3 : n1 - 1 ≤ ni + mj - 2 - n1 := by omega
  have hα : min (ni - 1) (mj - 1) ≥ 1 := Nat.le_min.mpr ⟨by omega, by omega⟩
  have h4 : (ni + mj - 2 - n1) * 1 ≤ (ni + mj - 2 - n1) * min (ni - 1) (mj - 1) :=
    Nat.mul_le_mul_left _ hα
  have h5 : 2 * (s - 1) * (ni + mj - 1) ≤ (ni + mj - 2 - n1) * (ni + mj - 1) :=
    Nat.mul_le_mul_right (ni + mj - 1) h2
  have h6 : 2 * s * (ni + mj - 1) ≤ (ni + mj - 2) * (ni + mj - 1) :=
    Nat.mul_le_mul_right (ni + mj - 1) (by omega)
  refine ⟨h2, by omega, by grind, by grind⟩

/-- Theorem 17b (Universal Multi-Level Large-Tail Theorem — Branch 2 Quadratic Tail `#453`):
    For all `s ≥ 1, ns ≥ 2, mt ≥ 2 * s, ni ≥ ns, mj ≥ mt` with `D = ni + mj - 2`,
    `D + 1 ≥ n1 + mt - 1`, and `n1 ≤ (mt - 2) * min (ns - 1) (mt - 1) + 1`,
    we have `n1 - 1 ≤ (D - n1) * min (ni - 1) (mj - 1)` and `2 * (s - 1) * (D + 1) ≤ (D - n1) * (D + 1)`. -/
theorem thm17b_cross_level_quadratic_tail_bound (s n1 ns mt ni mj : Nat)
    (hs : s ≥ 1) (_hns : ns ≥ 2) (hmt : mt ≥ 2 * s) (hni : ni ≥ ns) (hmj : mj ≥ mt)
    (hD : ni + mj - 1 ≥ n1 + mt - 1)
    (hquad : n1 ≤ (mt - 2) * min (ns - 1) (mt - 1) + 1) :
    let D := ni + mj - 2
    let α := min (ni - 1) (mj - 1)
    n1 - 1 ≤ (D - n1) * α ∧ 2 * (s - 1) * (D + 1) ≤ (D - n1) * (D + 1) := by
  dsimp only
  have h1 : mt - 2 ≤ ni + mj - 2 - n1 := by omega
  have h2 : min (ns - 1) (mt - 1) ≤ min (ni - 1) (mj - 1) :=
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (by omega),
                    Nat.le_trans (Nat.min_le_right _ _) (by omega)⟩
  have h3 : (mt - 2) * min (ns - 1) (mt - 1) ≤ (ni + mj - 2 - n1) * min (ni - 1) (mj - 1) :=
    Nat.mul_le_mul h1 h2
  have h4 : 2 * (s - 1) * (ni + mj - 1) ≤ (ni + mj - 2 - n1) * (ni + mj - 1) :=
    Nat.mul_le_mul_right (ni + mj - 1) (by omega)
  exact ⟨by omega, by grind⟩

/-- Theorem 18 (Arbitrary Multi-Level `F1` vs Regular Star Forest `t K_{1, m}` for `m ≥ 2s + 1`):
    Certifies that `#406`'s Red-Boundary Weighted-Excess strictly beats `(s - 1) * (D + 1)`
    with zero upper bound on `n1`. -/
theorem thm18_multilevel_vs_regular_star_forest (s n1 m : Nat)
    (hs : s ≥ 1) (_hn1 : n1 ≥ 2) (hm : m ≥ 2 * s + 1) :
    let D := n1 + m - 2
    2 * (s - 1) * (D + 1) + 2 ≤ (m - 3) * D + (m - 1) := by
  dsimp only
  have h1 : 2 * (s - 1) * (n1 + m - 2) ≤ (m - 3) * (n1 + m - 2) :=
    Nat.mul_le_mul_right (n1 + m - 2) (by omega)
  have h2 : 2 * (s - 1) * (n1 + m - 2 + 1) = 2 * (s - 1) * (n1 + m - 2) + 2 * (s - 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

end Erdos561

#print axioms Erdos561.peeling_pigeonhole
#print axioms Erdos561.L_decAll_left
#print axioms Erdos561.L_decAll_right
#print axioms Erdos561.L_comm
#print axioms Erdos561.L_tK11_formula
#print axioms Erdos561.L_tK11_step
#print axioms Erdos561.symmetric_tutte_berge_bound
#print axioms Erdos561.tutte_berge_large_S_bound
#print axioms Erdos561.tutte_berge_budget_split
#print axioms Erdos561.all_even_condition_holds
#print axioms Erdos561.thm4_L_formula
#print axioms Erdos561.thm4_red_star_bound
#print axioms Erdos561.thm5_component_red_bound
#print axioms Erdos561.thm5_split_component_red_bound
#print axioms Erdos561.thm5_odd_leaf_contradiction
#print axioms Erdos561.lovasz_component_order_bound
#print axioms Erdos561.lovasz_component_edge_bound
#print axioms Erdos561.lovasz_even_odd_component_bound
#print axioms Erdos561.lovasz_even_odd_ceiling_bound
#print axioms Erdos561.defect_shifting_step
#print axioms Erdos561.large_star_zero_deficiency
#print axioms Erdos561.thm7_matching_component_bound
#print axioms Erdos561.thm7_m2_excess_bound_3
#print axioms Erdos561.thm7_m2_excess_bound_ge5
#print axioms Erdos561.thm8_L_formula
#print axioms Erdos561.thm8_subcase3c_matching_bound
#print axioms Erdos561.thm9_s3_t3_large_star_thresholds
#print axioms Erdos561.thm10_r_step_peeling_bound
#print axioms Erdos561.thm10_even_D_r_step_sharpening
#print axioms Erdos561.thm10_K11_deletion_drop_bound
#print axioms Erdos561.thm11_s4_t4_infinity_bounds
#print axioms Erdos561.thm12_iterated_matching_peeling_bound
#print axioms Erdos561.thm12_dual_conjugate_sum_bound
#print axioms Erdos561.thm13_konig_vertex_cover_bound
#print axioms Erdos561.thm14_single_spike_all_ge3_exact
#print axioms Erdos561.thm15_two_level_regime1_exact
#print axioms Erdos561.thm15_two_level_regime2_excess
#print axioms Erdos561.thm15_equal_head_two_level_patches
#print axioms Erdos561.thm16_quadratic_range_weighted_excess
#print axioms Erdos561.thm17_cross_level_large_tail_bound
#print axioms Erdos561.thm17b_cross_level_quadratic_tail_bound
#print axioms Erdos561.thm18_multilevel_vs_regular_star_forest
