import OMAReductions.R_arxiv_2307_09736_R3_H2_R1

/-!
# Iterated anti-commuting symmetric Hadamard products from symmetric conference matrices

An anti-commuting pair of symmetric Hadamard matrices `(X, Y)` of order `m`
satisfies `X^T = X`, `Y^T = Y`, `X^2 = Y^2 = m I`, and `X Y + Y X = 0`.
Starting from the order-2 base pair `([[1, 1], [1, -1]], [[1, -1], [-1, -1]])`,
every symmetric conference matrix `C` of order `n` (in particular, `n = q + 1`
for every prime power `q ≡ 1 (mod 4)`) lifts an anti-commuting pair of order `m`
to an anti-commuting pair of order `n * m`:
  `X' = I_n ⊗ X + C ⊗ Y`,   `Y' = I_n ⊗ Y - C ⊗ X`.

Iterating over any list `q₁, ..., q_r` of prime powers `q_i ≡ 1 (mod 4)` yields
an exact symmetric Hadamard matrix of order `2 * ∏ (q_i + 1)`, eliminating a
factor of `2^(r - 1)` compared to tensoring individual Paley Type II factors
`2 * (q_i + 1)`. The smallest newly covered order outside `R3.H2.R1` is
`520 = 2 * (9 + 1) * (25 + 1) = 4 * 130`, and 29 previously uncovered `H2`
orders with `64 < m ≤ 2000` are covered by deleting two coordinates.
-/

namespace OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R2

open Finset Matrix
open OMA.R_arxiv_2307_09736_R3_H2_R1

/-- Remaining uncovered odd `m > 64` (orders `4 * m - 2 ≡ 2 (mod 8)`), excluding
all products of small, dyadic, Paley, and iterated conference factors `2 * ∏ (q_i + 1)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 < m → Odd m → ¬ IsPrimePow (4 * m - 3) →
    (¬ ∃ l : List ℕ, l.prod = 4 * m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4 * j) ∨
        (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q + 1 else 2 * (q + 1))) ∨
        (∃ cs : List ℕ, (∀ q ∈ cs, IsPrimePow q ∧ q % 4 = 1) ∧ r = 2 * (cs.map (· + 1)).prod)) →
    ∃ H : Matrix (Fin (4 * m - 2)) (Fin (4 * m - 2)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

/-- Remaining uncovered even `m > 64` (orders `4 * m - 2 ≡ 6 (mod 8)`), excluding
all products of small, dyadic, Paley, and iterated conference factors `2 * ∏ (q_i + 1)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → Even m → ¬ IsPrimePow (4 * m - 3) →
    (¬ ∃ l : List ℕ, l.prod = 4 * m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4 * j) ∨
        (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q + 1 else 2 * (q + 1))) ∨
        (∃ cs : List ℕ, (∀ q ∈ cs, IsPrimePow q ∧ q % 4 = 1) ∧ r = 2 * (cs.map (· + 1)).prod)) →
    ∃ H : Matrix (Fin (4 * m - 2)) (Fin (4 * m - 2)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

lemma pm_mul' {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

lemma pm_neg' {a : ℤ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> decide

lemma diag_sq_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (u : ι) :
    ∑ k, A u k * A u k = (Fintype.card ι : ℤ) := by
  have h1 : ∀ k, A u k * A u k = 1 := fun k => by
    rcases hA u k with h | h <;> simp [h]
  simp [h1]

/-- Base anti-commuting pair of order 2. -/
lemma anticomm_two :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      X.IsSymm ∧ Y.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) ∧
      (∀ i j, i ≠ j → ∑ k, Y i k * Y j k = 0) ∧
      (∀ i j, ∑ k, (X i k * Y j k + Y i k * X j k) = 0) := by
  refine ⟨!![1, 1; 1, -1], !![1, -1; -1, -1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · exact Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]

/-- Lifting an anti-commuting pair by a symmetric conference matrix `C`:
`X' = I ⊗ X + C ⊗ Y`, `Y' = I ⊗ Y - C ⊗ X`. -/
lemma anticomm_conf_step {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : Matrix ι ι ℤ) (hsC : C.IsSymm) (hzC : ∀ i, C i i = 0)
    (hpC : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hoC : ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0)
    (X Y : Matrix κ κ ℤ)
    (hsX : X.IsSymm) (hsY : Y.IsSymm)
    (hpX : ∀ i j, X i j = 1 ∨ X i j = -1) (hpY : ∀ i j, Y i j = 1 ∨ Y i j = -1)
    (hoX : ∀ i j, i ≠ j → ∑ k, X i k * X j k = 0)
    (hoY : ∀ i j, i ≠ j → ∑ k, Y i k * Y j k = 0)
    (hac : ∀ i j, ∑ k, (X i k * Y j k + Y i k * X j k) = 0) :
    ∃ X' Y' : Matrix (ι × κ) (ι × κ) ℤ,
      X'.IsSymm ∧ Y'.IsSymm ∧
      (∀ i j, X' i j = 1 ∨ X' i j = -1) ∧
      (∀ i j, Y' i j = 1 ∨ Y' i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, X' i k * X' j k = 0) ∧
      (∀ i j, i ≠ j → ∑ k, Y' i k * Y' j k = 0) ∧
      (∀ i j, ∑ k, (X' i k * Y' j k + Y' i k * X' j k) = 0) := by
  let X' : Matrix (ι × κ) (ι × κ) ℤ := fun a b =>
    if a.1 = b.1 then X a.2 b.2 else C a.1 b.1 * Y a.2 b.2
  let Y' : Matrix (ι × κ) (ι × κ) ℤ := fun a b =>
    if a.1 = b.1 then Y a.2 b.2 else -(C a.1 b.1 * X a.2 b.2)
  have hXY_eq : ∀ u v : κ, ∑ w, Y u w * Y v w = ∑ w, X u w * X v w := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [diag_sq_eq Y hpY, diag_sq_eq X hpX]
    · rw [hoY u v huv, hoX u v huv]
  have hC_off : ∀ i j : ι, i ≠ j →
      ∑ k : ι, (if k = i ∨ k = j then (0 : ℤ) else C i k * C j k) = 0 := by
    intro i j hij
    have hEq : ∀ k : ι, (if k = i ∨ k = j then (0 : ℤ) else C i k * C j k) = C i k * C j k := by
      intro k
      split_ifs with h
      · rcases h with rfl | rfl
        · simp [hzC]
        · simp [hzC]
      · rfl
    simp_rw [hEq]
    exact hoC i j hij
  refine ⟨X', Y', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · subst h; simp [X', hsX.apply]
    · have h' : j ≠ i := Ne.symm h
      simp [X', h, h', hsC.apply i j, hsY.apply u v]
  · apply Matrix.IsSymm.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · subst h; simp [Y', hsY.apply]
    · have h' : j ≠ i := Ne.symm h
      simp [Y', h, h', hsC.apply i j, hsX.apply u v]
  · rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · simp [X', h, hpX]
    · simp [X', h, pm_mul' (hpC i j h) (hpY u v)]
  · rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · simp [Y', h, hpY]
    · simp only [Y', h, ↓reduceIte]
      exact pm_neg' (pm_mul' (hpC i j h) (hpX u v))
  · rintro ⟨i, u⟩ ⟨j, v⟩ hij
    rw [Fintype.sum_prod_type]
    by_cases he : i = j
    · subst he
      have huv : u ≠ v := fun h => hij (Prod.ext rfl h)
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : i = k
      · simp [X', hk, hoX u v huv]
      · simp only [X', hk, ↓reduceIte]
        calc ∑ w : κ, C i k * Y u w * (C i k * Y v w)
            = (C i k * C i k) * ∑ w : κ, Y u w * Y v w := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
          _ = 0 := by rw [hoY u v huv, mul_zero]
    · have hji : j ≠ i := Ne.symm he
      have hterm : ∀ k : ι,
          ∑ w : κ, X' (i, u) (k, w) * X' (j, v) (k, w) =
            (if k = i then C i j * ∑ w, X u w * Y v w else 0) +
            (if k = j then C i j * ∑ w, Y u w * X v w else 0) +
            (if k = i ∨ k = j then 0 else C i k * C j k) * ∑ w, Y u w * Y v w := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [X', ↓reduceIte, hji, he, true_or, zero_mul, add_zero]
          rw [hsC.apply _ j, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
        · by_cases hkj : k = j
          · subst hkj
            simp only [X', ↓reduceIte, he, hki, or_true, zero_mul, zero_add, add_zero]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring
          · have hik : i ≠ k := Ne.symm hki
            have hjk : j ≠ k := Ne.symm hkj
            simp only [X', hik, hjk, hki, hkj, ↓reduceIte, or_self, zero_add]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ← Finset.sum_mul, hC_off i j he, zero_mul, add_zero]
      rw [← mul_add, ← Finset.sum_add_distrib, hac u v, mul_zero]
  · rintro ⟨i, u⟩ ⟨j, v⟩ hij
    rw [Fintype.sum_prod_type]
    by_cases he : i = j
    · subst he
      have huv : u ≠ v := fun h => hij (Prod.ext rfl h)
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : i = k
      · simp [Y', hk, hoY u v huv]
      · simp only [Y', hk, ↓reduceIte]
        calc ∑ w : κ, -(C i k * X u w) * -(C i k * X v w)
            = (C i k * C i k) * ∑ w : κ, X u w * X v w := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
          _ = 0 := by rw [hoX u v huv, mul_zero]
    · have hji : j ≠ i := Ne.symm he
      have hterm : ∀ k : ι,
          ∑ w : κ, Y' (i, u) (k, w) * Y' (j, v) (k, w) =
            (if k = i then (-C i j) * ∑ w, Y u w * X v w else 0) +
            (if k = j then (-C i j) * ∑ w, X u w * Y v w else 0) +
            (if k = i ∨ k = j then 0 else C i k * C j k) * ∑ w, X u w * X v w := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [Y', ↓reduceIte, hji, he, true_or, zero_mul, add_zero]
          rw [hsC.apply _ j, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
        · by_cases hkj : k = j
          · subst hkj
            simp only [Y', ↓reduceIte, he, hki, or_true, zero_mul, zero_add, add_zero]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring
          · have hik : i ≠ k := Ne.symm hki
            have hjk : j ≠ k := Ne.symm hkj
            simp only [Y', hik, hjk, hki, hkj, ↓reduceIte, or_self, zero_add]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ← Finset.sum_mul, hC_off i j he, zero_mul, add_zero]
      have hcomm : ∑ w : κ, (Y u w * X v w + X u w * Y v w) = 0 := by
        simpa only [add_comm] using hac u v
      rw [← mul_add, ← Finset.sum_add_distrib, hcomm, mul_zero]
  · rintro ⟨i, u⟩ ⟨j, v⟩
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : i = k
    · subst hki
      by_cases hkj : j = i
      · subst hkj
        simpa [X', Y'] using hac u v
      · simp only [X', Y', ↓reduceIte, hkj]
        calc ∑ w : κ, (X u w * -(C j i * X v w) + Y u w * (C j i * Y v w))
            = C j i * ((∑ w : κ, Y u w * Y v w) - (∑ w : κ, X u w * X v w)) := by
              rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro w _; ring
          _ = 0 := by rw [hXY_eq u v, sub_self, mul_zero]
    · by_cases hkj : j = k
      · subst hkj
        simp only [X', Y', hki, ↓reduceIte]
        calc ∑ w : κ, (C i j * Y u w * Y v w + -(C i j * X u w) * X v w)
            = C i j * ((∑ w : κ, Y u w * Y v w) - (∑ w : κ, X u w * X v w)) := by
              rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro w _; ring
          _ = 0 := by rw [hXY_eq u v, sub_self, mul_zero]
      · simp only [X', Y', hki, hkj, ↓reduceIte]
        calc ∑ w : κ, (C i k * Y u w * -(C j k * X v w) + -(C i k * X u w) * (C j k * Y v w))
            = -(C i k * C j k) * ∑ w : κ, (X u w * Y v w + Y u w * X v w) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
          _ = 0 := by rw [hac u v, mul_zero]

lemma reindex_anticomm {ι : Type*} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    (h : ∃ X Y : Matrix ι ι ℤ,
      X.IsSymm ∧ Y.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) ∧
      (∀ i j, i ≠ j → ∑ k, Y i k * Y j k = 0) ∧
      (∀ i j, ∑ k, (X i k * Y j k + Y i k * X j k) = 0)) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℤ,
      X.IsSymm ∧ Y.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) ∧
      (∀ i j, i ≠ j → ∑ k, Y i k * Y j k = 0) ∧
      (∀ i j, ∑ k, (X i k * Y j k + Y i k * X j k) = 0) := by
  obtain ⟨X, Y, hsX, hsY, hpX, hpY, hoX, hoY, hac⟩ := h
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨X.submatrix e e, Y.submatrix e e,
    Matrix.IsSymm.ext (fun _ _ => hsX.apply _ _),
    Matrix.IsSymm.ext (fun _ _ => hsY.apply _ _),
    fun _ _ => hpX _ _, fun _ _ => hpY _ _, ?_, ?_, ?_⟩
  · intro i j hij
    exact (e.sum_comp (fun k => X (e i) k * X (e j) k)).trans (hoX _ _ (e.injective.ne hij))
  · intro i j hij
    exact (e.sum_comp (fun k => Y (e i) k * Y (e j) k)).trans (hoY _ _ (e.injective.ne hij))
  · intro i j
    exact (e.sum_comp (fun k => X (e i) k * Y (e j) k + Y (e i) k * X (e j) k)).trans (hac _ _)

/-- Symmetric conference matrix of order `q + 1` for every prime power `q ≡ 1 (mod 4)`. -/
lemma paley_sym_conf (q : ℕ) (hq : IsPrimePow q) (h4 : q % 4 = 1) :
    ∃ C : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ, C.IsSymm ∧
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0 := by
  classical
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), he]
  have hF : ringChar F ≠ 2 := by
    intro h
    have hh := FiniteField.even_card_of_char_two h
    rw [hc] at hh
    omega
  have h4' : Fintype.card F % 4 ≠ 3 := by omega
  let χ := quadraticChar F
  let C0 : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | some a, some b => χ (-a + b)
    | _, _ => 1
  have hneg : χ (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr h4')
  have hsum (a : F) : ∑ x, χ (-a + x) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (-a)) χ).trans (quadraticChar_sum_zero hF)
  have hs0 : C0.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> try rfl
    rename_i a b
    change χ (-b + a) = χ (-a + b)
    rw [show -b + a = (-1 : F) * (-a + b) by ring, map_mul, hneg, one_mul]
  have hz0 : ∀ i, C0 i i = 0 := by rintro (_ | a) <;> simp [C0, χ]
  have hp0 : ∀ i j, i ≠ j → C0 i j = 1 ∨ C0 i j = -1 := by
    rintro (_ | a) (_ | b) h <;> simp [C0] at h ⊢
    exact quadraticChar_dichotomy (fun he => h (by linear_combination -he))
  have ho0 : ∀ i j, i ≠ j → ∑ k, C0 i k * C0 j k = 0 := by
    rintro (_ | a) (_ | b) h <;> rw [Fintype.sum_option] <;> simp [C0, hsum] at h ⊢
    have ht := char_corr hF (-a) (-b) (fun he => h (neg_injective he))
    change 1 + (∑ x, χ (-a + x) * χ (-b + x)) = 0
    rw [ht]; norm_num
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Option F) = q + 1 by simp [hc])).symm
  refine ⟨C0.submatrix e e, Matrix.IsSymm.ext (fun _ _ => hs0.apply _ _),
    fun i => hz0 (e i), fun i j h => hp0 _ _ (e.injective.ne h), ?_⟩
  intro i j hij
  exact (e.sum_comp (fun k => C0 (e i) k * C0 (e j) k)).trans (ho0 _ _ (e.injective.ne hij))

/-- Iterated anti-commuting symmetric Hadamard pair of order `2 * ∏ (q + 1)`
for any list of prime powers `q ≡ 1 (mod 4)`. -/
lemma anticomm_conf_list (cs : List ℕ) (hcs : ∀ q ∈ cs, IsPrimePow q ∧ q % 4 = 1) :
    ∃ X Y : Matrix (Fin (2 * (cs.map (· + 1)).prod)) (Fin (2 * (cs.map (· + 1)).prod)) ℤ,
      X.IsSymm ∧ Y.IsSymm ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) ∧
      (∀ i j, i ≠ j → ∑ k, Y i k * Y j k = 0) ∧
      (∀ i j, ∑ k, (X i k * Y j k + Y i k * X j k) = 0) := by
  induction cs with
  | nil =>
    exact reindex_anticomm (by simp) anticomm_two
  | cons q qs ih =>
    obtain ⟨hq, h4⟩ := hcs q List.mem_cons_self
    obtain ⟨C, hsC, hzC, hpC, hoC⟩ := paley_sym_conf q hq h4
    obtain ⟨X, Y, hsX, hsY, hpX, hpY, hoX, hoY, hac⟩ :=
      ih (fun r hr => hcs r (List.mem_cons_of_mem _ hr))
    have hstep := anticomm_conf_step C hsC hzC hpC hoC X Y hsX hsY hpX hpY hoX hoY hac
    have hcard : Fintype.card (Fin (q + 1) × Fin (2 * (qs.map (· + 1)).prod)) =
        2 * ((q :: qs).map (· + 1)).prod := by
      simp [Fintype.card_prod]; ring
    exact reindex_anticomm hcard hstep

/-- Exact symmetric Hadamard matrix for any product of extended generators. -/
lemma extended_exact_product (l : List ℕ)
    (hl : ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4 * j) ∨
        (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q + 1 else 2 * (q + 1))) ∨
        (∃ cs : List ℕ, (∀ q ∈ cs, IsPrimePow q ∧ q % 4 = 1) ∧ r = 2 * (cs.map (· + 1)).prod)) :
    ∃ M : Matrix (Fin l.prod) (Fin l.prod) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact ⟨Matrix.of (fun _ _ => 1), Matrix.IsSymm.ext (fun _ _ => rfl),
      fun _ _ => Or.inl rfl, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  | cons r l ih =>
    rw [List.prod_cons]
    refine product_orders ?_ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)))
    rcases hl r List.mem_cons_self with rfl | ⟨j, hj, hj', rfl⟩ | ⟨q, hq, ho, rfl⟩ | ⟨cs, hcs, rfl⟩
    · exact order_two
    · exact small_exact j hj hj'
    · exact paley_seed q hq ho
    · obtain ⟨X, _, hsX, _, hpX, _, hoX, _, _⟩ := anticomm_conf_list cs hcs
      exact ⟨X, hsX, hpX, hoX⟩

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3_H2_R1.H2 := by
  intro h1 h2 m hm hp _
  by_cases hgen : ∃ l : List ℕ, l.prod = 4 * m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4 * j) ∨
        (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q + 1 else 2 * (q + 1))) ∨
        (∃ cs : List ℕ, (∀ q ∈ cs, IsPrimePow q ∧ q % 4 = 1) ∧ r = 2 * (cs.map (· + 1)).prod)
  · obtain ⟨l, hprod, hl⟩ := hgen
    obtain ⟨A, hs, hpm, ho⟩ := extended_exact_product l hl
    obtain ⟨M, sm, pm, rm⟩ := restrict_bound (4 * m - 2)
      (by rw [Fintype.card_fin, hprod]; omega) 0 A hs hpm
      (fun i j hij => by simp [ho i j hij])
    refine ⟨M, sm, pm, fun i j hij => (rm i j hij).trans ?_⟩
    rw [Fintype.card_fin, hprod]
    omega
  · rcases Nat.even_or_odd m with he | ho
    · exact h2 m hm he hp hgen
    · exact h1 m hm ho hp hgen

end OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R2
