import OMAStatements.S_oeis_a119651_c2

open OMA.S_oeis_a119651_c2
namespace CoinProof

def low : Finset ℕ :=
  {0,4,8,9,12,13,16,17,18,20,21,22,25,26,27,29,30,31,34,35,38,39,43,47}

def shift (s : Finset ℕ) := s.image (· + 24)


lemma initial : a 1 = 4 ∧ a 2 = 10 ∧ a 3 = 20 ∧ a 4 = 34 ∧ a 5 = 52 ∧
    a 6 = 73 ∧ a 7 = 96 := by decide +kernel

lemma base : excess 8 = low ∪ shift (excess 7) := by decide +kernel


def step (s : Finset ℕ) :=
  s ∪ s.image (· + 4) ∪ s.image (· + 9) ∪ shift s

lemma mono : Monotone excess := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [excess]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

lemma distStep (s t : Finset ℕ) : step (s ∪ t) = step s ∪ step t := by
  simp only [step, shift, Finset.image_union]
  ext
  simp only [Finset.mem_union]
  tauto

lemma commute (s : Finset ℕ) : step (shift s) = shift (step s) := by
  simp only [step, shift, Finset.image_union, Finset.image_image, Function.comp_def]

lemma stable (n : ℕ) (hn : 7 ≤ n) : excess (n+1) = low ∪ shift (excess n) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have bound : step low ⊆ low ∪ shift (excess 8) := by decide +kernel
    have sub : step low ⊆ low ∪ shift (excess (n+1)) :=
      bound.trans (Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono (· + 24)
        (mono (show 8 ≤ n+1 by omega))))
    calc
      excess (n+1+1) = step (excess (n+1)) := by rw [excess]; rfl
      _ = step low ∪ shift (excess (n+1)) := by
        conv => lhs; rw [ih, distStep, commute]
        rfl
      _ = _ := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset sub Finset.subset_union_right
        · apply Finset.union_subset_union _ (Finset.Subset.refl _)
          exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hx))

lemma separate (n : ℕ) (hn : 7 ≤ n) : Disjoint low (shift (excess n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ∀ x ∈ low, x ∉ shift (excess 7) := by decide +kernel
    exact Finset.disjoint_left.mpr h
  | succ n hn _ =>
    rw [stable n hn, shift, Finset.image_union]
    have h : ∀ x ∈ low, x ∉ shift low := by decide +kernel
    have b : ∀ x ∈ low, x < 48 := by decide +kernel
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact h x hx hy
    · obtain ⟨y, hym, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hym
      specialize b _ hx
      omega

lemma closed (n : ℕ) (hn : 7 ≤ n) : a n = 24 * (n-3) := by
  induction n, hn using Nat.le_induction with
  | base => exact initial.2.2.2.2.2.2
  | succ n hn ih =>
    unfold a at *
    rw [stable n hn, Finset.card_union_of_disjoint (separate n hn),
      show low.card = 24 by decide, shift, Finset.card_image_of_injective _ (by
        intro x y h
        exact Nat.add_right_cancel h), ih]
    omega

lemma recurrence (n : ℕ) (hn : n > 2) :
    (a n : ℤ) = 2 * (a (n-1) : ℤ) - (a (n-2) : ℤ) ↔ n > 8 := by
  by_cases h : n > 8
  · rw [closed n (by omega), closed (n-1) (by omega), closed (n-2) (by omega)]
    omega
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := initial
    have h8 : a 8 = 120 := closed 8 (by decide)
    have hn8 : n ≤ 8 := by omega
    interval_cases n <;> norm_num [h1,h2,h3,h4,h5,h6,h7,h8]

open PowerSeries

lemma expand (F : PowerSeries ℚ) :
    F * (1 - X) ^ 2 = F - F * X - F * X + F * X * X := by ring

lemma numerator :
    X * (4 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 +
        4 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 + X ^ 7 : PowerSeries ℚ) =
    C (4 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 +
    C (4 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 5 + C (3 : ℚ) * X ^ 6 +
    C (2 : ℚ) * X ^ 7 + X ^ 8 := by
  simp only [map_ofNat]
  ring

lemma nextCoeff (F : PowerSeries ℚ) (n : ℕ) : coeff (n+1) (F * X) = coeff n F := by
  simp

lemma zeroCoeff (F : PowerSeries ℚ) : coeff 0 (F * X) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, mul_zero]

lemma prevCoeff (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (F * X) = if n = 0 then 0 else coeff (n-1) F := by
  cases n with
  | zero => simp only [zeroCoeff, if_true]
  | succ n => simp

end CoinProof

open CoinProof PowerSeries

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119651_c2.main := by
  refine ⟨?_, fun h => (by decide : ¬ (3 : ℕ) > 8) ((recurrence 3 (by decide)).mp
    (h 3 (by decide))), recurrence, closed⟩
  rw [expand, numerator]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := initial
  have h8 : a 8 = 120 := closed 8 (by decide)
  by_cases hn : n ≤ 8
  · interval_cases n <;> norm_num [prevCoeff, coeff_mk, h1,h2,h3,h4,h5,h6,h7,h8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 + 1 + 1 := ⟨n-9, by omega⟩
    simp (disch := omega) only [nextCoeff, coeff_mk, if_neg]
    rw [closed (m+7+1+1) (by omega), closed (m+7+1) (by omega), closed (m+7) (by omega)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 3 ≤ m+7+1+1),
      Nat.cast_sub (by omega : 3 ≤ m+7+1), Nat.cast_sub (by omega : 3 ≤ m+7),
      Nat.cast_add, Nat.cast_one]
    ring
