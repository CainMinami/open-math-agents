import OMAStatements.S_mo_220105_c2

open Finset ArithmeticFunction OMA.S_mo_220105_c2


private theorem widths (k : ℕ) :
    (window k 2).card = squareWidth k ∧ (window k 3).card = cubeWidth k := by
  simp only [window, Nat.card_Ico, squareWidth, cubeWidth]
  constructor
  · split
    · rw [min_eq_left (le_trans (Nat.pow_le_pow_left (show k+1 ≤ 3162 by omega) 2)
        (by decide)), show (k+1)^2 = 2*k+1+k^2 by ring, Nat.add_sub_cancel]
    · split
      · subst k
        decide
      · have h := Nat.pow_le_pow_left (show 3163 ≤ k by omega) 2
        omega
  · split
    · rw [min_eq_left (le_trans (Nat.pow_le_pow_left (show k+1 ≤ 215 by omega) 3)
        (by decide)), show (k+1)^3 = 3*k^2+3*k+1+k^3 by ring, Nat.add_sub_cancel]
    · split
      · subst k
        decide
      · have h := Nat.pow_le_pow_left (show 216 ≤ k by omega) 3
        omega

private theorem memLayer {k d n : ℕ} :
    n ∈ layer k d ↔ k^d ≤ n ∧ n < (k+1)^d ∧ n ≤ 10^7 ∧ cardFactors n = d := by
  simp only [layer, window, mem_filter, mem_Ico, lt_min_iff, Nat.lt_succ_iff, and_assoc]

private theorem apart (k : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (layer k i) (layer k j) := by
  rw [disjoint_left]
  intro n hi hj
  exact h ((memLayer.mp hi).2.2.2.symm.trans (memLayer.mp hj).2.2.2)

private theorem weighted (k d : ℕ) :
    ((window k d).card : ℚ) * density k d = (layer k d).card := by
  unfold density
  by_cases hz : (window k d).card = 0
  · have he := Finset.card_eq_zero.mp hz
    simp [layer, he]
  · rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hz : ((window k d).card : ℚ) ≠ 0)]

private theorem inside {k n d : ℕ} (hk : 57 ≤ k) (hd : d ≠ 0)
    (h : n ∈ layer k d) : n ∈ fiber k := by
  obtain ⟨lo, hi, cap, eq⟩ := memLayer.mp h
  have hn := (Nat.le_self_pow hd k).trans lo
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, cap⟩, ?_⟩
  rw [meanPrimeFactor, eq]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.nthRoot_lt_iff hd).mpr hi))
    ((Nat.le_nthRoot_iff hd).mpr lo)

private theorem partitionFiber (k : ℕ) (hk : 57 ≤ k) :
    fiber k = layer k 1 ∪ layer k 2 ∪ layer k 3 := by
  ext n
  rw [mem_union, mem_union]
  constructor
  · intro h
    obtain ⟨hn, he⟩ := mem_filter.mp h
    obtain ⟨hn2, cap⟩ := mem_Icc.mp hn
    have hd : cardFactors n ≠ 0 := by
      rw [cardFactors_apply, Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
      omega
    unfold meanPrimeFactor at he
    have lo := (Nat.le_nthRoot_iff hd).mp he.ge
    have hi := (Nat.nthRoot_lt_iff hd).mp (show Nat.nthRoot (cardFactors n) n < k+1 by omega)
    have small : cardFactors n < 4 := by
      by_contra! h4
      have bound := (Nat.pow_le_pow_left hk 4).trans
        ((Nat.pow_le_pow_right (by omega : k > 0) h4).trans lo)
      omega
    have hm := memLayer.mpr ⟨lo, hi, cap, rfl⟩
    rcases (show cardFactors n = 1 ∨ cardFactors n = 2 ∨ cardFactors n = 3 by omega) with e|e|e
    · exact Or.inl (Or.inl (e ▸ hm : n ∈ layer k 1))
    · exact Or.inl (Or.inr (e ▸ hm : n ∈ layer k 2))
    · exact Or.inr (e ▸ hm : n ∈ layer k 3)
  · rintro ((h|h)|h) <;> exact inside hk (by decide) h

theorem OMA.solution : type_of% @OMA.S_mo_220105_c2.main := by
  intro k hk hcap
  obtain ⟨hs, hc⟩ := widths k
  have one : (layer k 1).card = if k.Prime then 1 else 0 := by
    simp only [layer, window, pow_one, min_eq_left (Nat.add_le_add_right hcap 1),
      Nat.Ico_succ_singleton, filter_singleton, cardFactors_eq_one_iff_prime]
    split <;> simp
  have count : (fiber k).card =
      (if k.Prime then 1 else 0) + (layer k 2).card + (layer k 3).card := by
    rw [partitionFiber k hk, card_union_of_disjoint (disjoint_union_left.mpr
      ⟨apart k (by decide), apart k (by decide)⟩),
      card_union_of_disjoint (apart k (by decide)), one]
  refine ⟨hs, hc, count, ?_⟩
  rw [count, ← hs, ← hc, weighted, weighted]
  split <;> simp
