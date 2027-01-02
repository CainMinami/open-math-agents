import OMAStatements.S_arxiv_2601_22992_c2
import Mathlib

namespace Lane2EhrhartC2

open OMA.S_arxiv_2601_22992_c2

theorem ehr_eq (a b : ℚ) (hab : a ≤ b) (k : ℕ) :
    (ehr a b k : ℤ) = ⌊(k : ℚ) * b⌋ - ⌈(k : ℚ) * a⌉ + 1 := by
  have hset : {z : ℤ | (k : ℚ) * a ≤ z ∧ (z : ℚ) ≤ k * b} =
      ((Finset.Icc ⌈(k : ℚ) * a⌉ ⌊(k : ℚ) * b⌋ : Finset ℤ) : Set ℤ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor]
  rw [ehr, hset, Set.ncard_coe_finset, Int.card_Icc]
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hle : (k : ℚ) * a ≤ k * b := mul_le_mul_of_nonneg_left hab hk
  have h1 : ((⌈(k : ℚ) * a⌉ : ℤ) : ℚ) < k * a + 1 := Int.ceil_lt_add_one _
  have h2 : (k : ℚ) * b < ((⌊(k : ℚ) * b⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
  have h3 : ⌈(k : ℚ) * a⌉ ≤ ⌊(k : ℚ) * b⌋ + 1 := by
    have : ((⌈(k : ℚ) * a⌉ : ℤ) : ℚ) < ((⌊(k : ℚ) * b⌋ + 1 + 1 : ℤ) : ℚ) := by
      push_cast; linarith
    have := (Int.cast_lt (R := ℚ)).1 this
    omega
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem edition_thm : ∀ a b : ℚ, a ≤ b →
    (∀ k : ℕ, (ehr a b k : ℤ) = ⌊(k : ℚ) * b⌋ - ⌈(k : ℚ) * a⌉ + 1) ∧
    ∀ q : ℕ, 0 < q → (∃ m : ℤ, (q : ℚ) * a = m) → (∃ m : ℤ, (q : ℚ) * b = m) →
      Function.Periodic (fun k : ℕ => (ehr a b k : ℚ) - (b - a) * k) q := by
  intro a b hab
  refine ⟨ehr_eq a b hab, ?_⟩
  rintro q - ⟨ma, hma⟩ ⟨mb, hmb⟩ k
  have e1 := ehr_eq a b hab (k + q)
  have e2 := ehr_eq a b hab k
  have fb : ⌊((k + q : ℕ) : ℚ) * b⌋ = ⌊(k : ℚ) * b⌋ + mb := by
    rw [show ((k + q : ℕ) : ℚ) * b = (k : ℚ) * b + mb by push_cast; rw [← hmb]; ring]
    exact Int.floor_add_intCast _ _
  have ca : ⌈((k + q : ℕ) : ℚ) * a⌉ = ⌈(k : ℚ) * a⌉ + ma := by
    rw [show ((k + q : ℕ) : ℚ) * a = (k : ℚ) * a + ma by push_cast; rw [← hma]; ring]
    exact Int.ceil_add_intCast _ _
  rw [fb, ca] at e1
  have e3 : (ehr a b (k + q) : ℤ) = ehr a b k + (mb - ma) := by rw [e1, e2]; ring
  have e4 : ((ehr a b (k + q) : ℕ) : ℚ) = (ehr a b k : ℚ) + ((mb : ℚ) - ma) := by
    exact_mod_cast e3
  show ((ehr a b (k + q) : ℕ) : ℚ) - (b - a) * ((k + q : ℕ) : ℚ) =
    (ehr a b k : ℚ) - (b - a) * (k : ℚ)
  rw [e4, ← hma, ← hmb]
  push_cast
  ring

end Lane2EhrhartC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_22992_c2.main := Lane2EhrhartC2.edition_thm
