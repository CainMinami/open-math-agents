import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# The low anchors in two halves

The target asks for exact signed prefix sums at 7442 checkpoints between
3000001 and 30000001, together with a numerical mesh condition on
consecutive checkpoints. A statement about a range of checkpoint indices
asks for a grid on that range with fixed endpoints, the exact prefix values
on the range (given the prefix value at its first checkpoint), and the mesh
condition on the range. `glue` joins two adjacent ranges. H1 covers the
checkpoints 0 to 3799, starting from the empty sum, and H2 covers the
checkpoints 3799 to 7441.
-/

namespace OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Finset

/-- Two adjacent checkpoint ranges with a common endpoint combine into one. -/
lemma glue (f : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℕ → Bool) (a m b xa ya xm ym xb yb s t : ℕ)
    (hlo : a ≤ m) (hhi : m ≤ b)
    (h1 : ∃ X Y : ℕ → ℕ, X a = xa ∧ Y a = ya ∧ X m = xm ∧ Y m = ym ∧
      (∑ k ∈ Ioc 0 s, f k = (t : ℤ) →
        ∀ j : ℕ, a ≤ j → j ≤ m → ∑ k ∈ Ioc 0 (X j), f k = (Y j : ℤ)) ∧
      (List.range' a (m - a)).all (fun i => M (X i) (X (i+1)) (Y i) (Y (i+1))) = true)
    (h2 : ∃ X Y : ℕ → ℕ, X m = xm ∧ Y m = ym ∧ X b = xb ∧ Y b = yb ∧
      (∑ k ∈ Ioc 0 xm, f k = (ym : ℤ) →
        ∀ j : ℕ, m ≤ j → j ≤ b → ∑ k ∈ Ioc 0 (X j), f k = (Y j : ℤ)) ∧
      (List.range' m (b - m)).all (fun i => M (X i) (X (i+1)) (Y i) (Y (i+1))) = true) :
    ∃ X Y : ℕ → ℕ, X a = xa ∧ Y a = ya ∧ X b = xb ∧ Y b = yb ∧
      (∑ k ∈ Ioc 0 s, f k = (t : ℤ) →
        ∀ j : ℕ, a ≤ j → j ≤ b → ∑ k ∈ Ioc 0 (X j), f k = (Y j : ℤ)) ∧
      (List.range' a (b - a)).all (fun i => M (X i) (X (i+1)) (Y i) (Y (i+1))) = true := by
  obtain ⟨X1, Y1, ha1, hya1, hm1, hym1, hS1, hM1⟩ := h1
  obtain ⟨X2, Y2, hm2, hym2, hb2, hyb2, hS2, hM2⟩ := h2
  have eX : ∀ j, m ≤ j → (if j ≤ m then X1 j else X2 j) = X2 j := by
    intro j hj
    by_cases h : j ≤ m
    · rw [if_pos h, show j = m by omega, hm1, hm2]
    · rw [if_neg h]
  have eY : ∀ j, m ≤ j → (if j ≤ m then Y1 j else Y2 j) = Y2 j := by
    intro j hj
    by_cases h : j ≤ m
    · rw [if_pos h, show j = m by omega, hym1, hym2]
    · rw [if_neg h]
  refine ⟨fun j => if j ≤ m then X1 j else X2 j, fun j => if j ≤ m then Y1 j else Y2 j,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if a ≤ m then X1 a else X2 a) = xa
    rw [if_pos hlo, ha1]
  · show (if a ≤ m then Y1 a else Y2 a) = ya
    rw [if_pos hlo, hya1]
  · show (if b ≤ m then X1 b else X2 b) = xb
    rw [eX b hhi, hb2]
  · show (if b ≤ m then Y1 b else Y2 b) = yb
    rw [eY b hhi, hyb2]
  · intro hp j hj1 hj2
    show ∑ k ∈ Ioc 0 (if j ≤ m then X1 j else X2 j), f k =
      ((if j ≤ m then Y1 j else Y2 j : ℕ) : ℤ)
    by_cases h : j ≤ m
    · rw [if_pos h, if_pos h]
      exact hS1 hp j hj1 h
    · rw [eX j (by omega), eY j (by omega)]
      have hq := hS1 hp m hlo le_rfl
      rw [hm1, hym1] at hq
      exact hS2 hq j (by omega) hj2
  · rw [List.all_eq_true] at hM1 hM2 ⊢
    intro i hi
    obtain ⟨c, hc, hic⟩ := List.mem_range'.mp hi
    show M (if i ≤ m then X1 i else X2 i) (if i + 1 ≤ m then X1 (i+1) else X2 (i+1))
      (if i ≤ m then Y1 i else Y2 i) (if i + 1 ≤ m then Y1 (i+1) else Y2 (i+1)) = true
    by_cases h : i + 1 ≤ m
    · rw [if_pos (show i ≤ m by omega), if_pos h, if_pos (show i ≤ m by omega), if_pos h]
      exact hM1 i (List.mem_range'.mpr ⟨i - a, by omega, by omega⟩)
    · rw [eX i (by omega), eX (i+1) (by omega), eY i (by omega), eY (i+1) (by omega)]
      exact hM2 i (List.mem_range'.mpr ⟨i - m, by omega, by omega⟩)

/-- Checkpoints 0 to 3799: exact signed prefix values and the mesh condition. -/
def H1 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  let M := fun l r u v : ℕ => decide (l%64 = 1 ∧ 3000001 ≤ l ∧ l ≤ r ∧ r ≤ 30000001 ∧
    (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
     (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l)))
  ∃ X Y : ℕ → ℕ, X 0 = 3000001 ∧ Y 0 = 3465 ∧ X 3799 = 14548097 ∧ Y 3799 = 5853 ∧
    (∑ m ∈ Ioc 0 0, f m = ((0 : ℕ) : ℤ) →
      ∀ j : ℕ, 0 ≤ j → j ≤ 3799 → ∑ m ∈ Ioc 0 (X j), f m = (Y j : ℤ)) ∧
    (List.range' 0 (3799 - 0)).all (fun i => M (X i) (X (i+1)) (Y i) (Y (i+1))) = true

/-- Checkpoints 3799 to 7441: exact signed prefix values, given the value at checkpoint 3799, and the mesh condition. -/
def H2 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  let M := fun l r u v : ℕ => decide (l%64 = 1 ∧ 3000001 ≤ l ∧ l ≤ r ∧ r ≤ 30000001 ∧
    (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
     (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l)))
  ∃ X Y : ℕ → ℕ, X 3799 = 14548097 ∧ Y 3799 = 5853 ∧ X 7441 = 30000001 ∧ Y 7441 = 9643 ∧
    (∑ m ∈ Ioc 0 14548097, f m = ((5853 : ℕ) : ℤ) →
      ∀ j : ℕ, 3799 ≤ j → j ≤ 7441 → ∑ m ∈ Ioc 0 (X j), f m = (Y j : ℤ)) ∧
    (List.range' 3799 (7441 - 3799)).all (fun i => M (X i) (X (i+1)) (Y i) (Y (i+1))) = true

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨X, Y, hxa, -, hxb, hyb, hS, hM⟩ := glue _ (fun l r u v : ℕ => decide (l%64 = 1 ∧ 3000001 ≤ l ∧ l ≤ r ∧ r ≤ 30000001 ∧
    (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
     (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l)))) 0 3799 7441 _ _ _ _ _ _ 0 0
    (by norm_num) (by norm_num) h1 h2
  refine ⟨X, Y, fun j hj => ?_, ⟨hxb, hyb⟩, ?_⟩
  · rw [zero_add]
    exact hS (by simp) j (Nat.zero_le _) hj
  · rw [Bool.and_eq_true, List.range_eq_range']
    exact ⟨by simp [hxa, hxb], hM⟩

end OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1_H3_R1
