import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Goethals–Seidel rows for the residual primes through 75

Only 47 survives the arithmetic exclusions. We read the four sign rows from
bit masks and evaluate their periodic autocorrelations on natural representatives.
-/

-- Credit: @Qwert-ly

namespace Hadamard47

private theorem only47 {p : ℕ} (hi : p ≤ 75) (hp : p.Prime) (lo : 23 < p)
    (h4 : ¬ IsPrimePow (4 * p - 1)) (h2 : ¬ IsPrimePow (2 * p - 1))
    (h8 : p % 8 = 7) : p = 47 := by
  by_cases h : p ≤ 47
  · have casesP : p = 31 ∨ p = 39 ∨ p = 47 := by omega
    rcases casesP with rfl | rfl | rfl
    · exact (h2 (Nat.Prime.isPrimePow (by norm_num : Nat.Prime 61))).elim
    · exact absurd hp (by decide)
    · rfl
  · have casesP : p = 55 ∨ p = 63 ∨ p = 71 := by omega
    rcases casesP with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact (h4 (Nat.Prime.isPrimePow (by norm_num : Nat.Prime 283))).elim

private def maskA : ℕ := 0x3b1a700ae5b6
private def maskB : ℕ := 0x44e58ff5e5b6
private def maskC : ℕ := 0x44e5700a8b3e
private def maskD : ℕ := 0x3b1a8ff58b3e

private def entry (m t : ℕ) : ℤ := if m.testBit t then -1 else 1

private def signRow (m : ℕ) (x : ZMod 47) : ℤ := entry m x.val

private theorem signRow_pm (m : ℕ) (x : ZMod 47) :
    signRow m x = 1 ∨ signRow m x = -1 := by
  unfold signRow entry
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

-- A primitive recursion keeps the finite set machinery out of the closed calculations.
private noncomputable def total (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i acc => acc + f i) n

private theorem sum_range_total (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = total f n := by
  induction n with
  | zero => exact Finset.sum_range_zero f
  | succ n ih =>
    exact (Finset.sum_range_succ f n).trans (congrArg (fun z => z + f n) ih)

private theorem sum_val (f : ℕ → ℤ) :
    (∑ x : ZMod 47, f x.val) = total f 47 := by
  rw [← sum_range_total]
  refine Finset.sum_bij (fun (x : ZMod 47) _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective 47 h
  · intro i hi
    exact ⟨(i : ZMod 47), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  · intro x _
    rfl

private theorem row_total (m : ℕ) : (∑ x, signRow m x) = total (entry m) 47 :=
  sum_val (entry m)

private def contribution (k t : ℕ) : ℤ :=
  let u := (t + k) % 47
  entry maskA t * entry maskA u + entry maskB t * entry maskB u +
    entry maskC t * entry maskC u + entry maskD t * entry maskD u

private noncomputable def correlation (k : ℕ) : ℤ := total (contribution k) 47

private theorem correlation_eq (k : ZMod 47) :
    (∑ t, (signRow maskA t * signRow maskA (t + k) +
      signRow maskB t * signRow maskB (t + k) + signRow maskC t * signRow maskC (t + k) +
      signRow maskD t * signRow maskD (t + k))) = correlation k.val := by
  simp only [signRow, ZMod.val_add]
  exact sum_val (contribution k.val)

private def expected (k : ℕ) : ℤ := if k = 0 then 188 else 0

private def Checked (a b : ℕ) : Prop :=
  ∀ k : ℕ, a ≤ k → k < b → correlation k = expected k

private theorem checkBlock (a n : ℕ)
    (h : ∀ j : Fin n, correlation (a + j.val) = expected (a + j.val)) :
    Checked a (a + n) := by
  intro k hlo hhi
  have e : a + (k - a) = k := by omega
  have r := h ⟨k - a, by omega⟩
  change correlation (a + (k - a)) = expected (a + (k - a)) at r
  rw [e] at r
  exact r

private theorem joinBlocks {a b c : ℕ} (left : Checked a b) (right : Checked b c) :
    Checked a c := by
  intro k hlo hhi
  rcases lt_or_ge k b with h | h
  · exact left k hlo h
  · exact right k h hhi

-- Each closed proof evaluates at most four shifts.
private theorem block0 : Checked 0 4 := checkBlock 0 4 (by decide +kernel)
private theorem block4 : Checked 4 8 := checkBlock 4 4 (by decide +kernel)
private theorem block8 : Checked 8 12 := checkBlock 8 4 (by decide +kernel)
private theorem block12 : Checked 12 16 := checkBlock 12 4 (by decide +kernel)
private theorem block16 : Checked 16 20 := checkBlock 16 4 (by decide +kernel)
private theorem block20 : Checked 20 24 := checkBlock 20 4 (by decide +kernel)
private theorem block24 : Checked 24 28 := checkBlock 24 4 (by decide +kernel)
private theorem block28 : Checked 28 32 := checkBlock 28 4 (by decide +kernel)
private theorem block32 : Checked 32 36 := checkBlock 32 4 (by decide +kernel)
private theorem block36 : Checked 36 40 := checkBlock 36 4 (by decide +kernel)
private theorem block40 : Checked 40 44 := checkBlock 40 4 (by decide +kernel)
private theorem block44 : Checked 44 47 := checkBlock 44 3 (by decide +kernel)

private theorem allShifts : Checked 0 47 := by
  have h₁ := joinBlocks (joinBlocks block0 block4) (joinBlocks block8 block12)
  have h₂ := joinBlocks (joinBlocks block16 block20) (joinBlocks block24 block28)
  have h₃ := joinBlocks (joinBlocks block32 block36) (joinBlocks block40 block44)
  exact joinBlocks (joinBlocks h₁ h₂) h₃

end Hadamard47

open Hadamard47

theorem OMA.solution :
    OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p hi _ hp lo _ h4 h2 _ h8
  have heq := only47 hi hp lo h4 h2 h8
  subst p
  refine ⟨signRow maskA, signRow maskB, signRow maskC, signRow maskD,
    signRow_pm _, signRow_pm _, signRow_pm _, signRow_pm _, ?_, ?_⟩
  · simp only [row_total]
    decide +kernel
  · intro k hk
    have hn : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).mp h)
    apply le_of_eq
    rw [correlation_eq, allShifts k.val (Nat.zero_le _) (ZMod.val_lt k), expected, if_neg hn]
