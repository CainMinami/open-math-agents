import OMAStatements.S_oeis_a376358

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/34049
open OMA.S_oeis_a376358

private def jump (n : ℕ) := if n < 4 then n else n % n.sqrt ^ 2

private theorem step (n : ℕ) : A007961 n % 10 = A007961 (jump n) % 10 := by
  unfold jump
  split
  · rfl
  have skip (m k : ℕ) (h : m.sqrt ≤ k) : rep m k = A007961 m := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      have l := Nat.sqrt_lt'.mp (show m.sqrt < k+1 by omega)
      simp [rep, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, ih]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n.sqrt from Nat.le_sqrt'.mpr (by omega))
  unfold A007961
  rw [e, rep, skip _ (k + 1) (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    (Nat.mod_lt _ (by positivity)))), pow_succ 10, ← Nat.mul_assoc, Nat.mul_add_mod']
  rfl

-- A single term suffices: no permitted difference can reach another term.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376358.main) := by
  intro eq
  let x := 7789633076174397
  have window (i : Fin 8) : A007961 (x + i.val) % 10 = 1 ↔ i.val = 0 := by
    iterate 6 rw [step]
    unfold x
    revert i
    decide +kernel
  let p := fun m => 1 ≤ m ∧ A007961 m % 10 = 1
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := p) (a := x)
    ⟨by omega, (window 0).mpr rfl⟩
  let y := Nat.nth p (k + 1)
  have hy : y - x ∈ ({2,3,4,5,6,7} : Set ℕ) := by
    rw [← eq]
    exact ⟨k + 1, by omega, congrArg (y - ·) hk⟩
  simp at hy
  have h : y = 0 ∨ p y := Nat.range_nth_subset (p := p) ⟨k + 1, rfl⟩
  have w := window ⟨y - x, by omega⟩
  unfold p at h
  grind
