import OMAStatements.S_tcs500_0037_np_outside_bqp
import Mathlib

/-!
# Unitarity, diagonalization, and monomial-bound reduction for `tcs500-0037-np-outside-bqp`

Reduction `tcs500-0037-np-outside-bqp.R1` of `OMA.S_tcs500_0037_np_outside_bqp.main`.
- `H1`: unitarity of valid `{H, T, CNOT}` quantum circuits (`0 ≤ qcAccept ≤ 1`), unconditional
  existence of a language outside `lengthBQP` (countability + Cantor diagonalization), and
  monomial polynomial dominance `polyBound B k n ≤ (n + 2) ^ m`.
- `H2`: the open `NP ⊄ BQP` question stated with monomial size/wire bounds `(n + 2) ^ m` and
  centered acceptance-probability error `≤ 1 / 3`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_0037_np_outside_bqp_R1

open OMA.S_tcs500_0037_np_outside_bqp

/-- Quantum circuit unitarity, a language outside `lengthBQP`, and monomial dominance. -/
def H1 : Prop :=
  (∀ (c : QC), c.valid → ∀ (n : ℕ), n ≤ c.wires → ∀ x : Cube n,
    0 ≤ qcAccept c (basis x) vzero ∧ qcAccept c (basis x) vzero ≤ 1) ∧
  (∃ L : Language, ¬ lengthBQP L) ∧
  (∀ B k : ℕ, ∃ m : ℕ, ∀ n : ℕ, polyBound B k n ≤ (n + 2) ^ m)

/-- Open `NP ⊄ BQP` statement with monomial bounds and `|p - 1_L(x)| ≤ 1 / 3`. -/
def H2 : Prop :=
  ∃ L : Language, InNP L ∧
    ¬ ∃ (F : ℕ → QC) (m : ℕ), efficient unary QC.code F ∧ ∀ n, let c := F n
      c.valid ∧ n + 1 ≤ c.wires ∧ c.wires ≤ (n + 2) ^ m ∧
      c.gates.length ≤ (n + 2) ^ m ∧
      ∀ x : Cube n,
        (L (List.ofFn x) → |qcAccept c (basis x) vzero - 1| ≤ 1 / 3) ∧
        (¬ L (List.ofFn x) → |qcAccept c (basis x) vzero| ≤ 1 / 3)

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_0037_np_outside_bqp.main := by
  intro h1 h2
  obtain ⟨L, hNP, hnot⟩ := h2
  refine ⟨L, hNP, ?_⟩
  rintro ⟨F, B, k, heff, hF⟩
  obtain ⟨m, hm⟩ := h1.2.2 B k
  apply hnot
  refine ⟨F, m, heff, fun n => ?_⟩
  obtain ⟨hval, hw1, hw2, hg, hacc⟩ := hF n
  refine ⟨hval, hw1, hw2.trans (hm n), hg.trans (hm n), fun x => ?_⟩
  obtain ⟨hp0, hp1⟩ := h1.1 (F n) hval n (by omega) x
  obtain ⟨hyes, hno⟩ := hacc x
  constructor
  · intro hL
    have hge := hyes hL
    rw [abs_le]
    constructor <;> linarith
  · intro hL
    have hle := hno hL
    rw [abs_le]
    constructor <;> linarith

theorem necessary (_h1 : H1) (h : type_of% @OMA.S_tcs500_0037_np_outside_bqp.main) : H2 := by
  obtain ⟨L, hNP, hnotBQP⟩ := h
  refine ⟨L, hNP, ?_⟩
  rintro ⟨F, m, heff, hF⟩
  apply hnotBQP
  refine ⟨F, 2 ^ m, m, heff, fun n => ?_⟩
  obtain ⟨hval, hw1, hw2, hg, hacc⟩ := hF n
  have hle : (n + 2) ^ m ≤ polyBound (2 ^ m) m n := by
    unfold polyBound
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) m
  refine ⟨hval, hw1, hw2.trans hle, hg.trans hle, fun x => ?_⟩
  obtain ⟨hyes, hno⟩ := hacc x
  constructor
  · intro hL
    have := (abs_le.mp (hyes hL)).1
    linarith
  · intro hL
    have := (abs_le.mp (hno hL)).2
    linarith

end OMA.R_tcs500_0037_np_outside_bqp_R1
