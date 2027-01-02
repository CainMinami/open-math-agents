import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Safe-Prime Bit-1 Hard-Core Predicate of Discrete Logarithm (`R2.H3.R4.H1.R1.H1.R1.H1.R3`)

Reduces full padded discrete logarithm hardness (`R2.H3.R4.H1.R1.H1.R1.H1`) to the hardness of
computing bit 1 (`i.testBit 1 = decide ((i / 2) % 2 = 1)`) of the discrete logarithm on safe-prime
moduli `p = 2 * q + 1` (with `q` an odd prime and certified order factorization `qs = [2, q]`).

Because `4 ∤ p - 1 = 2 * q`, unlike bit 0 (which Euler's criterion decides in `P`), bit 1 is a
cryptographically hard-core predicate (equivalent to full discrete logarithm in the prime-order
quadratic-residue subgroup of order `q`). Extracting bit 1 from a full discrete-log solver is a
single polytime projection isolated in `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R3

open ComplexityTheory

private lemma headD_drop_one_eq_testBit_one (l : List Bool) :
    (l.drop 1).headD false =
      (l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0).testBit 1 := by
  rcases l with _ | ⟨b0, _ | ⟨b1, bs⟩⟩
  · simp
  · cases b0 <;> decide
  · simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.foldr_cons,
      Nat.testBit_succ, Nat.testBit_zero]
    cases b0 <;> cases b1 <;> simp <;> omega

/-- Computing bit 1 (`i.testBit 1`) of the discrete logarithm on certified safe-prime moduli
`n + 1 = 2 * q + 1` (`qs = [2, q]`, `q` odd prime) is hard in polynomial time. -/
def H1 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false, false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n + 1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n / q) % (n + 1) ≠ 1
  ¬ ∃ bit1 : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit1 ∧
    ∀ t : ℕ, 16 ≤ t → ∀ w : List Bool, 24 * w.length ≤ t ^ 4 →
      let g := (fields w).headD 0
      let qs := (fields w).tail
      let n := qs.prod
      (∃ q : ℕ, Nat.Prime q ∧ 3 ≤ q ∧ qs = [2, q]) →
      valid g qs → n < 2 ^ w.length → ∀ i : ℕ, i < n →
        ∀ y : List Bool, y.length = w.length → val y + 1 = g ^ i % (n + 1) →
          bit1 ((List.replicate t false, List.replicate (2 ^ t) false), w ++ y) = i.testBit 1

/-- Polynomial-time closure of extracting bit 1 of the payload output of a solver. -/
def H2 : Prop :=
  ∀ solve : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime solve →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      ((solve p).drop (p.2.length / 2 + 1)).headD false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1.H1 := by
  rintro hBit1 hExt ⟨solve, hPoly, hCorr⟩
  apply hBit1
  refine ⟨fun p => ((solve p).drop (p.2.length / 2 + 1)).headD false, hExt solve hPoly, ?_⟩
  intro t ht w hw g qs n _ hv hn i hi y hy hgy
  have hlen : (w ++ y).length / 2 = w.length := by
    rw [List.length_append, hy]; omega
  have hres := hCorr t ht w hw hv hn i hi y hy hgy
  dsimp only at hres ⊢
  rw [hlen, ← List.drop_drop, headD_drop_one_eq_testBit_one, hres]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R3
