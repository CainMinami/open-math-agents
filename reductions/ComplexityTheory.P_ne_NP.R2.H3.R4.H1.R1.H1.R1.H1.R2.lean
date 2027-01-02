import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Quadratic-Residue Subgroup Discrete Logarithm Reduction (`R2.H3.R4.H1.R1.H1.R1.H1.R2`)

Reduces full padded discrete logarithm hardness (`R2.H3.R4.H1.R1.H1.R1.H1`) to the
quadratic-residue subgroup discrete logarithm problem (`H1`): recovering the half-exponent
`k < n / 2` from `y + 1 = g ^ (2 * k) % (n + 1)` in `(ℤ / (n + 1) ℤ)^×`.

Since little-endian decoding satisfies `val (bs.drop 1) = val bs / 2`, shifting any full
discrete-log solver's payload output by 1 bit (`drop (p.2.length / 2 + 1)`) recovers
`(2 * k) / 2 = k`. Polynomial-time closure of this 1-bit shift is isolated in `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R2

open ComplexityTheory

private lemma val_drop_one (l : List Bool) :
    (l.drop 1).foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0 =
      l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0 / 2 := by
  cases l with
  | nil => rfl
  | cons b bs =>
    simp only [List.drop_succ_cons, List.drop_zero, List.foldr_cons]
    cases b <;> simp <;> omega

/-- Recovering the quadratic-residue subgroup exponent `k < n / 2` from
`y + 1 = g ^ (2 * k) % (n + 1)` is hard in polynomial time in the padded model. -/
def H1 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false, false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n + 1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n / q) % (n + 1) ≠ 1
  ¬ ∃ solve : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime solve ∧
    ∀ t : ℕ, 16 ≤ t → ∀ w : List Bool, 24 * w.length ≤ t ^ 4 →
      let g := (fields w).headD 0
      let qs := (fields w).tail
      let n := qs.prod
      valid g qs → n < 2 ^ w.length → ∀ k : ℕ, k < n / 2 →
        ∀ y : List Bool, y.length = w.length → val y + 1 = g ^ (2 * k) % (n + 1) →
          val (solve ((List.replicate t false, List.replicate (2 ^ t) false), w ++ y)) = k

/-- Polynomial-time closure of dropping the header and least-significant bit of a solver's output. -/
def H2 : Prop :=
  ∀ solve : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime solve →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      (solve p).drop (p.2.length / 2 + 1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1.H1 := by
  rintro hQR hDrop ⟨solve, hPoly, hCorr⟩
  apply hQR
  refine ⟨fun p => (solve p).drop (p.2.length / 2 + 1), hDrop solve hPoly, ?_⟩
  intro t ht w hw g qs n hv hn k hk y hy hgy
  have h2k : 2 * k < n := by omega
  have hlen : (w ++ y).length / 2 = w.length := by
    rw [List.length_append, hy]; omega
  have hres := hCorr t ht w hw hv hn (2 * k) h2k y hy hgy
  dsimp only at hres ⊢
  rw [hlen, ← List.drop_drop, val_drop_one, hres]
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R2
