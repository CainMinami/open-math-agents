import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1

/-!
# Positive Leading-Coefficient Normalization (`0 < f.leadingCoeff`) and Quadratic vs. Higher-Degree Split for `Erdos976.erdos_976.parts.ii.R1.H2`

Unconditionally normalizes any irreducible `f : ℤ[X]` of degree `≥ 2` to have strictly positive
leading coefficient `0 < f.leadingCoeff` (replacing `f` by `-f` when `f.leadingCoeff < 0`, which
preserves irreducibility, `natDegree`, and divisibility `(p : ℤ) ∣ f.eval m`).
Splits the sole remaining open leaf `OMA.R_Erdos976_erdos_976_parts_ii_R1.H2` cleanly into:
- `H1`: irreducible quadratics (`f.natDegree = 2`, `0 < f.leadingCoeff`);
- `H2`: irreducible polynomials of degree at least `3` (`3 ≤ f.natDegree`, `0 < f.leadingCoeff`).
-/

namespace OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R2

open Polynomial

/-- Irreducible quadratics over `ℤ` with positive leading coefficient (`f.natDegree = 2`). -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → f.natDegree = 2 → 0 < f.leadingCoeff →
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧
        n ^ 2 ≤ C * p

/-- Irreducible polynomials over `ℤ` of degree at least `3` with positive leading coefficient. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 3 ≤ f.natDegree → 0 < f.leadingCoeff →
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧
        n ^ f.natDegree ≤ C * p

theorem main : H1 → H2 → OMA.R_Erdos976_erdos_976_parts_ii_R1.H2 := by
  intro hquad hhigh f hirr hdeg
  have hpos_case :
      ∀ g : ℤ[X], Irreducible g → 2 ≤ g.natDegree → 0 < g.leadingCoeff →
        ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
          ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ g.eval (m : ℤ) ∧
            n ^ g.natDegree ≤ C * p := by
    intro g hgirr hgdeg hgpos
    by_cases h2 : g.natDegree = 2
    · rw [h2]
      exact hquad g hgirr h2 hgpos
    · exact hhigh g hgirr (by omega) hgpos
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · have hneg_irr : Irreducible (-f) :=
      ⟨fun hu => hirr.1 (by simpa using hu.neg), fun a b hab => by
        simpa using hirr.2 (a := -a) (b := b) (by rw [neg_mul, ← hab, neg_neg])⟩
    have hneg_deg : (-f).natDegree = f.natDegree := Polynomial.natDegree_neg f
    have hneg_pos : 0 < (-f).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      omega
    obtain ⟨C, N₀, hC, hN₀⟩ := hpos_case (-f) hneg_irr (by omega) hneg_pos
    refine ⟨C, N₀, hC, fun n hn => ?_⟩
    obtain ⟨m, hm1, hmn, p, hp, hdvd, hbd⟩ := hN₀ n hn
    rw [hneg_deg] at hbd
    rw [Polynomial.eval_neg, dvd_neg] at hdvd
    exact ⟨m, hm1, hmn, p, hp, hdvd, hbd⟩
  · exact hpos_case f hirr hdeg hpos

end OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R2
