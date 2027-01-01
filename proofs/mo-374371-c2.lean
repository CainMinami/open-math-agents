import OMAStatements.S_mo_374371_c2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# An obstruction to self-duality in four variables

Source: Denis Serre, https://mathoverflow.net/questions/374371
Following the multiset convention in the original edition by @yhay81.
The vectors (1,0,0,0) and (-1,3,3,3) force 8a ≥ 1. The vector z below then
pairs nonnegatively with every x in the cone, since the pairing reduces
to (1+4a)(x₀+x₁). But its third elementary function is -4a(1+2a).
-/

open OMA.S_mo_374371_c2

namespace Serre

lemma three (p : ℕ → Prop) :
    (∀ j, 1 ≤ j → j ≤ 3 → p j) ↔ p 1 ∧ p 2 ∧ p 3 := by
  grind

lemma four (x : Fin 4 → ℝ) : Finset.univ.val.map x =
    x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ x 3 ::ₘ 0 := rfl

lemma mem (x : Fin 4 → ℝ) :
    x ∈ cone 3 ↔
    0 ≤ x 0 + x 1 + x 2 + x 3 ∧
    0 ≤ x 0*x 1 + (x 0+x 1)*(x 2+x 3) + x 2*x 3 ∧
    0 ≤ x 0*x 1*(x 2+x 3) + x 2*x 3*(x 0+x 1) := by
  simp only [cone, Set.mem_ofPred_eq, four, three, Multiset.esymm, Multiset.powersetCard_cons,
    Multiset.powersetCard_zero_right]
  simp
  ring_nf

/-- If the first pair sum is negative, use the second and third constraints
to eliminate the product of the last two coordinates. -/
lemma pair {x : Fin 4 → ℝ} (hx : x ∈ cone 3) : 0 ≤ x 0 + x 1 := by
  obtain ⟨h, g, j⟩ := (mem x).mp hx
  by_contra! hh
  linarith only [mul_nonpos_of_nonpos_of_nonneg hh.le g, j,
    mul_nonneg (show 0 ≤ x 2+x 3-(x 0+x 1) by linarith) (sq_nonneg (x 0-x 1)),
    mul_nonneg (sq_nonneg (x 0+x 1)) h, pow_pos (neg_pos.mpr hh) 3]

@[simp] lemma second (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 2 = c := rfl

@[simp] lemma third (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 3 = d := rfl

/-- The proposed dual vector has strictly negative third elementary function. -/
theorem obstruction (a : ℝ) (e : @cone 4 3 = dual a (cone 3)) : False := by
  have h := e.subset (show (![1,0,0,0] : Fin 4 → ℝ) ∈ cone 3 by
      norm_num [mem])
    _ (show (![-1,3,3,3] : Fin 4 → ℝ) ∈ cone 3 by
      norm_num [mem])
  norm_num [form, Fin.sum_univ_four] at h
  let z : Fin 4 → ℝ := ![1+2*a,1+2*a,-2*a,-2*a]
  have hz : z ∈ dual a (cone 3) := by
    intro x hx
    simp [form, z, Fin.sum_univ_four]
    linarith [mul_nonneg (pair hx) (show 0 ≤ 1+4*a by linarith)]
  have bad := ((mem z).mp (e.symm.subset hz)).2.2
  simp [z] at bad
  linarith [sq_nonneg a]

end Serre

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374371_c2.main) :=
  fun h => (h 4 (by decide) 3 (by decide) (by decide)).elim
    (fun a ha => Serre.obstruction a ha.2)
