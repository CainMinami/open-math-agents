import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1
-- Worst-case hard-core predicate for a length-preserving permutation against 2^t-padded machines.

/-!
# Worst-case hard-core predicate to padded permutation inversion hardness

Given a length-preserving injective polynomial-time map `f` and a polynomial-time
predicate `P : List Bool → Bool` such that no polynomial-time machine with `2^t`
unary padding computes `P x` from `f x` on all inputs satisfying `12 * |x| ≤ t^4`,
no polynomial-time machine with the same padding can invert `f`: composing an inverter
`inv` with `P` immediately computes `P (inv (pad, f x)) = P x`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2

open ComplexityTheory

/-- A length-preserving permutation with a worst-case hard-core predicate against padded machines. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        pred ((List.replicate t false, List.replicate (2 ^ t) false), f x) = P x

/-- Machine closure for composing a predicate with a padded inverter. -/
def H2 : Prop :=
  ∀ (P : List Bool → Bool) (inv : ((List Bool × List Bool) × List Bool) → List Bool),
    IsPolyTime P → IsPolyTime inv →
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool => P (inv q))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1.H1 := by
  rintro ⟨f, P, hf, hP, hinj, hlen, hhard⟩ hComp
  refine ⟨f, hf, hinj, hlen, ?_⟩
  rintro ⟨inv, hinv, hcorr⟩
  apply hhard
  refine ⟨fun q => P (inv q), hComp P inv hP hinv, ?_⟩
  intro t ht x hx
  dsimp only
  rw [hcorr t ht x hx]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2
