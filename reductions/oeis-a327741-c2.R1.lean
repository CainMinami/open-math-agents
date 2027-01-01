import OMAStatements.S_oeis_a327741_c2
import Mathlib

-- Reduction oeis-a327741-c2.R1 of A327741
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A327741, J. M. Bergot and Robert Israel.
-- Use (s,t) = (2,1) in the parametrization, with even scale 2v.

namespace OMA.R_oeis_a327741_c2_R1

open OMA.S_oeis_a327741_c2 Polynomial

-- The algebraic condition is uniform in the scale of the variable.
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → Irreducible ((C (a : ℚ) * X) ^ 2 + 1 : ℚ[X])

-- Simultaneous local admissibility, even for composite moduli.
def H2 : Prop :=
  ∀ m N : ℕ, 1 < m → ∃ v > N, ∀ a : ℕ, Nat.Coprime ((a*v)^2 + 1) m

-- The remaining prime-values question concerns just these three polynomials.
def H3 : Prop :=
  let A : Finset ℕ := {2, 10, 14}
  (∀ a ∈ A, Irreducible ((C (a : ℚ) * X) ^ 2 + 1 : ℚ[X])) →
  (∀ m N : ℕ, 1 < m → ∃ v > N, ∀ a ∈ A, Nat.Coprime ((a*v)^2 + 1) m) →
  ∀ N : ℕ, ∃ v > N, ∀ a ∈ A, ((a*v)^2 + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a327741_c2.main := by
  intro irr localAdm sim
  unfold H1 at irr
  unfold H2 at localAdm
  dsimp only [H3] at sim
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hA : ∀ a ∈ ({2, 10, 14} : Finset ℕ),
      Irreducible ((C (a : ℚ) * X) ^ 2 + 1 : ℚ[X]) := by
    intro a ha
    apply irr
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  obtain ⟨v, hv, prime⟩ := sim hA (by
    intro m B hm
    obtain ⟨u, hu, cop⟩ := localAdm m B hm
    exact ⟨u, hu, fun a _ => cop a⟩) N
  have mem : ∀ a ∈ ({2, 10, 14} : Finset ℕ), InA002496 ((a*v)^2 + 1) := by
    intro a ha
    have ha' : 0 < a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    have hv' : 0 < v := by omega
    exact ⟨prime a ha, a*v, by positivity, rfl⟩
  have hv₂ : v ≤ v^2 := by nlinarith
  refine ⟨(10*v)^2 + 1, ?_, by nlinarith⟩
  refine ⟨mem 10 (by decide), (2*v)^2+1, (14*v)^2+1,
    mem 2 (by decide), mem 14 (by decide), ?_, by ring⟩
  intro eq
  nlinarith

end OMA.R_oeis_a327741_c2_R1
