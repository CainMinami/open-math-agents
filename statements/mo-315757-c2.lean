-- corrects: mo-315757
import Mathlib

/-!
Tamagawa number of GL(n), https://mathoverflow.net/questions/315757
Credit: @pankajarm
Background result. A comment (by "Not a grad student") gets τ(GL_n) = 1 from "GL_n = SL_n × G_m". `main` proves what
is true of that decomposition, for n = m + 1:
(1) for every commutative ring R, GL_n(R) is a semidirect product SL_n(R) ⋊ Rˣ, by an isomorphism that is det on the
second factor, the inclusion on SL_n(R), and u ↦ diag(u, 1, ..., 1) on Rˣ;
(2) the homomorphism (A, c) ↦ c·A from SL_n(R) × Rˣ to GL_n(R) has as image the g whose determinant is an n-th power
of a unit, so for n ≥ 2 and R = ℚ it is not surjective;
(3) over a field with q elements, (1 - 1/q)⁻¹ |GL_n| / q^(n²) = |SL_n| / q^(n² - 1) = ∏_{i=2}^{n} (1 - q^(-i)): with the
usual convergence factor, the local densities of GL_n are those of SL_n.
Tamagawa measures are not formalized, and the value τ(GL_n) = 1 is not proved or covered here. Whether SL_n(ℚ) × ℚˣ and
GL_n(ℚ) are isomorphic by some other map is not addressed.
-/

namespace OMA.S_mo_315757_c2

open Matrix

theorem main :
    (∀ (R : Type) [CommRing R] (m : ℕ),
      ∃ (φ : Rˣ →* MulAut (SpecialLinearGroup (Fin (m + 1)) R))
        (e : GL (Fin (m + 1)) R ≃* SpecialLinearGroup (Fin (m + 1)) R ⋊[φ] Rˣ),
        (∀ g, (e g).right = GeneralLinearGroup.det g) ∧
        (∀ A : SpecialLinearGroup (Fin (m + 1)) R, e (A : GL (Fin (m + 1)) R) = SemidirectProduct.inl A) ∧
        ∀ u : Rˣ, (e.symm (SemidirectProduct.inr u)).val = diagonal (Pi.mulSingle 0 (u : R))) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (g : GL (Fin (m + 1)) R),
      (∃ (A : SpecialLinearGroup (Fin (m + 1)) R) (c : Rˣ), g.val = (c : R) • A.val) ↔
        ∃ c : Rˣ, GeneralLinearGroup.det g = c ^ (m + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ g : GL (Fin (m + 1)) ℚ,
      ¬ ∃ (A : SpecialLinearGroup (Fin (m + 1)) ℚ) (c : ℚˣ), g.val = (c : ℚ) • A.val) ∧
    (∀ (F : Type) [Field F] [Fintype F] (m : ℕ),
      (1 - 1 / (Fintype.card F : ℝ))⁻¹ *
          (Nat.card (GL (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2)) =
        Nat.card (SpecialLinearGroup (Fin (m + 1)) F) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) ∧
      (Nat.card (SpecialLinearGroup (Fin (m + 1)) F) : ℝ) / (Fintype.card F : ℝ) ^ ((m + 1) ^ 2 - 1) =
        ∏ i ∈ Finset.Icc 2 (m + 1), (1 - 1 / (Fintype.card F : ℝ) ^ i)) := by sorry

end OMA.S_mo_315757_c2
