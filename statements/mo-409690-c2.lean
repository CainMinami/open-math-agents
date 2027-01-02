-- corrects: mo-409690
import Mathlib

/-!
# Exactness in the middle of the dualized sequence, for discrete groups

Source: https://mathoverflow.net/questions/409690
Credit: @pankajarm, with the comments of Chris Wuthrich (for finite S all groups are finite and duality is exact)

What is proved: let 0 -> K -> H -> P be an exact sequence of abelian groups (i injective, image of i = kernel of f),
and write G^* for the group of homomorphisms G -> Q/Z, with Q/Z discrete. Then the dual sequence
P^* -> H^* -> K^* -> 0 is exact: a character of H vanishes on K if and only if it is the pull-back of a character
of P (exactness at H^*, the step the post asks about), and every character of K extends to H (exactness at K^*).
Applied with K = Sha^1_S(k, M'), H = H^1(G_S, M') and P = P^1_S(k, M'), this settles the step for finite S, where
M' finite makes all three groups finite and every homomorphism continuous.
Not covered: infinite S, where P^1_S is a restricted product with a nondiscrete topology and continuity of the
characters is the real issue.
The earlier statement records exactness at K^* (injectivity of Q/Z), which the post already uses; the question asks
for exactness at the middle term H^*.
-/

namespace OMA.S_mo_409690_c2

/-- The group Q/Z, as a Z-module, with the discrete topology implicit (all homomorphisms). -/
abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem main :
    ∀ (K H P : Type) [AddCommGroup K] [AddCommGroup H] [AddCommGroup P]
      (i : K →ₗ[ℤ] H) (f : H →ₗ[ℤ] P),
      Function.Injective i → LinearMap.range i = LinearMap.ker f →
      (∀ χ : H →ₗ[ℤ] QZ, χ.comp i = 0 ↔ ∃ ψ : P →ₗ[ℤ] QZ, ψ.comp f = χ) ∧
      Function.Surjective (fun χ : H →ₗ[ℤ] QZ => χ.comp i) := by
  sorry

end OMA.S_mo_409690_c2
