-- corrects: mo-454208
import Mathlib

/-!
When can we lift transitivity of an action from geometric points to a flat cover?,
https://mathoverflow.net/questions/454208
Credit: @pankajarm
Partial answer: the example from Jason Starr's last comment, worked out. The group 𝔾_m acts on X = 𝔾_m by g • y = g^p y,
over a field k of prime characteristic p. `main` proves: (1) the action is transitive on points over algebraically
closed fields; (2) for every scheme T and x, y in X(T) there are a flat surjective U → T and g in 𝔾_m(U) with
g • y = x on U; (3) for T = Spec k[t, t⁻¹], x = t and y = 1, no smooth U → T with U nonempty has such a g. So
geometric transitivity gives flat covers here, but not smooth or étale ones. General G and X are left open.
-/

namespace OMA.S_mo_454208_c2

open AlgebraicGeometry CategoryTheory

/-- The `U`-points of `𝔾_m`: invertible global functions. -/
abbrev Gm (U : Scheme.{0}) : Type := (Γ(U, ⊤))ˣ

/-- Pull-back of points of `𝔾_m` along `f : U ⟶ T`. -/
noncomputable def pull {U T : Scheme.{0}} (f : U ⟶ T) : Gm T →* Gm U := Units.map f.appTop.hom.toMonoidHom

/-- The action of `𝔾_m` on `X = 𝔾_m` on `U`-points, `g • y = g ^ p y`. -/
def act (p : ℕ) {U : Scheme.{0}} (g y : Gm U) : Gm U := g ^ p * y

/-- The coordinate `t` as a point of `𝔾_m` over `Spec k[t, t⁻¹]`. -/
noncomputable def coord (k : Type) [Field k] : Gm (Spec (.of (LaurentPolynomial k))) :=
  Units.map (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom.toMonoidHom
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero,
      by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero⟩

theorem main : ∀ (p : ℕ), p.Prime →
    (∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Gm (Spec (.of K))), ∃ g, act p g y = x) ∧
    (∀ (T : Scheme.{0}) (x y : Gm T), ∃ (U : Scheme.{0}) (f : U ⟶ T), Flat f ∧ Surjective f ∧
      ∃ g, act p g (pull f y) = pull f x) ∧
    (∀ (k : Type) [Field k] [CharP k p] (U : Scheme.{0}) [Nonempty U]
      (f : U ⟶ Spec (.of (LaurentPolynomial k))), Smooth f →
        ¬ ∃ g, act p g (pull f 1) = pull f (coord k)) := by sorry

end OMA.S_mo_454208_c2
