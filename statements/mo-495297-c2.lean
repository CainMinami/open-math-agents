-- corrects: mo-495297
import Mathlib

/-!
# Connection between the monodromy group and the Galois group of an irreducible polynomial

Source: https://mathoverflow.net/questions/495297
Credit: @YevhenDiachenko0, @yhay81

A nonconstant polynomial `p ∈ ℚ[X]` is viewed as a branched cover of the Riemann sphere, with
finite critical values `critVal p` and base point `b ∉ critVal p`. The question asks whether the
monodromy group of `p` is always isomorphic to the Galois group `Gal(p)`.

The parent statement `mo-495297` allowed reducible polynomials and was refuted by `p = X^2`, whose
Galois group over `ℚ` is trivial while its monodromy group is `ℤ/2ℤ`.

`main` states the corrected claim restricted to irreducible polynomials `Irreducible p` over `ℚ`
(with `1 ≤ p.natDegree`). Not covered: comparing the monodromy group with the Galois group of
`p(X) - t` over `ℚ(t)` rather than `p(X)` over `ℚ`.
-/

namespace OMA.S_mo_495297_c2

open Polynomial

/-- `p` as a complex polynomial. -/
noncomputable def pc (p : ℚ[X]) : ℂ[X] := p.map (algebraMap ℚ ℂ)

/-- The finite critical values of `p`. -/
def critVal (p : ℚ[X]) : Set ℂ :=
  {w | ∃ z : ℂ, (derivative (pc p)).eval z = 0 ∧ (pc p).eval z = w}

/-- The fibre of `p` over `b`. -/
abbrev Fiber (p : ℚ[X]) (b : ℂ) : Type := {z : ℂ // (pc p).eval z = b}

/-- `σ` is the permutation of the fibre induced by some loop at `b` avoiding the critical
values. -/
def IsMonodromy (p : ℚ[X]) (b : ℂ) (σ : Equiv.Perm (Fiber p b)) : Prop :=
  ∃ γ : Path b b, (∀ t, γ t ∉ critVal p) ∧
    ∀ z : Fiber p b, ∃ Γ : Path z.1 (σ z).1, ∀ t, (pc p).eval (Γ t) = γ t

/-- The monodromy group of `p` at the base point `b`. -/
def monodromyGroup (p : ℚ[X]) (b : ℂ) : Subgroup (Equiv.Perm (Fiber p b)) :=
  Subgroup.closure {σ | IsMonodromy p b σ}

theorem main : ∀ p : ℚ[X], Irreducible p → 1 ≤ p.natDegree → ∀ b : ℂ, b ∉ critVal p →
    Nonempty (monodromyGroup p b ≃* p.Gal) := by
  sorry

end OMA.S_mo_495297_c2
