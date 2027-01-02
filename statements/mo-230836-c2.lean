-- corrects: mo-230836
import Mathlib

/-!
MathOverflow 230836, following Pavel Safronov's comment.
A flow by disk automorphisms cannot integrate the proposed infinitesimal
translation, even on the regular subring. Use the Euler generator instead.
The extended group is realized inside pairs of a dilation and a permutation
of the standard vector space. Its normal form is (q,A) acting by A σ_q.
Over the field F every rank n vector space admits a frame. A difference
connection in a frame is a bijective σ_q-semilinear operator, and changing
frames amounts to linear intertwining. Surjectivity and the orbit criterion
state the induced bijection on isomorphism classes.
-/

noncomputable section
namespace OMA.S_mo_230836_c2

open PowerSeries
abbrev R := PowerSeries ℂ
abbrev F := LaurentSeries ℂ
abbrev V (n : ℕ) := Fin n → F
abbrev GLV (n : ℕ) := V n ≃ₗ[F] V n
abbrev Ambient (n : ℕ) := ℂˣ × Equiv.Perm (V n)

def σ (q : ℂˣ) : F →+* F :=
  IsFractionRing.lift (K := F) (g := (algebraMap R F).comp (rescale (q : ℂ)))
    ((IsFractionRing.injective R F).comp (rescale_injective q.ne_zero))

def twist {n : ℕ} (q : ℂˣ) (v : V n) : V n := fun i => σ q (v i)

def frame {n : ℕ} (g : GLV n) : Ambient n := (1, g.toEquiv)

structure Connection (n : ℕ) where
  q : ℂˣ
  T : Equiv.Perm (V n)
  additive : ∀ u v, T (u + v) = T u + T v
  semilinear : ∀ a : F, ∀ v, T (a • v) = σ q a • T v

def Isomorphic {n : ℕ} (D E : Connection n) : Prop :=
  D.q = E.q ∧ ∃ g : GLV n, ∀ v, g (D.T v) = E.T (g v)

theorem main :
    (¬ ∃ φ : ℂ → (R ≃+* R), φ 0 = 1 ∧
      ∀ f : R, ∀ k : ℕ, HasDerivAt (fun z => coeff k (φ z f))
        (coeff k (derivative ℂ f)) 0) ∧
    (∀ f : R, ∀ k : ℕ, HasDerivAt (fun z : ℂ => coeff k (rescale z f))
      (coeff k (X * derivative ℂ f)) 1) ∧
    (∀ q : ℂˣ, ∀ f : R, σ q (algebraMap R F f) =
      algebraMap R F (rescale (q : ℂ) f)) ∧
    (∀ p q : ℂˣ, ∀ a : F, σ (p*q) a = σ p (σ q a)) ∧
    ∀ n : ℕ, ∃ H : Subgroup (Ambient n),
      (∀ p : Ambient n, p ∈ H ↔ ∃ A : GLV n, ∀ v, p.2 v = A (twist p.1 v)) ∧
      (∀ q : ℂˣ, ∀ A : GLV n, ∃ h : H, h.val.1 = q ∧
        ∀ v, h.val.2 v = A (twist q v)) ∧
      (∀ g : GLV n, frame g ∈ H) ∧
      ∃ classify : H → Connection n,
        (∀ h, (classify h).q = h.val.1 ∧ (classify h).T = h.val.2) ∧
        Function.Surjective classify ∧
        ∀ h k : H, (∃ g : GLV n, frame g * h.val * (frame g)⁻¹ = k.val) ↔
          Isomorphic (classify h) (classify k) := by sorry

end OMA.S_mo_230836_c2
