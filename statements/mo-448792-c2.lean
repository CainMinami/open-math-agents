-- corrects: mo-448792
import Mathlib

/-!
Conjugacy in PΓL(2,q), MathOverflow 448792.

We use homogeneous representatives (x,1) and (1,0). A semilinear projectivity
transforms their determinants by a global determinant factor and one change
of representative per point. This is the bracket model of PΓL. Conversely
the brackets against the images of the two coordinate lines determine both
coordinates in that basis, giving the semilinear matrix up to scale.

The conjugacy test uses only the field part and the images of a frame, in
coordinates intrinsic to that frame. The power statement explains the cycle
obstruction. The final example uses Peter Mueller's map from the comments.
-/

namespace OMA.S_mo_448792_c2

variable {K : Type} [Field K]

def det : Option K → Option K → K
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => x - y

def Frame (a b c : Option K) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

noncomputable def coord (a b c x : Option K) : Option K := by
  classical
  exact if x = a then none else some ((det x b * det c a) / (det x a * det c b))

def Semi (σ : K ≃+* K) (f : Option K → Option K) : Prop :=
  Function.Bijective f ∧ ∃ (d : K) (w : Option K → K), d ≠ 0 ∧ (∀ x, w x ≠ 0) ∧
    ∀ x y, det (f x) (f y) = d * σ (det x y) / (w x * w y)

def Conjugate (f g : Option K → Option K) : Prop :=
  ∃ (τ : K ≃+* K) (h : Option K → Option K), Semi τ h ∧ ∀ x, h (f x) = g (h x)

def shiftCube (x : Option K) : Option K := x.map (fun z => z ^ 3 + 1)

theorem main :
    (∀ (F : Type) [Field F] [Finite F] (σ ρ : F ≃+* F)
        (f g : Option F → Option F), Semi σ f → Semi ρ g →
      (Conjugate f g ↔ ∃ (τ : F ≃+* F) (a b c : Option F), Frame a b c ∧
        (∀ z, τ (σ z) = ρ (τ z)) ∧
        (coord a b c (f a)).map τ = g none ∧
        (coord a b c (f b)).map τ = g (some 0) ∧
        (coord a b c (f c)).map τ = g (some 1))) ∧
    (∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F) (f : Option F → Option F),
      Semi σ f → ∀ (n : ℕ) (a b c : Option F), Frame a b c →
      f^[n] a = a → f^[n] b = b → f^[n] c = c →
      Function.Bijective (coord a b c) ∧
      (∀ x, coord a b c (f^[n] x) = (coord a b c x).map ((⇑σ)^[n])) ∧
      (σ = RingEquiv.refl F → ∀ x, f^[n] x = x)) ∧
    (∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
      p < Nat.card F →
      ∃ σ : F ≃+* F, (∀ x, σ x = x ^ p) ∧ Semi σ (Option.map σ) ∧
        ∀ g : Option F → Option F, Semi (RingEquiv.refl F) g →
          ¬ ∃ h : Equiv.Perm (Option F), ∀ x, h (x.map σ) = g (h x)) ∧
    (∀ (F : Type) [Field F] [Finite F] [CharP F 3], Nat.card F = 9 →
      (∃ σ : F ≃+* F, (∀ x, σ x = x ^ 3) ∧ Semi σ shiftCube) ∧
      shiftCube (none : Option F) = none ∧
      ∀ z : F, shiftCube^[2] (some z) ≠ some z ∧
        (shiftCube^[3] (some z) = some z ↔ z = 0 ∨ z = 1 ∨ z = -1) ∧
        shiftCube^[6] (some z) = some z) := by
  sorry

end OMA.S_mo_448792_c2
