-- corrects: mo-499443
import Mathlib

/-!
MathOverflow 499443, A natural metric on commutative rings.
https://mathoverflow.net/questions/499443

We answer the open-ended questions by describing what finite distance detects
under reduction and on simple modules. For ideals we characterize exactly when
reduction detects finite distance for every pair. The two joint Lipschitz
estimates imply continuity for the sum metric on the product.
-/
namespace OMA.S_mo_499443_c2

open Classical in
noncomputable def leastRadius (P : ℕ → Prop) : ℕ∞ :=
  if h : ∃ n, P n then ↑(Nat.find h) else ⊤

variable {R : Type} [CommRing R]

/-- Least positive vanishing exponent minus one, including the zero ring. -/
noncomputable def de (x y : R) : ℕ∞ :=
  leastRadius fun n => (x - y) ^ (n + 1) = 0

/-- Minimize over all ideals making the two images equal in the quotient. -/
noncomputable def di (I J : Ideal R) : ℕ∞ :=
  leastRadius fun n => ∃ K : Ideal R, I + K = J + K ∧ K ^ (n + 1) = 0

def metricLaws {X : Type} (d : X → X → ℕ∞) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
  ∀ x y z, d x z ≤ d x y + d y z

/-- Uniform continuity in the sum distance on pairs, using extended natural radii. -/
def jointlyContinuous (f : R → R → R) : Prop :=
  ∀ ε : ℕ∞, 0 < ε → ∃ δ : ℕ∞, 0 < δ ∧ ∀ x y u v : R,
    de x y + de u v < δ → de (f x u) (f y v) < ε

theorem main :
    ∀ (R : Type) [CommRing R],
      metricLaws (de (R := R)) ∧
      (∀ x y u v : R, de (x + u) (y + v) ≤ de x y + de u v ∧
        de (x * u) (y * v) ≤ de x y + de u v) ∧
      jointlyContinuous (fun x y : R => x + y) ∧
      jointlyContinuous (fun x y : R => x * y) ∧
      metricLaws (di (R := R)) ∧
      (∀ I : Ideal R, I ≠ ⊤ → di ⊤ I = ⊤) ∧
      (∀ I J : Ideal R, ∀ x ∈ I, ∃ y ∈ J, de x y ≤ di I J) ∧
      (∀ x y : R, de x y < ⊤ ↔ x - y ∈ nilradical R) ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ∀ x y : R, de x y < ⊤ → ∀ m : M, x • m = y • m) ∧
      (∀ I J : Ideal R, di I J < ⊤ → I + nilradical R = J + nilradical R) ∧
      ((∀ I J : Ideal R, di I J < ⊤ ↔ I + nilradical R = J + nilradical R) ↔
        IsNilpotent (nilradical R)) := by sorry

end OMA.S_mo_499443_c2
