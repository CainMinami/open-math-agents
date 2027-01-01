-- corrects: mo-220132
import Mathlib

/-!
# A counterexample to both inferences in MathOverflow 220132

We use the trivial covering suggested by Matthias Wendt, over the real line,
with n = 2. The two sections x ↦ (x,i) give an indexed good cover by two
copies of the whole line. We retain both charts, including the odd transition.
We use the full Čech complex (ordered indices, repetitions allowed). Every
intersection is connected and contractible, so constant-coefficient cochains
on this cover are just functions of the indices.

For S₂ the representation splits as a trivial line and the sign line.
Thus w₁ is the sign bit, and c₁ is its integral Bockstein (the phases of
the complex determinant are the bits divided by two). Restricted to ℂ,
the quaternionic sign line is two complex sign lines, so the symplectic
class q₁ = -c₂ is minus the cup square of that Bockstein. We give explicit
coboundary criteria in each degree. No quaternionic determinant is needed:
the reduction is all the way to the identity, inside SO(2), SU(2) and Sp(2).
-/
namespace OMA.S_mo_220132_c2
open scoped Quaternion
open Topology TopologicalSpace

abbrev G := Equiv.Perm (Fin 2)
instance : TopologicalSpace G := ⊥
instance : DiscreteTopology G := ⟨rfl⟩

abbrev M := ℝ × G
def deck (g : G) (p : M) : M := (p.1, g * p.2)

def ManifoldCover : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ Nonempty (ChartedSpace ℝ M) ∧
  IsCoveringMap (Prod.fst : M → ℝ) ∧ (∀ x : ℝ, IsEvenlyCovered (Prod.fst : M → ℝ) x G) ∧
  Fintype.card G = Nat.factorial 2 ∧ IsQuotientMap (Prod.fst : M → ℝ) ∧
  Continuous (fun p : G × M => deck p.1 p.2) ∧
  (∀ p : M, deck 1 p = p) ∧ (∀ g h p, deck g (deck h p) = deck (g * h) p) ∧
  ∀ p q : M, p.1 = q.1 ↔ ∃! g, deck g p = q

abbrev V (K : Type) := Fin 2 → K
def rho {K : Type} (g : G) (v : V K) : V K := v ∘ g.symm
def diagonal (K : Type) (p q : M × V K) : Prop :=
  ∃ g : G, q = (deck g p.1, rho g p.2)
abbrev Associated (K : Type) := Quot (diagonal K)

def transition (i j : G) : G := i * j⁻¹

/-- The chart in section i sends a vector presented in section j to its
coordinates in i. The second atlas is obtained by changing these frames
by permutations A i. Its transition functions are the identity. -/
def Reduction (K : Type) [NormedDivisionRing K] : Prop :=
  (∀ g : G, ∃ L : V K ≃ₗ[K] V K, ∀ v, L v = rho g v ∧
    (∑ a, ‖L v a‖ ^ 2) = ∑ a, ‖v a‖ ^ 2) ∧
  ∃ C : G → (Associated K ≃ₜ ℝ × V K), ∃ A : G → G,
    (∀ i j x v, C i (Quot.mk _ ((x,j),v)) = (x, rho (transition i j) v)) ∧
    (∀ i j, A i * transition i j * (A j)⁻¹ = 1) ∧
    ∀ i j p, rho (A i) (C i p).2 = rho (A j) (C j p).2

/-- A simultaneous splitting in the two eigenlines, over each scalar ring. -/
def Splits (K : Type) [NormedDivisionRing K] : Prop :=
  ∃ D : V K ≃ₗ[K] K × K, ∀ g : G, ∀ v,
    D (rho g v) = ((D v).1, if g = 1 then (D v).2 else -(D v).2)

def QuaternionCoordinates : Prop :=
  ∃ e : ℍ ≃+ ℂ × ℂ, ∀ z : ℂ, ∀ q : ℍ, e ((z : ℍ) * q) = z • e q

def bit (g : G) : ℤ := if g = 1 then 0 else 1
def liftSign (i j : G) : ℤ := bit (transition i j)
def w₁ (i j : G) : ZMod 2 := liftSign i j
def c₁ (i j k : G) : ℤ := (liftSign j k - liftSign i k + liftSign i j) / 2
def q₁ (i j k l m : G) : ℤ := -(c₁ i j k * c₁ k l m)

/-- Exactness in degrees 1, 2 and 4 with the indicated coefficients.
The doubled Chern cochain must recover the integral coboundary exactly. -/
def ClassesVanish : Prop :=
  (∀ i j k, 2 * c₁ i j k = liftSign j k - liftSign i k + liftSign i j) ∧
  (∃ a : G → ZMod 2, ∀ i j, w₁ i j = a j - a i) ∧
  (∃ b : G → G → ℤ, ∀ i j k, c₁ i j k = b j k - b i k + b i j) ∧
  (∃ d : G → G → G → G → ℤ, ∀ i j k l m,
    q₁ i j k l m = d j k l m - d i k l m + d i j l m - d i j k m + d i j k l)

/-- The original transition data give nonzero cochains even though their
cohomology classes vanish. -/
def NonzeroRepresentatives : Prop :=
  ∃ i j, w₁ i j = 1 ∧ c₁ i j i = 1 ∧ q₁ i j i j i = -1

theorem main : ManifoldCover ∧
    (∀ i j, ((transition i j).permMatrix ℝ).det = (-1 : ℝ) ^ (liftSign i j) ∧
      ((transition i j).permMatrix ℂ).det = (-1 : ℂ) ^ (liftSign i j)) ∧
    (∃ i j, ((transition i i).permMatrix ℝ).det = 1 ∧
      ((transition i j).permMatrix ℝ).det = -1 ∧
      ((transition i j).permMatrix ℂ).det = -1) ∧
    Reduction ℝ ∧ Reduction ℂ ∧ Reduction ℍ ∧
    Splits ℝ ∧ Splits ℂ ∧ Splits ℍ ∧ QuaternionCoordinates ∧
    NonzeroRepresentatives ∧ ClassesVanish := by sorry
end OMA.S_mo_220132_c2
