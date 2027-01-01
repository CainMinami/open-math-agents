-- corrects: mo-356439
import Mathlib

/-!
MathOverflow 356439. We use the germ formulation of smooth superfunctions.
The rings may be noncommutative. Left spans suffice for graded ideals of
supercommutative rings. No transversality is needed for the sum question.

The geometric inputs are stated explicitly. Smooth sections are determined
by germs and admit locally finite sums. On the target, a finite-dimensional
body admits a locally finite refinement in finitely many discrete families
(shrink twice and take bump functions). The normal coordinate property
is local Hadamard division by the even and odd normal coordinates, cut off
near each point. Off the closed submanifold one uses a bump equal to one.
Stalk coefficients can be represented by global sections by cutting off.
-/
namespace OMA.S_mo_356439_c2

structure Sections (X A : Type) [TopologicalSpace X] [Ring A] where
  stalk : X → RingCat.{0}
  germ : ∀ x, A →+* stalk x
  sep : ∀ a b, (∀ x, germ x a = germ x b) → a = b
  locality : ∀ a b, IsOpen {x | germ x a = germ x b}
  glue : ∀ (I : Type) (f : I → A),
    LocallyFinite (fun i => {x | germ x (f i) ≠ 0}) →
    ∃ a, ∀ x (s : Finset I), (∀ i, germ x (f i) ≠ 0 → i ∈ s) →
      germ x a = ∑ i ∈ s, germ x (f i)

variable {X A : Type} [TopologicalSpace X] [Ring A]

def GermSum (S : Sections X A) {I : Type} (f : I → A) (a : A) : Prop :=
  ∀ x (s : Finset I), (∀ i, S.germ x (f i) ≠ 0 → i ∈ s) →
    S.germ x a = ∑ i ∈ s, S.germ x (f i)

def Partitions (S : Sections X A) : Prop :=
  ∀ U : X → Set X, (∀ x, IsOpen (U x)) → (∀ x, x ∈ U x) →
    ∃ w : X → A, LocallyFinite (fun i => {x | S.germ x (w i) ≠ 0}) ∧
      (∀ i x, S.germ x (w i) ≠ 0 → x ∈ U i) ∧ GermSum S w 1

def ColoredBumps (S : Sections X A) : Prop :=
  ∀ U : X → Set X, (∀ x, IsOpen (U x)) → (∀ x, x ∈ U x) →
    ∃ (d : ℕ) (w : Fin d → X → A),
      (∀ c, LocallyFinite (fun i => {x | S.germ x (w c i) ≠ 0})) ∧
      (∀ c i x, S.germ x (w c i) ≠ 0 → x ∈ U i) ∧
      (∀ c x i k, S.germ x (w c i) ≠ 0 → S.germ x (w c k) ≠ 0 → i = k) ∧
      (∀ x, ∃ c i, S.germ x (w c i) = 1 ∧ S.germ x (w c i) ≠ 0)

/-- Locality of vanishing on N and a uniform bound on the number of
normal coordinates per neighborhood. There is no global generation hypothesis. -/
def Embedded (S : Sections X A) {B : Type} [Ring B] (j : A →+* B) : Prop :=
  (∀ a, (∀ x, ∃ b, j b = 0 ∧ S.germ x a = S.germ x b) → j a = 0) ∧
  ∃ n : ℕ, ∀ x, ∃ (U : Set X) (g : Fin n → A), IsOpen U ∧ x ∈ U ∧
    (∀ k, j (g k) = 0) ∧ ∀ y ∈ U, ∀ a, j a = 0 →
      ∃ h : Fin n → A, S.germ y a = S.germ y (∑ k, h k * g k)

theorem main :
    ∀ (X Y M N L : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [Ring M] [Ring N] [Ring L] (S : Sections X M) (T : Sections Y L)
      (j : M →+* N) (ψ : M →+* L) (p : C(Y, X)),
      Embedded S j → ColoredBumps S → Partitions T →
      (∀ y a b, S.germ (p y) a = S.germ (p y) b →
        T.germ y (ψ a) = T.germ y (ψ b)) →
      ∀ (I : Type) (f : I → L), (∀ i, f i ∈ Ideal.map ψ (RingHom.ker j)) →
        LocallyFinite (fun i => {y | T.germ y (f i) ≠ 0}) →
        ∃ a, GermSum T f a ∧ a ∈ Ideal.map ψ (RingHom.ker j) := by sorry

end OMA.S_mo_356439_c2
