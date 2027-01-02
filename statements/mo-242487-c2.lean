-- corrects: mo-242487
import Mathlib

/-!
MathOverflow 242487, Simpson II.3.7 and II.3.9.
A semantic formulation over arbitrary number domains, including nonstandard ones.
Sets are the second-order part S. E and B are interpretations of elementary
terms and bounded formulas with parameters, in a language expanded by pairing
and bounded counting (primitive recursive in the set parameters). Variables
are tuplified. The closure rules allow any such interpretation. Only the two
schemes below allow unbounded existential quantification. In particular the
counting equations apply only to bounded tests, never to their Σ₁ projections.
-/
namespace OMA.S_mo_242487_c2

structure RCA (M : Type) [CommSemiring M] [LinearOrder M] where
  bot : ∀ x : M, 0 ≤ x
  disc : ∀ x y : M, x < y ↔ x + 1 ≤ y
  grow : ∀ x : M, x < x + 1
  mono : ∀ {x y : M}, x ≤ y → x + 1 ≤ y + 1
  pred : ∀ x : M, x ≠ 0 → ∃ y, x = y + 1
  addLt : ∀ {x y : M}, x < y → ∀ z, x + z < y + z
  mulLt : ∀ {x y z : M}, x < y → 0 < z → x * z < y * z
  p : M → M → M
  l : M → M
  r : M → M
  left : ∀ x y, l (p x y) = x
  right : ∀ x y, r (p x y) = y
  code : ∀ x, p (l x) (r x) = x
  lb : ∀ x, l x ≤ x
  rb : ∀ x, r x ≤ x
  S : (M → Prop) → Prop
  E : (M → M) → Prop
  B : (M → Prop) → Prop
  varE : E (fun x => x)
  constE : ∀ a, E (fun _ => a)
  plusE : ∀ {f g}, E f → E g → E (fun x => f x + g x)
  timesE : ∀ {f g}, E f → E g → E (fun x => f x * g x)
  pairE : ∀ {f g}, E f → E g → E (fun x => p (f x) (g x))
  fstE : ∀ {f}, E f → E (fun x => l (f x))
  sndE : ∀ {f}, E f → E (fun x => r (f x))
  atom : ∀ {X}, S X → B X
  substB : ∀ {P f}, B P → E f → B (fun x => P (f x))
  less : ∀ {f g}, E f → E g → B (fun x => f x < g x)
  equal : ∀ {f g}, E f → E g → B (fun x => f x = g x)
  conj : ∀ {P Q}, B P → B Q → B (fun x => P x ∧ Q x)
  neg : ∀ {P}, B P → B (fun x => ¬ P x)
  bounded : ∀ {P f}, B P → E f → B (fun x => ∃ i, i < f x ∧ P (p x i))
  count : (M → Prop) → M → M → M
  countE : ∀ {P f g}, B P → E f → E g → E (fun x => count P (f x) (g x))
  start : ∀ {P}, B P → ∀ a, count P a 0 = 0
  hit : ∀ {P}, B P → ∀ a i, P (p a i) → count P a (i+1) = count P a i + 1
  miss : ∀ {P}, B P → ∀ a i, ¬ P (p a i) → count P a (i+1) = count P a i
  sigmaInd : ∀ {P : M → Prop}, B P →
    (∃ w, P (p 0 w)) → (∀ k, (∃ w, P (p k w)) → ∃ w, P (p (k+1) w)) →
    ∀ k, ∃ w, P (p k w)
  deltaComp : ∀ {P Q}, B P → B Q →
    (∀ i, (∃ w, P (p i w)) ↔ ¬ ∃ w, Q (p i w)) →
    ∃ X, S X ∧ ∀ i, X i ↔ ∃ w, P (p i w)

variable {M : Type} [CommSemiring M] [LinearOrder M]

def FirstPair (A : RCA M) (R : M → Prop) (z : M) : Prop :=
  R z ∧ ¬ ∃ k, k < A.r z ∧ R (A.p (A.l z) k)

def Enumeration (A : RCA M) (R G : M → Prop) : Prop :=
  A.S G ∧ (∀ m, ∃! i, G (A.p m i)) ∧
  (∀ m n i, G (A.p m i) → G (A.p n i) → m = n) ∧
  ∀ i, (∃ w, R (A.p i w)) ↔ ∃ m, G (A.p m i)

theorem main : ∀ (M : Type) [CommSemiring M] [LinearOrder M] (A : RCA M)
    (R : M → Prop), A.B R →
    A.S (FirstPair A R) ∧
    ((∃ b, (∀ z, FirstPair A R z → z < b) ∧
      ∃ X, A.S X ∧ (∀ i, X i → i < b) ∧
        ∀ i, (X i ↔ ∃ w, R (A.p i w)) ∧ (X i ↔ ∃ w, w < b ∧ R (A.p i w))) ∨
     (∃ G, Enumeration A R G)) ∧
    ∀ n, ∃ X, A.S X ∧ ∀ i, X i ↔ i < n ∧ ∃ w, R (A.p i w) := by sorry

end OMA.S_mo_242487_c2
