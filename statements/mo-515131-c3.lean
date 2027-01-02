-- corrects: mo-515131-c2
import Mathlib

/-!
# Covering the reals via F_sigma-sets in second-order and higher-order arithmetic

Source: https://mathoverflow.net/questions/515131

This edition corrects `mo-515131-c2`, reusing its two-sorted semantic framework
(`Arithmetic`, `Term`, `Below`, `RationalOrder`, `Above`, `RealCut`, `ClosedAt`,
`SigmaAt`, `CodedReduction`) and addressing the mathematics missing from it:

1. **Coded F_sigma reduction in RCA_0**: `mo-515131-c2` proved `CodedReduction`
   over models of `ACA_0`. Here we formalize `RCA_0` (Peano arithmetic with
   Cantor pairing, `Delta^0_1`-comprehension, and `Sigma^0_1`-induction) and
   state `CodedReduction` over all (possibly nonstandard) models of `RCA_0`,
   strictly strengthening both the original `ATR_0` question and `ACA_0`.
2. **Uncoded F_sigma reduction in a specified higher-order subsystem**:
   `mo-515131-c2` only stated `UncodedReduction` classically on `Set ℝ` with no
   subsystem restriction. Here we extend `Arithmetic` to a three-sorted
   higher-order structure `HigherArithmetic` whose third-order domain `families`
   consists of uncoded sequences of subsets of reals, with closedness defined
   purely topologically (`IsClosedCut`) without open-interval codes. We state
   `UncodedReduction` over all models of `RCA_0 + (exists^2) + BOOT`
   (`RCA₀_BOOT`), a specified higher-order subsystem strictly weaker than full
   third-order comprehension `Z_2^Omega`.
-/

namespace OMA.S_mo_515131_c3

/-- Two-sorted structure for second-order arithmetic (reused from `mo-515131-c2`). -/
structure Arithmetic (N : Type) where
  zero : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  pair : N → N → N
  fst : N → N
  snd : N → N
  sets : Set (Set N)

/-- Three-sorted structure adding a domain of sequences of uncoded subsets of reals. -/
structure HigherArithmetic (N : Type) extends Arithmetic N where
  families : Set (N → Set (Set N))

section TwoSorted

variable {N : Type} (M : Arithmetic N)

/-- First-order terms with number parameters (reused from `mo-515131-c2`). -/
inductive Term : (N → N) → Prop where
  | var : Term (fun z => z)
  | const (a : N) : Term (fun _ => a)
  | succ {f} : Term f → Term (fun z => M.succ (f z))
  | add {f g} : Term f → Term g → Term (fun z => M.add (f z) (g z))
  | mul {f g} : Term f → Term g → Term (fun z => M.mul (f z) (g z))
  | pair {f g} : Term f → Term g → Term (fun z => M.pair (f z) (g z))
  | fst {f} : Term f → Term (fun z => M.fst (f z))
  | snd {f} : Term f → Term (fun z => M.snd (f z))

variable [LinearOrder N]

/-- Bounded (`Delta^0_0`) arithmetic formulas with set parameters in `M.sets`. -/
inductive Delta0 : (N → Prop) → Prop where
  | eq {f g} : Term M f → Term M g → Delta0 (fun z => f z = g z)
  | lt {f g} : Term M f → Term M g → Delta0 (fun z => f z < g z)
  | le {f g} : Term M f → Term M g → Delta0 (fun z => f z ≤ g z)
  | mem {f} {A : Set N} : A ∈ M.sets → Term M f → Delta0 (fun z => f z ∈ A)
  | neg {P} : Delta0 P → Delta0 (fun z => ¬ P z)
  | conj {P Q} : Delta0 P → Delta0 Q → Delta0 (fun z => P z ∧ Q z)
  | disj {P Q} : Delta0 P → Delta0 Q → Delta0 (fun z => P z ∨ Q z)
  | imp {P Q} : Delta0 P → Delta0 Q → Delta0 (fun z => P z → Q z)
  | bex {t} {P : N → N → Prop} : Term M t →
      Delta0 (fun z => P (M.fst z) (M.snd z)) →
      Delta0 (fun z => ∃ y, y ≤ t z ∧ P z y)
  | ball {t} {P : N → N → Prop} : Term M t →
      Delta0 (fun z => P (M.fst z) (M.snd z)) →
      Delta0 (fun z => ∀ y, y ≤ t z → P z y)

/-- `Sigma^0_1` formulas: a single existential number quantifier over a `Delta^0_0` matrix. -/
def Sigma1 (P : N → Prop) : Prop :=
  ∃ Q : N → N → Prop, Delta0 M (fun z => Q (M.fst z) (M.snd z)) ∧ ∀ z, P z ↔ ∃ y, Q z y

/-- Semantic axioms of `RCA_0`: Peano arithmetic with Cantor pairing,
`Delta^0_1`-comprehension, and `Sigma^0_1`-induction. -/
structure RCA₀ : Prop where
  bottom : ∀ a, M.zero ≤ a
  step : ∀ a b, a < M.succ b ↔ a ≤ b
  pred : ∀ a, a = M.zero ∨ ∃ b, a = M.succ b
  add_zero : ∀ a, M.add a M.zero = a
  add_succ : ∀ a b, M.add a (M.succ b) = M.succ (M.add a b)
  mul_zero : ∀ a, M.mul a M.zero = M.zero
  mul_succ : ∀ a b, M.mul a (M.succ b) = M.add (M.mul a b) a
  cantor : ∀ a b, M.add (M.pair a b) (M.pair a b) =
    M.add (M.mul (M.add a b) (M.succ (M.add a b))) (M.add b b)
  left : ∀ a b, M.fst (M.pair a b) = a
  right : ∀ a b, M.snd (M.pair a b) = b
  unpack : ∀ z, M.pair (M.fst z) (M.snd z) = z
  comp : ∀ {P : N → Prop}, Sigma1 M P → Sigma1 M (fun z => ¬ P z) → {z | P z} ∈ M.sets
  induction : ∀ {P : N → Prop}, Sigma1 M P → P M.zero →
    (∀ a, P a → P (M.succ a)) → ∀ a, P a

omit [LinearOrder N] in
/-- Strict dense linear order without endpoints coding `ℚ` (reused from `mo-515131-c2`). -/
def Below (Q : Set N) (a b : N) : Prop := M.pair a b ∈ Q

omit [LinearOrder N] in
def RationalOrder (Q : Set N) : Prop :=
  Q ∈ M.sets ∧
  (∀ a, ¬ Below M Q a a) ∧
  (∀ a b c, Below M Q a b → Below M Q b c → Below M Q a c) ∧
  (∀ a b, Below M Q a b ∨ a = b ∨ Below M Q b a) ∧
  (∀ a b, Below M Q a b → ∃ c, Below M Q a c ∧ Below M Q c b) ∧
  (∀ a, ∃ b c, Below M Q b a ∧ Below M Q a c)

omit [LinearOrder N] in
/-- Strict lower Dedekind cut `x < b` (reused from `mo-515131-c2`). -/
def Above (Q x : Set N) (b : N) : Prop := ∃ t, ¬ t ∈ x ∧ Below M Q t b

omit [LinearOrder N] in
def RealCut (Q x : Set N) : Prop :=
  x ∈ M.sets ∧ (∃ a, a ∈ x) ∧ (∃ b, b ∉ x) ∧
  (∀ a b, Below M Q a b → b ∈ x → a ∈ x) ∧
  (∀ a ∈ x, ∃ b ∈ x, Below M Q a b)

omit [LinearOrder N] in
/-- Coded closed set at index `m` via open-interval complement code `X` (reused from `mo-515131-c2`). -/
def ClosedAt (Q X : Set N) (m : N) (x : Set N) : Prop :=
  ∀ a b, M.pair m (M.pair a b) ∈ X → a ∈ x → ¬ Above M Q x b

omit [LinearOrder N] in
def SigmaAt (Q X : Set N) (i : N) (x : Set N) : Prop :=
  ∃ k, ClosedAt M Q X (M.pair i k) x

/-- Coded `F_sigma` disjointification in second-order arithmetic (reused from `mo-515131-c2`). -/
def CodedReduction : Prop :=
  ∀ Q, RationalOrder M Q → ∀ (n : N) (X : Set N), X ∈ M.sets →
    (∀ x, RealCut M Q x → ∃ i, i ≤ n ∧ SigmaAt M Q X i x) →
    ∃ Y ∈ M.sets,
      (∀ i, i ≤ n → ∀ x, RealCut M Q x → SigmaAt M Q Y i x → SigmaAt M Q X i x) ∧
      (∀ x, RealCut M Q x → ∃! i, i ≤ n ∧ SigmaAt M Q Y i x)

end TwoSorted

section ThreeSorted

variable {N : Type} [LinearOrder N] (M : HigherArithmetic N)

/-- Purely topological (uncoded) closedness of a subset `A` of reals in `M`. -/
def IsClosedCut (Q : Set N) (A : Set (Set N)) : Prop :=
  ∀ x, RealCut M.toArithmetic Q x → x ∉ A →
    ∃ a b, a ∈ x ∧ Above M.toArithmetic Q x b ∧
      ∀ y, RealCut M.toArithmetic Q y → a ∈ y → Above M.toArithmetic Q y b → y ∉ A

/-- Arithmetic comprehension formulas over `N` defining third-order families
(representing Kleene's `(exists^2)` with parameters in `M.sets` and `M.families`). -/
inductive FamArith : (N → Set N → Prop) → Prop where
  | eq {f g} : Term M.toArithmetic f → Term M.toArithmetic g →
      FamArith (fun z _ => f z = g z)
  | lt {f g} : Term M.toArithmetic f → Term M.toArithmetic g →
      FamArith (fun z _ => f z < g z)
  | le {f g} : Term M.toArithmetic f → Term M.toArithmetic g →
      FamArith (fun z _ => f z ≤ g z)
  | memParam {f} {A : Set N} : A ∈ M.sets → Term M.toArithmetic f →
      FamArith (fun z _ => f z ∈ A)
  | memSelf {f} : Term M.toArithmetic f →
      FamArith (fun z y => f z ∈ y)
  | memFam {f} {F : N → Set (Set N)} : F ∈ M.families → Term M.toArithmetic f →
      FamArith (fun z y => y ∈ F (f z))
  | neg {P} : FamArith P → FamArith (fun z y => ¬ P z y)
  | conj {P Q} : FamArith P → FamArith Q → FamArith (fun z y => P z y ∧ Q z y)
  | disj {P Q} : FamArith P → FamArith Q → FamArith (fun z y => P z y ∨ Q z y)
  | imp {P Q} : FamArith P → FamArith Q → FamArith (fun z y => P z y → Q z y)
  | exN {P : N → N → Set N → Prop} :
      FamArith (fun z y => P (M.fst z) (M.snd z) y) →
      FamArith (fun z y => ∃ k : N, P z k y)
  | allN {P : N → N → Set N → Prop} :
      FamArith (fun z y => P (M.fst z) (M.snd z) y) →
      FamArith (fun z y => ∀ k : N, P z k y)

/-- Higher-order subsystem `RCA_0 + (exists^2) + BOOT`:
`RCA_0` on numbers/sets, arithmetic family comprehension `(exists^2)`,
and the projection principle `BOOT` (`Sigma^1_1`-comprehension for type-2 families). -/
structure RCA₀_BOOT : Prop where
  rca : RCA₀ M.toArithmetic
  famComp : ∀ {P : N → Set N → Prop}, FamArith M P → (fun z => {y | P z y}) ∈ M.families
  boot : ∀ F ∈ M.families, {z | ∃ y ∈ M.sets, y ∈ F z} ∈ M.sets

/-- Uncoded `F_sigma` disjointification inside a higher-order model `M`:
both inputs and outputs are uncoded families of topologically closed sets in `M.families`. -/
def UncodedReduction : Prop :=
  ∀ Q, RationalOrder M.toArithmetic Q → ∀ (n : N) (F : N → Set (Set N)), F ∈ M.families →
    (∀ i, i ≤ n → ∀ k, IsClosedCut M Q (F (M.pair i k))) →
    (∀ x, RealCut M.toArithmetic Q x → ∃ i, i ≤ n ∧ ∃ k, x ∈ F (M.pair i k)) →
    ∃ G ∈ M.families,
      (∀ i, i ≤ n → ∀ l, IsClosedCut M Q (G (M.pair i l))) ∧
      (∀ i, i ≤ n → ∀ x, RealCut M.toArithmetic Q x →
        (∃ l, x ∈ G (M.pair i l)) → ∃ k, x ∈ F (M.pair i k)) ∧
      (∀ x, RealCut M.toArithmetic Q x → ∃! i, i ≤ n ∧ ∃ l, x ∈ G (M.pair i l))

end ThreeSorted

theorem main :
    (∀ (D : Type) [LinearOrder D] (M : Arithmetic D), RCA₀ M → CodedReduction M) ∧
    (∀ (D : Type) [LinearOrder D] (M : HigherArithmetic D), RCA₀_BOOT M → UncodedReduction M) := by
  sorry

end OMA.S_mo_515131_c3
