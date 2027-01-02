import Mathlib.Computability.TuringDegree
import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.FinCases
/-!
# $Δ^1_3$ reals in transitive models

Source: https://mathoverflow.net/questions/480308
Credit: @mudradimukesh

Part 1 states the author's proposed equiconsistency with a Woodin cardinal.
Part 2 includes the base question and its stronger computability variant.
Part 3 uses boldface determinacy and countably coded inner models.
The real belongs to the witnessing model, as clarified by the author.
-/
namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language

inductive Rel : ℕ → Type
  | mem : Rel 2

def Lset : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

abbrev T (n : ℕ) := Lset.Term (Empty ⊕ Fin n)

abbrev F (n : ℕ) := Lset.BoundedFormula Empty n

def memSym : Lset.Relations 2 := Rel.mem

def mem {n : ℕ} (s t : T n) : F n := Relations.boundedFormula₂ memSym s t

def x {n : ℕ} (i : Fin n) : T n := Term.var (Sum.inr i)

def top (n : ℕ) : T (n + 1) := x (Fin.last n)

def up {n : ℕ} (t : T n) : T (n + 1) := t.relabel (Sum.map id Fin.castSucc)

def isSing {n : ℕ} (w a : T n) : F n := ∀' (mem (top n) (up w) ⇔ Term.bdEqual (top n) (up a))

def isDoub {n : ℕ} (w a b : T n) : F n :=
  ∀' (mem (top n) (up w) ⇔ (Term.bdEqual (top n) (up a) ⊔ Term.bdEqual (top n) (up b)))

def isPair {n : ℕ} (p a b : T n) : F n :=
  ∀' (mem (top n) (up p) ⇔ (isSing (top n) (up a) ⊔ isDoub (top n) (up a) (up b)))

def inRel {n : ℕ} (r a b : T n) : F n := ∃' (mem (top n) (up r) ⊓ isPair (top n) (up a) (up b))

def extensionality : Lset.Sentence :=
  ∀' ∀' ((∀' (mem (x 2) (x 0) ⇔ mem (x 2) (x 1))) ⟹ Term.bdEqual (x 0) (x 1))

def foundation : Lset.Sentence :=
  ∀' ((∃' mem (x 1) (x 0)) ⟹ ∃' (mem (x 1) (x 0) ⊓ ∀' (mem (x 2) (x 1) ⟹ ∼(mem (x 2) (x 0)))))

def pairing : Lset.Sentence := ∀' ∀' ∃' (mem (x 0) (x 2) ⊓ mem (x 1) (x 2))

def union : Lset.Sentence := ∀' ∃' ∀' ∀' ((mem (x 3) (x 2) ⊓ mem (x 2) (x 0)) ⟹ mem (x 3) (x 1))

def infinity : Lset.Sentence :=
  ∃' ((∃' (mem (x 1) (x 0) ⊓ ∀' ∼(mem (x 2) (x 1)))) ⊓
    ∀' (mem (x 1) (x 0) ⟹
      ∃' (mem (x 2) (x 0) ⊓ ∀' (mem (x 3) (x 2) ⇔ (mem (x 3) (x 1) ⊔ Term.bdEqual (x 3) (x 1))))))

def powerSet : Lset.Sentence := ∀' ∃' ∀' ((∀' (mem (x 3) (x 2) ⟹ mem (x 3) (x 0))) ⟹ mem (x 2) (x 1))

def separation {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀' ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k + 1, by omega⟩) ⇔
    (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⊓ φ.liftAt 1 (k + 1))))

def replacement {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀'
    ((∀' (mem (x ⟨k + 1, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (φ.liftAt 1 k ⊓ ∀' ((φ.liftAt 1 k).liftAt 1 (k + 2) ⟹
          Term.bdEqual (x ⟨k + 3, by omega⟩) (x ⟨k + 2, by omega⟩))))) ⟹
      ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (mem (x ⟨k + 3, by omega⟩) (x ⟨k + 1, by omega⟩) ⊓ φ.liftAt 2 k))))

def collection {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀'
    ((∀' (mem (x ⟨k + 1, by omega⟩) (x ⟨k, by omega⟩) ⟹ ∃' φ.liftAt 1 k)) ⟹
      ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (mem (x ⟨k + 3, by omega⟩) (x ⟨k + 1, by omega⟩) ⊓ φ.liftAt 2 k))))

def choice : Lset.Sentence :=
  ∀' (((∀' (mem (x 1) (x 0) ⟹ ∃' mem (x 2) (x 1))) ⊓
      (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 0) ⟹
        (∼(Term.bdEqual (x 1) (x 2)) ⟹ ∀' (mem (x 3) (x 1) ⟹ ∼(mem (x 3) (x 2)))))))) ⟹
    ∃' ∀' (mem (x 2) (x 0) ⟹
      ∃' (mem (x 3) (x 2) ⊓ mem (x 3) (x 1) ⊓
        ∀' ((mem (x 4) (x 2) ⊓ mem (x 4) (x 1)) ⟹ Term.bdEqual (x 4) (x 3)))))

def wellOrdering : Lset.Sentence :=
  ∀' ∃'
    ((∀' (mem (x 2) (x 0) ⟹ ∼(inRel (x 1) (x 2) (x 2)))) ⊓
     (∀' (mem (x 2) (x 0) ⟹ ∀' (mem (x 3) (x 0) ⟹ ∀' (mem (x 4) (x 0) ⟹
        ((inRel (x 1) (x 2) (x 3) ⊓ inRel (x 1) (x 3) (x 4)) ⟹ inRel (x 1) (x 2) (x 4)))))) ⊓
     (∀' (mem (x 2) (x 0) ⟹ ∀' (mem (x 3) (x 0) ⟹
        (∼(Term.bdEqual (x 2) (x 3)) ⟹ (inRel (x 1) (x 2) (x 3) ⊔ inRel (x 1) (x 3) (x 2)))))) ⊓
     (∀' (((∀' (mem (x 3) (x 2) ⟹ mem (x 3) (x 0))) ⊓ ∃' mem (x 3) (x 2)) ⟹
        ∃' (mem (x 3) (x 2) ⊓ ∀' (mem (x 4) (x 2) ⟹ ∼(inRel (x 1) (x 4) (x 3)))))))

def baseAxioms : Lset.Theory := {extensionality, foundation, pairing, union, infinity}

def separationScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = separation φ}

def replacementScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = replacement φ}

def collectionScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = collection φ}

def ZFC : Lset.Theory := baseAxioms ∪ {powerSet, choice} ∪ separationScheme ∪ replacementScheme

def ZFCminus : Lset.Theory := baseAxioms ∪ {wellOrdering} ∪ separationScheme ∪ collectionScheme

def ZFCminusRepl : Lset.Theory := baseAxioms ∪ {choice} ∪ separationScheme ∪ replacementScheme

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

instance zfsetStr : Lset.Structure ZFSet.{u} where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, Rel.mem => xs 0 ∈ xs 1

variable {n : ℕ} {v : Empty → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}

section Schemes
variable {k : ℕ}

noncomputable def pick (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  by classical exact if h : ∃ y, P y then Classical.choose h else ∅

noncomputable def img (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  @ZFSet.image f (Classical.allZFSetDefinable _) x

end Schemes

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

abbrev Elts (W : Set ZFSet.{u}) := {z : ZFSet.{u} // z ∈ W}

instance eltsStr (W : Set ZFSet.{u}) : Lset.Structure (Elts W) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, Rel.mem => (xs 0).1 ∈ (xs 1).1

def ofSet (M : ZFSet.{u}) : Set ZFSet.{u} := {z | z ∈ M}

def IsTransitiveClass (W : Set ZFSet.{u}) : Prop := ∀ y ∈ W, ∀ z ∈ y, z ∈ W

def IsTransitiveModel (T : Lset.Theory) (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ Elts (ofSet M) ⊨ T

noncomputable def num (n : ℕ) : ZFSet.{u} := Ordinal.toZFSet (n : Ordinal.{u})

noncomputable def omegaSet : ZFSet.{u} := Ordinal.toZFSet Ordinal.omega0.{u}

section Omega
variable {N : Type*} [Lset.Structure N]

def Mem (a b : N) : Prop := RelMap memSym ![a, b]

def IsNumeral : ℕ → N → Prop
  | 0, a => ∀ b, ¬ Mem b a
  | n + 1, a => ∃ b, IsNumeral n b ∧ ∀ c, Mem c a ↔ (Mem c b ∨ c = b)

end Omega

def isEmpty' {n : ℕ} (s : T n) : F n := ∀' ∼(mem (top n) (up s))

def isSuccOf {n : ℕ} (s z : T n) : F n :=
  ∀' (mem (top n) (up s) ⇔ (mem (top n) (up z) ⊔ Term.bdEqual (top n) (up z)))

def zeroOrSucc {n : ℕ} (s : T n) : F n :=
  isEmpty' s ⊔ ∃' (mem (top n) (up s) ⊓ isSuccOf (up s) (top n))

def isNat : F 1 :=
  (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 1) ⟹ mem (x 2) (x 0)))) ⊓
  (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 0) ⟹
      (mem (x 1) (x 2) ⊔ Term.bdEqual (x 1) (x 2) ⊔ mem (x 2) (x 1))))) ⊓
  zeroOrSucc (x 0) ⊓
  (∀' (mem (x 1) (x 0) ⟹ zeroOrSucc (x 1)))

def IsOmegaModel (T : Lset.Theory) (N : Type*) [Lset.Structure N] : Prop :=
  N ⊨ T ∧ ∀ a : N, isNat.Realize (default : Empty → N) ![a] → ∃ n, IsNumeral n a

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

def realOf (x : ZFSet.{u}) : Set ℕ := {n | num n ∈ x}

inductive SOA : ℕ → ℕ → Type
  | zero {a s : ℕ} (i : Fin a) : SOA a s
  | succ {a s : ℕ} (i j : Fin a) : SOA a s
  | add {a s : ℕ} (i j k : Fin a) : SOA a s
  | mul {a s : ℕ} (i j k : Fin a) : SOA a s
  | eq {a s : ℕ} (i j : Fin a) : SOA a s
  | mem {a s : ℕ} (i : Fin a) (X : Fin s) : SOA a s
  | falsum {a s : ℕ} : SOA a s
  | imp {a s : ℕ} (φ ψ : SOA a s) : SOA a s
  | allN {a s : ℕ} (φ : SOA (a + 1) s) : SOA a s
  | allS {a s : ℕ} (φ : SOA a (s + 1)) : SOA a s

namespace SOA

variable {a s : ℕ}

def neg (φ : SOA a s) : SOA a s := imp φ falsum

def exS (φ : SOA a (s + 1)) : SOA a s := neg (allS (neg φ))

def exN (φ : SOA (a + 1) s) : SOA a s := neg (allN (neg φ))

def Sat (R : Set (Set ℕ)) : {a s : ℕ} → SOA a s → (Fin a → ℕ) → (Fin s → Set ℕ) → Prop
  | _, _, zero i, ns, _ => ns i = 0
  | _, _, succ i j, ns, _ => ns j = ns i + 1
  | _, _, add i j k, ns, _ => ns i + ns j = ns k
  | _, _, mul i j k, ns, _ => ns i * ns j = ns k
  | _, _, eq i j, ns, _ => ns i = ns j
  | _, _, mem i X, ns, Xs => ns i ∈ Xs X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, ns, Xs => Sat R φ ns Xs → Sat R ψ ns Xs
  | _, _, allN φ, ns, Xs => ∀ m : ℕ, Sat R φ (Fin.snoc ns m) Xs
  | _, _, allS φ, ns, Xs => ∀ X ∈ R, Sat R φ ns (Fin.snoc Xs X)

def IsArith : {a s : ℕ} → SOA a s → Prop
  | _, _, imp φ ψ => IsArith φ ∧ IsArith ψ
  | _, _, allN φ => IsArith φ
  | _, _, allS _ => False
  | _, _, _ => True

end SOA

open SOA

inductive IsSigPi : Bool → ℕ → {a s : ℕ} → SOA a s → Prop
  | arith {b : Bool} {n a s : ℕ} {φ : SOA a s} : IsArith φ → IsSigPi b n φ
  | ex {n a s : ℕ} {φ : SOA a (s + 1)} : IsSigPi false n φ → IsSigPi true (n + 1) (exS φ)
  | all {n a s : ℕ} {φ : SOA a (s + 1)} : IsSigPi true n φ → IsSigPi false (n + 1) (allS φ)

abbrev IsSigma (n : ℕ) {a s : ℕ} (φ : SOA a s) : Prop := IsSigPi true n φ

abbrev IsPi (n : ℕ) {a s : ℕ} (φ : SOA a s) : Prop := IsSigPi false n φ

def realsOf (W : Set ZFSet.{u}) : Set (Set ℕ) :=
  {X | ∃ x ∈ W, x ⊆ omegaSet.{u} ∧ realOf x = X}

def IsDeltaIn (n : ℕ) (W : Set ZFSet.{u}) (r : Set ℕ) : Prop :=
  ∃ φ ψ : SOA 1 0, IsSigma n φ ∧ IsPi n ψ ∧
    ∀ m : ℕ, (m ∈ r ↔ φ.Sat (realsOf W) ![m] ![]) ∧ (m ∈ r ↔ ψ.Sat (realsOf W) ![m] ![])

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

inductive RelA : ℕ → Type
  | mem : RelA 2
  | pred : RelA 1

def LsetA : Language.{0, 0} := ⟨fun _ => Empty, RelA⟩

def EltsA (_A : ZFSet.{u}) (X : ZFSet.{u}) : Type (u + 1) := {z : ZFSet.{u} // z ∈ X}

instance eltsAStr (A X : ZFSet.{u}) : LsetA.Structure (EltsA A X) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, RelA.mem => (xs 0).1 ∈ (xs 1).1
    | 1, RelA.pred => (xs 0).1 ∈ A

def IsDefinableA (A X Y : ZFSet.{u}) : Prop :=
  ∃ (k : ℕ) (φ : LsetA.BoundedFormula Empty (k + 1)) (ps : Fin k → EltsA A X),
    ∀ z (h : z ∈ X), z ∈ Y ↔ φ.Realize default (Fin.snoc ps (⟨z, h⟩ : EltsA A X))

noncomputable def DefA (A X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun Y => IsDefinableA A X Y) (ZFSet.powerset X)

noncomputable def LA (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => DefA A (LA A a)
termination_by o
decreasing_by exact a.2

def LClass (A : ZFSet.{u}) : Set ZFSet.{u} := {z | ∃ o, z ∈ LA A o}

def Lconstr : Set ZFSet.{u} := LClass ∅

noncomputable def ordHeight (M : ZFSet.{u}) : Ordinal.{u} := sInf {o | Ordinal.toZFSet o ∉ M}

def IsVeqLA (A M : ZFSet.{u}) : Prop := M = LA A (ordHeight M)

def memA01 : LsetA.BoundedFormula Empty 2 :=
  Relations.boundedFormula₂ (L := LsetA) (show LsetA.Relations 2 from RelA.mem) (&1) (&0)

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

def IsFunSet (f a b : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ z ∈ a, ∃ y ∈ b, p = ZFSet.pair z y) ∧ ∀ z ∈ a, ∃! y, ZFSet.pair z y ∈ f

def IsBijSet (f a b : ZFSet.{u}) : Prop :=
  IsFunSet f a b ∧ (∀ z z' y, ZFSet.pair z y ∈ f → ZFSet.pair z' y ∈ f → z = z') ∧
    ∀ y ∈ b, ∃ z, ZFSet.pair z y ∈ f

def IsCardIn (W : Set ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  κ.toZFSet ∈ W ∧ ∀ α < κ, ∀ f ∈ W, ¬ IsBijSet f α.toZFSet κ.toZFSet

noncomputable def alephIn (W : Set ZFSet.{u}) : ℕ → Ordinal.{u}
  | 0 => Ordinal.omega0
  | n + 1 => sInf {κ | alephIn W n < κ ∧ IsCardIn W κ}

noncomputable def alephOmegaIn (W : Set ZFSet.{u}) : Ordinal.{u} := ⨆ n : ℕ, alephIn W n

def CardGtIn (W : Set ZFSet.{u}) (α κ : Ordinal.{u}) : Prop :=
  ∀ γ ≤ κ, ∀ g ∈ W, ¬ IsBijSet g γ.toZFSet α.toZFSet

def codeTermA {n : ℕ} : LsetA.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.val
  | .func f _ => (show Empty from f).elim

def codeRelA {n l : ℕ} (R : LsetA.Relations l) (ts : Fin l → LsetA.Term (Empty ⊕ Fin n)) : ℕ :=
  match l, (show RelA l from R), ts with
  | _, RelA.mem, ts => 2 * Nat.pair (codeTermA (ts 0)) (codeTermA (ts 1))
  | _, RelA.pred, ts => 2 * codeTermA (ts 0) + 1

def godelA : {n : ℕ} → LsetA.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 5 * Nat.pair (codeTermA t₁) (codeTermA t₂) + 1
  | _, .rel R ts => 5 * codeRelA R ts + 2
  | _, .imp φ ψ => 5 * Nat.pair (godelA φ) (godelA ψ) + 3
  | _, .all φ => 5 * godelA φ + 4

def codeA (n : ℕ) (φ : LsetA.BoundedFormula Empty n) : ℕ := Nat.pair n (godelA φ)

def mkA (A X z : ZFSet.{u}) (h : z ∈ X) : EltsA A X := ⟨z, h⟩

def sharpIn (W : Set ZFSet.{u}) (A : ZFSet.{u}) : Set ℕ :=
  {c | ∃ (n : ℕ) (φ : LsetA.BoundedFormula Empty n)
      (h : ∀ i : Fin n, (alephIn W (i.val + 1)).toZFSet ∈ LA A (alephOmegaIn W)),
      c = codeA n φ ∧
      φ.Realize default (fun i => mkA A (LA A (alephOmegaIn W)) _ (h i))}

def IsElemSet (A f : ZFSet.{u}) (α β : Ordinal.{u}) : Prop :=
  IsFunSet f (LA A α) (LA A β) ∧
  ∀ (n : ℕ) (φ : LsetA.BoundedFormula Empty n) (zs ys : Fin n → ZFSet.{u})
    (hz : ∀ i, zs i ∈ LA A α) (hy : ∀ i, ys i ∈ LA A β), (∀ i, ZFSet.pair (zs i) (ys i) ∈ f) →
    (φ.Realize default (fun i => mkA A (LA A α) (zs i) (hz i)) ↔
      φ.Realize default (fun i => mkA A (LA A β) (ys i) (hy i)))

def IsCritSet (f : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  (∀ γ < κ, ZFSet.pair γ.toZFSet γ.toZFSet ∈ f) ∧ ∃ y, y ≠ κ.toZFSet ∧ ZFSet.pair κ.toZFSet y ∈ f

def SharpExistsIn (W : Set ZFSet.{u}) (A : ZFSet.{u}) : Prop :=
  ∃ (α β κ : Ordinal.{u}) (f : ZFSet.{u}), Order.IsSuccLimit α ∧ Order.IsSuccLimit β ∧ f ∈ W ∧
    IsElemSet A f α β ∧ IsCritSet f κ ∧ κ < α ∧ CardGtIn W α κ

noncomputable def realToSet (r : Set ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ n ∈ r, z = num n) omegaSet

noncomputable def charPF (r : Set ℕ) : ℕ →. ℕ := by
  classical exact fun n => Part.some (if n ∈ r then 1 else 0)

def ComputableFrom (r s : Set ℕ) : Prop := TuringReducible (charPF r) (charPF s)

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

def mkE (M : Set ZFSet.{u}) (z : ZFSet.{u}) (h : z ∈ M) : Elts M := ⟨z, h⟩

def IsElemEmb (j : ZFSet.{u} → ZFSet.{u}) (M : Set ZFSet.{u}) : Prop :=
  IsTransitiveClass M ∧ ∃ h : ∀ x, j x ∈ M,
    ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n) (xs : Fin n → ZFSet.{u}),
      φ.Realize default xs ↔ φ.Realize default (fun i => mkE M (j (xs i)) (h _))

def HasCrit (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  (∀ γ < κ, j γ.toZFSet = γ.toZFSet) ∧ j κ.toZFSet ≠ κ.toZFSet

noncomputable def appSet (g z : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if h : ∃ y, ZFSet.pair z y ∈ g then Classical.choose h else ∅

def IsWoodin (δ : Ordinal.{u}) : Prop :=
  ∀ f : ZFSet.{u}, IsFunSet f δ.toZFSet δ.toZFSet →
    ∃ κ < δ, (∀ γ < κ, ∃ γ' < κ, ZFSet.pair γ.toZFSet γ'.toZFSet ∈ f) ∧
      ∃ (j : ZFSet.{u} → ZFSet.{u}) (M : Set ZFSet.{u}), IsElemEmb j M ∧ HasCrit j κ ∧
        ∀ z, z ∈ ZFSet.vonNeumann (appSet (j f) κ.toZFSet).rank → z ∈ M

def ExistsWoodin : Prop := ∃ δ : Ordinal.{u}, IsWoodin δ

abbrev Strategy := List ℕ → ℕ

def playI (σ : Strategy) (y : ℕ → ℕ) : ℕ → ℕ := fun n =>
  Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [if k % 2 = 0 then σ l else y (k / 2)]) (n + 1)
    |>.getLast?.getD 0

def playII (τ : Strategy) (x : ℕ → ℕ) : ℕ → ℕ := fun n =>
  Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [if k % 2 = 0 then x (k / 2) else τ l]) (n + 1)
    |>.getLast?.getD 0

def IsDetermined (A : Set (ℕ → ℕ)) : Prop :=
  (∃ σ : Strategy, ∀ y, playI σ y ∈ A) ∨ (∃ τ : Strategy, ∀ x, playII τ x ∉ A)

def graphReal (x : ℕ → ℕ) : Set ℕ := {m | ∃ n, m = Nat.pair n (x n)}

def IsBold (b : Bool) (n : ℕ) (A : Set (ℕ → ℕ)) : Prop :=
  ∃ (φ : SOA 0 2) (p : Set ℕ), IsSigPi b n φ ∧ ∀ x, x ∈ A ↔ φ.Sat Set.univ ![] ![graphReal x, p]

def Delta12Determinacy : Prop :=
  ∀ A : Set (ℕ → ℕ), IsBold true 2 A → IsBold false 2 A → IsDetermined A

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language in

def ClassA (_A : ZFSet.{u}) (W : Set ZFSet.{u}) : Type (u + 1) := {z : ZFSet.{u} // z ∈ W}

open FirstOrder FirstOrder.Language in
instance classAStr (A : ZFSet.{u}) (W : Set ZFSet.{u}) : LsetA.Structure (ClassA A W) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, RelA.mem => (xs 0).1 ∈ (xs 1).1
    | 1, RelA.pred => (xs 0).1 ∈ A

def zeroSharp : Set ℕ := sharpIn (Set.univ : Set ZFSet.{u}) ∅

def AllRealsHaveSharps : Prop := ∀ x : ZFSet.{u}, x ⊆ omegaSet.{u} → SharpExistsIn Set.univ x

def IsTransModelZFCVeqL0Sharp (M : ZFSet.{u}) : Prop :=
  IsTransitiveModel ZFC M ∧ SharpExistsIn (ofSet M) ∅ ∧
    IsVeqLA (realToSet (sharpIn (ofSet M) ∅)) M

def Part2 : Prop :=
  AllRealsHaveSharps.{u} →
    ∀ r : Set ℕ, realToSet.{u} zeroSharp.{u} ∉ LClass (realToSet.{u} r) →
      ∃ M : ZFSet.{u}, IsTransModelZFCVeqL0Sharp M ∧ realToSet r ∈ M ∧ IsDeltaIn 3 (ofSet M) r

def Part2Strong : Prop :=
  AllRealsHaveSharps.{u} →
    ∀ r : Set ℕ, realToSet.{u} zeroSharp.{u} ∉ LClass (realToSet.{u} r) →
      ∃ M : ZFSet.{u}, IsTransModelZFCVeqL0Sharp M ∧ realToSet r ∈ M ∧ IsDeltaIn 3 (ofSet M) r ∧
        ComputableFrom r (sharpIn (ofSet M) ∅)

open FirstOrder FirstOrder.Language in

def IsInnerModel (T : Lset.Theory) (W : Set ZFSet.{u}) : Prop :=
  IsTransitiveClass W ∧ (∀ o : Ordinal.{u}, o.toZFSet ∈ W) ∧ Elts W ⊨ T

open FirstOrder FirstOrder.Language in

def IsCountablyCoded (W : Set ZFSet.{u}) : Prop :=
  ∃ x : ZFSet.{u}, x ⊆ omegaSet.{u} ∧ ∃ (φ : LsetA.BoundedFormula Empty 2) (hx : x ∈ LClass x),
    ∀ z, z ∈ W ↔ ∃ hz : z ∈ LClass x,
      φ.Realize (L := LsetA) (M := ClassA x (LClass x)) default ![⟨z, hz⟩, ⟨x, hx⟩]

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

universe u v w

def FinSub (κ : Ordinal.{u}) (m : ℕ) : Set (Finset Ordinal.{u}) := {s | (∀ x ∈ s, x < κ) ∧ s.card = m}

noncomputable def proj (b a s : Finset Ordinal.{u}) : Finset Ordinal.{u} :=
  (((s.sort (· ≤ ·)).zip (b.sort (· ≤ ·))).filter (fun p => decide (p.2 ∈ a))).map Prod.fst |>.toFinset

noncomputable def coord (b s : Finset Ordinal.{u}) (β : Ordinal.{u}) : Ordinal.{u} :=
  (((s.sort (· ≤ ·)).zip (b.sort (· ≤ ·))).find? (fun p => decide (p.2 = β))).map Prod.fst |>.getD 0

abbrev ExtFamily := Finset Ordinal.{u} → Ultrafilter (Finset Ordinal.{u})

def IsExtender (E : ExtFamily.{u}) (κ lam : Ordinal.{u}) : Prop :=
  κ ≤ lam ∧

  (∀ a : Finset Ordinal.{u}, (∀ x ∈ a, x < lam) →
    FinSub κ a.card ∈ E a ∧
    ∀ S : Set (Set (Finset Ordinal.{u})), Cardinal.mk S < Cardinal.lift.{u + 1} κ.card →
      (∀ X ∈ S, X ∈ E a) → ⋂₀ S ∈ E a) ∧

  (∀ x < κ, ({({x} : Finset Ordinal.{u})} : Set (Finset Ordinal.{u})) ∈ E {x}) ∧

  (∃ a : Finset Ordinal.{u}, (∀ x ∈ a, x < lam) ∧ ∃ S : Set (Set (Finset Ordinal.{u})),
    Cardinal.mk S ≤ Cardinal.lift.{u + 1} κ.card ∧ (∀ X ∈ S, X ∈ E a) ∧ ⋂₀ S ∉ E a) ∧

  (∀ a b : Finset Ordinal.{u}, a ⊆ b → (∀ x ∈ b, x < lam) → ∀ X : Set (Finset Ordinal.{u}),
    X ∈ E a ↔ {s | proj b a s ∈ X} ∈ E b) ∧

  (∀ (a : Finset Ordinal.{u}) (f : Finset Ordinal.{u} → Ordinal.{u}), (∀ x ∈ a, x < lam) →
    {s | ∃ m ∈ s, f s < m} ∈ E a →
    ∃ β, (∃ m ∈ a, β < m) ∧
      {s | f (proj (insert β a) a s) = coord (insert β a) s β} ∈ E (insert β a)) ∧

  (∀ (as : ℕ → Finset Ordinal.{u}) (Xs : ℕ → Set (Finset Ordinal.{u})), (∀ n, ∀ x ∈ as n, x < lam) →
    (∀ n, Xs n ∈ E (as n)) →
    ∃ d : Ordinal.{u} → Ordinal.{u}, (∀ x y, x < y → (∃ n, x ∈ as n) → (∃ n, y ∈ as n) → d x < d y) ∧
      (∀ x, (∃ n, x ∈ as n) → d x < κ) ∧ ∀ n, (as n).image d ∈ Xs n)

abbrev ExtRep := Finset Ordinal.{u} × (Finset Ordinal.{u} → ZFSet.{u})

def ultEq (E : ExtFamily.{u}) (p q : ExtRep.{u}) : Prop :=
  {s | p.2 (proj (p.1 ∪ q.1) p.1 s) = q.2 (proj (p.1 ∪ q.1) q.1 s)} ∈ E (p.1 ∪ q.1)

def ultMem (E : ExtFamily.{u}) (p q : ExtRep.{u}) : Prop :=
  {s | p.2 (proj (p.1 ∪ q.1) p.1 s) ∈ q.2 (proj (p.1 ∪ q.1) q.1 s)} ∈ E (p.1 ∪ q.1)

def IsWellFoundedExt (E : ExtFamily.{u}) : Prop := WellFounded (ultMem E)

noncomputable def projList (c b s : Finset Ordinal.{u}) : List (Ordinal.{u} × Ordinal.{u}) :=
  ((s.sort (· ≤ ·)).zip (c.sort (· ≤ ·))).filter (fun p => decide (p.2 ∈ b))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

noncomputable def fld (X : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.sUnion X)

noncomputable def triple (a b c : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (ZFSet.pair a b) c

noncomputable def tfld (X : ZFSet.{u}) : ZFSet.{u} := fld X ∪ fld (fld X)

noncomputable def fiber (X z : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun v => ZFSet.pair z v ∈ X) (fld X)

noncomputable def godelOp (A : ZFSet.{u}) : Fin 12 → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, X, Y => {X, Y}
  | 1, X, Y => ZFSet.prod X Y
  | 2, X, Y => ZFSet.sep (fun p => ∃ a ∈ X, ∃ b ∈ Y, a ∈ b ∧ p = ZFSet.pair a b) (ZFSet.prod X Y)
  | 3, X, Y => X \ Y
  | 4, X, Y => X ∩ Y
  | 5, X, _ => ZFSet.sUnion X
  | 6, X, _ => ZFSet.sep (fun a => ∃ b, ZFSet.pair a b ∈ X) (fld X)
  | 7, X, _ => ZFSet.sep (fun p => ∃ a b, p = ZFSet.pair a b ∧ ZFSet.pair b a ∈ X) (ZFSet.prod (fld X) (fld X))
  | 8, X, _ => ZFSet.sep (fun p => ∃ a b c, p = triple a b c ∧ triple a c b ∈ X)
      (ZFSet.prod (ZFSet.prod (tfld X) (tfld X)) (tfld X))
  | 9, X, _ => ZFSet.sep (fun p => ∃ a b c, p = triple a b c ∧ triple b c a ∈ X)
      (ZFSet.prod (ZFSet.prod (tfld X) (tfld X)) (tfld X))
  | 10, X, _ => X ∩ A
  | 11, X, Y => img (fiber X) Y

noncomputable def apply2 (g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (img (fun x => img (fun y => g x y) X) X)

noncomputable def rudStep (A X : ZFSet.{u}) : ZFSet.{u} :=
  X ∪ ZFSet.iUnion (fun i : Fin 12 => apply2 (godelOp A i) X)

noncomputable def rudIter (A X : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => X
  | n + 1 => rudStep A (rudIter A X n)

noncomputable def rudCl (A X : ZFSet.{u}) : ZFSet.{u} := ZFSet.iUnion (fun n : ℕ => rudIter A X n)

noncomputable def JA (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => rudCl A (insert (JA A a) (JA A a))
termination_by o
decreasing_by exact a.2

def HerIn (T z : ZFSet.{u}) : Prop := z ∈ T ∧ ∀ w, Relation.TransGen (· ∈ ·) w z → w ∈ T

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

def IsDelta0 : {n : ℕ} → F n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | n, .all (.imp a ψ) => (∃ i : Fin n, a = mem (top n) (up (x i))) ∧ IsDelta0 ψ
  | _, .all _ => False

def IsSigma0Elem (j : ZFSet.{u} → ZFSet.{u}) (M N : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ N.IsTransitive ∧ ∃ h : ∀ z ∈ M, j z ∈ N,
    ∀ (n : ℕ) (φ : F n), IsDelta0 φ → ∀ (zs : Fin n → ZFSet.{u}) (hz : ∀ i, zs i ∈ M),
      φ.Realize default (fun i => mkE (ofSet M) (zs i) (hz i)) ↔
        φ.Realize default (fun i => mkE (ofSet N) (j (zs i)) (h _ (hz i)))

def IsCritOn (j : ZFSet.{u} → ZFSet.{u}) (M : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  κ.toZFSet ∈ M ∧ j κ.toZFSet ≠ κ.toZFSet ∧ ∀ γ < κ, j γ.toZFSet = γ.toZFSet

def IsRudClosed (M : ZFSet.{u}) : Prop :=
  ∀ (i : Fin 12), i ≠ 10 → ∀ a ∈ M, ∀ b ∈ M, godelOp ∅ i a b ∈ M

noncomputable def finZ (s : Finset Ordinal.{u}) : ZFSet.{u} :=
  s.toList.foldr (fun o z => insert o.toZFSet z) ∅

def finSubZ (κ : Ordinal.{u}) (m : ℕ) : Set ZFSet.{u} :=
  {z | ∃ s : Finset Ordinal.{u}, z = finZ s ∧ (∀ o ∈ s, o < κ) ∧ s.card = m}

def derivedExt (j : ZFSet.{u} → ZFSet.{u}) (M : ZFSet.{u}) (κ lam : Ordinal.{u}) :
    Set (Finset Ordinal.{u} × ZFSet.{u}) :=
  {p | (∀ o ∈ p.1, o < lam) ∧ (∀ z ∈ p.2, z ∈ finSubZ κ p.1.card) ∧ p.2 ∈ M ∧ finZ p.1 ∈ j p.2}

def IsExtenderOver (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : Prop :=
  κ < lam ∧ M.IsTransitive ∧ IsRudClosed M ∧
  ∃ (j : ZFSet.{u} → ZFSet.{u}) (N : ZFSet.{u}), IsSigma0Elem j M N ∧ IsRudClosed N ∧
    IsCritOn j M κ ∧ lam.toZFSet ∈ j κ.toZFSet ∧ E = derivedExt j M κ lam

def extMeasure (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (a : Finset Ordinal.{u}) : Set ZFSet.{u} :=
  {x | (a, x) ∈ E}

def IsOntoSet (f a b : ZFSet.{u}) : Prop := IsFunSet f a b ∧ ∀ y ∈ b, ∃ z, ZFSet.pair z y ∈ f

def IsAcceptableAt (A : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ β < α, ∀ κ : Ordinal.{u},
    (∃ y, y ⊆ κ.toZFSet ∧ y ∈ JA A (Order.succ β) ∧ y ∉ JA A β) →
      JA A β = ∅ ∨ ∃ f ∈ JA A (Order.succ β), IsOntoSet f κ.toZFSet (JA A β)

abbrev ExtSeq := Ordinal.{u} → ZFSet.{u}

noncomputable def seqPred (Es : ExtSeq.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun b : Set.Iio α => img (fun z => ZFSet.pair (b.1.toZFSet) z) (Es b.1)

noncomputable def JE (Es : ExtSeq.{u}) (α : Ordinal.{u}) : ZFSet.{u} := JA (seqPred Es α) α

def IsActive (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop := Es α ≠ ∅

def IsAmenable (M B : ZFSet.{u}) : Prop := ∀ z ∈ M, B ∩ z ∈ M

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

def aeE (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (c : Finset Ordinal.{u}) (P : Finset Ordinal.{u} → Prop) :
    Prop :=
  ∃ x, (c, x) ∈ E ∧ ∀ u : Finset Ordinal.{u}, finZ u ∈ x → P u

noncomputable def finSubSet (κ : Ordinal.{u}) (m : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => z ∈ finSubZ κ m) (ZFSet.powerset κ.toZFSet)

def IsUltRep (M : ZFSet.{u}) (κ lam : Ordinal.{u}) (p : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  (∀ o ∈ p.1, o < lam) ∧ p.2 ∈ M ∧ ∃ b, IsFunSet p.2 (finSubSet κ p.1.card) b

noncomputable def liftApp (f : ZFSet.{u}) (c a u : Finset Ordinal.{u}) : ZFSet.{u} := appSet f (finZ (proj c a u))

def ultEqM (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (p q : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  aeE E (p.1 ∪ q.1) fun u => liftApp p.2 (p.1 ∪ q.1) p.1 u = liftApp q.2 (p.1 ∪ q.1) q.1 u

def ultMemM (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (p q : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  aeE E (p.1 ∪ q.1) fun u => liftApp p.2 (p.1 ∪ q.1) p.1 u ∈ liftApp q.2 (p.1 ∪ q.1) q.1 u

noncomputable def constFun (κ : Ordinal.{u}) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.prod (finSubSet κ 1) {x}

noncomputable def constRep (κ : Ordinal.{u}) (x : ZFSet.{u}) : Finset Ordinal.{u} × ZFSet.{u} :=
  ({0}, constFun κ x)

noncomputable def idOne (κ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ o : Ordinal.{u}, o < κ ∧ p = ZFSet.pair (finZ {o}) o.toZFSet)
    (ZFSet.prod (finSubSet κ 1) κ.toZFSet)

noncomputable def idRep (κ ξ : Ordinal.{u}) : Finset Ordinal.{u} × ZFSet.{u} := ({ξ}, idOne κ)

def IsGenerator (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam ξ : Ordinal.{u}) : Prop :=
  ξ < lam ∧ ∀ (a : Finset Ordinal.{u}) (f : ZFSet.{u}), (∀ o ∈ a, o < ξ) → IsUltRep M κ lam (a, f) →
    ¬ ultEqM E (a, f) (idRep κ ξ)

noncomputable def succCardIn (M : ZFSet.{u}) (κ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {μ | κ < μ ∧ IsCardIn (ofSet M) μ}

noncomputable def supportNu (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) :
    Ordinal.{u} :=
  max (succCardIn M κ) (sSup {μ | ∃ ξ, IsGenerator M E κ lam ξ ∧ μ = Order.succ ξ})

inductive PpmType | typeI | typeII | typeIII

def HasPpmType (ν κplus : Ordinal.{u}) : PpmType → Prop
  | .typeI => ν = κplus
  | .typeII => ∃ μ, ν = Order.succ μ
  | .typeIII => Order.IsSuccLimit ν ∧ κplus < ν

section Derived
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {n : ℕ} {W : Set ZFSet.{u}} {xs : Fin n → Elts W}

def interSub : F 3 := ∀' (mem (top 3) (up (x 1)) ⟹ (mem (top 3) (up (x 2)) ⟹ mem (top 3) (up (x 0))))

end Derived

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

structure IsCompatibleExt (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (lam : Ordinal.{u}) : Prop where
  card : ∀ c x, (c, x) ∈ E → ∀ u : Finset Ordinal.{u}, finZ u ∈ x → u.card = c.card
  nonempty : ∀ c : Finset Ordinal.{u}, (∀ o ∈ c, o < lam) → ∃ x, (c, x) ∈ E
  inter : ∀ (c : Finset Ordinal.{u}) (P Q : Finset Ordinal.{u} → Prop),
    aeE E c P → aeE E c Q → aeE E c (fun u => P u ∧ Q u)
  compat : ∀ (a c : Finset Ordinal.{u}) (P : Finset Ordinal.{u} → Prop), a ⊆ c → (∀ o ∈ c, o < lam) →
    (aeE E a P ↔ aeE E c (fun u => P (proj c a u)))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

inductive RelAB : ℕ → Type
  | mem : RelAB 2
  | pA : RelAB 1
  | pB : RelAB 1

def LsetAB : Language.{0, 0} := ⟨fun _ => Empty, RelAB⟩

def EltsAB (_A _B : ZFSet.{u}) (X : ZFSet.{u}) : Type (u + 1) := {z : ZFSet.{u} // z ∈ X}

instance eltsABStr (A B X : ZFSet.{u}) : LsetAB.Structure (EltsAB A B X) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, RelAB.mem => (xs 0).1 ∈ (xs 1).1
    | 1, RelAB.pA => (xs 0).1 ∈ A
    | 1, RelAB.pB => (xs 0).1 ∈ B

def mkAB (A B X z : ZFSet.{u}) (h : z ∈ X) : EltsAB A B X := ⟨z, h⟩

abbrev FAB (n : ℕ) := LsetAB.BoundedFormula Empty n

def memSymAB : LsetAB.Relations 2 := RelAB.mem

def memAB {n : ℕ} (i j : Fin n) : FAB n :=
  Relations.boundedFormula₂ memSymAB (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

def IsDelta0AB : {n : ℕ} → FAB n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => IsDelta0AB φ ∧ IsDelta0AB ψ
  | n, .all (.imp a ψ) => (∃ i : Fin n, a = memAB (Fin.last n) i.castSucc) ∧ IsDelta0AB ψ
  | _, .all _ => False

def exsAB {n : ℕ} : (k : ℕ) → FAB (n + k) → FAB n
  | 0, ψ => ψ
  | k + 1, ψ => exsAB k (∃' ψ)

def IsSigma1AB {n : ℕ} (φ : FAB n) : Prop := ∃ (k : ℕ) (ψ : FAB (n + k)), IsDelta0AB ψ ∧ φ = exsAB k ψ

noncomputable def sigma1Set (A B X : ZFSet.{u}) (ρ : Ordinal.{u}) {k : ℕ} (φ : FAB (k + 1))
    (ps : Fin k → EltsAB A B X) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ h : z ∈ X, φ.Realize default (Fin.snoc ps (mkAB A B X z h))) ρ.toZFSet

noncomputable def rho1 (A B X : ZFSet.{u}) : Ordinal.{u} :=
  sInf {ρ | ∃ (k : ℕ) (φ : FAB (k + 1)) (ps : Fin k → EltsAB A B X), IsSigma1AB φ ∧ sigma1Set A B X ρ φ ps ∉ X}

def IsParamAbove (X : ZFSet.{u}) (ρ : Ordinal.{u}) (p : Finset Ordinal.{u}) : Prop :=
  ∀ o ∈ p, ρ ≤ o ∧ o.toZFSet ∈ X

def IsGoodParam (A B X : ZFSet.{u}) (p : Finset Ordinal.{u}) : Prop :=
  IsParamAbove X (rho1 A B X) p ∧ ∃ (h : finZ p ∈ X) (φ : FAB 2), IsSigma1AB φ ∧
    sigma1Set A B X (rho1 A B X) φ (fun _ => mkAB A B X (finZ p) h) ∉ X

def sigma1Hull (A B X : ZFSet.{u}) (Y : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | z ∈ X ∧ ∃ (k : ℕ) (φ : FAB (k + 1)) (ps : Fin k → EltsAB A B X), (∀ i, (ps i).1 ∈ Y) ∧ IsSigma1AB φ ∧
    ∀ (w : ZFSet.{u}) (hw : w ∈ X), φ.Realize default (Fin.snoc ps (mkAB A B X w hw)) ↔ w = z}

def IsVeryGoodParam (A B X : ZFSet.{u}) (r : Finset Ordinal.{u}) : Prop :=
  IsParamAbove X (rho1 A B X) r ∧
    sigma1Hull A B X ({z | ∃ o < rho1 A B X, z = o.toZFSet} ∪ {finZ r}) = {z | z ∈ X}

def paramLt (p q : Finset Ordinal.{u}) : Prop :=
  ∃ o ∈ q, o ∉ p ∧ ∀ o', o < o' → (o' ∈ p ↔ o' ∈ q)

def IsStdParam1 (A B X : ZFSet.{u}) (p : Finset Ordinal.{u}) : Prop :=
  IsGoodParam A B X p ∧ ∀ q, IsGoodParam A B X q → q ≠ p → paramLt p q

def IsSound1 (A B X : ZFSet.{u}) : Prop := ∃ p, IsStdParam1 A B X p ∧ IsVeryGoodParam A B X p

def codeTermAB {n : ℕ} : LsetAB.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.val
  | .func f _ => (show Empty from f).elim

def codeRelAB {n l : ℕ} (R : LsetAB.Relations l) (ts : Fin l → LsetAB.Term (Empty ⊕ Fin n)) : ℕ :=
  match l, (show RelAB l from R), ts with
  | _, RelAB.mem, ts => 3 * Nat.pair (codeTermAB (ts 0)) (codeTermAB (ts 1))
  | _, RelAB.pA, ts => 3 * codeTermAB (ts 0) + 1
  | _, RelAB.pB, ts => 3 * codeTermAB (ts 0) + 2

def godelAB : {n : ℕ} → FAB n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 5 * Nat.pair (codeTermAB t₁) (codeTermAB t₂) + 1
  | _, .rel R ts => 5 * codeRelAB R ts + 2
  | _, .imp φ ψ => 5 * Nat.pair (godelAB φ) (godelAB ψ) + 3
  | _, .all φ => 5 * godelAB φ + 4

structure JS where
  A : ZFSet.{u}
  D : ZFSet.{u}
  X : ZFSet.{u}

namespace JS

noncomputable def rho (M : JS.{u}) : Ordinal.{u} := rho1 M.A M.D M.X

noncomputable def lev (M : JS.{u}) (ρ : Ordinal.{u}) : ZFSet.{u} := JA M.A (ρ / Ordinal.omega0)

noncomputable def stdCode (M : JS.{u}) (p : Finset Ordinal.{u}) (ρ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ (i : ℕ) (y : ZFSet.{u}) (φ : FAB 2), z = ZFSet.pair (num i) y ∧ godelAB φ = i ∧
      IsSigma1AB φ ∧ ∃ (hy : y ∈ M.X) (hp : finZ p ∈ M.X),
        φ.Realize default ![mkAB M.A M.D M.X y hy, mkAB M.A M.D M.X (finZ p) hp])
    (ZFSet.prod omegaSet (M.lev ρ))

noncomputable def reduct (M : JS.{u}) (p : Finset Ordinal.{u}) (ρ : Ordinal.{u}) : JS.{u} :=
  ⟨M.A, M.stdCode p ρ, M.lev ρ⟩

noncomputable def levels (M : JS.{u}) : (n : ℕ) → (Fin (n + 1) → Ordinal.{u}) × ((Fin n → Finset Ordinal.{u}) → JS.{u})
  | 0 => (fun _ => ordHeight M.X, fun _ => M)
  | n + 1 =>
    let rhos := (levels M n).1
    let red := (levels M n).2
    let gam : (Fin n → Finset Ordinal.{u}) → Prop :=
      fun q => ∀ i : Fin n, ∀ o ∈ q i, rhos i.succ ≤ o ∧ o < rhos i.castSucc
    let ρ' := sInf {ρ | ∃ q, gam q ∧ ρ = (red q).rho}
    (Fin.snoc rhos ρ', fun p => (red (Fin.init p)).reduct (p (Fin.last n)) ρ')

noncomputable def rhoN (M : JS.{u}) (n : ℕ) : Ordinal.{u} := (M.levels n).1 (Fin.last n)

noncomputable def reductN (M : JS.{u}) (n : ℕ) (p : Fin n → Finset Ordinal.{u}) : JS.{u} := (M.levels n).2 p

def Gamma (M : JS.{u}) (n : ℕ) (p : Fin n → Finset Ordinal.{u}) : Prop :=
  ∀ i : Fin n, ∀ o ∈ p i, (M.levels n).1 i.succ ≤ o ∧ o < (M.levels n).1 i.castSucc

def GoodN (b : Bool) (M : JS.{u}) : (n : ℕ) → (Fin n → Finset Ordinal.{u}) → Prop
  | 0, _ => True
  | n + 1, p => M.Gamma (n + 1) p ∧ GoodN b M n (Fin.init p) ∧
      (M.reductN n (Fin.init p)).rho = M.rhoN (n + 1) ∧
      (if b then IsGoodParam (M.reductN n (Fin.init p)).A (M.reductN n (Fin.init p)).D
          (M.reductN n (Fin.init p)).X (p (Fin.last n))
        else IsVeryGoodParam (M.reductN n (Fin.init p)).A (M.reductN n (Fin.init p)).D
          (M.reductN n (Fin.init p)).X (p (Fin.last n)))

def IsSoundN (M : JS.{u}) (n : ℕ) : Prop := ∀ p, GoodN false M n p ↔ GoodN true M n p
def IsSound (M : JS.{u}) : Prop := ∀ n, M.IsSoundN n

noncomputable def ranUnion {n : ℕ} (p : Fin n → Finset Ordinal.{u}) : Finset Ordinal.{u} :=
  Finset.univ.biUnion p

def IsStdParamN (M : JS.{u}) (n : ℕ) (p : Fin n → Finset Ordinal.{u}) : Prop :=
  GoodN true M n p ∧ ∀ q, GoodN true M n q → ranUnion q ≠ ranUnion p → paramLt (ranUnion p) (ranUnion q)

noncomputable def rhoOmega (M : JS.{u}) : Ordinal.{u} := ⨅ n : ℕ, M.rhoN n

end JS

namespace JS

def IsAcceptable (M : JS.{u}) : Prop :=
  ∃ α : Ordinal.{u}, M.X = JA M.A α ∧ IsAcceptableAt M.A α ∧ IsAmenable M.X M.D

def SatOrd (M : JS.{u}) {l : ℕ} (φ : FAB (l + 1)) (ξs : Fin l → Ordinal.{u}) (q : Finset Ordinal.{u}) : Prop :=
  ∃ (hξ : ∀ i, (ξs i).toZFSet ∈ M.X) (hq : finZ q ∈ M.X),
    φ.Realize default (Fin.snoc (fun i => mkAB M.A M.D M.X _ (hξ i)) (mkAB M.A M.D M.X _ hq))

def IsWitness (M W : JS.{u}) (p : Finset Ordinal.{u}) (ν : Ordinal.{u}) (r : Finset Ordinal.{u}) : Prop :=
  W.IsAcceptable ∧ (∀ ξ < ν, ξ.toZFSet ∈ W.X) ∧ (∀ o ∈ r, o.toZFSet ∈ W.X) ∧
    ∀ (l : ℕ) (φ : FAB (l + 1)) (ξs : Fin l → Ordinal.{u}), IsSigma1AB φ → (∀ i, ξs i < ν) →
      M.SatOrd φ ξs (p.filter (fun o => ν < o)) → W.SatOrd φ ξs r

def MemJS (W M : JS.{u}) : Prop := W.X ∈ M.X ∧ W.D ∈ M.X ∧ W.A = M.A

def IsSolid1 (M : JS.{u}) : Prop :=
  ∀ p, IsStdParam1 M.A M.D M.X p → ∀ ν ∈ p, ∃ (W : JS.{u}) (r : Finset Ordinal.{u}),
    MemJS W M ∧ IsWitness M W p ν r

def IsSolidN (M : JS.{u}) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k < n) (pk : Fin k → Finset Ordinal.{u}) (pk1 : Fin (k + 1) → Finset Ordinal.{u})
    (pn : Fin n → Finset Ordinal.{u}), M.IsStdParamN k pk → M.IsStdParamN (k + 1) pk1 → M.IsStdParamN n pn →
      let R := M.reductN k pk
      IsStdParam1 R.A R.D R.X (pk1 (Fin.last k)) ∧ pk1 (Fin.last k) = pn ⟨k, hk⟩ ∧ R.IsSolid1

end JS

noncomputable def blowUp (X : ZFSet.{u}) (μb : Ordinal.{u}) (a b : Finset Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ v : Finset Ordinal.{u}, z = finZ v ∧ finZ (proj b a v) ∈ X) (finSubSet μb b.card)

def IsExtenderSZ (M : ZFSet.{u}) (E : Finset Ordinal.{u} → Set ZFSet.{u}) (μ : Finset Ordinal.{u} → Ordinal.{u})
    (κ ν : Ordinal.{u}) : Prop :=

  (∀ a : Finset Ordinal.{u}, (∀ o ∈ a, o < ν) →
    (∀ X ∈ E a, X ∈ M ∧ X ⊆ finSubSet (μ a) a.card) ∧
    finSubSet (μ a) a.card ∈ E a ∧
    (∀ X ∈ M, X ⊆ finSubSet (μ a) a.card → (X ∈ E a ∨ finSubSet (μ a) a.card \ X ∈ E a)) ∧
    (∀ X ∈ E a, ∀ Y ∈ M, X ⊆ Y → Y ⊆ finSubSet (μ a) a.card → Y ∈ E a) ∧
    ∅ ∉ E a ∧

    (∀ (s f : ZFSet.{u}) (γ : Ordinal.{u}), γ < κ → s ∈ M → IsFunSet s γ.toZFSet f →
      (∀ β < γ, appSet s β.toZFSet ∈ E a) →
      ZFSet.sep (fun z => ∀ β < γ, z ∈ appSet s β.toZFSet) (finSubSet (μ a) a.card) ∈ E a) ∧

    (∀ μ' < μ a, finSubSet μ' a.card ∉ E a)) ∧

  (∀ a b : Finset Ordinal.{u}, a ⊆ b → (∀ o ∈ b, o < ν) → ∀ X ∈ M, X ⊆ finSubSet (μ a) a.card →
    (X ∈ E a ↔ blowUp X (μ b) a b ∈ E b)) ∧

  μ {κ} = κ ∧

  (∀ (a : Finset Ordinal.{u}) (f : ZFSet.{u}), (∀ o ∈ a, o < ν) → f ∈ M →
    IsFunSet f (finSubSet (μ a) a.card) (μ a).toZFSet →
    ZFSet.sep (fun z => ∃ v : Finset Ordinal.{u}, z = finZ v ∧ ∃ m ∈ v, appSet f z ∈ m.toZFSet)
        (finSubSet (μ a) a.card) ∈ E a →
    ∃ β, (∃ m ∈ a, β < m) ∧
      ZFSet.sep (fun z => ∃ v : Finset Ordinal.{u}, z = finZ v ∧
          appSet f (finZ (proj (insert β a) a v)) = (coord (insert β a) v β).toZFSet)
        (finSubSet (μ (insert β a)) (insert β a).card) ∈ E (insert β a))

noncomputable def derivedSZ (π : ZFSet.{u} → ZFSet.{u}) (M : ZFSet.{u}) :
    (Finset Ordinal.{u} → Set ZFSet.{u}) × (Finset Ordinal.{u} → Ordinal.{u}) :=
  let μ : Finset Ordinal.{u} → Ordinal.{u} := fun a => sInf {m | ∀ o ∈ a, o.toZFSet ∈ π m.toZFSet}
  (fun a => {X | X ∈ M ∧ X ⊆ finSubSet (μ a) a.card ∧ finZ a ∈ π X}, μ)

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {W : Set ZFSet.{u}}

def bAll {n : ℕ} (i : Fin n) (ψ : F (n + 1)) : F n := ∀' (mem (top n) (up (x i)) ⟹ ψ)

def bEx {n : ℕ} (i : Fin n) (ψ : F (n + 1)) : F n := ∼(bAll i (∼ψ))

def ballsK {N : ℕ} (i : Fin N) : (k : ℕ) → F (N + k) → F N
  | 0, ψ => ψ
  | k + 1, ψ => ballsK i k (bAll (Fin.castAdd k i) ψ)

noncomputable def setEqF {n : ℕ} (w : Fin n) (S : Finset (Fin n)) : F n :=
  bAll w (BoundedFormula.iSup fun s : S => Term.bdEqual (top n) (up (x s.1))) ⊓
    BoundedFormula.iInf fun s : S => mem (x s.1) (x w)

noncomputable def chainF (N k : ℕ) : F (N + k) :=
  BoundedFormula.iInf fun i : {i : Fin k // i.1 + 1 < k} =>
    mem (x (Fin.natAdd N i.1)) (x (Fin.natAdd N ⟨i.1.1 + 1, i.2⟩))

def transF : F 1 := bAll 0 (bAll (Fin.last 1) (mem (x (Fin.last 2)) (x 0)))

noncomputable def blowF (n : ℕ) (S : Finset (Fin n)) : F 3 :=
  ballsK (2 : Fin 3) n
    (chainF 3 n ⟹
      bAll (Fin.castAdd n (1 : Fin 3))
        (setEqF (Fin.last (3 + n)) (S.image fun i => (Fin.natAdd 3 i).castSucc) ⟹
          bEx (Fin.castAdd n (0 : Fin 3)).castSucc
            (setEqF (Fin.last (3 + n + 1)) (Finset.univ.image fun i => (Fin.natAdd 3 i).castSucc.castSucc))))

section
variable {α : Type*} {N k : ℕ} (xs : Fin N → α) (ys : Fin k → α) (w v : α)

end

noncomputable def imgF (n : ℕ) (S : Finset (Fin n)) : F 2 :=
  bAll 0 (ballsK (Fin.last 2) n
    (chainF 3 n ⟹
      (setEqF (Fin.castAdd n (Fin.last 2)) (Finset.univ.image (Fin.natAdd 3)) ⟹
        bEx (Fin.castAdd n (Fin.castSucc (1 : Fin 2)))
          (setEqF (Fin.last (3 + n)) (S.image fun i => (Fin.natAdd 3 i).castSucc)))))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

noncomputable abbrev enum (d : Finset Ordinal.{u}) : Fin d.card → Ordinal.{u} := d.orderEmbOfFin rfl

def emptyF : F 1 := bAll 0 ⊥

def emptyMemF : F 1 := bEx 0 (bAll (Fin.last 1) ⊥)

def dichF : F 3 := bAll 0 (mem (top 3) (up (x 1)) ⊔ mem (top 3) (up (x 2)))

section
variable {W : Set ZFSet.{u}}

end

noncomputable def projImage (y : ZFSet.{u}) (κ : Ordinal.{u}) (c a : Finset Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w => ∃ v : Finset Ordinal.{u}, finZ v ∈ y ∧ w = finZ (proj c a v)) (finSubSet κ a.card)

structure UltClosed (M : ZFSet.{u}) (κ : Ordinal.{u}) : Prop where
  blowUp_mem : ∀ x ∈ M, ∀ c d : Finset Ordinal.{u}, blowUp x κ c d ∈ M
  projImage_mem : ∀ y ∈ M, ∀ c a : Finset Ordinal.{u}, y ⊆ finSubSet κ c.card → projImage y κ c a ∈ M

structure DerivedSetup (j : ZFSet.{u} → ZFSet.{u}) (M N : ZFSet.{u}) (κ lam : Ordinal.{u}) : Prop where
  elem : IsSigma0Elem j M N
  rud : IsRudClosed M
  closed : UltClosed M κ
  kappa_mem : κ.toZFSet ∈ M
  lam_le : lam.toZFSet ∈ j κ.toZFSet

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {W : Set ZFSet.{u}}

noncomputable def pairF {m : ℕ} (p A y : Fin m) : F m :=
  (bAll p (setEqF (Fin.last m) {A.castSucc} ⊔ setEqF (Fin.last m) {A.castSucc, y.castSucc}) ⊓
    bEx p (setEqF (Fin.last m) {A.castSucc})) ⊓ bEx p (setEqF (Fin.last m) {A.castSucc, y.castSucc})

noncomputable def pairAll {m : ℕ} (fi : Fin m) (ψ : F (m + 5)) : F m :=
  bAll fi (bAll (Fin.last m) (bAll (Fin.last (m + 1)) (bAll (Fin.last m).castSucc.castSucc
    (bAll (Fin.last (m + 3)) (pairF ⟨m, by omega⟩ ⟨m + 2, by omega⟩ ⟨m + 4, by omega⟩ ⟹ ψ)))))

noncomputable def enumAll {N : ℕ} (i : Fin N) (n : ℕ) (ψ : F (N + 1 + n)) : F N :=
  bAll i (ballsK (Fin.last N) n (chainF (N + 1) n ⟹
    (setEqF (Fin.castAdd n (Fin.last N)) (Finset.univ.image (Fin.natAdd (N + 1))) ⟹ ψ)))

noncomputable def relF {m : ℕ} : Bool → Fin m → Fin m → F m
  | true, i, k => mem (x i) (x k)
  | false, i, k => Term.bdEqual (x i) (x k)

def relZ : Bool → ZFSet.{u} → ZFSet.{u} → Prop
  | true, y, z => y ∈ z
  | false, y, z => y = z

noncomputable def valF (n : ℕ) (Sa Sb : Finset (Fin n)) (r : Bool) : F 3 :=
  enumAll 0 n (pairAll ⟨1, by omega⟩ (pairAll ⟨2, by omega⟩
    (setEqF ⟨3 + 1 + n + 2, by omega⟩ (Sa.image fun s => ⟨3 + 1 + s.1, by omega⟩) ⟹
      (setEqF ⟨3 + 1 + n + 5 + 2, by omega⟩ (Sb.image fun s => ⟨3 + 1 + s.1, by omega⟩) ⟹
        relF r ⟨3 + 1 + n + 4, by omega⟩ ⟨3 + 1 + n + 5 + 4, by omega⟩))))

noncomputable def totF : F 2 :=
  bAll 0 (bEx ⟨1, by omega⟩ (bEx (Fin.last 3) (bEx (Fin.last 4)
    (pairF ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨5, by omega⟩))))

noncomputable def kRep (j : ZFSet.{u} → ZFSet.{u}) (p : Finset Ordinal.{u} × ZFSet.{u}) : ZFSet.{u} :=
  appSet (j p.2) (finZ p.1)

noncomputable def constF : F 2 := pairAll (0 : Fin 2) (Term.bdEqual (x ⟨6, by omega⟩) (x ⟨1, by omega⟩))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

def relIn (S : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) (z w : ZFSet.{u}) : Prop := z ∈ S ∧ w ∈ S ∧ r z w

noncomputable def collapse (S : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} → ZFSet.{u} := by
  classical
  exact if h : WellFounded (relIn S r) then
    h.fix (fun w IH => img (fun z => if hz : relIn S r z w then IH z hz else ∅) (ZFSet.sep (fun z => r z w) S))
  else fun _ => ∅

noncomputable def collapseSet (S : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  img (collapse S r) S

noncomputable def ultCode (p : Finset Ordinal.{u} × ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (finZ p.1) p.2

noncomputable def decode (z : ZFSet.{u}) : Finset Ordinal.{u} × ZFSet.{u} := by
  classical
  exact if h : ∃ p : Finset Ordinal.{u} × ZFSet.{u}, z = ultCode p then Classical.choose h else (∅, ∅)

noncomputable def ultCodes (M : ZFSet.{u}) (κ lam : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ p, z = ultCode p ∧ IsUltRep M κ lam p) (ZFSet.prod (ZFSet.powerset lam.toZFSet) M)

def ultMemZ (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (z w : ZFSet.{u}) : Prop := ultMemM E (decode z) (decode w)

noncomputable def ultU (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : ZFSet.{u} :=
  collapseSet (ultCodes M κ lam) (ultMemZ E)

noncomputable def ultClass (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u})
    (p : Finset Ordinal.{u} × ZFSet.{u}) : ZFSet.{u} :=
  collapse (ultCodes M κ lam) (ultMemZ E) (ultCode p)

noncomputable def iEZ (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u})
    (x : ZFSet.{u}) : ZFSet.{u} :=
  ultClass M E κ lam (constRep κ x)

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

def extOf (z : ZFSet.{u}) : Set (Finset Ordinal.{u} × ZFSet.{u}) := {p | ultCode p ∈ z}

def extRestrict (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (η : Ordinal.{u}) : Set (Finset Ordinal.{u} × ZFSet.{u}) :=
  {p | p ∈ E ∧ ∀ o ∈ p.1, o < η}

noncomputable def critE (E : Set (Finset Ordinal.{u} × ZFSet.{u})) : Ordinal.{u} :=
  sInf {ξ | (({ξ} : Finset Ordinal.{u}), ({finZ {ξ}} : ZFSet.{u})) ∉ E}

noncomputable def trivCompl (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) :
    Set (Finset Ordinal.{u} × ZFSet.{u}) :=
  derivedExt (iEZ M E κ lam) M κ (succCardIn (ultU M E κ lam) (supportNu M E κ lam))

def IsTypeZ (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : Prop :=
  ∃ l : Ordinal.{u}, Order.IsSuccLimit l ∧ supportNu M E κ lam = Order.succ l ∧
    l = supportNu M (extRestrict E l) κ l ∧
    succCardIn (ultU M E κ lam) l = succCardIn (ultU M (extRestrict E l) κ l) l

noncomputable def seqAt (P : ZFSet.{u}) (γ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ZFSet.pair γ.toZFSet z ∈ P) (ZFSet.sUnion (ZFSet.sUnion P))

noncomputable def predBelow (P : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w => ∃ β < α, ∃ z, w = ZFSet.pair β.toZFSet z) P

def SuccCardExists (M : ZFSet.{u}) (κ : Ordinal.{u}) : Prop := ∃ μ, κ < μ ∧ IsCardIn (ofSet M) μ

section Def24

variable (Es : ExtSeq.{u})

def topExt (α : Ordinal.{u}) : Set (Finset Ordinal.{u} × ZFSet.{u}) := extOf (Es α)

def IsCoherentAt (α κ : Ordinal.{u}) : Prop :=
  let i := iEZ (JE Es α) (topExt Es α) κ α
  predBelow (i (seqPred Es κ)) α = seqPred Es α ∧ seqAt (i (seqPred Es κ)) α = ∅

def IsISCAt (α κ : Ordinal.{u}) : Prop :=
  let J := JE Es α
  let F := topExt Es α
  ∀ η : Ordinal.{u}, succCardIn J κ ≤ η → η < supportNu J F κ α →
    η = supportNu J (extRestrict F η) κ η → ¬ IsTypeZ J (extRestrict F η) κ η →
      (∃ γ < α, topExt Es γ = trivCompl J (extRestrict F η) κ η) ∨
      (Es η ≠ ∅ ∧
        let μ := critE (topExt Es η)
        let j := iEZ (JE Es η) (topExt Es η) μ η
        ∃ γ < α, extOf (seqAt (j (seqPred Es μ)) γ) = trivCompl J (extRestrict F η) κ η)

def IsGoodTopAt (α κ : Ordinal.{u}) : Prop :=
  let J := JE Es α
  let F := topExt Es α
  SuccCardExists J κ ∧ IsExtenderOver J F κ α ∧
    F = trivCompl J (extRestrict F (supportNu J F κ α)) κ (supportNu J F κ α) ∧ ¬ IsTypeZ J F κ α ∧
    IsCoherentAt Es α κ ∧ IsISCAt Es α κ

def IsFineExtSeq (δ : Ordinal.{u}) : Prop :=
  (∀ α, δ ≤ α → Es α = ∅) ∧
  ∀ α < δ, IsAcceptableAt (seqPred Es α) α ∧ (Es α = ∅ ∨ ∃ κ, IsGoodTopAt Es α κ)

def IsPPM (α : Ordinal.{u}) : Prop := IsFineExtSeq (fun β => if β ≤ α then Es β else ∅) (Order.succ α)

noncomputable def nuTop (α : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if Es α = ∅ then 0 else supportNu (JE Es α) (topExt Es α) (critE (topExt Es α)) α

noncomputable def muTop (α : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if Es α = ∅ then 0 else critE (topExt Es α)

def PpmTypeIs (α : Ordinal.{u}) (t : PpmType) : Prop :=
  IsActive Es α ∧ HasPpmType (nuTop Es α) (succCardIn (JE Es α) (muTop Es α)) t

noncomputable def extCut (α η ξ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w => ∃ a x, w = ultCode (a, x) ∧ (∀ o ∈ a, o < η) ∧ x ∈ JE Es ξ) (Es α)

noncomputable def extCode (α : Ordinal.{u}) : ZFSet.{u} :=
  let ν := nuTop Es α
  let κ := muTop Es α
  let κp := succCardIn (JE Es α) κ
  ZFSet.sep (fun q => ∃ (γ ξ : Ordinal.{u}) (w : ZFSet.{u}), q = ZFSet.pair γ.toZFSet (ZFSet.pair ξ.toZFSet w) ∧
      ν < γ ∧ γ < α ∧ κ < ξ ∧ ξ < κp ∧ extCut Es α ν ξ ∈ JE Es γ ∧ w ∈ extCut Es α γ ξ)
    (ZFSet.prod α.toZFSet (ZFSet.prod κp.toZFSet (Es α)))

def CodeAmenable (α : Ordinal.{u}) : Prop := IsAmenable (JE Es α) (extCode Es α)

end Def24

end OMA.S_mo_480308

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

def lexLt (R : ZFSet.{u} → ZFSet.{u} → Prop) (t t' : Fin 12 × ZFSet.{u} × ZFSet.{u}) : Prop :=
  t.1 < t'.1 ∨ (t.1 = t'.1 ∧ (R t.2.1 t'.2.1 ∨ (t.2.1 = t'.2.1 ∧ R t.2.2 t'.2.2)))

def iterLt (A X : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) : ℕ → ZFSet.{u} → ZFSet.{u} → Prop
  | 0 => R
  | n + 1 => fun x y =>
    let L := rudIter A X n
    (x ∈ L ∧ y ∈ L ∧ iterLt A X R n x y) ∨ (x ∈ L ∧ y ∉ L) ∨
    (x ∉ L ∧ y ∉ L ∧ ∃ (i : Fin 12) (a b : ZFSet.{u}), a ∈ L ∧ b ∈ L ∧ godelOp A i a b = x ∧
      ∀ (i' : Fin 12) (a' b' : ZFSet.{u}), a' ∈ L → b' ∈ L → godelOp A i' a' b' = y →
        lexLt (iterLt A X R n) (i, a, b) (i', a', b'))

def rudLt (A X : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}) : Prop :=
  ∃ n, x ∈ rudIter A X n ∧ y ∈ rudIter A X n ∧ iterLt A X R n x y

noncomputable def ltJ (A : ZFSet.{u}) (β : Ordinal.{u}) (x y : ZFSet.{u}) : Prop :=
  ∃ γ : Set.Iio β, rudLt A (insert (JA A γ.1) (JA A γ.1))
    (fun x' y' => (x' ∈ JA A γ.1 ∧ y' ∈ JA A γ.1 ∧ ltJ A γ.1 x' y') ∨ (x' ∈ JA A γ.1 ∧ y' = JA A γ.1)) x y
termination_by β
decreasing_by exact γ.2

noncomputable def trivLen (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) :
    Ordinal.{u} :=
  succCardIn (ultU M E κ lam) (supportNu M E κ lam)

noncomputable def extToZ (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (lam : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => decode z ∈ E ∧ ∃ p, z = ultCode p) (ZFSet.prod (ZFSet.powerset lam.toZFSet) M)

noncomputable def gammaTop (Es : ExtSeq.{u}) (α : Ordinal.{u}) : ZFSet.{u} := by
  classical
  let J := JE Es α
  let E := topExt Es α
  let κ := muTop Es α
  let ν := nuTop Es α
  let ν1 := Ordinal.pred ν
  let F1 := trivCompl J (extRestrict E ν1) κ ν1
  let ν2 := Ordinal.pred (supportNu J (extRestrict E ν1) κ ν1)
  let F2 := trivCompl J (extRestrict E ν2) κ ν2
  let F := if IsTypeZ J F1 κ (trivLen J (extRestrict E ν1) κ ν1) then F2 else F1
  let lF := if IsTypeZ J F1 κ (trivLen J (extRestrict E ν1) κ ν1) then trivLen J (extRestrict E ν2) κ ν2
    else trivLen J (extRestrict E ν1) κ ν1
  exact if PpmTypeIs Es α .typeII then
    (if h : ∃ ξ, topExt Es ξ = F then (Classical.choose h).toZFSet else
      let η := supportNu J F κ lF
      let Jη := JE Es η
      let Eη := topExt Es η
      let κη := critE Eη
      let Fz := extToZ J F lF
      pick fun g => ∃ p : Finset Ordinal.{u} × ZFSet.{u}, g = ZFSet.pair η.toZFSet (ultCode p) ∧
        IsUltRep Jη κη η p ∧ ultClass Jη Eη κη η p = Fz ∧
        ∀ q, IsUltRep Jη κη η q → ultClass Jη Eη κη η q = Fz → q = p ∨ ltJ (seqPred Es η) η (ultCode p) (ultCode q))
  else ∅

noncomputable def tagPred (F μ ν γ : ZFSet.{u}) : ZFSet.{u} :=
  img (ZFSet.pair (num 0)) F ∪ {ZFSet.pair (num 1) μ, ZFSet.pair (num 2) ν, ZFSet.pair (num 3) γ}

noncomputable def restrictCode (Es : ExtSeq.{u}) (α ν : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w => ∃ p : Finset Ordinal.{u} × ZFSet.{u}, w = ultCode p ∧ ∀ o ∈ p.1, o < ν) (Es α)

noncomputable def C0 (Es : ExtSeq.{u}) (α : Ordinal.{u}) : JS.{u} := by
  classical
  exact if Es α = ∅ then ⟨seqPred Es α, tagPred ∅ ∅ ∅ ∅, JE Es α⟩
    else if PpmTypeIs Es α .typeIII then
      ⟨seqPred Es (nuTop Es α), tagPred (restrictCode Es α (nuTop Es α)) (muTop Es α).toZFSet ∅ ∅,
        JE Es (nuTop Es α)⟩
    else ⟨seqPred Es α, tagPred (extCode Es α) (muTop Es α).toZFSet (nuTop Es α).toZFSet (gammaTop Es α),
      JE Es α⟩

noncomputable def rhoP (Es : ExtSeq.{u}) (α : Ordinal.{u}) (n : ℕ) : Ordinal.{u} := (C0 Es α).rhoN n

def IsStdParamP (Es : ExtSeq.{u}) (α : Ordinal.{u}) (n : ℕ) (p : Fin n → Finset Ordinal.{u}) : Prop :=
  (C0 Es α).IsStdParamN n p

def IsSoundP (Es : ExtSeq.{u}) (α : Ordinal.{u}) (n : ℕ) : Prop :=
  (C0 Es α).IsSolidN n ∧ (C0 Es α).IsSoundN n

def IsOmegaSound (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop := ∀ n, IsSoundP Es α n

def IsPremouse (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop := IsPPM Es α ∧ ∀ β < α, IsOmegaSound Es β

noncomputable def ultPred (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u})
    (P : ZFSet.{u}) : ZFSet.{u} :=
  img (collapse (ultCodes M κ lam) (ultMemZ E))
    (ZFSet.sep (fun z => aeE E (decode z).1 fun u => liftApp (decode z).2 (decode z).1 (decode z).1 u ∈ P)
      (ultCodes M κ lam))

noncomputable def ult0JS (M : JS.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : JS.{u} :=
  ⟨ultPred M.X E κ lam M.A, ultPred M.X E κ lam M.D, ultU M.X E κ lam⟩

instance : Nonempty JS.{u} := ⟨⟨∅, ∅, ∅⟩⟩

noncomputable def ultN (M : JS.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) (n : ℕ) :
    JS.{u} :=
  Classical.epsilon fun N : JS.{u} => N.IsSoundN n ∧ ∃ pM pN, M.IsStdParamN n pM ∧ N.IsStdParamN n pN ∧
    N.reductN n pN = ult0JS (M.reductN n pM) E κ lam

def SatJS (M : JS.{u}) {l : ℕ} (φ : FAB l) (xs : Fin l → ZFSet.{u}) : Prop :=
  ∃ h : ∀ i, xs i ∈ M.X, φ.Realize default (fun i => mkAB M.A M.D M.X (xs i) (h i))

def IsSigma1ElemJS (π : ZFSet.{u} → ZFSet.{u}) (M N : JS.{u}) : Prop :=
  (∀ x ∈ M.X, π x ∈ N.X) ∧ ∀ (l : ℕ) (φ : FAB l) (xs : Fin l → ZFSet.{u}), IsSigma1AB φ → (∀ i, xs i ∈ M.X) →
    (SatJS M φ xs ↔ SatJS N φ (π ∘ xs))

def MapsOrd (π : ZFSet.{u} → ZFSet.{u}) (o o' : Ordinal.{u}) : Prop := π o.toZFSet = o'.toZFSet

def IsNEmbedding (π : ZFSet.{u} → ZFSet.{u}) (M N : JS.{u}) (n : ℕ) : Prop :=
  M.IsSolidN n ∧ M.IsSoundN n ∧ N.IsSolidN n ∧ N.IsSoundN n ∧
  (∀ k ≤ n, ∀ pM pN, M.IsStdParamN k pM → N.IsStdParamN k pN →
    IsSigma1ElemJS π (M.reductN k pM) (N.reductN k pN) ∧
    ∀ i : Fin k, ∀ o, o ∈ pM i ↔ ∃ o' ∈ pN i, MapsOrd π o o') ∧
  (∀ i < n, MapsOrd π (M.rhoN i) (N.rhoN i)) ∧
  N.rhoN n = sSup {o' | ∃ o < M.rhoN n, MapsOrd π o o'}

def IsClose (M : JS.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : Prop :=
  ∀ a : Finset Ordinal.{u}, (∀ o ∈ a, o < lam) →
    (∃ (l : ℕ) (φ : FAB (l + 1)) (ps : Fin l → ZFSet.{u}), IsSigma1AB φ ∧ (∀ i, ps i ∈ M.X) ∧
      ∀ x ∈ M.X, ((a, x) ∈ E ↔ SatJS M φ (Fin.snoc ps x))) ∧
    ∀ A ∈ M.X, (∃ f ∈ M.X, ∃ γ ≤ κ, IsOntoSet f γ.toZFSet A) →
      ZFSet.sep (fun x => (a, x) ∈ E) A ∈ M.X

namespace JS

noncomputable def hullZ (M : JS.{u}) (Y : Set ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => z ∈ sigma1Hull M.A M.D M.X Y) M.X

noncomputable def stdWitness (M : JS.{u}) (p : Finset Ordinal.{u}) (ν : Ordinal.{u}) : JS.{u} :=
  let H := M.hullZ ({z | ∃ ξ < ν, z = ξ.toZFSet} ∪ {finZ (p.filter fun o => ν < o)})
  let π := collapse H (· ∈ ·)
  ⟨img π (ZFSet.sep (· ∈ M.A) H), img π (ZFSet.sep (· ∈ M.D) H), collapseSet H (· ∈ ·)⟩

def IsSolid1Std (M : JS.{u}) : Prop :=
  ∀ p, IsStdParam1 M.A M.D M.X p → ∀ ν ∈ p, MemJS (M.stdWitness p ν) M

end JS

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

noncomputable def tup : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | n + 1, us => ZFSet.pair (tup (Fin.init us)) (us (Fin.last n))

noncomputable def prodN : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => {∅}
  | n + 1, Xs => ZFSet.prod (prodN (Fin.init Xs)) (Xs (Fin.last n))

noncomputable def relSet {n : ℕ} (Xs : Fin n → ZFSet.{u}) (P : (Fin n → ZFSet.{u}) → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun t => ∃ us, t = tup us ∧ P us) (prodN Xs)

noncomputable def lastIn {n : ℕ} (j : Fin n) (Xs : Fin n → ZFSet.{u}) (Y : ZFSet.{u}) : ZFSet.{u} :=
  relSet (Fin.snoc (α := fun _ => ZFSet.{u}) Xs Y) fun us => us (Fin.last n) ∈ us j.castSucc

noncomputable def lastNi {n : ℕ} (j : Fin n) (Xs : Fin n → ZFSet.{u}) (Y : ZFSet.{u}) : ZFSet.{u} :=
  relSet (Fin.snoc (α := fun _ => ZFSet.{u}) Xs Y) fun us => us j.castSucc ∈ us (Fin.last n)

abbrev UU := Elts (Set.univ : Set ZFSet.{u})

def toU (z : ZFSet.{u}) : UU.{u} := ⟨z, trivial⟩

def satU {n : ℕ} (φ : F n) (us : Fin n → ZFSet.{u}) : Prop := φ.Realize default (fun i => toU (us i))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

noncomputable def blowSepF (n : ℕ) (S : Finset (Fin n)) : F 2 :=
  ballsK (1 : Fin 2) n (chainF 2 n ⟹ (setEqF (Fin.castAdd n (1 : Fin 2)) (Finset.univ.image (Fin.natAdd 2)) ⟹
    bEx (Fin.castAdd n (0 : Fin 2)) (setEqF (Fin.last (2 + n)) (S.image fun s => (Fin.natAdd 2 s).castSucc))))

noncomputable def imgSepF (n : ℕ) (S : Finset (Fin n)) : F 2 :=
  bEx 0 (ballsK (Fin.last 2) n (chainF 3 n ⟹
    (setEqF (Fin.castAdd n (Fin.last 2)) (Finset.univ.image (Fin.natAdd 3)) ⟹
      setEqF (Fin.castAdd n (1 : Fin 3)) (S.image (Fin.natAdd 3)))))

noncomputable def enumN (v : Finset Ordinal.{u}) {n : ℕ} (h : v.card = n) : Fin n → Ordinal.{u} :=
  fun i => enum v (Fin.cast h.symm i)

section
variable {M : ZFSet.{u}} (hM : IsRudClosed M)
end

def subF : F 2 := bAll 0 (mem (x ⟨2, by omega⟩) (x ⟨1, by omega⟩))

def relF3 : F 3 := bAll 0 (mem (x ⟨3, by omega⟩) (x ⟨1, by omega⟩)) ⊓
  (mem (x 2) (x 0) ⊔ Term.bdEqual (x 2) (x 1))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {W : Set ZFSet.{u}}

noncomputable def sngPairF : F 1 :=
  bEx 0 (bEx ⟨1, by omega⟩ (bEx ⟨0, by omega⟩ (bEx ⟨3, by omega⟩
    (pairF ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ ⊓ setEqF ⟨2, by omega⟩ {⟨4, by omega⟩}))))

noncomputable def thetaF {N : ℕ} (fi wi : Fin N) (n : ℕ) (Sa : Finset (Fin n)) (t : Fin n) : F N :=
  ballsK wi n (chainF N n ⟹ (setEqF (Fin.castAdd n wi) (Finset.univ.image (Fin.natAdd N)) ⟹
    pairAll (Fin.castAdd n fi)
      (setEqF ⟨N + n + 2, by omega⟩ (Sa.image fun s => ⟨N + s.1, by omega⟩) ⟹
        Term.bdEqual (x ⟨N + n + 4, by omega⟩) (x ⟨N + t.1, by omega⟩))))

noncomputable def funcF : F 1 :=
  pairAll 0 (pairAll ⟨0, by omega⟩
    (Term.bdEqual (x ⟨3, by omega⟩) (x ⟨8, by omega⟩) ⟹ Term.bdEqual (x ⟨5, by omega⟩) (x ⟨10, by omega⟩)))

noncomputable def idF : F 1 := pairAll 0 (setEqF ⟨3, by omega⟩ {⟨5, by omega⟩})

def thetaZ (n : ℕ) (Sa : Finset (Fin n)) (t : Fin n) (f w : ZFSet.{u}) : Prop :=
  ∀ ys : Fin n → ZFSet.{u}, (∀ k, ys k ∈ w) → (∀ (i : ℕ) (h : i + 1 < n), ys ⟨i, by omega⟩ ∈ ys ⟨i + 1, h⟩) →
    (∀ z, z ∈ w ↔ ∃ k, z = ys k) →
    ∀ A y : ZFSet.{u}, ZFSet.pair A y ∈ f → (∀ z, z ∈ A ↔ ∃ s ∈ Sa, z = ys s) → y = ys t

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {W : Set ZFSet.{u}}

noncomputable def thetaVF {N : ℕ} (fi wi yi : Fin N) (n : ℕ) (Sa : Finset (Fin n)) : F N :=
  ballsK wi n (chainF N n ⟹ (setEqF (Fin.castAdd n wi) (Finset.univ.image (Fin.natAdd N)) ⟹
    pairAll (Fin.castAdd n fi)
      (setEqF ⟨N + n + 2, by omega⟩ (Sa.image fun s => ⟨N + s.1, by omega⟩) ⟹
        Term.bdEqual (x ⟨N + n + 4, by omega⟩) (x ⟨yi.1, by omega⟩))))

def thetaVZ (n : ℕ) (Sa : Finset (Fin n)) (f w y : ZFSet.{u}) : Prop :=
  ∀ ys : Fin n → ZFSet.{u}, (∀ k, ys k ∈ w) → (∀ (i : ℕ) (h : i + 1 < n), ys ⟨i, by omega⟩ ∈ ys ⟨i + 1, h⟩) →
    (∀ z, z ∈ w ↔ ∃ k, z = ys k) →
    ∀ A y' : ZFSet.{u}, ZFSet.pair A y' ∈ f → (∀ z, z ∈ A ↔ ∃ s ∈ Sa, z = ys s) → y' = y

noncomputable def memPairF {m : ℕ} (q w t : Fin m) : F m := bEx q (pairF (Fin.last m) w.castSucc t.castSucc)

noncomputable def liftGraph (κ : Ordinal.{u}) (c a : Finset Ordinal.{u}) (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∀ w ∈ finSubSet κ c.card, ∀ y ∈ fld f, p = ZFSet.pair w y →
      thetaVZ c.card (Finset.univ.filter fun i => enum c i ∈ a) f w y)
    (ZFSet.prod (finSubSet κ c.card) (fld f))

noncomputable def liftGraphF (n : ℕ) (Sa : Finset (Fin n)) : F 4 :=
  bAll 1 (bAll ⟨2, by omega⟩ (pairF ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ ⟹
    thetaVF ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ n Sa))

noncomputable def combine (VG G D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∀ w ∈ D, ∀ s ∈ ZFSet.prod (fld VG) (fld G), ∀ t ∈ fld VG, ∀ y ∈ fld G,
      p = ZFSet.pair w s → s = ZFSet.pair t y → ZFSet.pair w t ∈ VG ∧ ZFSet.pair w y ∈ G)
    (ZFSet.prod D (ZFSet.prod (fld VG) (fld G)))

noncomputable def combF : F 7 :=
  bAll 2 (bAll ⟨3, by omega⟩ (bAll ⟨4, by omega⟩ (bAll ⟨5, by omega⟩
    (pairF ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟹ (pairF ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟹
      (memPairF ⟨0, by omega⟩ ⟨7, by omega⟩ ⟨9, by omega⟩ ⊓ memPairF ⟨1, by omega⟩ ⟨7, by omega⟩ ⟨10, by omega⟩))))))

noncomputable def vals {n : ℕ} (ps : Fin n → Finset Ordinal.{u} × ZFSet.{u}) (c u : Finset Ordinal.{u}) :
    Fin n → ZFSet.{u} :=
  fun i => liftApp (ps i).2 c (ps i).1 u

noncomputable def valGraph (κ : Ordinal.{u}) (c : Finset Ordinal.{u}) :
    {n : ℕ} → (Fin n → Finset Ordinal.{u} × ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ZFSet.prod (finSubSet κ c.card) {∅}
  | _ + 1, ps => combine (valGraph κ c (Fin.init ps)) (liftGraph κ c (ps (Fin.last _)).1 (ps (Fin.last _)).2)
      (finSubSet κ c.card)

noncomputable def selSet (VG T D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w => ∃ t ∈ fld VG, ZFSet.pair w t ∈ VG ∧ t ∈ T) D

noncomputable def selF : F 4 :=
  bEx 1 (memPairF ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⊓ mem (x ⟨4, by omega⟩) (x ⟨2, by omega⟩))

noncomputable def measSet (κ : Ordinal.{u}) (c : Finset Ordinal.{u}) {n : ℕ}
    (ps : Fin n → Finset Ordinal.{u} × ZFSet.{u}) (φ : F n) : ZFSet.{u} :=
  selSet (valGraph κ c ps) (relSet (fun i => fld (ps i).2) (satU φ)) (finSubSet κ c.card)

def IsWOSet (R X : ZFSet.{u}) : Prop :=
  (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ZFSet.pair a b ∈ R ∨ ZFSet.pair b a ∈ R) ∧
  ∀ S : Set ZFSet.{u}, S.Nonempty → S ⊆ (X : Set ZFSet.{u}) → ∃ m ∈ S, ∀ b ∈ S, ZFSet.pair b m ∉ R

def HasWellOrders (M : ZFSet.{u}) : Prop := ∀ X ∈ M, ∃ R ∈ M, IsWOSet R X

noncomputable def witGraph (VG Q Wo D U : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∀ w ∈ D, ∀ y ∈ U, p = ZFSet.pair w y → ∃ t ∈ fld VG, ZFSet.pair w t ∈ VG ∧
      ((ZFSet.pair t y ∈ Q ∧ ∀ y' ∈ U, ZFSet.pair t y' ∈ Q → ZFSet.pair y' y ∉ Wo) ∨
        (y = ∅ ∧ ∀ y' ∈ U, ZFSet.pair t y' ∉ Q)))
    (ZFSet.prod D U)

noncomputable def witF : F 7 :=
  bAll 4 (bAll ⟨5, by omega⟩ (pairF ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟹
    bEx ⟨1, by omega⟩ (memPairF ⟨0, by omega⟩ ⟨7, by omega⟩ ⟨9, by omega⟩ ⊓
      ((memPairF ⟨2, by omega⟩ ⟨9, by omega⟩ ⟨8, by omega⟩ ⊓
          bAll ⟨5, by omega⟩ (memPairF ⟨2, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟹
            (memPairF ⟨3, by omega⟩ ⟨10, by omega⟩ ⟨8, by omega⟩ ⟹ ⊥))) ⊔
        (bAll ⟨8, by omega⟩ ⊥ ⊓
          bAll ⟨5, by omega⟩ (memPairF ⟨2, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟹ ⊥))))))

def extF : F 2 :=
  (bAll 0 (mem (x ⟨2, by omega⟩) (x ⟨1, by omega⟩)) ⊓ bAll 1 (mem (x ⟨2, by omega⟩) (x ⟨0, by omega⟩))) ⟹
    Term.bdEqual (x 0) (x 1)

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

inductive D0 : ((ℕ → ZFSet.{u}) → Prop) → Prop
  | mem (i j : ℕ) : D0 (fun e => e i ∈ e j)
  | eq (i j : ℕ) : D0 (fun e => e i = e j)
  | fls : D0 (fun _ => False)
  | imp {P Q : (ℕ → ZFSet.{u}) → Prop} : D0 P → D0 Q → D0 (fun e => P e → Q e)
  | ball {P : (ℕ → ZFSet.{u}) → Prop} (k n : ℕ) : D0 P → D0 (fun e => ∀ y ∈ e k, P (Function.update e n y))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

variable {M : ZFSet.{u}}

noncomputable def fibSet (X : ZFSet.{u}) : ZFSet.{u} :=
  img (fiber (ZFSet.sep (fun q => ∃ x y w, q = triple x y w ∧ w ∈ fiber x y)
    (ZFSet.prod (ZFSet.prod X (ZFSet.sUnion X)) (fld (ZFSet.sUnion X))))) (ZFSet.prod X (ZFSet.sUnion X))

noncomputable def opBound (X : ZFSet.{u}) : Fin 12 → ZFSet.{u}
  | 0 => X
  | 1 => ZFSet.prod (ZFSet.sUnion X) (ZFSet.sUnion X)
  | 2 => ZFSet.prod (ZFSet.sUnion X) (ZFSet.sUnion X)
  | 3 => ZFSet.sUnion X
  | 4 => ZFSet.sUnion X
  | 5 => ZFSet.sUnion (ZFSet.sUnion X)
  | 6 => fld (ZFSet.sUnion X)
  | 7 => ZFSet.prod (fld (ZFSet.sUnion X)) (fld (ZFSet.sUnion X))
  | 8 => ZFSet.prod (ZFSet.prod (tfld (ZFSet.sUnion X)) (tfld (ZFSet.sUnion X))) (tfld (ZFSet.sUnion X))
  | 9 => ZFSet.prod (ZFSet.prod (tfld (ZFSet.sUnion X)) (tfld (ZFSet.sUnion X))) (tfld (ZFSet.sUnion X))
  | 10 => ZFSet.sUnion X
  | 11 => fibSet X

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Order

noncomputable def Sx (A X : ZFSet.{u}) : ZFSet.{u} := rudStep A (insert X X)

noncomputable def Sq (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => Sx A (Sq A a)
termination_by o
decreasing_by exact a.2

variable {A : ZFSet.{u}}

noncomputable def ext1 (X R : ZFSet.{u}) : ZFSet.{u} := R ∪ ZFSet.prod X {X}

def LexLt (R : ZFSet.{u}) (c c' : Fin 12 × ZFSet.{u} × ZFSet.{u}) : Prop :=
  c.1 < c'.1 ∨ (c.1 = c'.1 ∧ (ZFSet.pair c.2.1 c'.2.1 ∈ R ∨ (c.2.1 = c'.2.1 ∧ ZFSet.pair c.2.2 c'.2.2 ∈ R)))

def IsCode (A Y x : ZFSet.{u}) (c : Fin 12 × ZFSet.{u} × ZFSet.{u}) : Prop :=
  c.2.1 ∈ Y ∧ c.2.2 ∈ Y ∧ x = godelOp A c.1 c.2.1 c.2.2

def CodeLt (A Y R x y : ZFSet.{u}) : Prop :=
  ∃ c, IsCode A Y x c ∧ ∀ c', IsCode A Y y c' → LexLt R c c'

def BLt (A Y R x y : ZFSet.{u}) : Prop :=
  (x ∈ Y ∧ y ∈ Y ∧ ZFSet.pair x y ∈ R) ∨ (x ∈ Y ∧ y ∉ Y) ∨ (x ∉ Y ∧ y ∉ Y ∧ CodeLt A Y R x y)

noncomputable def BS (A Y R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ x y, q = ZFSet.pair x y ∧ BLt A Y R x y) (ZFSet.prod (rudStep A Y) (rudStep A Y))

noncomputable def B1 (A X R : ZFSet.{u}) : ZFSet.{u} := BS A (insert X X) (ext1 X R)

noncomputable def Wq (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => B1 A (Sq A a) (Wq A a)
termination_by o
decreasing_by exact a.2

def WGood (A : ZFSet.{u}) (o : Ordinal.{u}) : Prop :=
  IsWOSet (Wq A o) (Sq A o) ∧ Wq A o ⊆ ZFSet.prod (Sq A o) (Sq A o)

def WCoh (A : ZFSet.{u}) (o : Ordinal.{u}) : Prop :=
  ∀ b < o, ∀ x y, y ∈ Sq A (succ b) → (ZFSet.pair x y ∈ Wq A o ↔ ZFSet.pair x y ∈ B1 A (Sq A b) (Wq A b))

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function Order Ordinal

def Clause (p C y w : ZFSet.{u}) : Prop :=
  (y = ∅ ∧ w = ∅) ∨
  (∃ y' w', ZFSet.pair y' w' ∈ C ∧ (y = Sx p y' ∧ w = B1 p y' w')) ∨
  ((∃ v ∈ y, True) ∧ (∀ v ∈ y, ∃ y' w', ZFSet.pair y' w' ∈ C ∧ (y' ∈ y ∧ v ∈ y')) ∧
    (∀ y' w', ZFSet.pair y' w' ∈ C → y' ∈ y → y' ⊆ y ∧ w' ⊆ w) ∧
    (∀ q ∈ w, ∃ y' w', ZFSet.pair y' w' ∈ C ∧ (y' ∈ y ∧ q ∈ w')))

def Valid (p C : ZFSet.{u}) : Prop := ∀ y w, ZFSet.pair y w ∈ C → Clause p C y w

variable {A : ZFSet.{u}}

noncomputable def certZ (A : ZFSet.{u}) (δ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio (succ δ) => ({ZFSet.pair (Sq A a) (Wq A a)} : ZFSet.{u})

noncomputable def env3 (a b c : ZFSet.{u}) : ℕ → ZFSet.{u} := update (update (fun _ => a) 1 b) 2 c

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u v

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Function

inductive Fm : Type
  | mem : ℕ → ℕ → Fm
  | eq : ℕ → ℕ → Fm
  | fls : Fm
  | imp : Fm → Fm → Fm
  | all : ℕ → Fm → Fm

namespace Fm

variable {N : Type v} [Lset.Structure N]

def sat : Fm → (ℕ → N) → Prop
  | mem i j, e => RelMap memSym ![e i, e j]
  | eq i j, e => e i = e j
  | fls, _ => False
  | imp a b, e => sat a e → sat b e
  | all n a, e => ∀ y, sat a (update e n y)

def toF : Fm → (K : ℕ) → (ℕ → Fin K) → F K
  | mem i j, _, ρ => OMA.S_mo_480308.mem (x (ρ i)) (x (ρ j))
  | eq i j, _, ρ => Term.bdEqual (x (ρ i)) (x (ρ j))
  | fls, _, _ => BoundedFormula.falsum
  | imp a b, K, ρ => (a.toF K ρ).imp (b.toF K ρ)
  | all n a, K, ρ => ∀' (a.toF (K + 1) (fun i => if i = n then Fin.last K else (ρ i).castSucc))

def sentence (a : Fm) : Lset.Sentence := ∀' (a.toF 1 (fun _ => 0))

def neg (a : Fm) : Fm := imp a fls
def tru : Fm := imp fls fls
def and (a b : Fm) : Fm := neg (imp a (neg b))
def or (a b : Fm) : Fm := imp (neg a) b
def iff (a b : Fm) : Fm := and (imp a b) (imp b a)
def ex (n : ℕ) (a : Fm) : Fm := neg (all n (neg a))
def ball (k n : ℕ) (a : Fm) : Fm := all n (imp (mem n k) a)
def bex (k n : ℕ) (a : Fm) : Fm := ex n (and (mem n k) a)
def nmem (i j : ℕ) : Fm := neg (mem i j)

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def isEmptyF (z f : ℕ) : Fm := all f (nmem f z)

def subF (a b f : ℕ) : Fm := ball a f (mem f b)

def pair2F (z a b f : ℕ) : Fm :=
  and (mem a z) (and (mem b z) (ball z f (or (eq f a) (eq f b))))

def pairF (z a b f : ℕ) : Fm :=
  ex f (ex (f + 1) (and (pair2F f a a (f + 2)) (and (pair2F (f + 1) a b (f + 2))
    (and (mem f z) (and (mem (f + 1) z) (ball z (f + 2) (or (eq (f + 2) f) (eq (f + 2) (f + 1)))))))))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function FirstOrder FirstOrder.Language

namespace Fm

def succOfF (s z f : ℕ) : Fm := all f (iff (mem f s) (or (mem f z) (eq f z)))

def zeroOrSuccF (s f : ℕ) : Fm := or (isEmptyF s f) (bex s f (succOfF s f (f + 1)))

def natF (v f : ℕ) : Fm :=
  and (ball v f (ball f (f + 1) (mem (f + 1) v)))
    (and (ball v f (ball v (f + 1) (or (mem f (f + 1)) (or (eq f (f + 1)) (mem (f + 1) f)))))
      (and (zeroOrSuccF v f) (ball v f (zeroOrSuccF f (f + 1)))))

def ZOS (a : ZFSet.{u}) : Prop := a = ∅ ∨ ∃ z ∈ a, a = insert z z

def NatP (a : ZFSet.{u}) : Prop :=
  (∀ y ∈ a, ∀ z ∈ y, z ∈ a) ∧ (∀ y ∈ a, ∀ z ∈ a, y ∈ z ∨ y = z ∨ z ∈ y) ∧ ZOS a ∧ ∀ y ∈ a, ZOS y

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def omegaF (z f : ℕ) : Fm := and (ball z f (natF f (f + 1))) (all f (imp (natF f (f + 1)) (mem f z)))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def transF (x f : ℕ) : Fm := ball x f (ball f (f + 1) (mem (f + 1) x))

def ordF (x f : ℕ) : Fm := and (transF x f) (ball x f (transF f (f + 1)))

def pairMemF (a b r f : ℕ) : Fm := bex r f (pairF f a b (f + 1))

def isFunF (r f : ℕ) : Fm :=
  and (ball r f (ex (f + 1) (ex (f + 2) (pairF f (f + 1) (f + 2) (f + 3)))))
    (all f (all (f + 1) (all (f + 2) (imp (pairMemF f (f + 1) r (f + 3))
      (imp (pairMemF f (f + 2) r (f + 3)) (eq (f + 1) (f + 2)))))))

def IsFunZ (R : ZFSet.{u}) : Prop :=
  (∀ p ∈ R, ∃ a b, p = ZFSet.pair a b) ∧ ∀ a b c, ZFSet.pair a b ∈ R → ZFSet.pair a c ∈ R → b = c

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def numF (z : ℕ) : ℕ → ℕ → Fm
  | 0, f => isEmptyF z f
  | k + 1, f => ex f (and (numF f k (f + 1)) (succOfF z f (f + 1)))

noncomputable def codeZ : Fm → ZFSet.{u}
  | mem i j => ZFSet.pair (num 0) (ZFSet.pair (num i) (num j))
  | eq i j => ZFSet.pair (num 1) (ZFSet.pair (num i) (num j))
  | fls => ZFSet.pair (num 2) ∅
  | imp a b => ZFSet.pair (num 3) (ZFSet.pair (codeZ a) (codeZ b))
  | all n a => ZFSet.pair (num 4) (ZFSet.pair (num n) (codeZ a))

def tagF (c k p f : ℕ) : Fm := ex f (and (numF f k (f + 1)) (pairF c f p (f + 1)))

def tag2F (c k a b f : ℕ) : Fm := ex f (and (pairF f a b (f + 1)) (tagF c k f (f + 1)))

def closedF (S w f : ℕ) : Fm :=
  and (ball w f (ball w (f + 1) (and (ex (f + 2) (and (tag2F (f + 2) 0 f (f + 1) (f + 3)) (mem (f + 2) S)))
      (ex (f + 2) (and (tag2F (f + 2) 1 f (f + 1) (f + 3)) (mem (f + 2) S))))))
    (and (ex f (and (isEmptyF f (f + 1)) (ex (f + 1) (and (tagF (f + 1) 2 f (f + 2)) (mem (f + 1) S)))))
      (and (ball S f (ball S (f + 1) (ex (f + 2) (and (tag2F (f + 2) 3 f (f + 1) (f + 3)) (mem (f + 2) S)))))
        (ball w f (ball S (f + 1) (ex (f + 2) (and (tag2F (f + 2) 4 f (f + 1) (f + 3)) (mem (f + 2) S)))))))

def ClosedZ (S : ZFSet.{u}) : Prop :=
  (∀ i ∈ omegaSet.{u}, ∀ j ∈ omegaSet.{u}, ZFSet.pair (num 0) (ZFSet.pair i j) ∈ S ∧
      ZFSet.pair (num 1) (ZFSet.pair i j) ∈ S) ∧
    ZFSet.pair (num 2) ∅ ∈ S ∧
    (∀ a ∈ S, ∀ b ∈ S, ZFSet.pair (num 3) (ZFSet.pair a b) ∈ S) ∧
    (∀ n ∈ omegaSet.{u}, ∀ a ∈ S, ZFSet.pair (num 4) (ZFSet.pair n a) ∈ S)

def fmlF (c w f : ℕ) : Fm := all f (imp (closedF f w (f + 1)) (mem c f))

noncomputable def fmlSet : ZFSet.{u} := ZFSet.range (fun a : Fm => codeZ.{u} a)

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def AsgZ (M s : ZFSet.{u}) : Prop :=
  (∀ p ∈ s, ∃ n ∈ omegaSet.{u}, ∃ y ∈ M, p = ZFSet.pair n y) ∧
    (∀ n ∈ omegaSet.{u}, ∃ y ∈ M, ZFSet.pair n y ∈ s) ∧
    ∀ n y y', ZFSet.pair n y ∈ s → ZFSet.pair n y' ∈ s → y = y'

def UpdZ (s' s n y : ZFSet.{u}) : Prop :=
  ∀ k ∈ omegaSet.{u}, ∀ v, ZFSet.pair k v ∈ s' ↔ (k = n ∧ v = y) ∨ (k ≠ n ∧ ZFSet.pair k v ∈ s)

def ValMemZ (s i j : ZFSet.{u}) : Prop := ∃ a b, ZFSet.pair i a ∈ s ∧ ZFSet.pair j b ∈ s ∧ a ∈ b

def ValEqZ (s i j : ZFSet.{u}) : Prop := ∃ a, ZFSet.pair i a ∈ s ∧ ZFSet.pair j a ∈ s

def ClauseZ (M T c s : ZFSet.{u}) : Prop :=
  (∃ i j, c = ZFSet.pair (num 0) (ZFSet.pair i j) ∧ ValMemZ s i j) ∨
  (∃ i j, c = ZFSet.pair (num 1) (ZFSet.pair i j) ∧ ValEqZ s i j) ∨
  (∃ a b, c = ZFSet.pair (num 3) (ZFSet.pair a b) ∧ (ZFSet.pair a s ∈ T → ZFSet.pair b s ∈ T)) ∨
  (∃ n a, c = ZFSet.pair (num 4) (ZFSet.pair n a) ∧
    ∀ y ∈ M, ∀ s', AsgZ M s' → UpdZ s' s n y → ZFSet.pair a s' ∈ T)

def SatRelZ (M T : ZFSet.{u}) : Prop :=
  ∀ c ∈ fmlSet.{u}, ∀ s, AsgZ M s → (ZFSet.pair c s ∈ T ↔ ClauseZ M T c s)

def SatZ (M c s : ZFSet.{u}) : Prop := ∃ T, SatRelZ M T ∧ ZFSet.pair c s ∈ T

def asgF (M s w f : ℕ) : Fm :=
  and (ball s f (bex w (f + 1) (bex M (f + 2) (pairF f (f + 1) (f + 2) (f + 3)))))
    (and (ball w f (bex M (f + 1) (pairMemF f (f + 1) s (f + 2))))
      (all f (all (f + 1) (all (f + 2) (imp (pairMemF f (f + 1) s (f + 3))
        (imp (pairMemF f (f + 2) s (f + 3)) (eq (f + 1) (f + 2))))))))

def updF (s' s n y w f : ℕ) : Fm :=
  ball w f (all (f + 1) (iff (pairMemF f (f + 1) s' (f + 2))
    (or (and (eq f n) (eq (f + 1) y)) (and (neg (eq f n)) (pairMemF f (f + 1) s (f + 2))))))

def valMemF (s i j f : ℕ) : Fm :=
  ex f (ex (f + 1) (and (pairMemF i f s (f + 2)) (and (pairMemF j (f + 1) s (f + 2)) (mem f (f + 1)))))

def valEqF (s i j f : ℕ) : Fm := ex f (and (pairMemF i f s (f + 1)) (pairMemF j f s (f + 1)))

def clauseF (M T c s w f : ℕ) : Fm :=
  or (ex f (ex (f + 1) (and (tag2F c 0 f (f + 1) (f + 2)) (valMemF s f (f + 1) (f + 2)))))
  (or (ex f (ex (f + 1) (and (tag2F c 1 f (f + 1) (f + 2)) (valEqF s f (f + 1) (f + 2)))))
  (or (ex f (ex (f + 1) (and (tag2F c 3 f (f + 1) (f + 2))
      (imp (pairMemF f s T (f + 2)) (pairMemF (f + 1) s T (f + 2))))))
    (ex f (ex (f + 1) (and (tag2F c 4 f (f + 1) (f + 2))
      (ball M (f + 2) (all (f + 3) (imp (asgF M (f + 3) w (f + 4))
        (imp (updF (f + 3) s f (f + 2) w (f + 4)) (pairMemF (f + 1) (f + 3) T (f + 4)))))))))))

def satRelF (M T w f : ℕ) : Fm :=
  all f (imp (fmlF f w (f + 1)) (all (f + 1) (imp (asgF M (f + 1) w (f + 2))
    (iff (pairMemF f (f + 1) T (f + 2)) (clauseF M T f (f + 1) w (f + 2))))))

def satF (M c s w f : ℕ) : Fm := ex f (and (satRelF M f w (f + 1)) (pairMemF c s f (f + 1)))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

variable {M : ZFSet.{u}}

noncomputable def valZ (s : ZFSet.{u}) (i : ℕ) : ZFSet.{u} :=
  Classical.epsilon (fun y => ZFSet.pair (num i) y ∈ s)

def OneStep (M T : ZFSet.{u}) : Fm → ZFSet.{u} → Prop
  | mem i j, s => valZ s i ∈ valZ s j
  | eq i j, s => valZ s i = valZ s j
  | fls, _ => False
  | imp a b, s => ZFSet.pair (codeZ a) s ∈ T → ZFSet.pair (codeZ b) s ∈ T
  | all n a, s => ∀ y ∈ M, ∀ s', AsgZ M s' → UpdZ s' s (num n) y → ZFSet.pair (codeZ a) s' ∈ T

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

inductive Src
  | lit : ℕ → Src
  | lvl : ℕ → Src

inductive CT
  | mem : Src → Src → CT
  | eq : Src → Src → CT
  | fls : CT
  | imp : CT → CT → CT
  | all : Src → CT → CT
  | hole : ℕ → CT

def Src.val (ρ : ℕ → ℕ) : Src → ℕ
  | lit n => n
  | lvl k => ρ k

def CT.toFm (ρ : ℕ → ℕ) (H : ℕ → Fm) : CT → Fm
  | mem a b => Fm.mem (a.val ρ) (b.val ρ)
  | eq a b => Fm.eq (a.val ρ) (b.val ρ)
  | fls => Fm.fls
  | imp a b => Fm.imp (a.toFm ρ H) (b.toFm ρ H)
  | all n a => Fm.all (n.val ρ) (a.toFm ρ H)
  | hole k => H k

def Src.Ok (e : ℕ → ZFSet.{u}) (ρ : ℕ → ℕ) (f : ℕ) : Src → Prop
  | lit _ => True
  | lvl k => k < f ∧ e k = num (ρ k)

def CT.Ok (e : ℕ → ZFSet.{u}) (ρ : ℕ → ℕ) (H : ℕ → Fm) (f : ℕ) : CT → Prop
  | mem a b => a.Ok e ρ f ∧ b.Ok e ρ f
  | eq a b => a.Ok e ρ f ∧ b.Ok e ρ f
  | fls => True
  | imp a b => a.Ok e ρ H f ∧ b.Ok e ρ H f
  | all n a => n.Ok e ρ f ∧ a.Ok e ρ H f
  | hole k => k < f ∧ e k = codeZ (H k)

def srcF (z : ℕ) : Src → ℕ → Fm
  | Src.lit n, f => numF z n f
  | Src.lvl k, _ => eq z k

def ctF : CT → ℕ → ℕ → Fm
  | CT.mem a b, z, f => ex f (ex (f + 1) (and (srcF f a (f + 2)) (and (srcF (f + 1) b (f + 2))
      (tag2F z 0 f (f + 1) (f + 2)))))
  | CT.eq a b, z, f => ex f (ex (f + 1) (and (srcF f a (f + 2)) (and (srcF (f + 1) b (f + 2))
      (tag2F z 1 f (f + 1) (f + 2)))))
  | CT.fls, z, f => ex f (and (isEmptyF f (f + 1)) (tagF z 2 f (f + 1)))
  | CT.imp a b, z, f => ex f (ex (f + 1) (and (ctF a f (f + 2)) (and (ctF b (f + 1) (f + 2))
      (tag2F z 3 f (f + 1) (f + 2)))))
  | CT.all n a, z, f => ex f (ex (f + 1) (and (srcF f n (f + 2)) (and (ctF a (f + 1) (f + 2))
      (tag2F z 4 f (f + 1) (f + 2)))))
  | CT.hole k, z, _ => eq z k

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

namespace CT

def L (n : ℕ) : Src := Src.lit n
def neg (a : CT) : CT := imp a fls
def and (a b : CT) : CT := neg (imp a (neg b))
def or (a b : CT) : CT := imp (neg a) b
def iff (a b : CT) : CT := and (imp a b) (imp b a)
def ex (n : Src) (a : CT) : CT := neg (all n (neg a))
def m (a b : ℕ) : CT := mem (L a) (L b)
def q (a b : ℕ) : CT := eq (L a) (L b)
def A (n : ℕ) (a : CT) : CT := all (L n) a
def E (n : ℕ) (a : CT) : CT := ex (L n) a
def ball (x n : ℕ) (a : CT) : CT := A n (imp (m n x) a)
def bex (x n : ℕ) (a : CT) : CT := E n (and (m n x) a)
def sing (s a f : ℕ) : CT := A f (iff (m f s) (q f a))
def dbl (s a b f : ℕ) : CT := A f (iff (m f s) (or (q f a) (q f b)))
def isPair (p a b f : ℕ) : CT :=
  E f (E (f + 1) (and (sing f a (f + 2)) (and (dbl (f + 1) a b (f + 2))
    (A (f + 2) (iff (m (f + 2) p) (or (q (f + 2) f) (q (f + 2) (f + 1))))))))
def pm (a b r f : ℕ) : CT := E f (and (m f r) (isPair f a b (f + 1)))

def extC : CT := A 0 (A 1 (imp (A 2 (iff (m 2 0) (m 2 1))) (q 0 1)))
def foundC : CT := A 0 (imp (E 1 (m 1 0)) (E 1 (and (m 1 0) (A 2 (imp (m 2 1) (neg (m 2 0)))))))
def pairC : CT := A 0 (A 1 (E 2 (and (m 0 2) (m 1 2))))
def unionC : CT := A 0 (E 1 (A 2 (A 3 (imp (and (m 3 2) (m 2 0)) (m 3 1)))))
def infC : CT := E 0 (and (E 1 (and (m 1 0) (A 2 (neg (m 2 1)))))
  (A 1 (imp (m 1 0) (E 2 (and (m 2 0) (A 3 (iff (m 3 2) (or (m 3 1) (q 3 1)))))))))
def sgl (w a l : ℕ) : CT := A l (iff (m l w) (q l a))
def dbl2 (w a b l : ℕ) : CT := A l (iff (m l w) (or (q l a) (q l b)))
def isPr (p a b l : ℕ) : CT := A l (iff (m l p) (or (sgl l a (l + 1)) (dbl2 l a b (l + 1))))
def inR (r a b l : ℕ) : CT := E l (and (m l r) (isPr l a b (l + 1)))
def woC : CT := A 0 (E 1 (and (and (and
  (A 2 (imp (m 2 0) (neg (inR 1 2 2 3))))
  (A 2 (imp (m 2 0) (A 3 (imp (m 3 0) (A 4 (imp (m 4 0)
    (imp (and (inR 1 2 3 5) (inR 1 3 4 5)) (inR 1 2 4 5)))))))))
  (A 2 (imp (m 2 0) (A 3 (imp (m 3 0) (imp (neg (q 2 3)) (or (inR 1 2 3 4) (inR 1 3 2 4))))))))
  (A 2 (imp (and (A 3 (imp (m 3 2) (m 3 0))) (E 3 (m 3 2)))
    (E 3 (and (m 3 2) (A 4 (imp (m 4 2) (neg (inR 1 4 3 5))))))))))

def sepC (z y x h : ℕ) : CT :=
  all (Src.lvl z) (ex (Src.lvl y) (all (Src.lvl x) (iff (mem (Src.lvl x) (Src.lvl y))
    (and (mem (Src.lvl x) (Src.lvl z)) (hole h)))))

def collC (z y x w h : ℕ) : CT :=
  all (Src.lvl z) (imp (all (Src.lvl x) (imp (mem (Src.lvl x) (Src.lvl z)) (ex (Src.lvl w) (hole h))))
    (ex (Src.lvl y) (all (Src.lvl x) (imp (mem (Src.lvl x) (Src.lvl z))
      (ex (Src.lvl w) (and (mem (Src.lvl w) (Src.lvl y)) (hole h)))))))

end CT

def sepFm (φ : Fm) (z y x : ℕ) : Fm :=
  Fm.all z (Fm.ex y (Fm.all x (Fm.iff (Fm.mem x y) (Fm.and (Fm.mem x z) φ))))

def collFm (φ : Fm) (z y x w : ℕ) : Fm :=
  Fm.all z (Fm.imp (Fm.all x (Fm.imp (Fm.mem x z) (Fm.ex w φ)))
    (Fm.ex y (Fm.all x (Fm.imp (Fm.mem x z) (Fm.ex w (Fm.and (Fm.mem w y) φ))))))

def InTC (v c : ZFSet.{u}) : Prop := ∀ T : ZFSet.{u}, T.IsTransitive → c ⊆ T → v ∈ T

def inTCF (v c f : ℕ) : Fm := all f (imp (and (transF f (f + 1)) (subF c f (f + 1))) (mem v f))

def rho (l : List ℕ) : ℕ → ℕ := fun k => l.getD k 0

def closedAx : List CT := [CT.extC, CT.foundC, CT.pairC, CT.unionC, CT.infC, CT.woC]

def axL : Set Fm :=
  {a | (∃ t ∈ closedAx, a = t.toFm id (fun _ => fls)) ∨
    (∃ φ : Fm, ∃ z y x : ℕ, z ≠ y ∧ z ≠ x ∧ y ≠ x ∧ ¬ InTC (num.{u} y) (codeZ.{u} φ) ∧
      a = sepFm φ z y x) ∨
    (∃ φ : Fm, ∃ z y x w : ℕ, z ≠ y ∧ z ≠ x ∧ z ≠ w ∧ y ≠ x ∧ y ≠ w ∧ x ≠ w ∧
      ¬ InTC (num.{u} y) (codeZ.{u} φ) ∧ a = collFm φ z y x w)}

def IsZFmL (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ ∀ a ∈ axL.{u}, ∀ e : ℕ → Elts (ofSet M), a.sat e

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def Src.isLit : Src → Bool
  | Src.lit _ => true
  | Src.lvl _ => false

def CT.noVar : CT → Bool
  | CT.mem a b => a.isLit && b.isLit
  | CT.eq a b => a.isLit && b.isLit
  | CT.fls => true
  | CT.imp a b => a.noVar && b.noVar
  | CT.all n a => n.isLit && a.noVar
  | CT.hole _ => false

def anyF : List Fm → Fm
  | [] => fls
  | a :: l => or a (anyF l)

def closedAxF (c f : ℕ) : Fm := anyF (closedAx.map fun t => ctF t c f)

def ρ3 (f a b c : ℕ) : ℕ → ℕ := fun k => if k = f then a else if k = f + 1 then b else c
def ρ4 (f a b c d : ℕ) : ℕ → ℕ := fun k => if k = f then a else if k = f + 1 then b else if k = f + 2 then c else d

def sepPartF (c w f : ℕ) : Fm :=
  ex f (ex (f + 1) (ex (f + 2) (ex (f + 3) (and (mem f w) (and (mem (f + 1) w) (and (mem (f + 2) w)
    (and (neg (eq f (f + 1))) (and (neg (eq f (f + 2))) (and (neg (eq (f + 1) (f + 2)))
    (and (fmlF (f + 3) w (f + 4)) (and (neg (inTCF (f + 1) (f + 3) (f + 4)))
      (ctF (CT.sepC f (f + 1) (f + 2) (f + 3)) c (f + 4)))))))))))))

def SepPart (c : ZFSet.{u}) : Prop :=
  ∃ φ : Fm, ∃ z y x : ℕ, z ≠ y ∧ z ≠ x ∧ y ≠ x ∧ ¬ InTC (num.{u} y) (codeZ.{u} φ) ∧ c = codeZ (sepFm φ z y x)

def collPartF (c w f : ℕ) : Fm :=
  ex f (ex (f + 1) (ex (f + 2) (ex (f + 3) (ex (f + 4) (and (mem f w) (and (mem (f + 1) w) (and (mem (f + 2) w)
    (and (mem (f + 3) w) (and (neg (eq f (f + 1))) (and (neg (eq f (f + 2))) (and (neg (eq f (f + 3)))
    (and (neg (eq (f + 1) (f + 2))) (and (neg (eq (f + 1) (f + 3))) (and (neg (eq (f + 2) (f + 3)))
    (and (fmlF (f + 4) w (f + 5)) (and (neg (inTCF (f + 1) (f + 4) (f + 5)))
      (ctF (CT.collC f (f + 1) (f + 2) (f + 3) (f + 4)) c (f + 5))))))))))))))))))

def CollPart (c : ZFSet.{u}) : Prop :=
  ∃ φ : Fm, ∃ z y x w : ℕ, z ≠ y ∧ z ≠ x ∧ z ≠ w ∧ y ≠ x ∧ y ≠ w ∧ x ≠ w ∧
    ¬ InTC (num.{u} y) (codeZ.{u} φ) ∧ c = codeZ (collFm φ z y x w)

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

variable {M : ZFSet.{u}}

def axF (c w f : ℕ) : Fm := or (closedAxF c f) (or (sepPartF c w f) (collPartF c w f))

noncomputable def asgOf (e : ℕ → Elts (ofSet M)) : ZFSet.{u} :=
  ZFSet.range (fun i : ULift.{u} ℕ => ZFSet.pair (num i.down) (e i.down).1)

def zfmF (M w f : ℕ) : Fm :=
  and (transF M f) (all f (imp (axF f w (f + 1)) (all (f + 1) (imp (asgF M (f + 1) w (f + 2))
    (satF M f (f + 1) w (f + 2))))))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def AddZ (a b c : ZFSet.{u}) : Prop :=
  ∃ g, IsFunZ g ∧ ZFSet.pair ∅ a ∈ g ∧
    (∀ i ∈ b, ∀ v, ZFSet.pair i v ∈ g → ZFSet.pair (insert i i) (insert v v) ∈ g) ∧ ZFSet.pair b c ∈ g

def MulZ (a b c : ZFSet.{u}) : Prop :=
  ∃ g, IsFunZ g ∧ ZFSet.pair ∅ ∅ ∈ g ∧
    (∀ i ∈ b, ∀ v, ZFSet.pair i v ∈ g → ∃ w, AddZ v a w ∧ ZFSet.pair (insert i i) w ∈ g) ∧ ZFSet.pair b c ∈ g

noncomputable def graphZ (b : ℕ) (h : ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun i : ULift.{u} (Fin (b + 1)) => ZFSet.pair (num (i.down : ℕ)) (num (h i.down)))

def succPairMemF (i v g f : ℕ) : Fm :=
  ex f (ex (f + 1) (and (succOfF f i (f + 2)) (and (succOfF (f + 1) v (f + 2)) (pairMemF f (f + 1) g (f + 2)))))

def addF (a b c f : ℕ) : Fm :=
  ex f (and (isFunF f (f + 1)) (and (ex (f + 1) (and (isEmptyF (f + 1) (f + 2)) (pairMemF (f + 1) a f (f + 2))))
    (and (ball b (f + 1) (all (f + 2) (imp (pairMemF (f + 1) (f + 2) f (f + 3))
      (succPairMemF (f + 1) (f + 2) f (f + 3))))) (pairMemF b c f (f + 1)))))

def mulStepF (a g f : ℕ) : Fm :=
  all (f + 2) (imp (pairMemF (f + 1) (f + 2) g (f + 3))
    (ex (f + 3) (and (addF (f + 2) a (f + 3) (f + 4))
      (ex (f + 4) (and (succOfF (f + 4) (f + 1) (f + 5)) (pairMemF (f + 4) (f + 3) g (f + 5)))))))

def mulF (a b c f : ℕ) : Fm :=
  ex f (and (isFunF f (f + 1)) (and (ex (f + 1) (and (isEmptyF (f + 1) (f + 2)) (pairMemF (f + 1) (f + 1) f (f + 2))))
    (and (ball b (f + 1) (mulStepF a f f)) (pairMemF b c f (f + 1)))))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

inductive S2 : Type
  | zero : ℕ → S2
  | succ : ℕ → ℕ → S2
  | add : ℕ → ℕ → ℕ → S2
  | mul : ℕ → ℕ → ℕ → S2
  | eq : ℕ → ℕ → S2
  | mem : ℕ → ℕ → S2
  | fls : S2
  | imp : S2 → S2 → S2
  | allN : ℕ → S2 → S2
  | allS : ℕ → S2 → S2

namespace S2

def sat (R : Set (Set ℕ)) : S2 → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | zero i, n, _ => n i = 0
  | succ i j, n, _ => n j = n i + 1
  | add i j k, n, _ => n i + n j = n k
  | mul i j k, n, _ => n i * n j = n k
  | eq i j, n, _ => n i = n j
  | mem i X, n, x => n i ∈ x X
  | fls, _, _ => False
  | imp a b, n, x => sat R a n x → sat R b n x
  | allN k a, n, x => ∀ m : ℕ, sat R a (update n k m) x
  | allS k a, n, x => ∀ X ∈ R, sat R a n (update x k X)

noncomputable def code : S2 → ZFSet.{u}
  | zero i => ZFSet.pair (num 0) (num i)
  | succ i j => ZFSet.pair (num 1) (ZFSet.pair (num i) (num j))
  | add i j k => ZFSet.pair (num 2) (ZFSet.pair (num i) (ZFSet.pair (num j) (num k)))
  | mul i j k => ZFSet.pair (num 3) (ZFSet.pair (num i) (ZFSet.pair (num j) (num k)))
  | eq i j => ZFSet.pair (num 4) (ZFSet.pair (num i) (num j))
  | mem i X => ZFSet.pair (num 5) (ZFSet.pair (num i) (num X))
  | fls => ZFSet.pair (num 6) ∅
  | imp a b => ZFSet.pair (num 7) (ZFSet.pair (code a) (code b))
  | allN k a => ZFSet.pair (num 8) (ZFSet.pair (num k) (code a))
  | allS k a => ZFSet.pair (num 9) (ZFSet.pair (num k) (code a))

noncomputable def fmlSet : ZFSet.{u} := ZFSet.range (fun a : S2 => code.{u} a)

def Clause (R T c sN sS : ZFSet.{u}) : Prop :=
  (∃ i, c = ZFSet.pair (num 0) i ∧ ∃ a, ZFSet.pair i a ∈ sN ∧ a = ∅) ∨
  (∃ i j, c = ZFSet.pair (num 1) (ZFSet.pair i j) ∧
    ∃ a b, ZFSet.pair i a ∈ sN ∧ ZFSet.pair j b ∈ sN ∧ b = insert a a) ∨
  (∃ i j k, c = ZFSet.pair (num 2) (ZFSet.pair i (ZFSet.pair j k)) ∧
    ∃ a b d, ZFSet.pair i a ∈ sN ∧ ZFSet.pair j b ∈ sN ∧ ZFSet.pair k d ∈ sN ∧ AddZ a b d) ∨
  (∃ i j k, c = ZFSet.pair (num 3) (ZFSet.pair i (ZFSet.pair j k)) ∧
    ∃ a b d, ZFSet.pair i a ∈ sN ∧ ZFSet.pair j b ∈ sN ∧ ZFSet.pair k d ∈ sN ∧ MulZ a b d) ∨
  (∃ i j, c = ZFSet.pair (num 4) (ZFSet.pair i j) ∧ ∃ a, ZFSet.pair i a ∈ sN ∧ ZFSet.pair j a ∈ sN) ∨
  (∃ i X, c = ZFSet.pair (num 5) (ZFSet.pair i X) ∧
    ∃ a b, ZFSet.pair i a ∈ sN ∧ ZFSet.pair X b ∈ sS ∧ a ∈ b) ∨
  (∃ a b, c = ZFSet.pair (num 7) (ZFSet.pair a b) ∧
    (ZFSet.pair a (ZFSet.pair sN sS) ∈ T → ZFSet.pair b (ZFSet.pair sN sS) ∈ T)) ∨
  (∃ k a, c = ZFSet.pair (num 8) (ZFSet.pair k a) ∧
    ∀ y ∈ omegaSet.{u}, ∀ s', AsgZ omegaSet.{u} s' → UpdZ s' sN k y → ZFSet.pair a (ZFSet.pair s' sS) ∈ T) ∨
  (∃ k a, c = ZFSet.pair (num 9) (ZFSet.pair k a) ∧
    ∀ y ∈ R, ∀ s', AsgZ R s' → UpdZ s' sS k y → ZFSet.pair a (ZFSet.pair sN s') ∈ T)

def SatRel (R T : ZFSet.{u}) : Prop :=
  ∀ c ∈ fmlSet.{u}, ∀ sN sS, AsgZ omegaSet.{u} sN → AsgZ R sS →
    (ZFSet.pair c (ZFSet.pair sN sS) ∈ T ↔ Clause R T c sN sS)

def Sat (R c sN sS : ZFSet.{u}) : Prop := ∃ T, SatRel R T ∧ ZFSet.pair c (ZFSet.pair sN sS) ∈ T

def realsZ (R : ZFSet.{u}) : Set (Set ℕ) := {X | ∃ x ∈ R, realOf x = X}

noncomputable def natOf (z : ZFSet.{u}) : ℕ := Classical.epsilon (fun n : ℕ => num.{u} n = z)

noncomputable def evN (sN : ZFSet.{u}) : ℕ → ℕ := fun i => natOf (valZ sN i)
noncomputable def evS (sS : ZFSet.{u}) : ℕ → Set ℕ := fun i => realOf (valZ sS i)

def OneStep (R T : ZFSet.{u}) : S2 → ZFSet.{u} → ZFSet.{u} → Prop
  | zero i, sN, _ => evN sN i = 0
  | succ i j, sN, _ => evN sN j = evN sN i + 1
  | add i j k, sN, _ => evN sN i + evN sN j = evN sN k
  | mul i j k, sN, _ => evN sN i * evN sN j = evN sN k
  | eq i j, sN, _ => evN sN i = evN sN j
  | mem i X, sN, sS => evN sN i ∈ evS sS X
  | fls, _, _ => False
  | imp a b, sN, sS => ZFSet.pair (code a) (ZFSet.pair sN sS) ∈ T → ZFSet.pair (code b) (ZFSet.pair sN sS) ∈ T
  | allN k a, sN, sS => ∀ y ∈ omegaSet.{u}, ∀ s', AsgZ omegaSet.{u} s' → UpdZ s' sN (num k) y →
      ZFSet.pair (code a) (ZFSet.pair s' sS) ∈ T
  | allS k a, sN, sS => ∀ y ∈ R, ∀ s', AsgZ R s' → UpdZ s' sS (num k) y →
      ZFSet.pair (code a) (ZFSet.pair sN s') ∈ T

end S2

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

namespace S2

def tag3F (c k a b d f : ℕ) : Fm := ex f (and (pairF f b d (f + 1)) (tag2F c k a f (f + 1)))

def ClosedS (S : ZFSet.{u}) : Prop :=
  (∀ i ∈ omegaSet.{u}, ZFSet.pair (num 0) i ∈ S) ∧
  (∀ i ∈ omegaSet.{u}, ∀ j ∈ omegaSet.{u}, ZFSet.pair (num 1) (ZFSet.pair i j) ∈ S ∧
    ZFSet.pair (num 4) (ZFSet.pair i j) ∈ S ∧ ZFSet.pair (num 5) (ZFSet.pair i j) ∈ S) ∧
  (∀ i ∈ omegaSet.{u}, ∀ j ∈ omegaSet.{u}, ∀ k ∈ omegaSet.{u},
    ZFSet.pair (num 2) (ZFSet.pair i (ZFSet.pair j k)) ∈ S ∧ ZFSet.pair (num 3) (ZFSet.pair i (ZFSet.pair j k)) ∈ S) ∧
  ZFSet.pair (num 6) ∅ ∈ S ∧
  (∀ a ∈ S, ∀ b ∈ S, ZFSet.pair (num 7) (ZFSet.pair a b) ∈ S) ∧
  (∀ k ∈ omegaSet.{u}, ∀ a ∈ S, ZFSet.pair (num 8) (ZFSet.pair k a) ∈ S ∧ ZFSet.pair (num 9) (ZFSet.pair k a) ∈ S)

end S2

def inS (k a b S f : ℕ) : Fm := ex f (and (tag2F f k a b (f + 1)) (mem f S))

def inS3 (k a b d S f : ℕ) : Fm := ex f (and (S2.tag3F f k a b d (f + 1)) (mem f S))

def inS1 (k a S f : ℕ) : Fm := ex f (and (tagF f k a (f + 1)) (mem f S))

def closedSF (S w f : ℕ) : Fm :=
  and (ball w f (inS1 0 f S (f + 1)))
  (and (ball w f (ball w (f + 1) (and (inS 1 f (f + 1) S (f + 2)) (and (inS 4 f (f + 1) S (f + 2))
      (inS 5 f (f + 1) S (f + 2))))))
  (and (ball w f (ball w (f + 1) (ball w (f + 2) (and (inS3 2 f (f + 1) (f + 2) S (f + 3))
      (inS3 3 f (f + 1) (f + 2) S (f + 3))))))
  (and (ex f (and (isEmptyF f (f + 1)) (inS1 6 f S (f + 1))))
  (and (ball S f (ball S (f + 1) (inS 7 f (f + 1) S (f + 2))))
    (ball w f (ball S (f + 1) (and (inS 8 f (f + 1) S (f + 2)) (inS 9 f (f + 1) S (f + 2)))))))))

def fmlSF (c w f : ℕ) : Fm := all f (imp (closedSF f w (f + 1)) (mem c f))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def inT (a sN sS T f : ℕ) : Fm := ex f (and (pairF f sN sS (f + 1)) (pairMemF a f T (f + 1)))

def clauseSF (R T c sN sS w f : ℕ) : Fm :=
  or (ex f (and (tagF c 0 f (f + 1)) (ex (f + 1) (and (pairMemF f (f + 1) sN (f + 2)) (isEmptyF (f + 1) (f + 2))))))
  (or (ex f (ex (f + 1) (and (tag2F c 1 f (f + 1) (f + 2)) (ex (f + 2) (ex (f + 3)
      (and (pairMemF f (f + 2) sN (f + 4)) (and (pairMemF (f + 1) (f + 3) sN (f + 4))
        (succOfF (f + 3) (f + 2) (f + 4)))))))))
  (or (ex f (ex (f + 1) (ex (f + 2) (and (S2.tag3F c 2 f (f + 1) (f + 2) (f + 3)) (ex (f + 3) (ex (f + 4) (ex (f + 5)
      (and (pairMemF f (f + 3) sN (f + 6)) (and (pairMemF (f + 1) (f + 4) sN (f + 6))
        (and (pairMemF (f + 2) (f + 5) sN (f + 6)) (addF (f + 3) (f + 4) (f + 5) (f + 6))))))))))))
  (or (ex f (ex (f + 1) (ex (f + 2) (and (S2.tag3F c 3 f (f + 1) (f + 2) (f + 3)) (ex (f + 3) (ex (f + 4) (ex (f + 5)
      (and (pairMemF f (f + 3) sN (f + 6)) (and (pairMemF (f + 1) (f + 4) sN (f + 6))
        (and (pairMemF (f + 2) (f + 5) sN (f + 6)) (mulF (f + 3) (f + 4) (f + 5) (f + 6))))))))))))
  (or (ex f (ex (f + 1) (and (tag2F c 4 f (f + 1) (f + 2)) (ex (f + 2)
      (and (pairMemF f (f + 2) sN (f + 3)) (pairMemF (f + 1) (f + 2) sN (f + 3)))))))
  (or (ex f (ex (f + 1) (and (tag2F c 5 f (f + 1) (f + 2)) (ex (f + 2) (ex (f + 3)
      (and (pairMemF f (f + 2) sN (f + 4)) (and (pairMemF (f + 1) (f + 3) sS (f + 4)) (mem (f + 2) (f + 3)))))))))
  (or (ex f (ex (f + 1) (and (tag2F c 7 f (f + 1) (f + 2))
      (imp (inT f sN sS T (f + 2)) (inT (f + 1) sN sS T (f + 2))))))
  (or (ex f (ex (f + 1) (and (tag2F c 8 f (f + 1) (f + 2))
      (ball w (f + 2) (all (f + 3) (imp (asgF w (f + 3) w (f + 4))
        (imp (updF (f + 3) sN f (f + 2) w (f + 4)) (inT (f + 1) (f + 3) sS T (f + 4)))))))))
    (ex f (ex (f + 1) (and (tag2F c 9 f (f + 1) (f + 2))
      (ball R (f + 2) (all (f + 3) (imp (asgF R (f + 3) w (f + 4))
        (imp (updF (f + 3) sS f (f + 2) w (f + 4)) (inT (f + 1) sN (f + 3) T (f + 4))))))))))))))))

def satRelSF (R T w f : ℕ) : Fm :=
  all f (imp (fmlSF f w (f + 1)) (all (f + 1) (all (f + 2) (imp (asgF w (f + 1) w (f + 3))
    (imp (asgF R (f + 2) w (f + 3)) (iff (inT f (f + 1) (f + 2) T (f + 3))
      (clauseSF R T f (f + 1) (f + 2) w (f + 3))))))))

def satSF (R c sN sS w f : ℕ) : Fm := ex f (and (satRelSF R f w (f + 1)) (inT c sN sS f (f + 1)))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

namespace S2

def neg (a : S2) : S2 := imp a fls
def exS (k : ℕ) (a : S2) : S2 := neg (allS k (neg a))

def IsArith : S2 → Prop
  | imp a b => IsArith a ∧ IsArith b
  | allN _ a => IsArith a
  | allS _ _ => False
  | _ => True

inductive IsSP : Bool → ℕ → S2 → Prop
  | arith {b : Bool} {n : ℕ} {φ : S2} : IsArith φ → IsSP b n φ
  | ex {n : ℕ} (k : ℕ) {φ : S2} : IsSP false n φ → IsSP true (n + 1) (exS k φ)
  | all {n : ℕ} (k : ℕ) {φ : S2} : IsSP true n φ → IsSP false (n + 1) (allS k φ)

def DeltaS (n : ℕ) (R : Set (Set ℕ)) (r : Set ℕ) : Prop :=
  ∃ φ ψ : S2, IsSP true n φ ∧ IsSP false n ψ ∧
    ∀ (eN : ℕ → ℕ) (eS : ℕ → Set ℕ), (∀ i, eS i ∈ R) →
      (eN 0 ∈ r ↔ φ.sat R eN eS) ∧ (eN 0 ∈ r ↔ ψ.sat R eN eS)

def ArithClosed (S : ZFSet.{u}) : Prop :=
  (∀ i ∈ omegaSet.{u}, ZFSet.pair (num 0) i ∈ S) ∧
  (∀ i ∈ omegaSet.{u}, ∀ j ∈ omegaSet.{u}, ZFSet.pair (num 1) (ZFSet.pair i j) ∈ S ∧
    ZFSet.pair (num 4) (ZFSet.pair i j) ∈ S ∧ ZFSet.pair (num 5) (ZFSet.pair i j) ∈ S) ∧
  (∀ i ∈ omegaSet.{u}, ∀ j ∈ omegaSet.{u}, ∀ k ∈ omegaSet.{u},
    ZFSet.pair (num 2) (ZFSet.pair i (ZFSet.pair j k)) ∈ S ∧ ZFSet.pair (num 3) (ZFSet.pair i (ZFSet.pair j k)) ∈ S) ∧
  ZFSet.pair (num 6) ∅ ∈ S ∧
  (∀ a ∈ S, ∀ b ∈ S, ZFSet.pair (num 7) (ZFSet.pair a b) ∈ S) ∧
  (∀ k ∈ omegaSet.{u}, ∀ a ∈ S, ZFSet.pair (num 8) (ZFSet.pair k a) ∈ S)

noncomputable def arithSet : ZFSet.{u} := ZFSet.sep (fun c => ∃ a : S2, IsArith a ∧ code a = c) fmlSet.{u}

noncomputable def flsCode : ZFSet.{u} := ZFSet.pair (num 6) ∅

end S2

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def arithClosedF (S w f : ℕ) : Fm :=
  and (ball w f (inS1 0 f S (f + 1)))
  (and (ball w f (ball w (f + 1) (and (inS 1 f (f + 1) S (f + 2)) (and (inS 4 f (f + 1) S (f + 2))
      (inS 5 f (f + 1) S (f + 2))))))
  (and (ball w f (ball w (f + 1) (ball w (f + 2) (and (inS3 2 f (f + 1) (f + 2) S (f + 3))
      (inS3 3 f (f + 1) (f + 2) S (f + 3))))))
  (and (ex f (and (isEmptyF f (f + 1)) (inS1 6 f S (f + 1))))
  (and (ball S f (ball S (f + 1) (inS 7 f (f + 1) S (f + 2))))
    (ball w f (ball S (f + 1) (inS 8 f (f + 1) S (f + 2))))))))

def arithF (c w f : ℕ) : Fm := all f (imp (arithClosedF f w (f + 1)) (mem c f))

def exSCodeF (c k a f : ℕ) : Fm :=
  ex f (and (ex (f + 1) (and (isEmptyF (f + 1) (f + 2)) (tagF f 6 (f + 1) (f + 2))))
    (ex (f + 1) (and (tag2F (f + 1) 7 a f (f + 2)) (ex (f + 2) (and (tag2F (f + 2) 9 k (f + 1) (f + 3))
      (tag2F c 7 (f + 2) f (f + 3)))))))

def spF : Bool → ℕ → ℕ → ℕ → ℕ → Fm
  | _, 0, c, w, f => arithF c w f
  | true, n + 1, c, w, f => or (arithF c w f)
      (bex w f (ex (f + 1) (and (spF false n (f + 1) w (f + 2)) (exSCodeF c f (f + 1) (f + 2)))))
  | false, n + 1, c, w, f => or (arithF c w f)
      (bex w f (ex (f + 1) (and (spF true n (f + 1) w (f + 2)) (tag2F c 9 f (f + 1) (f + 2)))))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def zeroInF (sN r f : ℕ) : Fm :=
  ex f (ex (f + 1) (and (isEmptyF f (f + 2)) (and (pairMemF f (f + 1) sN (f + 2)) (mem (f + 1) r))))

def DeltaZ (r R : ZFSet.{u}) : Prop :=
  ∃ c d, (∃ φ : S2, S2.IsSP true 3 φ ∧ S2.code φ = c) ∧ (∃ ψ : S2, S2.IsSP false 3 ψ ∧ S2.code ψ = d) ∧
    ∀ sN sS, AsgZ omegaSet.{u} sN → AsgZ R sS →
      ((∃ m, ZFSet.pair ∅ m ∈ sN ∧ m ∈ r) ↔ S2.Sat R c sN sS) ∧
      ((∃ m, ZFSet.pair ∅ m ∈ sN ∧ m ∈ r) ↔ S2.Sat R d sN sS)

def deltaF (r R w f : ℕ) : Fm :=
  ex f (ex (f + 1) (and (spF true 3 f w (f + 2)) (and (spF false 3 (f + 1) w (f + 2))
    (all (f + 2) (all (f + 3) (imp (asgF w (f + 2) w (f + 4)) (imp (asgF R (f + 3) w (f + 4))
      (and (iff (zeroInF (f + 2) r (f + 4)) (satSF R f (f + 2) (f + 3) w (f + 4)))
        (iff (zeroInF (f + 2) r (f + 4)) (satSF R (f + 1) (f + 2) (f + 3) w (f + 4)))))))))))

noncomputable def realsSet (M : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun x => x ⊆ omegaSet.{u}) M

def realsOfF (z M w f : ℕ) : Fm := all f (iff (mem f z) (and (mem f M) (subF f w (f + 1))))

def SigmaZ : Prop :=
  ∃ r : ZFSet.{u}, r ⊆ omegaSet.{u} ∧ ∀ M : ZFSet.{u}, IsZFmL M → (∃ z, z ∈ M) → ¬ DeltaZ r (realsSet M)

def sigmaF : Fm :=
  ex 0 (and (omegaF 0 1) (ex 1 (and (subF 1 0 2) (all 2 (imp (zfmF 2 0 3)
    (imp (ex 3 (mem 3 2)) (ex 3 (and (realsOfF 3 2 0 4) (neg (deltaF 1 3 0 4))))))))))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

def VAlphaZ (α z : ZFSet.{u}) : Prop :=
  ∃ g, IsFunZ g ∧ (∀ β ∈ insert α α, ∃ v, ZFSet.pair β v ∈ g) ∧
    (∀ β v, ZFSet.pair β v ∈ g → β ∈ insert α α ∧ ∀ x, x ∈ v ↔ ∃ γ ∈ β, ∃ w, ZFSet.pair γ w ∈ g ∧ x ⊆ w) ∧
    ZFSet.pair α z ∈ g

def FunOnZ (f a b : ZFSet.{u}) : Prop :=
  IsFunZ f ∧ (∀ x ∈ a, ∃ y ∈ b, ZFSet.pair x y ∈ f) ∧ ∀ p ∈ f, ∃ x ∈ a, ∃ y ∈ b, p = ZFSet.pair x y

def CompZ (s' j s : ZFSet.{u}) : Prop := ∀ n y y', ZFSet.pair n y ∈ s → ZFSet.pair y y' ∈ j → ZFSet.pair n y' ∈ s'

def ElemZ (V N j : ZFSet.{u}) : Prop :=
  ∀ c ∈ fmlSet.{u}, ∀ s, AsgZ V s → ∀ s', AsgZ N s' → CompZ s' j s → (SatZ V c s ↔ SatZ N c s')

def WoodinZ (δ : ZFSet.{u}) : Prop :=
  δ.IsOrdinal ∧ ∀ f, FunOnZ f δ δ → ∃ κ ∈ δ, (∀ a ∈ κ, ∀ b, ZFSet.pair a b ∈ f → b ∈ κ) ∧
    ∃ V N j, VAlphaZ (insert δ δ) V ∧ N.IsTransitive ∧ FunOnZ j V N ∧ ElemZ V N j ∧
      (∀ a ∈ κ, ZFSet.pair a a ∈ j) ∧ ZFSet.pair κ κ ∉ j ∧
      ∃ g l W, ZFSet.pair f g ∈ j ∧ ZFSet.pair κ l ∈ g ∧ VAlphaZ l W ∧ W ⊆ N

def valphaF (α z f : ℕ) : Fm :=
  ex f (and (isFunF f (f + 1)) (and (all (f + 1) (imp (or (eq (f + 1) α) (mem (f + 1) α))
      (ex (f + 2) (pairMemF (f + 1) (f + 2) f (f + 3)))))
    (and (all (f + 1) (all (f + 2) (imp (pairMemF (f + 1) (f + 2) f (f + 3))
      (and (or (eq (f + 1) α) (mem (f + 1) α)) (all (f + 3) (iff (mem (f + 3) (f + 2))
        (bex (f + 1) (f + 4) (ex (f + 5) (and (pairMemF (f + 4) (f + 5) f (f + 6)) (subF (f + 3) (f + 5) (f + 6)))))))))))
      (pairMemF α z f (f + 1)))))

def funOnF (g a b f : ℕ) : Fm :=
  and (isFunF g f) (and (ball a f (bex b (f + 1) (pairMemF f (f + 1) g (f + 2))))
    (ball g f (bex a (f + 1) (bex b (f + 2) (pairF f (f + 1) (f + 2) (f + 3))))))

def compF (s' j s f : ℕ) : Fm :=
  all f (all (f + 1) (all (f + 2) (imp (pairMemF f (f + 1) s (f + 3)) (imp (pairMemF (f + 1) (f + 2) j (f + 3))
    (pairMemF f (f + 2) s' (f + 3))))))

def elemF (V N j w f : ℕ) : Fm :=
  all f (imp (fmlF f w (f + 1)) (all (f + 1) (imp (asgF V (f + 1) w (f + 3)) (all (f + 2)
    (imp (asgF N (f + 2) w (f + 3)) (imp (compF (f + 2) j (f + 1) (f + 3))
      (iff (satF V f (f + 1) w (f + 3)) (satF N f (f + 2) w (f + 3)))))))))

def woodinF (δ w f : ℕ) : Fm :=
  and (ordF δ f) (all f (imp (funOnF f δ δ (f + 1)) (bex δ (f + 1)
    (and (ball (f + 1) (f + 2) (all (f + 3) (imp (pairMemF (f + 2) (f + 3) f (f + 4)) (mem (f + 3) (f + 1)))))
    (ex (f + 2) (ex (f + 3) (ex (f + 4) (and (ex (f + 5) (and (succOfF (f + 5) δ (f + 6)) (valphaF (f + 5) (f + 2) (f + 6))))
      (and (transF (f + 3) (f + 5)) (and (funOnF (f + 4) (f + 2) (f + 3) (f + 5)) (and (elemF (f + 2) (f + 3) (f + 4) w (f + 5))
      (and (ball (f + 1) (f + 5) (pairMemF (f + 5) (f + 5) (f + 4) (f + 6)))
      (and (neg (pairMemF (f + 1) (f + 1) (f + 4) (f + 5)))
      (ex (f + 5) (ex (f + 6) (ex (f + 7) (and (pairMemF f (f + 5) (f + 4) (f + 8))
        (and (pairMemF (f + 1) (f + 6) (f + 5) (f + 8)) (and (valphaF (f + 6) (f + 7) (f + 8))
          (subF (f + 7) (f + 3) (f + 8)))))))))))))))))))))

def existsWoodinF : Fm := ex 0 (and (omegaF 0 1) (ex 1 (woodinF 1 0 2)))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language

def Con (T : Lset.Theory) : Prop := ∃ (N : Type) (inst : Lset.Structure N), Nonempty N ∧ @Theory.Model _ N inst T

def sigmaSentence : Lset.Sentence := Fm.sigmaF.sentence

def woodinSentence : Lset.Sentence := Fm.existsWoodinF.sentence

def Part1 : Prop := Con (ZFC ∪ {sigmaSentence}) ↔ Con (ZFC ∪ {woodinSentence})

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open Function

namespace Fm

namespace S2

def ofSOA : {a s : ℕ} → SOA a s → S2
  | _, _, .zero i => zero i
  | _, _, .succ i j => succ i j
  | _, _, .add i j k => add i j k
  | _, _, .mul i j k => mul i j k
  | _, _, .eq i j => eq i j
  | _, _, .mem i X => mem i X
  | _, _, .falsum => fls
  | _, _, .imp φ ψ => imp (ofSOA φ) (ofSOA ψ)
  | a, _, .allN φ => allN a (ofSOA φ)
  | _, s, .allS φ => allS s (ofSOA φ)

def toSOA : {a s : ℕ} → (ℕ → Fin a) → (ℕ → Option (Fin s)) → S2 → SOA a s
  | _, _, cN, _, zero i => .zero (cN i)
  | _, _, cN, _, succ i j => .succ (cN i) (cN j)
  | _, _, cN, _, add i j k => .add (cN i) (cN j) (cN k)
  | _, _, cN, _, mul i j k => .mul (cN i) (cN j) (cN k)
  | _, _, cN, _, eq i j => .eq (cN i) (cN j)
  | _, _, cN, cS, mem i X => match cS X with
    | some Y => .mem (cN i) Y
    | none => .falsum
  | _, _, _, _, fls => .falsum
  | _, _, cN, cS, imp p q => .imp (toSOA cN cS p) (toSOA cN cS q)
  | a, _, cN, cS, allN k p => .allN (toSOA (update (Fin.castSucc ∘ cN) k (Fin.last a)) cS p)
  | _, s, cN, cS, allS k p => .allS (toSOA cN (update (fun j => (cS j).map Fin.castSucc) k (some (Fin.last s))) p)

def envS {s : ℕ} (cS : ℕ → Option (Fin s)) (Xs : Fin s → Set ℕ) (j : ℕ) : Set ℕ :=
  match cS j with
  | some Y => Xs Y
  | none => ∅

def DeltaSOA (n : ℕ) (R : Set (Set ℕ)) (r : Set ℕ) : Prop :=
  ∃ φ ψ : SOA 1 0, IsSigma n φ ∧ IsPi n ψ ∧
    ∀ m : ℕ, (m ∈ r ↔ φ.Sat R ![m] ![]) ∧ (m ∈ r ↔ ψ.Sat R ![m] ![])

end S2

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u v

open FirstOrder FirstOrder.Language Function

namespace Fm

def tv {n : ℕ} : Lset.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.val
  | .func f _ => (show Empty from f).elim

def relF {n l : ℕ} (R : Lset.Relations l) (ts : Fin l → Lset.Term (Empty ⊕ Fin n)) : Fm :=
  match l, (show Rel l from R), ts with
  | _, Rel.mem, ts => mem (tv (ts 0)) (tv (ts 1))

def ofBF : {n : ℕ} → Lset.BoundedFormula Empty n → Fm
  | _, .falsum => fls
  | _, .equal t₁ t₂ => eq (tv t₁) (tv t₂)
  | _, .rel R ts => relF R ts
  | _, .imp φ ψ => imp (ofBF φ) (ofBF ψ)
  | n, .all φ => all n (ofBF φ)

variable {N : Type v} [Lset.Structure N]

def Occ (i : ℕ) : Fm → Prop
  | mem a b => i = a ∨ i = b
  | eq a b => i = a ∨ i = b
  | fls => False
  | imp a b => Occ i a ∨ Occ i b
  | all n a => i = n ∨ Occ i a

def memN (a b : N) : Prop := Structure.RelMap memSym ![a, b]

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language Function

namespace Fm

def relv (v : ℕ) : Fm → Fm
  | mem a b => mem a b
  | eq a b => eq a b
  | fls => fls
  | imp a b => imp (relv v a) (relv v b)
  | all n a => all n (imp (mem n v) (relv v a))

inductive D0 : Fm → Prop
  | mem (a b : ℕ) : D0 (mem a b)
  | eq (a b : ℕ) : D0 (eq a b)
  | fls : D0 fls
  | imp {a b : Fm} : D0 a → D0 b → D0 (imp a b)
  | ball {k n : ℕ} {a : Fm} : k ≠ n → D0 a → D0 (ball k n a)
  | bex {k n : ℕ} {a : Fm} : k ≠ n → D0 a → D0 (bex k n a)

def isPairD (p a b f : ℕ) : Fm :=
  bex p f (bex p (f + 1) (and (pair2F f a a (f + 2)) (and (pair2F (f + 1) a b (f + 2))
    (ball p (f + 2) (or (eq (f + 2) f) (eq (f + 2) (f + 1)))))))

def pairMemD (a b r f : ℕ) : Fm := bex r f (isPairD f a b (f + 1))

def fA1 : Fm := ball 0 3 (bex 1 4 (pairMemD 3 4 2 5))
def fA2 : Fm := ball 0 3 (ball 1 4 (ball 1 5 (imp (pairMemD 3 4 2 6) (imp (pairMemD 3 5 2 6) (eq 4 5)))))
def fA3 : Fm := ball 0 4 (ball 1 5 (imp (pairMemD 4 5 2 8)
  (imp (bex 4 6 (bex 1 7 (and (pairMemD 6 7 2 8) (ball 3 12 (mem 12 7))))) (mem 3 5))))
def fA4 : Fm := ball 0 4 (ball 1 5 (imp (pairMemD 4 5 2 8) (imp (ball 3 12 (mem 12 5)) (mem 3 1))))
def fF1 : Fm := ball 0 3 (bex 0 4 (pairMemD 3 4 1 5))
def fF2 : Fm := ball 1 3 (bex 0 4 (bex 0 5 (isPairD 3 4 5 6)))

end Fm

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open SOA

def IsArithReal (r : Set ℕ) : Prop :=
  ∃ φ : SOA 1 0, φ.IsArith ∧ ∀ m : ℕ, m ∈ r ↔ φ.Sat ∅ ![m] ![]

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language

def codeTermL {n : ℕ} : Lset.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.val
  | .func f _ => (show Empty from f).elim

def codeRelL {n l : ℕ} (R : Lset.Relations l) (ts : Fin l → Lset.Term (Empty ⊕ Fin n)) : ℕ :=
  match l, (show Rel l from R), ts with
  | _, Rel.mem, ts => Nat.pair (codeTermL (ts 0)) (codeTermL (ts 1))

def godelL : {n : ℕ} → Lset.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 5 * Nat.pair (codeTermL t₁) (codeTermL t₂) + 1
  | _, .rel R ts => 5 * codeRelL R ts + 2
  | _, .imp φ ψ => 5 * Nat.pair (godelL φ) (godelL ψ) + 3
  | _, .all φ => 5 * godelL φ + 4

def ThOf (W : Set ZFSet.{u}) : Lset.Theory := {σ | Elts W ⊨ σ}

def IsCE (S : Set ℕ) : Prop := ∃ g : ℕ → Option ℕ, Computable g ∧ ∀ n, n ∈ S ↔ ∃ k, g k = some n

def IsCESubtheory (T : Lset.Theory) (W : Set ZFSet.{u}) : Prop :=
  T ⊆ ThOf W ∧ IsCE {n | ∃ σ ∈ T, godelL σ = n}

end OMA.S_mo_480308

namespace OMA.S_mo_480308

universe u

open FirstOrder FirstOrder.Language

open scoped Classical

def IsFineExtSeqR (Es : ExtSeq.{u}) (δ : Ordinal.{u}) : Prop :=
  (∀ α, δ ≤ α → Es α = ∅) ∧
  ∀ α < δ, IsAcceptableAt (seqPred Es α) α ∧ (α = 0 ∨ Es α = ∅ ∨ ∃ κ, IsGoodTopAt Es α κ)

def IsPPMR (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop :=
  IsFineExtSeqR (fun β => if β ≤ α then Es β else ∅) (Order.succ α)

def IsPremouseOver (r : Set ℕ) (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop :=
  Es 0 = realToSet.{u} r ∧ IsPPMR Es α ∧ ∀ β < α, IsOmegaSound Es β

structure PM where
  Es : ExtSeq.{u}
  ht : Ordinal.{u}

instance : Inhabited PM.{u} := ⟨⟨fun _ => ∅, 0⟩⟩

namespace PM

noncomputable def code (N : PM.{u}) : ZFSet.{u} := ZFSet.pair (seqPred N.Es N.ht) (ZFSet.pair (N.Es N.ht) N.ht.toZFSet)

noncomputable def c0 (N : PM.{u}) : JS.{u} := C0 N.Es N.ht

def seg (N : PM.{u}) (η : Ordinal.{u}) : PM.{u} := ⟨N.Es, η⟩

def top (N : PM.{u}) (γ : Ordinal.{u}) : Set (Finset Ordinal.{u} × ZFSet.{u}) := topExt N.Es γ

noncomputable def crit (N : PM.{u}) (γ : Ordinal.{u}) : Ordinal.{u} := critE (N.top γ)

noncomputable def nu (N : PM.{u}) (γ : Ordinal.{u}) : Ordinal.{u} := nuTop N.Es γ

noncomputable def rho (N : PM.{u}) (n : ℕ) : Ordinal.{u} := rhoP N.Es N.ht n

def IsPM (N : PM.{u}) : Prop := (∃ r, IsPremouseOver r N.Es N.ht) ∧ ∀ β, N.ht < β → N.Es β = ∅

end PM

def DecodesTo (U : JS.{u}) (P : PM.{u}) : Prop := P.IsPM ∧ P.c0 = U

noncomputable def ofC0 (U : JS.{u}) : PM.{u} := Classical.epsilon fun P => DecodesTo U P

noncomputable def stabIdx (N : PM.{u}) : ℕ :=
  if h : ∃ n, ∀ m, n ≤ m → N.rho m = N.rho n then Nat.find h else 0

noncomputable def natDeg (N : PM.{u}) (d : ℕ∞) : ℕ := if d = ⊤ then stabIdx N else d.toNat

noncomputable def degAt (N : PM.{u}) (κ : Ordinal.{u}) (cap : ℕ∞) : ℕ∞ :=
  if h : ∀ n, κ < N.rho n then cap else min cap ((Nat.find (not_forall.1 h) - 1 : ℕ) : ℕ∞)

def UltWF (M : JS.{u}) (F : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) (n : ℕ) : Prop :=
  ∃ p, M.IsStdParamN n p ∧ WellFounded (relIn (ultCodes (M.reductN n p).X κ lam) (ultMemZ F))

noncomputable def ultEmbN (M : JS.{u}) (F : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) (n : ℕ) :
    ZFSet.{u} → ZFSet.{u} :=
  Classical.epsilon fun π => IsNEmbedding π M (ultN M F κ lam n) n ∧
    ∀ p, M.IsStdParamN n p → ∀ x ∈ (M.reductN n p).X, π x = iEZ (M.reductN n p).X F κ lam x

noncomputable def dlCodes (lam : Ordinal.{u}) (I : Set Ordinal.{u}) (X : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio lam => if a.1 ∈ I then ZFSet.prod {a.1.toZFSet} (X a.1) else ∅

def dlRel (I : Set Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → ZFSet.{u} → ZFSet.{u})
    (R : ZFSet.{u} → ZFSet.{u} → Prop) (z w : ZFSet.{u}) : Prop :=
  ∃ ξ x η y, z = ZFSet.pair ξ.toZFSet x ∧ w = ZFSet.pair η.toZFSet y ∧
    ∃ ζ ∈ I, ξ ≤ ζ ∧ η ≤ ζ ∧ R (e ξ ζ x) (e η ζ y)

structure DL where
  lam : Ordinal.{u}
  I : Set Ordinal.{u}
  M : Ordinal.{u} → JS.{u}
  e : Ordinal.{u} → Ordinal.{u} → ZFSet.{u} → ZFSet.{u}

namespace DL

noncomputable def S (D : DL.{u}) : ZFSet.{u} := dlCodes D.lam D.I fun ξ => (D.M ξ).X

def rel (D : DL.{u}) : ZFSet.{u} → ZFSet.{u} → Prop := dlRel D.I D.e (· ∈ ·)

def WF (D : DL.{u}) : Prop := WellFounded (relIn D.S D.rel)

noncomputable def emb (D : DL.{u}) (ξ : Ordinal.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  collapse D.S D.rel (ZFSet.pair ξ.toZFSet x)

noncomputable def predImg (D : DL.{u}) (P : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  img (collapse D.S D.rel) (ZFSet.sep (fun z => ∃ ξ x, z = ZFSet.pair ξ.toZFSet x ∧ x ∈ P ξ) D.S)

noncomputable def lim (D : DL.{u}) : JS.{u} :=
  ⟨D.predImg fun ξ => (D.M ξ).A, D.predImg fun ξ => (D.M ξ).D, collapseSet D.S D.rel⟩

end DL

structure Node where
  M : PM.{u}
  below : Set Ordinal.{u}
  ok : Set Ordinal.{u}
  emb : Ordinal.{u} → ZFSet.{u} → ZFSet.{u}
  deg : ℕ∞
  legal : Prop
  good : Prop

instance : Inhabited Node.{u} := ⟨⟨default, ∅, ∅, fun _ x => x, 0, True, True⟩⟩

def measuresBelow (Mb Ma : PM.{u}) (γ κ η : Ordinal.{u}) : Prop :=
  ∀ x ∈ JE Mb.Es η, x ⊆ κ.toZFSet → x ∈ JE Ma.Es γ

noncomputable def succNode (k : ℕ∞) (α ξ γ : Ordinal.{u}) (P : Ordinal.{u} → Node.{u}) (prevExt : Ordinal.{u} → Ordinal.{u}) :
    Node.{u} :=
  let Ma := (P ξ).M
  let F := Ma.top γ
  let κ := Ma.crit γ
  let β := sInf {β | β ≤ ξ ∧ κ < (P β).M.nu (prevExt β)}
  let Mb := (P β).M
  let η := sSup {η | η ≤ Mb.ht ∧ measuresBelow Mb Ma γ κ η}
  let Ms := Mb.seg η
  let dropHere := η < Mb.ht
  let noDrop := 0 ∈ (P β).ok ∧ ¬ dropHere
  let d := degAt Ms κ (if noDrop then k else ⊤)
  let n := natDeg Ms d
  let U := ultN Ms.c0 F κ γ n
  let ist := ultEmbN Ms.c0 F κ γ n
  { M := ofC0 U
    below := insert β (P β).below
    ok := if dropHere then {α} else insert α (P β).ok
    emb := fun δ x => if δ = α then x else ist ((P β).emb δ x)
    deg := d
    legal := Ma.Es γ ≠ ∅ ∧ 0 < γ ∧ γ ≤ Ma.ht ∧ ∀ ζ < ξ, prevExt ζ < γ
    good := UltWF Ms.c0 F κ γ n ∧ ∃ Q, DecodesTo U Q }

def IsCofBranch (lam : Ordinal.{u}) (b : Set Ordinal.{u}) (P : Ordinal.{u} → Node.{u}) : Prop :=
  b ⊆ Set.Iio lam ∧ (∀ ξ < lam, ∃ β ∈ b, ξ ≤ β) ∧ (∀ β ∈ b, (P β).below ⊆ b) ∧
    ∀ β ∈ b, ∀ β' ∈ b, β = β' ∨ β ∈ (P β').below ∨ β' ∈ (P β).below

noncomputable def limNode (lam : Ordinal.{u}) (b0 : Set Ordinal.{u}) (P : Ordinal.{u} → Node.{u}) : Node.{u} :=
  let b := b0 ∩ Set.Iio lam
  let I := {ξ | ξ ∈ b ∧ ∀ β ∈ b, ξ ≤ β → ξ ∈ (P β).ok}
  let D : DL.{u} := ⟨lam, I, fun ξ => (P ξ).M.c0, fun ξ β => (P β).emb ξ⟩
  { M := ofC0 D.lim
    below := b
    ok := insert lam I
    emb := fun δ x => if δ = lam then x else D.emb δ x
    deg := if h : ∃ d, ∃ ξ ∈ I, ∀ β ∈ I, ξ ≤ β → (P β).deg = d then Classical.choose h else ⊤
    legal := True
    good := IsCofBranch lam b P ∧ I.Nonempty ∧ D.WF ∧ ∃ Q, DecodesTo D.lim Q }

noncomputable def stepNode (M0 : PM.{u}) (k : ℕ∞) (I : Ordinal.{u} → PM.{u} → Ordinal.{u})
    (br : Ordinal.{u} → Set Ordinal.{u}) (α : Ordinal.{u}) (P : Ordinal.{u} → Node.{u}) : Node.{u} :=
  if α = 0 then ⟨M0, ∅, {0}, fun _ x => x, k, True, True⟩
  else if Order.IsSuccLimit α then limNode α (br α) P
  else succNode k α (Ordinal.pred α) (I (Ordinal.pred α) (P (Ordinal.pred α)).M) P fun ζ => I ζ (P ζ).M

noncomputable def treeCore (M0 : PM.{u}) (k : ℕ∞) (I : Ordinal.{u} → PM.{u} → Ordinal.{u})
    (br : Ordinal.{u} → Set Ordinal.{u}) : Ordinal.{u} → Node.{u} :=
  Ordinal.lt_wf.fix fun α IH => stepNode M0 k I br α fun β => if h : β < α then IH β h else default

noncomputable def tree (M0 : PM.{u}) (k : ℕ∞) (ext : Ordinal.{u} → Ordinal.{u}) (br : Ordinal.{u} → Set Ordinal.{u}) :
    Ordinal.{u} → Node.{u} :=
  treeCore M0 k (fun ξ _ => ext ξ) br

def IIWins (M0 : PM.{u}) (k : ℕ∞) (θ : Ordinal.{u}) (ext : Ordinal.{u} → Ordinal.{u}) (br : Ordinal.{u} → Set Ordinal.{u}) :
    Prop :=
  ∀ α < θ, (∀ β ≤ α, (tree M0 k ext br β).legal) → (tree M0 k ext br α).good

noncomputable def ordSetCode (b : Set Ordinal.{u}) (lam : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ o ∈ b, z = o.toZFSet) lam.toZFSet

noncomputable def moveCode (ext : Ordinal.{u} → Ordinal.{u}) (br : Ordinal.{u} → Set Ordinal.{u}) (α : Ordinal.{u}) :
    ZFSet.{u} :=
  if α = 0 then ∅ else if Order.IsSuccLimit α then ordSetCode (br α) α else (ext (Ordinal.pred α)).toZFSet

noncomputable def playCode (θ : Ordinal.{u}) (ext : Ordinal.{u} → Ordinal.{u}) (br : Ordinal.{u} → Set Ordinal.{u}) :
    ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio θ => {ZFSet.pair a.1.toZFSet (moveCode ext br a.1)}

def Follows (Sg : ZFSet.{u}) (θ : Ordinal.{u}) (ext : Ordinal.{u} → Ordinal.{u}) (br : Ordinal.{u} → Set Ordinal.{u}) :
    Prop :=
  ∀ lam < θ, Order.IsSuccLimit lam → ZFSet.pair (playCode lam ext br) (ordSetCode (br lam) lam) ∈ Sg

def IsStrategyIn (W : Set ZFSet.{u}) (M0 : PM.{u}) (k : ℕ∞) (θ : Ordinal.{u}) (Sg : ZFSet.{u}) : Prop :=
  (∀ θ' ≤ θ, ∀ ext br, playCode θ' ext br ∈ W → Follows Sg θ' ext br → IIWins M0 k θ' ext br) ∧
  ∀ lam < θ, Order.IsSuccLimit lam → ∀ ext br, playCode lam ext br ∈ W → Follows Sg lam ext br →
    (∀ β < lam, (tree M0 k ext br β).legal) → ∃ b ⊆ Set.Iio lam, ZFSet.pair (playCode lam ext br) (ordSetCode b lam) ∈ Sg

def IsIterableIn (W : Set ZFSet.{u}) (M0 : PM.{u}) (k : ℕ∞) (θ : Ordinal.{u}) : Prop :=
  ∃ Sg ∈ W, IsStrategyIn W M0 k θ Sg

noncomputable def omega1In (W : Set ZFSet.{u}) : Ordinal.{u} := alephIn W 1

def OneSmall (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ γ ≤ α, 0 < γ → Es γ ≠ ∅ → ¬ Elts (ofSet (JE Es (critE (topExt Es γ)))) ⊨ woodinSentence

def IsM1SharpOver (W : Set ZFSet.{u}) (r : Set ℕ) (N : PM.{u}) : Prop :=
  N.code ∈ W ∧ IsPremouseOver r N.Es N.ht ∧ (∀ β, N.ht < β → N.Es β = ∅) ∧ IsOmegaSound N.Es N.ht ∧
    ¬ OneSmall N.Es N.ht ∧ (∀ β < N.ht, OneSmall N.Es β) ∧ IsIterableIn W N ⊤ (omega1In W)

def M1SharpExistsIn (W : Set ZFSet.{u}) : Prop := ∃ N : PM.{u}, IsM1SharpOver W ∅ N

noncomputable def linIter (N : PM.{u}) : Ordinal.{u} → Node.{u} :=
  treeCore N ⊤ (fun _ P => P.ht) fun lam => Set.Iio lam

def iterClass (N : PM.{u}) : Set ZFSet.{u} :=
  {z | ∃ α, z ∈ JE (linIter N α).M.Es ((linIter N α).M.crit (linIter N α).M.ht)}

def M1Of (r : Set ℕ) : Set ZFSet.{u} := {z | ∃ N : PM.{u}, IsM1SharpOver Set.univ r N ∧ z ∈ iterClass N}

def M1 : Set ZFSet.{u} := M1Of ∅

def Part3 : Prop :=
  Delta12Determinacy → ∀ T : Lset.Theory, IsCESubtheory T M1.{u} → ∀ r : Set ℕ, ¬ M1SharpExistsIn (M1Of.{u} r) →
    ∃ W : Set ZFSet.{u}, IsInnerModel T W ∧ IsCountablyCoded W ∧ realToSet r ∈ W ∧ IsDeltaIn 3 W r

end OMA.S_mo_480308

namespace OMA.S_mo_480308
theorem main : Part1 ∧ Part2.{0} ∧ Part2Strong.{0} ∧ Part3.{0} := by
  sorry

end OMA.S_mo_480308
