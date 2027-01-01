-- corrects: mo-371030
import Mathlib

/-!
MathOverflow 371030. We use first-order completeness to express Q-provability
of each closed sentence by validity in every model of the seven axioms.
Small models suffice by downward Löwenheim–Skolem. The formulas below use
typed variable contexts, with a fresh variable at none under each binder.
-/
namespace OMA.S_mo_371030_c2

structure Arithmetic (M : Type) where
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M

variable {M V : Type}

def IsQ (A : Arithmetic M) : Prop :=
  (∀ x, A.succ x ≠ A.zero) ∧
  Function.Injective A.succ ∧
  (∀ x, x = A.zero ∨ ∃ y, x = A.succ y) ∧
  (∀ x, A.add x A.zero = x) ∧
  (∀ x y, A.add x (A.succ y) = A.succ (A.add x y)) ∧
  (∀ x, A.mul x A.zero = A.zero) ∧
  (∀ x y, A.mul x (A.succ y) = A.add (A.mul x y) x)

def Below (A : Arithmetic M) (x y : M) : Prop :=
  ∃ z, A.add (A.succ z) x = y

def QProves (p : (D : Type) → Arithmetic D → Prop) : Prop :=
  ∀ (D : Type) (A : Arithmetic D), IsQ A → p D A

inductive Term (V : Type) where
  | var (v : V)
  | zero
  | succ (t : Term V)
  | add (s t : Term V)
  | mul (s t : Term V)

def Term.eval (A : Arithmetic M) (ρ : V → M) : Term V → M
  | .var v => ρ v
  | .zero => A.zero
  | .succ t => A.succ (t.eval A ρ)
  | .add s t => A.add (s.eval A ρ) (t.eval A ρ)
  | .mul s t => A.mul (s.eval A ρ) (t.eval A ρ)

inductive Bounded : Type → Type 1 where
  | eq {V : Type} (s t : Term V) : Bounded V
  | lt {V : Type} (s t : Term V) : Bounded V
  | neg {V : Type} (p : Bounded V) : Bounded V
  | conj {V : Type} (p q : Bounded V) : Bounded V
  | exLt {V : Type} (t : Term V) (p : Bounded (Option V)) : Bounded V

def Bounded.holds (A : Arithmetic M) : {W : Type} → Bounded W → (W → M) → Prop
  | _, .eq s t, ρ => s.eval A ρ = t.eval A ρ
  | _, .lt s t, ρ => Below A (s.eval A ρ) (t.eval A ρ)
  | _, .neg p, ρ => ¬ p.holds A ρ
  | _, .conj p q, ρ => p.holds A ρ ∧ q.holds A ρ
  | _, .exLt t p, ρ => ∃ u, Below A u (t.eval A ρ) ∧ p.holds A (Option.elim · u ρ)

structure SigmaOne (n : ℕ) where
  witnesses : ℕ
  matrix : Bounded (Option (Fin n) ⊕ Fin witnesses)

def SigmaOne.graph {n : ℕ} (φ : SigmaOne n) (A : Arithmetic M)
    (x : Fin n → M) (y : M) : Prop :=
  ∃ w : Fin φ.witnesses → M, φ.matrix.holds A (Sum.elim (Option.elim · y x) w)

inductive RingTerm (V : Type) where
  | var (v : V)
  | add (s t : RingTerm V)
  | mul (s t : RingTerm V)

def RingTerm.eval (A : Arithmetic M) (ρ : V → M) : RingTerm V → M
  | .var v => ρ v
  | .add s t => A.add (s.eval A ρ) (t.eval A ρ)
  | .mul s t => A.mul (s.eval A ρ) (t.eval A ρ)

theorem main :
    ∃ (n : ℕ) (φ : SigmaOne n),
      (QProves fun D A => ∀ x : Fin n → D, ∃! y, φ.graph A x y) ∧
      ∀ (k : ℕ) (t : RingTerm (Fin n ⊕ Fin k)),
        QProves fun D A => ∀ z : Fin k → D, ∃ a : D, ∀ x : Fin n → D,
          (∀ i, Below A a (x i)) → ¬ φ.graph A x (t.eval A (Sum.elim x z)) := by
  sorry

end OMA.S_mo_371030_c2
