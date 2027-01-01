-- corrects: mo-381162
import Mathlib

/-!
MathOverflow 381162. We take the pointwise definable model as given, as in
the question. Reals are subsets of omega. We use only a fragment of ZF,
with full first-order Separation. No correctness about external subsets
or even standardness of the model's natural numbers is assumed.

Variables are de Bruijn indices. Giving every free variable the same
value is substitution of one variable for all free variables, so it
allows exactly unary definitions without parameters.
-/
namespace OMA.S_mo_381162_c2

inductive Form where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Form)
  | conj (p q : Form)
  | ex (p : Form)
  deriving Encodable

variable {M : Type}

def push (x : M) (ρ : ℕ → M) : ℕ → M
  | 0 => x
  | n+1 => ρ n

def Sat (E : M → M → Prop) : Form → (ℕ → M) → Prop
  | .eq i j, ρ => ρ i = ρ j
  | .mem i j, ρ => E (ρ i) (ρ j)
  | .neg p, ρ => ¬ Sat E p ρ
  | .conj p q, ρ => Sat E p ρ ∧ Sat E q ρ
  | .ex p, ρ => ∃ x, Sat E p (push x ρ)

def Defines (E : M → M → Prop) (p : Form) (x : M) : Prop :=
  ∀ y, Sat E p (fun _ => y) ↔ y = x

def Sub (E : M → M → Prop) (x y : M) : Prop := ∀ z, E z x → E z y

def SuccSet (E : M → M → Prop) (a b : M) : Prop :=
  ∀ t, E t b ↔ E t a ∨ t = a

def PairSet (E : M → M → Prop) (a b c : M) : Prop :=
  ∀ t, E t c ↔ t = a ∨ t = b

structure Fragment (E : M → M → Prop) (w : M) (num : ℕ → M) : Prop where
  ext : ∀ a b, (∀ t, E t a ↔ E t b) → a = b
  pair : ∀ a b, ∃ c, PairSet E a b c
  unionSet : ∀ a, ∃ b, ∀ t, E t b ↔ ∃ u, E u a ∧ E t u
  power : ∀ a, ∃ b, ∀ t, E t b ↔ Sub E t a
  empty : ∀ t, ¬ E t (num 0)
  succ : ∀ n, SuccSet E (num n) (num (n+1))
  zeroMem : E (num 0) w
  closed : ∀ a b, E a w → SuccSet E a b → E b w
  least : ∀ s, E (num 0) s → (∀ a b, E a s → SuccSet E a b → E b s) → Sub E w s
  sep : ∀ a p ρ, ∃ b, ∀ t, E t b ↔ E t a ∧ Sat E p (push t ρ)

/-- Membership of the Kuratowski pair (n,x) in a set g of the model. -/
def SetGraph (E : M → M → Prop) (g n x : M) : Prop :=
  ∃ a b c, PairSet E n n a ∧ PairSet E n x b ∧ PairSet E a b c ∧ E c g

/-- Even a partial single-valued relation covering every real would suffice. -/
def Lists (E : M → M → Prop) (w : M) (R : M → M → Prop) : Prop :=
  (∀ n x y, E n w → R n x → R n y → x = y) ∧
  ∀ x, Sub E x w → ∃ n, E n w ∧ R n x

def Trace (E : M → M → Prop) (num : ℕ → M) (x : M) : Set ℕ :=
  {n | E (num n) x}

/-!
Internal uncountability holds independently of pointwise definability.
In a pointwise definable model even the external enumeration of all objects
by defining formulas cannot be implemented by a formula with parameters.
The obstruction applies already to correctness on standard codes, with
no restrictions on nonstandard inputs. The final clause concerns a
different ambient structure containing representatives of all actual reals.
-/
theorem main :
    ∀ (M : Type) (E : M → M → Prop) (w : M) (num : ℕ → M), Fragment E w num →
    (∀ g, ¬ Lists E w (SetGraph E g)) ∧
    ((∀ x, ∃ p, Defines E p x) →
      Countable M ∧ (∃ f : M → Form, Function.Injective f ∧ ∀ x, Defines E (f x) x) ∧
      (∃ r : Set ℕ, ∀ x, Sub E x w → Trace E num x ≠ r) ∧
      (∀ (code : Form → ℕ) (q : Form) (ρ : ℕ → M),
        ¬ ∀ p x, Sat E q (push x (push (num (code p)) ρ)) ↔ Defines E p x)) ∧
    ((∀ r : Set ℕ, ∃ x, Sub E x w ∧ Trace E num x = r) →
      ∃ r : Set ℕ, (∃ x, Sub E x w ∧ Trace E num x = r) ∧
        ∀ x, Sub E x w → Trace E num x = r → ∀ p, ¬ Defines E p x) := by
  sorry

end OMA.S_mo_381162_c2
