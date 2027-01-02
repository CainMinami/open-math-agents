-- corrects: mo-503572
import Mathlib

/-!
# Categorifying the order on the natural numbers
https://mathoverflow.net/questions/503572

We answer the mathematical request for further consequences by constructing the
free FI-set on a species. We work on the skeleton of finite sets. Composition
is written in diagrammatic order. The historical question is outside the theorem.
-/

namespace OMA.S_mo_503572_c2

abbrev B (n m : ℕ) := Fin n ≃ Fin m
abbrev P (n m : ℕ) := Fin n ↪ Fin m

def unit {n m : ℕ} (s : B n m) : P n m := s.toEmbedding

def mult {n m k : ℕ} (f : P n m) (g : P m k) : P n k := f.trans g

def act {a b c d : ℕ} (s : B a b) (t : B c d) (f : P b c) : P a d :=
  mult (mult (unit s) f) (unit t)

/-- Elementwise presentation in Prof. Balancing in the middle variable is
precisely descent of multiplication to the coend. -/
structure PromonadLaws : Prop where
  identity : ∀ {n m} (f : P n m), act (Equiv.refl _) (Equiv.refl _) f = f
  compose : ∀ {a b c d e h} (s : B a b) (t : B b c) (f : P c d)
    (u : B d e) (v : B e h), act s v (act t u f) = act (s.trans t) (u.trans v) f
  naturalUnit : ∀ {a b c d} (s : B a b) (t : B b c) (u : B c d),
    act s u (unit t) = unit ((s.trans t).trans u)
  naturalMult : ∀ {a b c d e} (s : B a b) (f : P b c) (g : P c d) (t : B d e),
    act s t (mult f g) = mult (act s (Equiv.refl _) f) (act (Equiv.refl _) t g)
  balanced : ∀ {a b c d} (f : P a b) (s : B b c) (g : P c d),
    mult (act (Equiv.refl _) s f) g = mult f (act s (Equiv.refl _) g)
  leftUnit : ∀ {a b c} (s : B a b) (f : P b c),
    mult (unit s) f = act s (Equiv.refl _) f
  rightUnit : ∀ {a b c} (f : P a b) (s : B b c),
    mult f (unit s) = act (Equiv.refl _) s f
  assoc : ∀ {a b c d} (f : P a b) (g : P b c) (h : P c d),
    mult (mult f g) h = mult f (mult g h)

structure Species (X : ℕ → Type) where
  map : ∀ {n m}, B n m → X n → X m
  idLaw : ∀ {n} (x : X n), map (Equiv.refl _) x = x
  comp : ∀ {n m k} (s : B n m) (t : B m k) (x : X n),
    map (s.trans t) x = map t (map s x)

structure FI (X : ℕ → Type) where
  map : ∀ {n m}, P n m → X n → X m
  idLaw : ∀ {n} (x : X n), map (Function.Embedding.refl _) x = x
  comp : ∀ {n m k} (f : P n m) (g : P m k) (x : X n),
    map (f.trans g) x = map g (map f x)

variable {X Y : ℕ → Type}

/-- An action of the injection promonad on a covariant species. -/
structure Algebra (S : Species X) where
  run : ∀ {n m}, P n m → X n → X m
  balance : ∀ {n m k} (s : B n m) (f : P m k) (x : X n),
    run (act s (Equiv.refl _) f) x = run f (S.map s x)
  natural : ∀ {n m k} (f : P n m) (s : B m k) (x : X n),
    run (act (Equiv.refl _) s f) x = S.map s (run f x)
  unital : ∀ {n m} (s : B n m) (x : X n), run (unit s) x = S.map s x
  assoc : ∀ {n m k} (f : P n m) (g : P m k) (x : X n),
    run (mult f g) x = run g (run f x)

def Extends (S : Species X) (F : FI X) : Prop :=
  ∀ {n m} (s : B n m) (x : X n), F.map (unit s) x = S.map s x

/-- Representatives of the coend ∫ⁿ X(n) × Inj(n,m). -/
abbrev Rep (X : ℕ → Type) (m : ℕ) := Σ n, X n × P n m

inductive Slide (S : Species X) (m : ℕ) : Rep X m → Rep X m → Prop
  | move {a b} (s : B a b) (x : X a) (f : P b m) :
      Slide S m ⟨a, x, mult (unit s) f⟩ ⟨b, S.map s x, f⟩

def Free (S : Species X) (m : ℕ) := Quot (Slide S m)

def gen (S : Species X) {n : ℕ} (x : X n) : Free S n :=
  Quot.mk (Slide S n) ⟨n, x, Function.Embedding.refl _⟩

def NatFI (F : FI X) (G : FI Y) (h : ∀ n, X n → Y n) : Prop :=
  ∀ {n m} (f : P n m) (x : X n), h m (F.map f x) = G.map f (h n x)

def IsFree (S : Species X) (L : FI (Free S)) : Prop :=
  (∀ {n m} (s : B n m) (x : X n), L.map (unit s) (gen S x) = gen S (S.map s x)) ∧
  ∀ (Y : ℕ → Type) (G : FI Y) (u : ∀ n, X n → Y n),
    (∀ {n m} (s : B n m) (x : X n), u m (S.map s x) = G.map (unit s) (u n x)) →
    ∃! h : ∀ n, Free S n → Y n, NatFI L G h ∧ ∀ n (x : X n), h n (gen S x) = u n x

theorem main :
    PromonadLaws ∧ (∀ n m, Nonempty (P n m) ↔ n ≤ m) ∧
    ∀ (X : ℕ → Type) (S : Species X),
      (∃ e : Algebra S ≃ {F : FI X // Extends S F},
        ∀ (A : Algebra S) {n m} (f : P n m) (x : X n), (e A).val.map f x = A.run f x) ∧
      ∃ L : FI (Free S), IsFree S L := by
  sorry

end OMA.S_mo_503572_c2
