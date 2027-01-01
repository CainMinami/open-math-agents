-- corrects: mo-394998
import Mathlib

/-!
https://mathoverflow.net/questions/394998
We grade the partial semigroup by its local units. Its underlying set is
Σ a b, S a b, and exactly matching middle grades permit multiplication.
For x : S a b the principal presheaf at c consists of the products f · x.
Evaluation lands in U a. Its image contains the image of U x and is
described exactly by the relations between products ending in x.
-/
namespace OMA.S_mo_394998_c2

structure PartialComp {I : Type} (S : I → I → Type) where
  unit : ∀ a, S a a
  mul : ∀ {a b c}, S a b → S b c → S a c
  left : ∀ {a b} (f : S a b), mul (unit a) f = f
  right : ∀ {a b} (f : S a b), mul f (unit b) = f
  assoc : ∀ {a b c d} (f : S a b) (g : S b c) (h : S c d),
    mul (mul f g) h = mul f (mul g h)

variable {I : Type} {S : I → I → Type} (P : PartialComp S)

structure Action where
  obj : I → Type
  act : ∀ {a b}, S a b → obj b → obj a
  one : ∀ a (u : obj a), act (P.unit a) u = u
  prod : ∀ {a b c} (f : S a b) (g : S b c) (u : obj c),
    act (P.mul f g) u = act f (act g u)

variable (U : Action P) {a b : I} (x : S a b)

def Ideal (c : I) := {h : S c b // ∃ f : S c a, P.mul f x = h}

def pre {c d : I} (k : S d c) (h : Ideal P x c) : Ideal P x d :=
  ⟨P.mul k h.val, by
    obtain ⟨f, hf⟩ := h.property
    exact ⟨P.mul k f, (P.assoc k f x).trans (congrArg (P.mul k) hf)⟩⟩

def Trans := {t : ∀ c, Ideal P x c → U.obj c //
  ∀ {c d} (k : S d c) (h : Ideal P x c), t d (pre P x k h) = U.act k (t c h)}

def eval (t : Trans P U x) : U.obj a :=
  t.val a ⟨x, P.unit a, P.left x⟩

def Compatible (u : U.obj a) : Prop :=
  ∀ c (f g : S c a), P.mul f x = P.mul g x → U.act f u = U.act g u

theorem main : ∀ {I : Type} {S : I → I → Type} (P : PartialComp S)
    (U : Action P) {a b : I} (x : S a b),
    Function.Injective (eval P U x) ∧
    Set.range (eval P U x) = {u | Compatible P U x u} ∧
    Set.range (U.act x) ⊆ Set.range (eval P U x) ∧
    ((∃ y : S b a, P.mul x y = P.unit a ∧ P.mul y x = P.unit b) →
      Function.Bijective (eval P U x)) ∧
    Function.Bijective (eval P U (P.unit a)) := by
  sorry

end OMA.S_mo_394998_c2
