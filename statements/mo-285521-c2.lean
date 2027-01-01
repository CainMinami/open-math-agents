-- corrects: mo-285521
import Mathlib

/-!
https://mathoverflow.net/questions/285521

The order indexes positions. Relabeling acts on the relational reduct, so it
need not preserve that order. We derive the action from moving whole tuples
forward and describe all isomorphisms, including the freedom within each letter.
-/
namespace OMA.S_mo_285521_c2

variable {V A : Type}

/-- Direct image of an n-ary relation under a change of names. -/
def move (σ : Equiv.Perm V) {n : ℕ} (R : Set (Fin n → V)) : Set (Fin n → V) :=
  (fun t => σ ∘ t) '' R

def structureOf (x : V → A) (a : A) : Set (Fin 1 → V) :=
  {t | x (t 0) = a}

def Iso (x y : V → A) :=
  {σ : Equiv.Perm V // ∀ a, move σ (structureOf x a) = structureOf y a}

theorem main : ∀ (V A : Type) [LinearOrder V],
    (∀ R : A → Set (Fin 1 → V),
      (∀ v : V, ∃! a, (fun _ => v) ∈ R a) ↔ ∃! x : V → A, structureOf x = R) ∧
    (∀ (x y : V → A) (σ : Equiv.Perm V),
      (∀ a, move σ (structureOf x a) = structureOf y a) ↔
        ∀ v, y v = x (σ.symm v)) ∧
    ∀ x y : V → A, ∃ E : Iso x y ≃ (∀ a : A, {v // x v = a} ≃ {v // y v = a}),
      ∀ f a v, (E f a v).val = f.val v.val := by sorry

end OMA.S_mo_285521_c2
