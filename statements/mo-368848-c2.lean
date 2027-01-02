-- corrects: mo-368848
import Mathlib

/-!
Universal ZFC set theory? https://mathoverflow.net/questions/368848
We distinguish unrestricted set models from the externally well-founded reading
discussed by Blass. An elementary embedding need not have transitive range.
The second conclusion applies in particular to well-founded forcing extensions
with the ground model as a transitive subclass.
-/
namespace OMA.S_mo_368848_c2

/-- Pure membership language with numbered variables. -/
inductive F where
  | mem (i j : ℕ)
  | eqv (i j : ℕ)
  | neg (p : F)
  | conj (p q : F)
  | all (i : ℕ) (p : F)
  | substVars (r : ℕ → ℕ) (p : F)

open F

def F.eval {A : Type} (E : A → A → Prop) (v : ℕ → A) : F → Prop
  | mem i j => E (v i) (v j)
  | eqv i j => v i = v j
  | neg p => ¬ p.eval E v
  | conj p q => p.eval E v ∧ q.eval E v
  | all i p => ∀ x, p.eval E (Function.update v i x)
  | substVars r p => p.eval E (v ∘ r)

def someVar (i : ℕ) (p : F) := neg (all i (neg p))
def impl (p q : F) := neg (conj p (neg q))
def either (p q : F) := neg (conj (neg p) (neg q))
def iffF (p q : F) := conj (impl p q) (impl q p)

/-- Variables 0 and 1 of p receive x and y, all other free variables
receive arbitrary parameters from slots 6 onwards. -/
def instanceAt (p : F) (x y : ℕ) : F :=
  substVars (fun | 0 => x | 1 => y | n + 2 => n + 6) p

/-- Choice in the disjoint-family form. Replacement requires functionality
only on the given domain. All free variables are universally closed. -/
inductive ZFCAxiom : F → Prop where
  | ext : ZFCAxiom (impl (all 2 (iffF (mem 2 0) (mem 2 1))) (eqv 0 1))
  | empty : ZFCAxiom (someVar 0 (all 1 (neg (mem 1 0))))
  | pair : ZFCAxiom (someVar 2 (all 3 (iffF (mem 3 2) (either (eqv 3 0) (eqv 3 1)))))
  | union : ZFCAxiom (someVar 1 (all 2 (iffF (mem 2 1)
      (someVar 3 (conj (mem 3 0) (mem 2 3))))))
  | power : ZFCAxiom (someVar 1 (all 2 (iffF (mem 2 1)
      (all 3 (impl (mem 3 2) (mem 3 0))))))
  | infinity : ZFCAxiom (someVar 0 (conj
      (someVar 1 (conj (mem 1 0) (all 2 (neg (mem 2 1)))))
      (all 1 (impl (mem 1 0) (someVar 2 (conj (mem 2 0)
        (all 3 (iffF (mem 3 2) (either (mem 3 1) (eqv 3 1))))))))))
  | foundation : ZFCAxiom (impl (someVar 1 (mem 1 0))
      (someVar 1 (conj (mem 1 0) (all 2 (impl (mem 2 1) (neg (mem 2 0)))))))
  | separation (p : F) : ZFCAxiom (someVar 1 (all 2
      (iffF (mem 2 1) (conj (mem 2 0) (instanceAt p 2 2)))))
  | replacement (p : F) : ZFCAxiom (impl
      (all 2 (impl (mem 2 0) (someVar 3 (conj (instanceAt p 2 3)
        (all 4 (impl (instanceAt p 2 4) (eqv 4 3)))))))
      (someVar 1 (all 3 (iffF (mem 3 1)
        (someVar 2 (conj (mem 2 0) (instanceAt p 2 3)))))))
  | choice : ZFCAxiom (impl (conj
      (all 1 (impl (mem 1 0) (someVar 2 (mem 2 1))))
      (all 1 (all 2 (impl (conj (mem 1 0) (mem 2 0))
        (impl (someVar 3 (conj (mem 3 1) (mem 3 2))) (eqv 1 2))))))
      (someVar 4 (all 1 (impl (mem 1 0) (someVar 2 (conj
        (conj (mem 2 1) (mem 2 4))
        (all 3 (impl (conj (mem 3 1) (mem 3 4)) (eqv 3 2)))))))))

def ZFC {A : Type} (E : A → A → Prop) : Prop :=
  Nonempty A ∧ ∀ p, ZFCAxiom p → ∀ v, p.eval E v

variable {A B : Type}

/-- Isomorphism onto a downward-closed subclass for the target membership. -/
structure TransEmbedding (E : A → A → Prop) (D : B → B → Prop) where
  map : A ↪ B
  mem_iff : ∀ x y, D (map x) (map y) ↔ E x y
  closed : ∀ b x, D b (map x) → ∃ a, map a = b

def Universal (E : A → A → Prop) : Prop :=
  ∀ (B : Type) (D : B → B → Prop), ZFC D → Nonempty (TransEmbedding D E)

def UniversalWF (E : A → A → Prop) : Prop :=
  ∀ (B : Type) (D : B → B → Prop), ZFC D → WellFounded D → Nonempty (TransEmbedding D E)

def Elementary (E : A → A → Prop) (D : B → B → Prop) (j : A ↪ B) : Prop :=
  ∀ (p : F) (v : ℕ → A), p.eval D (j ∘ v) ↔ p.eval E v

theorem main : ∀ (A : Type) (E : A → A → Prop), ZFC E →
    (¬ Universal E) ∧
    (∃ (B : Type) (D : B → B → Prop) (j : A ↪ B),
      ZFC D ∧ Elementary E D j ∧ ¬ Nonempty (TransEmbedding D E)) ∧
    (WellFounded E → UniversalWF E →
      ∀ (B : Type) (D : B → B → Prop), ZFC D → WellFounded D →
        ∀ i : TransEmbedding E D, Function.Surjective i.map) := by sorry

end OMA.S_mo_368848_c2
