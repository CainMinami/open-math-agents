-- corrects: mo-466584
import Mathlib

/-!
# Read-once Boolean functions and their co-occurrence graphs

The terminology sought in https://mathoverflow.net/questions/466584 is
*read-once formulas* (also *μ-formulas* or *Boolean trees*).
See Angluin, Hellerstein and Karpinski, Learning Read-Once Formulas with Queries,
§2, Lemma 1, https://www2.eecs.berkeley.edu/Pubs/TechRpts/1989/Archive/CSD-89-528.pdf
and Golumbic and Gurvich, Read-once functions, §10.1,
https://www.ipu.ru/sites/default/files/news/readonce-chapter-final%20%281%29.pdf

We formalize the identification by a canonical representation theorem.
ReadOnce indexes the original grammar by the set of variables used, including
inessential ones. Taking the index to be the whole set gives the exactly-once
variant. Truth functions represent elements of the free Boolean algebra.
Reduced encodes the standard literal trees by their minterm families. OR takes
disjoint union of families and AND takes all unions of one term from each side.
This forgets order and bracketing of like gates. The corresponding graph is the
union/join cotree representation, with a loop for each signed leaf and an edge
between leaves whose lowest common ancestor is AND. The empty term distinguishes
true from false. The graph determines even the full minterm family.
-/
namespace OMA.S_mo_466584_c2

abbrev Family (X : Type) := Set (Set (X × Bool))
variable {X : Type}

inductive ReadOnce : Set X → ((X → Bool) → Prop) → Prop where
  | con (b : Bool) : ReadOnce ∅ (fun _ => b = true)
  | var (x : X) : ReadOnce {x} (fun v => v x = true)
  | neg {V f} : ReadOnce V f → ReadOnce V (fun v => ¬ f v)
  | conj {V W f g} : ReadOnce V f → ReadOnce W g → Disjoint V W →
      ReadOnce (V ∪ W) (fun v => f v ∧ g v)
  | disj {V W f g} : ReadOnce V f → ReadOnce W g → Disjoint V W →
      ReadOnce (V ∪ W) (fun v => f v ∨ g v)

def joinTerms (A B : Family X) : Family X :=
  {s | ∃ a ∈ A, ∃ b ∈ B, s = a ∪ b}

inductive Reduced : Set X → Family X → Prop where
  | lit (x : X) (b : Bool) : Reduced {x} {{(x,b)}}
  | conj {V W A B} : Reduced V A → Reduced W B → Disjoint V W →
      Reduced (V ∪ W) (joinTerms A B)
  | disj {V W A B} : Reduced V A → Reduced W B → Disjoint V W →
      Reduced (V ∪ W) (A ∪ B)

def Normal (A : Family X) : Prop := A = ∅ ∨ A = {∅} ∨ ∃ V, Reduced V A

def eval (A : Family X) (v : X → Bool) : Prop :=
  ∃ s ∈ A, ∀ l ∈ s, v l.1 = l.2

def edge (A : Family X) (x y : X × Bool) : Prop :=
  ∃ s ∈ A, x ∈ s ∧ y ∈ s

theorem main :
    (∀ (X : Type) (f : (X → Bool) → Prop),
      (∃ V, ReadOnce V f) ↔ ∃! A, Normal A ∧ eval A = f) ∧
    (∀ (X : Type) (A B : Family X), Normal A → Normal B →
      (eval A = eval B ↔ ((∅ ∈ A ↔ ∅ ∈ B) ∧ edge A = edge B))) := by sorry

end OMA.S_mo_466584_c2
