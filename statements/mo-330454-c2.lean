-- corrects: mo-330454
import Mathlib

/-!
https://mathoverflow.net/questions/330454/can-every-set-be-measurable
Proposal (2), following Elliot Glazer's comment.
We give a semantic characterization over ZF, including the incompatibility
with countable choice (hence with DC). Nontrivial means null on singletons.

We quantify over reducts, so the result applies even to nonstandard models.
Only elementary set operations of ZF and elementary laws of nonnegative
series are needed. In a model take U to be its domain, mem its membership,
omega its natural numbers, ev evaluation of a coded graph (default real
zero when undefined or ambiguous). Restricting evaluation to any given
set gives an internal function by Replacement, and every internal function
is represented by its graph. All sequence codes, families, domains
and measures below are elements of U. No closure under external sequences
or external separation is assumed. Each set operation below is given by
a bounded separation, image, or power set construction in ZF.

For the numerical part use the internal unit interval, extended nonnegative
sum and order. Only the zero series, single unit series and bounds involving
zero and one matter. We explicitly include countable subadditivity on
measurable sets, valid without choice by disjointifying a given sequence.

If generation fails on X, take the hereditary core of a witnessing family.
On two copies of X call a set small if its projection lies in this core.
Small sets and their complements form a complete probability space with
all singletons measurable and null. Neither copy belongs to the completion.
Conversely the measurable null sets of any proposed probability witness
failure of generation. The equivalence thus identifies exactly when (2)
holds vacuously, without assuming the existence of a model of either side.
-/
namespace OMA.S_mo_330454_c2

class World (U : Type) where
  mem : U → U → Prop
  ext : ∀ {a b}, (∀ x, mem x a ↔ mem x b) → a = b
  empty : U
  sing : U → U
  join : U → U → U
  diff : U → U → U
  inter : U → U → U
  power : U → U
  mem_empty : ∀ x, ¬ mem x empty
  mem_sing : ∀ x a, mem x (sing a) ↔ x = a
  mem_join : ∀ x a b, mem x (join a b) ↔ mem x a ∨ mem x b
  mem_diff : ∀ x a b, mem x (diff a b) ↔ mem x a ∧ ¬ mem x b
  mem_inter : ∀ x a b, mem x (inter a b) ↔ mem x a ∧ mem x b
  mem_power : ∀ a b, mem a (power b) ↔ ∀ x, mem x a → mem x b
  omega : U
  inhabited_omega : ∃ i, mem i omega
  ev : U → U → U
  big : U → U
  mem_big : ∀ x f, mem x (big f) ↔ ∃ i, mem i omega ∧ mem x (ev f i)
  binary : ∀ a b, ∃ f, big f = join a b ∧ ∀ i, mem i omega → ev f i = a ∨ ev f i = b
  slice : ∀ f a, ∃ g, ∀ i, mem i omega → ev g i = inter (ev f i) a
  singles : ∀ f, ∃ g, ∀ i, mem i omega → ev g i = sing (ev f i)
  comp : U → U → U
  ev_comp : ∀ p f i, mem i omega → ev (comp p f) i = ev p (ev f i)
  /- Two tagged copies, with projection given by first coordinate. -/
  tag : Bool → U → U
  fst : U → U
  copy : Bool → U → U
  proj : U → U
  tags : ∀ x y, tag false x ≠ tag true y
  untag : ∀ b x, fst (tag b x) = x
  mem_copy : ∀ z b a, mem z (copy b a) ↔ ∃ x, mem x a ∧ tag b x = z
  mem_proj : ∀ x a, mem x (proj a) ↔ ∃ z, mem z a ∧ fst z = x
  project : ∀ f, ∃ g, ∀ i, mem i omega → ev g i = proj (ev f i)
  /- Operations on families of subsets, all by separation on power sets. -/
  core : U → U → U
  liftProj : U → U → U
  flipSets : U → U → U
  fiber : U → U → U → U
  mem_core : ∀ a x d, mem a (core x d) ↔
    mem a (power x) ∧ ∀ b, mem b (power a) → mem b d
  mem_lift : ∀ a y d, mem a (liftProj y d) ↔ mem a (power y) ∧ mem (proj a) d
  mem_flip : ∀ a y d, mem a (flipSets y d) ↔ mem a (power y) ∧ mem (diff y a) d
  mem_fiber : ∀ a d p r, mem a (fiber d p r) ↔ mem a d ∧ ev p a = r
  /- Restricted indicator graph on d and internal series. -/
  zero : U
  one : U
  unit : U
  total : U → U
  le : U → U → Prop
  distinct : zero ≠ one
  zero_unit : mem zero unit
  one_unit : mem one unit
  indicator : U → U → U
  ind_yes : ∀ d e a, mem a d → mem a e → ev (indicator d e) a = one
  ind_no : ∀ d e a, mem a d → ¬ mem a e → ev (indicator d e) a = zero
  sum_zero : ∀ f, (∀ i, mem i omega → ev f i = zero) → total f = zero
  sum_single : ∀ f i, mem i omega → ev f i = one →
    (∀ j, mem j omega → j ≠ i → ev f j = zero) → total f = one
  zero_le_sum : ∀ f, (∀ i, mem i omega → mem (ev f i) unit) → le zero (total f)
  term_one_le : ∀ f, (∀ i, mem i omega → mem (ev f i) unit) →
    ∀ i, mem i omega → ev f i = one → le one (total f)
  le_zero : ∀ r, mem r unit → le r zero → r = zero
  /- Cantor separation and coding of countable families. For lists a take
     all partial maps omega ⇀ a covering a. Any cover can be restricted
     to the indices whose values belong to a. Flatten via omega × omega ≃ omega. -/
  diag : ∀ f, ∃ a, ∀ i, mem i a ↔ mem i omega ∧ ¬ mem i (ev f i)
  lists : U → U
  countables : U → U
  mem_countables : ∀ a x, mem a (countables x) ↔ mem a (power x) ∧ ∃ f, mem f (lists a)
  lists_spec : ∀ a, (∃ f, mem f (lists a)) ↔
    ∃ f, ∀ x, mem x a → ∃ i, mem i omega ∧ ev f i = x
  lists_sound : ∀ a f, mem f (lists a) → ∀ x, mem x a → ∃ i, mem i omega ∧ ev f i = x
  listSeq : ∀ f, ∃ g, ∀ i, mem i omega → ev g i = lists (ev f i)
  flatten : ∀ g, ∃ f, ∀ i, mem i omega → ∀ j, mem j omega →
    ∃ k, mem k omega ∧ ev f k = ev (ev g i) j

open World
variable {U : Type} [World U]

def Sub (a b : U) : Prop := ∀ x, mem x a → mem x b

def Counted (a : U) : Prop := ∃ f : U, ∀ x, mem x a → ∃ i, mem i omega ∧ ev f i = x

def Closed (d : U) : Prop :=
  ∀ f : U, (∀ i, mem i omega → mem (ev f i) d) → mem (big f) d

def Generates (x d : U) : Prop :=
  mem empty d ∧ (∀ z, mem z x → mem (sing z) d) ∧ Closed d

/-- Membership in the least family containing the empty set and the
singletons and closed under countable unions, by its intersection property. -/
def Generated (U : Type) [World U] : Prop :=
  ∀ x d : U, Generates x d → mem x d

def CountableChoice (U : Type) [World U] : Prop :=
  ∀ f : U, (∀ i, mem i omega → ∃ x, mem x (ev f i)) →
    ∃ g : U, ∀ i, mem i omega → mem (ev g i) (ev f i)

def DisjointSeq (f : U) : Prop :=
  ∀ i, mem i omega → ∀ j, mem j omega → j ≠ i →
    ∀ z, mem z (ev f i) → ¬ mem z (ev f j)

/-- A probability on a sigma algebra d on x, with measurable null points.
The function is read by restricting evaluation of p to d. -/
structure Probability (x d p : U) : Prop where
  subsets : ∀ a, mem a d → Sub a x
  full : mem x d
  compl : ∀ a, mem a d → mem (diff x a) d
  unions : Closed d
  range_unit : ∀ a, mem a d → mem (ev p a) unit
  normalized : ev p x = one
  empty_null : mem empty d ∧ ev p empty = zero
  point_null : ∀ z, mem z x → mem (sing z) d ∧ ev p (sing z) = zero
  subadd : ∀ f, (∀ i, mem i omega → mem (ev f i) d) →
    le (ev p (big f)) (total (comp p f))
  additive : ∀ f, (∀ i, mem i omega → mem (ev f i) d) → DisjointSeq f →
    ev p (big f) = total (comp p f)

/-- The finite-measure sandwich description of the completion. -/
def InCompletion (d p s : U) : Prop :=
  ∃ a b, mem a d ∧ mem b d ∧ Sub a s ∧ Sub s b ∧ ev p a = ev p b

def ProposalTwo (U : Type) [World U] : Prop :=
  ∀ x d p : U, ¬ Counted x → Probability x d p → ∀ s, Sub s x → InCompletion d p s

def NoProbability (U : Type) [World U] : Prop :=
  ∀ x d p : U, ¬ Counted x → ¬ Probability x d p

theorem main : ∀ (U : Type) [World U],
    (ProposalTwo U ↔ Generated U) ∧ (ProposalTwo U ↔ NoProbability U) ∧
    (CountableChoice U → ¬ ProposalTwo U) := by sorry

end OMA.S_mo_330454_c2
