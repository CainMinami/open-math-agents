-- corrects: mo-130123
import Mathlib

/-!
# Splay and Thompson's F

MathOverflow 130123. We use the rooted hull model of Levy and Tarjan,
A Foundation for Proving Splay is Dynamically Optimal, section 2.
Keys in a finite BST are named by their positions in symmetric order.
A position is a binary address p (equivalently the dyadic point 0.p1).
An order preserving relabelling of the ambient positions describes a
rearrangement of a rooted hull if it leaves the two child edges at every
position outside the hull intact. Thus the hanging subtrees, even empty
slots, are reattached in order. The requested key becomes the new root.

The group assertion quantifies over unrestricted lists in F. No starting
shape, admissibility relation or pointer occurs in it. Take inverse images
of 1/2 under successive partial products. Normalize the resulting points
successively by the bottom-up splay words. Charge the minimum word length
of each normalizing element in the addressed associators, plus one.
The comparison length counts non-affine dyadic cylinders of each input
factor (including the whole interval even for the identity). This is the
reduced diagram size with a minimum charge of one. In particular an
associator supported very deep down is expensive on the comparison side.
-/

namespace OMA.S_mo_130123_c2

abbrev Point := List Bool
abbrev Perm := Equiv.Perm Point

def before : Point → Point → Prop
  | [], [] => False
  | [], b :: _ => b = true
  | a :: _, [] => a = false
  | a :: p, b :: q => if a = b then before p q else a = false

def OrderedMap (f : Perm) : Prop :=
  ∀ p q, before (f p) (f q) ↔ before p q

/-- The restriction to this cylinder is a single prefix substitution. -/
def LinearOn (f : Perm) (p : Point) : Prop :=
  ∀ t : Point, f (p ++ t) = f p ++ t

/-- Thompson's F in its faithful action on the interior dyadics.
Outside finitely many exceptional prefixes it acts by prefix substitution.
Taking minimal nonexceptional prefixes gives the two finite prefix codes. -/
def thompsonF : Subgroup Perm where
  carrier := {f | OrderedMap f ∧ ∃ s : Finset Point, ∀ p ∉ s, LinearOn f p}
  one_mem' := by
    exact ⟨fun _ _ => Iff.rfl, ∅, fun _ _ _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    obtain ⟨of', s, hs⟩ := hf
    obtain ⟨og, t, ht⟩ := hg
    refine ⟨fun p q => (of' (g p) (g q)).trans (og p q), t ∪ s.image g.symm, ?_⟩
    intro p hp u
    have h₁ : p ∉ t := fun h => hp (Finset.mem_union_left _ h)
    have h₂ : g p ∉ s := fun h =>
      hp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g p, h, g.symm_apply_apply p⟩))
    change f (g (p ++ u)) = f (g p) ++ u
    rw [ht p h₁ u, hs (g p) h₂ u]
  inv_mem' := by
    intro f hf
    obtain ⟨ho, s, hs⟩ := hf
    refine ⟨?_, s.image f, ?_⟩
    · intro p q
      change before (f.symm p) (f.symm q) ↔ _
      simpa using (ho (f.symm p) (f.symm q)).symm
    · intro p hp u
      have h : f.symm p ∉ s := fun h =>
        hp (Finset.mem_image.mpr ⟨f.symm p, h, f.apply_symm_apply p⟩)
      change f.symm (p ++ u) = f.symm p ++ u
      apply f.injective
      rw [f.apply_symm_apply, hs _ h u, f.apply_symm_apply]

abbrev F := ↥thompsonF

noncomputable def mass (g : F) : ℕ :=
  Set.ncard {p : Point | p = [] ∨ ¬ LinearOn g.val p}

/-- Promote the child on side b, transporting all positions. -/
def turn : Bool → Point → Point
  | false, [] => [true]
  | false, [false] => []
  | false, false :: false :: t => false :: t
  | false, false :: true :: t => true :: false :: t
  | false, true :: t => true :: true :: t
  | true, [] => [false]
  | true, [true] => []
  | true, true :: true :: t => true :: t
  | true, true :: false :: t => false :: true :: t
  | true, false :: t => false :: false :: t

def rootGen (b : Bool) : Perm where
  toFun := turn b
  invFun := turn (!b)
  left_inv := by
    rintro (_ | ⟨a, _ | ⟨c, t⟩⟩) <;> cases b <;>
      (try cases a) <;> (try cases c) <;> rfl
  right_inv := by
    rintro (_ | ⟨a, _ | ⟨c, t⟩⟩) <;> cases b <;>
      (try cases a) <;> (try cases c) <;> rfl

def localize (b : Bool) (f : Perm) : Point → Point
  | [] => []
  | a :: t => a :: (if a = b then f t else t)

def intoHalf (b : Bool) (f : Perm) : Perm where
  toFun := localize b f
  invFun := localize b f.symm
  left_inv := by
    rintro (_ | ⟨a, t⟩)
    · rfl
    · by_cases h : a = b <;> simp [localize, h]
  right_inv := by
    rintro (_ | ⟨a, t⟩)
    · rfl
    · by_cases h : a = b <;> simp [localize, h]

def gen : Point → Bool → Perm
  | [], b => rootGen b
  | a :: p, b => intoHalf a (gen p b)

abbrev Word := List (Point × Bool)

def value : Word → Perm
  | [] => 1
  | (p,b) :: w => value w * gen p b

/-- Input is the path read upwards. Equal sides give zig-zig,
opposite sides give zig-zag. The surviving path is the grandparent's. -/
def steps : Point → Word
  | [] => []
  | [a] => [([], a)]
  | b :: a :: r =>
    let p := r.reverse
    (if a = b then (p,a) else (p ++ [a],b)) :: (p,a) :: steps r

def normalizeAt (p : Point) : Perm := value (steps p.reverse)

/-- Depth in nodes, updating all pending keys by the bottom-up rotations. -/
def splayCost : List Point → ℕ
  | [] => 0
  | x :: xs => x.length + 1 + splayCost (xs.map (normalizeAt x))
termination_by xs => xs.length

def Hull (T : Finset Point) : Prop :=
  ∀ p t : Point, p ++ t ∈ T → p ∈ T

/-- Replacement of any rooted hull Q of the current finite BST T.
The ambient order map also transports the unoccupied positions in each
gap. This records the attachment of every fringe by the same edge rule. -/
inductive Offline : Finset Point → List Point → ℕ → Prop
  | done (T) : Hull T → Offline T [] 0
  | step {T Q : Finset Point} {x : Point} {xs : List Point} {n : ℕ} (f : Perm) :
      Hull T → Hull Q → Q ⊆ T → x ∈ Q → OrderedMap f →
      (∀ p ∉ Q, ∀ b : Bool, f (p ++ [b]) = f p ++ [b]) →
      Hull (Q.image f) → f x = [] →
      Offline (T.image f) (xs.map f) n → Offline T (x :: xs) (Q.card + n)

def DynamicOptimality : Prop :=
  ∃ C K : ℕ, ∀ (T : Finset Point) (xs : List Point) (n : ℕ),
    Hull T → (∀ x ∈ xs, x ∈ T) → Offline T xs n →
      splayCost xs ≤ C * n + K * T.card

noncomputable def wordLength (f : Perm) : ℕ :=
  sInf {n : ℕ | ∃ w : Word, value w = f ∧ w.length = n}

def orbit : List F → List Point
  | [] => []
  | g :: gs => g.val.symm [] :: (orbit gs).map g.val.symm

noncomputable def energy : List Point → ℕ
  | [] => 0
  | x :: xs => wordLength (normalizeAt x) + 1 + energy (xs.map (normalizeAt x))
termination_by xs => xs.length

def GroupInequality : Prop :=
  ∃ C : ℕ, ∀ gs : List F, energy (orbit gs) ≤ C * (gs.map mass).sum

/-- A word metric reformulation, with the geodesic and finite realization
claims made explicit. The comparison has no additive initialization term. -/
theorem main :
    (∀ p b, gen p b ∈ thompsonF) ∧
    (∀ x, normalizeAt x x = [] ∧ wordLength (normalizeAt x) = x.length) ∧
    (∀ gs : List F, ∃ T : Finset Point, Hull T ∧ T.card ≤ (gs.map mass).sum ∧
      (∀ x ∈ orbit gs, x ∈ T) ∧ Offline T (orbit gs) (gs.map mass).sum) ∧
    (DynamicOptimality ↔ GroupInequality) := by sorry

end OMA.S_mo_130123_c2
