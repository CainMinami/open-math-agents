-- corrects: mo-186186
import Mathlib

/-!
MathOverflow 186186. The construction is the low-degree exact sequence of
pointed sets for a short exact sequence of sheaves of groups (compare SGA 4,
Exposé XII, §3). On a fixed cover the middle term consists of sections
lifting on that cover. We prove exactness, describe all fibres, and restrict
the boundary to the larger global image. No commutativity or normality
of the smaller global image is assumed. Arbitrary spaces and open covers
include the coordinate covers of the question.
-/
namespace OMA.S_mo_186186_c2
open TopologicalSpace

structure GS (X : Type) [TopologicalSpace X] where
  S : Opens X → Type
  grp : ∀ V, Group (S V)
  res : ∀ {V W}, W ≤ V → S V →* S W
  ident : ∀ V (a : S V), res le_rfl a = a
  comp : ∀ {A B D} (h : B ≤ A) (k : D ≤ B) (a : S A), res k (res h a) = res (k.trans h) a
  glue : ∀ {J : Type} {V : Opens X} (U : J → Opens X) (h : ∀ i, U i ≤ V), iSup U = V →
    ∀ (a : ∀ i, S (U i)), (∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (a i) =
      res inf_le_right (a j)) → ∃! b : S V, ∀ i, res (h i) b = a i

variable {X : Type} [TopologicalSpace X] {G Z : GS X} {I : Type}
instance (G : GS X) (V : Opens X) : Group (G.S V) := G.grp V

structure MapG (G Z : GS X) where
  p : ∀ V, G.S V →* Z.S V
  nat : ∀ {V W} (h : W ≤ V) (a : G.S V), Z.res h (p V a) = p W (G.res h a)

abbrev Family (G : GS X) := ∀ V, Subgroup (G.S V)

structure Subsheaf (A : Family G) : Prop where
  res : ∀ {V W} (h : W ≤ V) {a}, a ∈ A V → G.res h a ∈ A W
  local_mem : ∀ {J : Type} {V : Opens X} (U : J → Opens X) (h : ∀ i, U i ≤ V),
    iSup U = V → ∀ a : G.S V, (∀ i, G.res (h i) a ∈ A (U i)) → a ∈ A V

def EpiOn (q : MapG G Z) (A : Family G) : Prop :=
  ∀ V (z : Z.S V), ∃ (J : Type) (W : J → Opens X) (h : ∀ i, W i ≤ V),
    iSup W = V ∧ ∀ i, ∃ a ∈ A (W i), q.p _ a = Z.res (h i) z

def kerOn (q : MapG G Z) (A : Family G) : Family G := fun V => A V ⊓ (q.p V).ker
def imageOf (q : MapG G Z) (A : Family G) : Set (Z.S ⊤) :=
  {z | ∃ a ∈ A ⊤, q.p ⊤ a = z}

abbrev ZeroC (G : GS X) (U : I → Opens X) := ∀ i, G.S (U i)
abbrev OneC (G : GS X) (U : I → Opens X) := ∀ i j, G.S (U i ⊓ U j)
variable {U : I → Opens X}

def diff (f : ZeroC G U) : OneC G U :=
  fun i j => (G.res inf_le_left (f i))⁻¹ * G.res inf_le_right (f j)

def Cocycle (A : Family G) (c : OneC G U) : Prop :=
  (∀ i j, c i j ∈ A _) ∧ ∀ i j k (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j)
    (hk : V ≤ U k), G.res (le_inf hi hj) (c i j) * G.res (le_inf hj hk) (c j k) =
      G.res (le_inf hi hk) (c i k)

/-- Gauge orbit. Realize H¹ as a set of equivalence classes. -/
def orbit (A : Family G) (c : OneC G U) : Set (OneC G U) :=
  {d | ∃ a : ZeroC G U, (∀ i, a i ∈ A _) ∧ ∀ i j,
    d i j = (G.res inf_le_left (a i))⁻¹ * c i j * G.res inf_le_right (a j)}

def H1 (A : Family G) (U : I → Opens X) : Set (Set (OneC G U)) :=
  {s | ∃ c, Cocycle A c ∧ orbit A c = s}

/-- Inverse image of the base point under change of coefficients A → B.
The induced map sends the A-orbit of c to its B-orbit. -/
def pointedKer (A B : Family G) (U : I → Opens X) : Set (Set (OneC G U)) :=
  {s | ∃ c, Cocycle A c ∧ orbit A c = s ∧ orbit B c = orbit B 1}

def Lifts (q : MapG G Z) (A : Family G) (z : Z.S ⊤) (f : ZeroC G U) : Prop :=
  ∀ i, f i ∈ A _ ∧ q.p _ (f i) = Z.res le_top z

/-- Boundary on cover-liftable sections, extended by the empty set elsewhere. -/
def boundary (q : MapG G Z) (A : Family G) (U : I → Opens X) (z : Z.S ⊤) :
    Set (OneC G U) := {c | ∃ f, Lifts q A z f ∧ diff f = c}

def ExactRow (q : MapG G Z) (A : Family G) (U : I → Opens X) : Prop :=
  let L := {z | ∃ f : ZeroC G U, Lifts q A z f}
  let N := kerOn q A
  let δ := boundary q A U
  (∀ z (f : ZeroC G U), Lifts q A z f → δ z = orbit N (diff f) ∧ δ z ∈ H1 N U) ∧
  (∀ z, δ z = orbit N 1 ↔ z ∈ imageOf q A) ∧
  δ '' L = pointedKer N A U ∧
  ∀ z ∈ L, ∀ w ∈ L, δ z = δ w ↔ z * w⁻¹ ∈ imageOf q A

/-- Naturality and the resulting bijection of right cosets with the
intersection of the two pointed kernels, expressed by image and fibres. -/
theorem main : ∀ {X : Type} [TopologicalSpace X] {G Z : GS X} (q : MapG G Z)
    (F : Family G), Subsheaf F → EpiOn q F → ∀ {I : Type} (U : I → Opens X),
    iSup U = ⊤ → (∀ i (g : G.S (U i)), ∃ f ∈ F (U i), ∃ k ∈ (q.p (U i)).ker, g = f * k) →
    let C := kerOn q F
    let K := kerOn q ⊤
    let δ := boundary q F U
    ExactRow q F U ∧ ExactRow q ⊤ U ∧
    (∀ z (f : ZeroC G U), Lifts q F z f → boundary q ⊤ U z = orbit K (diff f)) ∧
    δ '' imageOf q ⊤ = pointedKer C F U ∩ pointedKer C K U ∧
    ∀ z ∈ imageOf q ⊤, ∀ w ∈ imageOf q ⊤, δ z = δ w ↔ z * w⁻¹ ∈ imageOf q F := by sorry

end OMA.S_mo_186186_c2
