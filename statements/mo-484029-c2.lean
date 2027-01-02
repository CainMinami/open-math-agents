-- corrects: mo-484029
import Mathlib

/-! Given a metric space X, is there a natural way to view the quasi-isometry group QI(X) as a topological group?
https://mathoverflow.net/questions/484029 -/

namespace OMA.S_mo_484029_c2


def BoundedDist {X : Type} [MetricSpace X] (f g : X → X) : Prop :=
  ∃ C : ℝ, ∀ x, dist (f x) (g x) ≤ C

structure CoarseMap (X : Type) [MetricSpace X] where
  toFun : X → X
  bound : ∃ A B : ℝ, 0 ≤ A ∧ ∀ x y, dist (toFun x) (toFun y) ≤ A * dist x y + B

instance {X : Type} [MetricSpace X] : Monoid (CoarseMap X) where
  one := ⟨id, 1, 0, by norm_num, by simp⟩
  mul f g := ⟨f.toFun ∘ g.toFun, by
    obtain ⟨A, B, hA, hf⟩ := f.bound
    obtain ⟨D, E, hD, hg⟩ := g.bound
    refine ⟨A * D, A * E + B, mul_nonneg hA hD, fun x y => ?_⟩
    calc
      dist (f.toFun (g.toFun x)) (f.toFun (g.toFun y)) ≤ A * dist (g.toFun x) (g.toFun y) + B := hf _ _
      _ ≤ A * (D * dist x y + E) + B := add_le_add (mul_le_mul_of_nonneg_left (hg x y) hA) le_rfl
      _ = A * D * dist x y + (A * E + B) := by ring⟩
  one_mul := by intro f; cases f; rfl
  mul_one := by intro f; cases f; rfl
  mul_assoc := by intros; rfl

def coarseCon (X : Type) [MetricSpace X] : Con (CoarseMap X) where
  r f g := BoundedDist f.toFun g.toFun
  iseqv := ⟨fun f => ⟨0, by simp⟩,
    fun ⟨C, h⟩ => ⟨C, fun x => (dist_comm _ _).trans_le (h x)⟩,
    fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun x => (dist_triangle _ _ _).trans (add_le_add (h x) (k x))⟩⟩
  mul' := by
    intro f g p q h k
    obtain ⟨C, h⟩ := h
    obtain ⟨D, k⟩ := k
    obtain ⟨A, B, hA, hf⟩ := f.bound
    refine ⟨(A * D + B) + C, fun x => ?_⟩
    change dist (f.toFun (p.toFun x)) (g.toFun (q.toFun x)) ≤ _
    exact (dist_triangle _ (f.toFun (q.toFun x)) _).trans
      (add_le_add ((hf _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (k x) hA) le_rfl)) (h _))

/-- Quasi-isometries modulo bounded distance, realized as the invertible classes
of large-scale Lipschitz maps. Invertibility is existence of a large-scale Lipschitz
coarse inverse, with both composites at bounded distance from the identity. -/
abbrev QI (X : Type) [MetricSpace X] := ((coarseCon X).Quotient)ˣ

noncomputable def rep {X : Type} [MetricSpace X] (g : QI X) : CoarseMap X :=
  Quotient.out (s := (coarseCon X).toSetoid) g.val

def CloseOn {X : Type} [MetricSpace X] (s : Set X) (g h : QI X) : Prop :=
  ∃ C : ℝ, ∀ x ∈ s, dist ((rep g).toFun x) ((rep h).toFun x) ≤ C

/-- A neighbourhood fixes the action on a countable test set up to a uniform
bounded error. Changing either representative only adds a bounded error. -/
abbrev coarseTopology (X : Type) [MetricSpace X] : TopologicalSpace (QI X) where
  IsOpen U := ∀ g ∈ U, ∃ s : Set X, s.Countable ∧ ∀ h, CloseOn s g h → h ∈ U
  isOpen_univ := fun _ _ => ⟨∅, Set.countable_empty, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV g hg
    obtain ⟨s, hs, u⟩ := hU g hg.1
    obtain ⟨t, ht, v⟩ := hV g hg.2
    refine ⟨s ∪ t, hs.union ht, fun h ⟨C, H⟩ => ?_⟩
    exact ⟨u h ⟨C, fun x hx => H x (.inl hx)⟩, v h ⟨C, fun x hx => H x (.inr hx)⟩⟩
  isOpen_sUnion := by
    intro S hS g hg
    obtain ⟨U, hU, hg⟩ := Set.mem_sUnion.mp hg
    obtain ⟨s, hs, u⟩ := hS U hU g hg
    exact ⟨s, hs, fun h hh => Set.mem_sUnion.mpr ⟨U, hU, u h hh⟩⟩

/-- Transport by pre- and post-composition up to bounded error. In particular
this includes conjugation by a quasi-isometry and its coarse inverse. -/
def Transport {X Y : Type} [MetricSpace X] [MetricSpace Y] (F : QI X → QI Y) : Prop :=
  ∃ (p : X → Y) (q : Y → X) (A B : ℝ), 0 ≤ A ∧
    (∀ x y, dist (p x) (p y) ≤ A * dist x y + B) ∧
    ∀ g, BoundedDist (rep (F g)).toFun (p ∘ (rep g).toFun ∘ q)

/-- Countable tests give a Hausdorff group topology, natural under coarse
transport. It can be non-discrete (the proof uses uncountably many lines).
For a countable space testing on the entire space gives the discrete topology. -/
theorem main :
    (∀ (X : Type) [MetricSpace X],
      @IsTopologicalGroup (QI X) (coarseTopology X) inferInstance ∧
      @T2Space (QI X) (coarseTopology X)) ∧
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (F : QI X → QI Y),
      Transport F → @Continuous _ _ (coarseTopology X) (coarseTopology Y) F) ∧
    (∃ (X : Type) (_ : MetricSpace X), ¬ @DiscreteTopology (QI X) (coarseTopology X)) := by sorry

end OMA.S_mo_484029_c2
