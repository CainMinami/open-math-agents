-- corrects: mo-139433
import Mathlib

/-!
Is a closed set with orbit capacity zero automatically thin?, https://mathoverflow.net/questions/139433
Credit: @pankajarm
This is a partial answer. For a continuous action of an infinite group G with a Følner sequence on a non-empty compact
Hausdorff space X, `main` proves: (1) the converse of the question: if the action is free, every thin closed set has orbit
capacity zero; (2) the question has a positive answer for finite sets: if the action is free and minimal, every finite set
has orbit capacity zero and is thin; (3) freeness and minimality cannot both be dropped: some continuous action
of ℤ on a compact Hausdorff space has a closed set with orbit capacity zero for every Følner sequence that is not thin (the
proof uses translation on the one-point compactification of ℤ and the set {0, 1}). Whether orbit capacity zero implies thin for all closed sets of a free minimal action is not covered.
-/

namespace OMA.S_mo_139433_c2
open Set Filter Topology Pointwise

/-- `F` is a (left) Følner sequence: non-empty finite sets with `|gFₙ \ Fₙ| / |Fₙ| → 0` for every `g`. -/
def IsFolner {G : Type} [Group G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n => ((g • (F n : Set G)) \ F n).ncard / ((F n).card : ℝ)) atTop (𝓝 0)

/-- Orbit capacity (Definition 2 of the question). -/
noncomputable def ocap {G X : Type} [Group G] [MulAction G X] (F : ℕ → Finset G) (E : Set X) : ℝ :=
  limsup (fun n => 1 / ((F n).card : ℝ) *
    ⨆ x : X, ∑ g ∈ F n, E.indicator (fun _ => (1 : ℝ)) (g • x)) atTop

/-- `A ≲ U` (Definition 1 of the question). -/
def Dominates (G : Type) {X : Type} [Group G] [MulAction G X] [TopologicalSpace X] (A U : Set X) : Prop :=
  ∃ (M : ℕ) (V : Fin M → Set X) (g : Fin M → G), (∀ i, IsOpen (V i)) ∧ A ⊆ ⋃ i, V i ∧
    (∀ i, g i • V i ⊆ U) ∧ Pairwise fun i j => Disjoint (g i • V i) (g j • V j)

/-- A closed set is thin when it is dominated by every non-empty open set. -/
def Thin (G : Type) {X : Type} [Group G] [MulAction G X] [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ ∀ U : Set X, IsOpen U → U.Nonempty → Dominates G A U

theorem main :
    (∀ (G X : Type) [Group G] [Infinite G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G), IsFolner F →
      (∀ (g : G) (x : X), g • x = x → g = 1) →
        (∀ A : Set X, Thin G A → ocap F A = 0) ∧
        ((∀ x : X, Dense (MulAction.orbit G x)) → ∀ A : Set X, A.Finite → ocap F A = 0 ∧ Thin G A)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (Multiplicative ℤ) X),
      CompactSpace X ∧ T2Space X ∧ ContinuousConstSMul (Multiplicative ℤ) X ∧
      ∃ A : Set X, IsClosed A ∧ (∀ F : ℕ → Finset (Multiplicative ℤ), IsFolner F → ocap F A = 0) ∧
        ¬ Thin (Multiplicative ℤ) A) := by sorry

end OMA.S_mo_139433_c2
