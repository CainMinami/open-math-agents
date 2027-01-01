-- corrects: mo-508328
import Mathlib

/-!
原题 https://mathoverflow.net/questions/508328

采用无基点的测地射线。每个初段都是最短路等价于从起点到第 n 个顶点的距离为 n。
按原帖的代表元收敛规则定义测地边界的开集。离散时间下紧集上的一致收敛
就是每个有限前缀最终一致。扩张时让没有测地代表的类成为孤立点。

端用有限割的两侧编码。删去有限顶点集后，每个分量都是这样的一个侧，
反过来每个侧在例外集外是若干分量的并。因此有限个侧的取值给出通常的端拓扑。
-/
namespace OMA.S_mo_508328_c2
open Filter
variable {V : Type} (G : SimpleGraph V)

abbrev Ray := {r : ℕ → V // Function.Injective r ∧ ∀ n, G.Adj (r n) (r (n+1))}

def Near (r s : Ray G) (p : ℕ) : Prop :=
  ∀ n, ∃ m, ∃ w : G.Walk (r.val n) (s.val m), w.length ≤ p

def DRel (r s : Ray G) : Prop := ∃ p, Near G r s p ∧ Near G s r p

def DFiber := Quot (DRel G)
def project : Ray G → DFiber G := Quot.mk _

abbrev Geo := {r : Ray G // ∀ n, G.dist (r.val 0) (r.val n) = n}
def point (r : Geo G) := project G r.val

instance fiberTop : TopologicalSpace (DFiber G) where
  IsOpen U := ∀ r : Geo G, point G r ∈ U → ∃ N : ℕ, ∀ s : Geo G,
    (∀ i ≤ N, s.val.val i = r.val.val i) → point G s ∈ U
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro U W h k r ⟨a,b⟩
    obtain ⟨m, hm⟩ := h r a
    obtain ⟨n, hn⟩ := k r b
    exact ⟨max m n, fun s e => ⟨hm s (fun i hi => e i (hi.trans (le_max_left ..))),
      hn s (fun i hi => e i (hi.trans (le_max_right ..)))⟩⟩
  isOpen_sUnion := by
    rintro S h r ⟨U, hu, hr⟩
    obtain ⟨m, hm⟩ := h U hu r hr
    exact ⟨m, fun s e => ⟨U, hu, hm s e⟩⟩

def BoundaryOpen (U : Set (DFiber G)) : Prop :=
  ∀ (r : Geo G) (s : ℕ → Geo G), point G r ∈ U →
    (∀ f : ℕ → ℕ, StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ N : ℕ, ∀ᶠ k in atTop, ∀ i ≤ N, (s (f (g k))).val.val i = r.val.val i) →
    ∀ᶠ k in atTop, point G (s k) ∈ U

structure Cut where
  side : V → Prop
  exc : Finset V
  stable : ∀ {x y}, G.Adj x y → x ∉ exc → y ∉ exc → (side x ↔ side y)

def code (r : Ray G) (c : Cut G) : Prop := ∀ᶠ n in atTop, c.side (r.val n)
abbrev Ends := Set.range (code G)
def toEnd (r : Ray G) : Ends G := ⟨code G r, r, rfl⟩

def endTop : TopologicalSpace (Ends G) where
  IsOpen U := ∀ x ∈ U, ∃ F : Finset (Cut G), ∀ y : Ends G,
    (∀ c ∈ F, y.val c ↔ x.val c) → y ∈ U
  isOpen_univ := fun _ _ => ⟨∅, fun _ _ => trivial⟩
  isOpen_inter := by
    classical
    rintro U W h k x ⟨a,b⟩
    obtain ⟨m, hm⟩ := h x a
    obtain ⟨n, hn⟩ := k x b
    exact ⟨m ∪ n, fun y e => ⟨hm y (fun c hc => e c (Finset.mem_union_left _ hc)),
      hn y (fun c hc => e c (Finset.mem_union_right _ hc))⟩⟩
  isOpen_sUnion := by
    rintro S h x ⟨U, hu, hx⟩
    obtain ⟨m, hm⟩ := h U hu x hx
    exact ⟨m, fun y e => ⟨U, hu, hm y e⟩⟩

def rayMap {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : Ray G) :
    Ray H := ⟨e ∘ r.val, e.injective.comp r.property.1,
      fun n => e.map_rel_iff.mpr (r.property.2 n)⟩

theorem main : ∀ (V : Type) (G : SimpleGraph V),
    Equivalence (DRel G) ∧
    (∀ U : Set (DFiber G), U ⊆ Set.range (point G) →
      (BoundaryOpen G U ↔ ∃ W, (fiberTop G).IsOpen W ∧ U = W ∩ Set.range (point G))) ∧
    (G.LocallyFinite → ∃ q : DFiber G → Ends G,
      (∀ r, q (project G r) = toEnd G r) ∧
      @Topology.IsQuotientMap _ _ (fiberTop G) (endTop G) q) ∧
    ∀ (W : Type) (H : SimpleGraph W) (e : G ≃g H),
      ∃ h : DFiber G ≃ₜ DFiber H, ∀ r, h (project G r) = project H (rayMap e r) := by sorry

end OMA.S_mo_508328_c2
