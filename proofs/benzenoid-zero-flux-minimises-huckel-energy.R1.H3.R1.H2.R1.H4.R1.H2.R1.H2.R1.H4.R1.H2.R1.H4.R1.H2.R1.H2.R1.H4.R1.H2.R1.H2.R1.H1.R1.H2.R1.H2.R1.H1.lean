import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
/-! The exact original arbitrary-size closed six-ring geometric seven-sector partition. All actual selected original sectors are nonempty, connected, hole-free, strictly smaller, with true cross-edge roots. Original problem credit @nlhoahiep; merged reduction authors; @damred. The three trimmed source blocks retain only actual used geometric declarations, with identical proof bodies; exact standalone proof must be freshly checked. -/

/- Exact previously verified source BenzenoidOriginalGeometryDefinitionsPureV1 49a2bcaa4c7bfa1ae0919d2006bd79b034aae3ef; all bodies unchanged. -/
/-! Exact pinned original statement definitions, private namespace for narrow mathematical source checking, no conjecture theorem. Original source ea989134 with original credit @nlhoahiep; actual original definitional bridge required. -/
namespace Astra2.BenzenoidPhysicalModelNarrow
open BigOperators

/-- Two cells of the hexagonal tiling share an edge. -/
def cellAdj (c d : ℤ × ℤ) : Prop :=
  d - c ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The edge-sharing graph of the cells. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel cellAdj

/-- The three cells (hexagons) around a vertex of the tiling. -/
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

/-- The six corners of a cell. -/
def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

/-- `H` is a benzenoid: nonempty, connected, and without holes. -/
def IsBenzenoid (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (cellGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- The vertices of the benzenoid `H`. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × Bool) :=
  H.biUnion corners

/-- `u v` is an edge of the benzenoid `H`. -/
def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H

end Astra2.BenzenoidPhysicalModelNarrow


/- Exact previously verified source BenzenoidOriginalClosedSixRingLocalPartitionAndJoinObligationsV2 9e3acb2aa1aebbf80ffa6d1ece88cdf49655d77d; retained declaration bodies only. -/
namespace Astra2.ClosedSixRingPhysicalLocalPartitionJoin
open Astra2.BenzenoidPhysicalModelNarrow
open scoped BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let root (a b:ℤ):Fin 7→(ℤ×ℤ):= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→
    ∃ p:Fin 7→Finset (ℤ×ℤ), (∀ i,root a b i∈p i) ∧
      (∀ c,c∈H↔∃ i,c∈p i) ∧ (∀ i j,i≠j→Disjoint (p i) (p j)) ∧
      (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=root a b i∧v=root a b j) ∧
      ∀ i,IsBenzenoid (p i) ∧ (p i).card<H.card

end Astra2.ClosedSixRingPhysicalLocalPartitionJoin


/- Exact previously verified source BenzenoidOneInteriorFillBaseGeometryOnlyNarrowV2 b2a8765d70e4f98aa405c66f5b9262139eda053a; all bodies unchanged. -/
/-! Exact role-private narrow original lattice filling prerequisites, extracted unchanged from the previously kernel-positive source f9e22068. Original credits including the original problem and merged reduction authors retained. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  induction H using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert c H hc ih =>
    obtain ⟨B,A,hB,hA⟩ := ih
    refine ⟨min B c.2,max A c.1,?_,?_⟩
    · intro a b hb h
      rcases Finset.mem_insert.mp h with e | h
      · have hb' : b < c.2 := lt_of_lt_of_le hb (min_le_right _ _)
        have he : b = c.2 := congrArg Prod.snd e
        exact (lt_irrefl _ ) (he ▸ hb')
      · exact hB a b (lt_of_lt_of_le hb (min_le_left _ _)) h
    · intro a b ha h
      rcases Finset.mem_insert.mp h with e | h
      · have ha' : c.1 < a := lt_of_le_of_lt (le_max_right _ _) ha
        have he : a = c.1 := congrArg Prod.fst e
        exact (lt_irrefl _ ) (he ▸ ha')
      · exact hA a b (lt_of_le_of_lt (le_max_left _ _) ha) h



end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOriginalClosedFullClusterDefinitionPureV1 bec8c0858119597c23741f2994984cae73aab93d; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalGeometryDataPureV1 6539fdd43ca1a641c001fb5b7d7166e3229817a7; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

def sixRingCenter (a b : ℤ) : Fin 6 → Vertex := ![(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)]
def sixRingPort (a b : ℤ) : Fin 6 → Vertex := ![(a,b,true),(a-1,b+1,false),(a,b+2,true),(a+1,b+1,false),(a+2,b,true),(a+1,b-1,false)]
def sixRingOuterRoot (a b : ℤ) : Fin 6 → Cell := ![(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
def sixRingAllRoot (a b : ℤ) : Fin 7 → Cell := ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
def sixRingNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex := ![![(a-1,b,false),(a-1,b+1,true)],![(a-1,b+2,true),(a-1,b+2,false)],![(a,b+2,false),(a+1,b+2,true)],![(a+2,b+1,true),(a+2,b,false)],![(a+2,b-1,false),(a+2,b-1,true)],![(a+1,b-1,true),(a,b-1,false)]]
def sixRingEnds (i : Fin 6) : Fin 2 → Fin 6 := ![![0,1],![1,2],![2,3],![3,4],![4,5],![5,0]] i
def sixRingVertex (a b : ℤ) : Fin 6 ⊕ Fin 6 → Vertex := Sum.elim (sixRingPort a b) (sixRingCenter a b)
def sixRingCluster (a b : ℤ) : Finset Vertex := Finset.univ.image (sixRingCenter a b)

lemma sixRingCluster_literal (a b:ℤ):
    sixRingCluster a b=({(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}:Finset Vertex) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    fin_cases i <;> simp [sixRingCenter]
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨5,Finset.mem_univ _,rfl⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidSixRingPhysicalRootIncidenceV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 f4296f0017d6cc4c89b3eee2d77f05b3274b72c2; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_center_central_root (a b : ℤ) (i : Fin 6) :
    (a+1,b+1)∈cellsOf (sixRingCenter a b i) := by
  fin_cases i <;> simp [sixRingCenter,cellsOf,Prod.mk.injEq] <;> omega
lemma sixRing_center_outer_root_iff (a b : ℤ) (i j : Fin 6) :
    sixRingOuterRoot a b i∈cellsOf (sixRingCenter a b j) ↔
      j∈Finset.univ.image (sixRingEnds i) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingOuterRoot,sixRingCenter,sixRingEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma sixRing_port_outer_root_iff (a b : ℤ) (i j : Fin 6) :
    sixRingOuterRoot a b i∈cellsOf (sixRingPort a b j) ↔
      j∈Finset.univ.image (sixRingEnds i) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingOuterRoot,sixRingPort,sixRingEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma sixRing_port_not_central_root (a b : ℤ) (i : Fin 6) :
    (a+1,b+1)∉cellsOf (sixRingPort a b i) := by
  fin_cases i <;> simp [sixRingPort,cellsOf,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorFillParityNarrowV1 db27b1033ece2a23d644c5582bdd9f83d25960cd; all bodies unchanged. -/
/-! Exact role-private narrow original lattice filling prerequisites, extracted unchanged from the previously kernel-positive source f9e22068. Original credits including the original problem and merged reduction authors retained. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]

lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]

theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]

lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOneInteriorFillCutV1GeometryOnlyV1 e5bc6bb138f22f0e321fa88b3a2429a4e4c1f337; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOneInteriorDualCycleV1GeometryOnlyV1 c2e4fa4c2451065037b98cc3dcdde4540ff112de; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel

theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOneInteriorDualTreeV1GeometryOnlyV1 3917f45a002f01907d3a2099cad31a359bcae1c1; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph

/-- If every cycle contains one fixed edge and that edge is not a bridge,
    deleting it gives a tree. -/
theorem mandatory_edge_tree {V : Type*} (G : SimpleGraph V) (x y : V)
    (hconn : G.Connected) (hnb : ¬ G.IsBridge s(x,y))
    (hcy : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.toSubgraph.Adj x y) :
    (G.deleteEdges {s(x,y)}).IsTree := by
  refine ⟨hconn.connected_delete_edge_of_not_isBridge hnb, ?_⟩
  intro u p hp
  have hle : G.deleteEdges {s(x,y)} ≤ G := SimpleGraph.deleteEdges_le _
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h => h)).mpr hp
  have h := hcy u (p.mapLe hle) hp'
  have ha := (SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp h
  have hd := p.toSubgraph.adj_sub ha
  exact (SimpleGraph.deleteEdges_adj.mp hd).2 (Set.mem_singleton _)

namespace FluxHex

/-- The diagonal endpoints of the unique complete triangular face are
    connected via its third cell even after their shared edge is deleted. -/
theorem unique_triangle_delete_diag_tree (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s) ⊆ H)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a,b,s))
    (x y : ↑(H : Set Cell)) (hx : x.val=(a+1,b)) (hy : y.val=(a,b+1)) :
    ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).IsTree := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let c : Cell := if s then (a,b) else (a+1,b+1)
  have hc : c ∈ H := by apply htri; cases s <;> simp [c,cellsOf]
  let z : ↑(H : Set Cell) := ⟨c,hc⟩
  have hz : z.val=c := rfl
  have hxz : G.Adj x z := by
    change cellGraph.Adj x.val z.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzy : G.Adj z y := by
    change cellGraph.Adj z.val y.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hxy : x≠y := by
    intro e
    have := congrArg Subtype.val e
    rw [hx,hy] at this
    simp [Prod.mk.injEq] at this
  have hnb : ¬ G.IsBridge s(x,y) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    have h₁ : (G.deleteEdges {s(x,y)}).Adj x z := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hzy.ne h.2) (fun h => hxy h.1)
    have h₂ : (G.deleteEdges {s(x,y)}).Adj z y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hzy,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxz.ne h.1.symm) (fun h => hxy h.2.symm)
    exact h₁.reachable.trans h₂.reachable
  apply mandatory_edge_tree G x y hB.2.1 hnb
  intro u p hp
  have he := every_dual_cycle_contains_unique_diagonal H hB a b s huniq p hp
  rw [←hx,←hy,SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at he
  obtain ⟨u',v',hh,hu,hv⟩ := he
  have eu : u'=x := Subtype.ext hu
  have ev : v'=y := Subtype.ext hv
  rwa [eu,ev] at hh


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOneInteriorLeafV5GeometryOnlyV2 8b36c97ad70c02151da16a8e3260471d58a3b93c; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite unicyclic graph with a distinguished triangle
    has a leaf outside that triangle unless the triangle is the entire graph. -/
theorem triangle_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V)
    (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hproper : ∃ w : V, w ∉ ({x,y,z} : Finset V)) :
    ∃ w : V, w ∉ ({x,y,z} : Finset V) ∧ G.degree w=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2 ≤ G.degree u := by
    have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa using ha
      · simpa using hb
    have h := Finset.card_le_card hsub
    simpa [hab,G.card_neighborFinset_eq_degree] using h
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3 ≤ G.degree u := by
    have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa using ha
      · simpa using hb
      · simpa using hc
    have h := Finset.card_le_card hsub
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using h
  by_contra hn
  push_neg at hn
  have hle (u : V) : 2 ≤ G.degree u := by
    by_cases h : u∈({x,y,z}:Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact two hxy hzx.symm hyz.ne
      · exact two hyz hxy.symm hzx.ne
      · exact two hzx hyz.symm hxy.ne
    · have hp := hconn.preconnected.degree_pos_of_nontrivial u
      have hh := hn u h
      omega
  have htotal : (∑ u : V, (2:ℕ)) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [Nat.mul_comm]
  have hdeg (u : V) : G.degree u=2 :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hle v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈({x,y,z}:Finset V)) :
      v∈({x,y,z}:Finset V) := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [e])
    have hvy : v≠y := fun e => hv (by simp [e])
    have hvz : v≠z := fun e => hv (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · have h := three hxy hzx.symm h hyz.ne hvy.symm hvz.symm
      rw [hdeg] at h; omega
    · have h := three hyz hxy.symm h hzx.ne hvz.symm hvx.symm
      rw [hdeg] at h; omega
    · have h := three hzx hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at h; omega
  obtain ⟨w,hw⟩ := hproper
  let f : V → Prop := fun u => u∈({x,y,z}:Finset V)
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x w
  have hfw : f w := he ▸ (show f x by simp [f])
  exact hw hfw

namespace FluxHex
open Astra2.BenzenoidPhysicalModelNarrow

theorem triple_subset_iff (H : Finset Cell) (v : Vertex) :
    cellsOf v ⊆ H ↔ v∈verts H ∧ (cellsOf v∩H).card=3 := by
  constructor
  · intro hs
    have he : cellsOf v∩H=cellsOf v := Finset.inter_eq_left.mpr hs
    have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
    obtain ⟨c,hc⟩ := hnon
    exact ⟨(vert_iff H v).mpr ⟨c,hs hc,hc⟩,by rw [he,cells_card]⟩
  · rintro ⟨hv,hc⟩
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hc,cells_card]

theorem unique_triple_subset (H : Finset Cell)
    (h : ((verts H).filter fun v => (cellsOf v∩H).card=3).card=1) :
    ∃ v : Vertex, cellsOf v⊆H ∧ ∀ w : Vertex, cellsOf w⊆H → w=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  have hvm : v∈(verts H).filter (fun w => (cellsOf w∩H).card=3) := by rw [hv];simp
  refine ⟨v,(triple_subset_iff _ _).mpr (Finset.mem_filter.mp hvm),?_⟩
  intro w hw
  have hm : w ∈ (verts H).filter (fun w => (cellsOf w∩H).card=3) := by
    rw [Finset.mem_filter]
    exact (triple_subset_iff H w).mp hw
  rw [hv,Finset.mem_singleton] at hm
  exact hm


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidOneInteriorPhysicalLeafV5GeometryOnlyV1PhysicalRepairV1 9398f7b9865a68907e33942ae2a8d89a0a491a96; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Every larger physical benzenoid with one complete triangle has a genuine
    dual leaf not in that triangle. -/
theorem one_interior_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (hproper : ∃ w∈H, w∉cellsOf (a,b,s)) :
    ∃ u : ↑(H : Set Cell), u.val∉cellsOf (a,b,s) ∧
      (cellGraph.induce (H : Set Cell)).degree u=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let x : ↑(H : Set Cell) := ⟨(a+1,b),htri (by cases s <;> simp [cellsOf])⟩
  let y : ↑(H : Set Cell) := ⟨(a,b+1),htri (by cases s <;> simp [cellsOf])⟩
  let c : Cell := if s then (a,b) else (a+1,b+1)
  let z : ↑(H : Set Cell) := ⟨c,htri (by cases s <;> simp [c,cellsOf])⟩
  have hx : x.val=(a+1,b) := rfl
  have hy : y.val=(a,b+1) := rfl
  have hz : z.val=c := rfl
  have hxy : G.Adj x y := by
    change cellGraph.Adj x.val y.val
    rw [hx,hy]
    apply (grid_neighbors ..).mpr
    right; right; right; right; right
    congr <;> omega
  have hyz : G.Adj y z := by
    change cellGraph.Adj y.val z.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzx : G.Adj z x := by
    change cellGraph.Adj z.val x.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have tree := unique_triangle_delete_diag_tree H hB a b s htri huniq x y hx hy
  have hmem : s(x,y) ∈ G.edgeFinset := by
    simpa using hxy
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have hcd : (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = Nat.card ↑(H : Set Cell) := by
    simpa only [Nat.card_coe_set_eq] using hcard
  rw [SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hxy)] at hcd
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell) := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    exact hcd
  have hcore (v : ↑(H : Set Cell)) :
      v∈({x,y,z}:Finset ↑(H : Set Cell)) ↔ v.val∈cellsOf (a,b,s) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,hx,hy,hz]
    cases s <;> simp [c,cellsOf] <;> tauto
  obtain ⟨w,hw,hwo⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  have hnoncore : w'∉({x,y,z}:Finset ↑(H : Set Cell)) :=
    fun h => hwo ((hcore w').mp h)
  obtain ⟨u,hu,hd⟩ := triangle_outside_leaf G hB.2.1 hgcard x y z hxy hyz hzx
    ⟨w',hnoncore⟩
  exact ⟨u,fun h => hu ((hcore u).mpr h),hd⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorEraseLeafV3GeometryOnlyV2 8675b88c1c151e39c71dbecdd2b7c0d948ba76a8; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Deleting a genuine leaf cell preserves both adjacently connected region
    and connected empty-cell complement. This is general, not a finite test. -/
theorem benzenoid_erase_dual_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u : ↑(H : Set Cell)) (hdeg : (cellGraph.induce (H : Set Cell)).degree u=1) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  change G.degree u=1 at hdeg
  obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let T := H.erase u.val
  have hwT : w.val∈T := by
    refine Finset.mem_erase.mpr ⟨?_,w.property⟩
    intro e
    exact hw.ne (Subtype.ext e.symm)
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : G.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hB.2.1.induce_compl_singleton_of_degree_eq_one hdeg).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
        let l' : ↑(H:Set Cell) := ⟨l,hL⟩
        have hR' : G.Adj u r' := hr
        have hL' : G.Adj u l' := hl
        have e : r=l := congrArg Subtype.val ((hunique r' hR').trans (hunique l' hL').symm)
        unfold r l at e
        have := (Prod.mk.inj e).1
        omega
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (T:Set Cell)ᶜ = (H:Set Cell)ᶜ ∪ {u.val} := by
    ext d
    change d∉H.erase u.val ↔ d∉H ∨ d=u.val
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u.val}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (T:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  exact ⟨⟨w.val,hwT⟩,hConnT,hC⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorGraftOrderV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1 8935e5eeff789fc2c3294de5bf603b83554626a0; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)

/-- The arbitrary-size physical one-interior-vertex geometry is a genuine
    triangle core followed by successive single-edge grafts. -/
theorem one_interior_graft_order (H : Finset Cell) (a b : ℤ) (s : Bool)
    (hB : IsBenzenoid H)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    GraftedCells (cellsOf (a,b,s)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=cellsOf (a,b,s)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉cellsOf (a,b,s) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn htri)
      obtain ⟨u,hu,hdeg⟩ := one_interior_physical_leaf H hB a b s htri huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have htriS : cellsOf (a,b,s)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hu (e ▸ hw),htri hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=(a,b,s) :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS htriS huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv,hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hv.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

/-- The actual registered predicate with exactly one triple vertex produces
    a concrete triangular core/graft history. -/
theorem one_interior_graft_of_card (H : Finset Cell) (hB : IsBenzenoid H)
    (h : ((verts H).filter fun w => (cellsOf w∩H).card=3).card=1) :
    ∃ a b : ℤ, ∃ s : Bool, GraftedCells (cellsOf (a,b,s)) H := by
  obtain ⟨⟨a,b,s⟩,htri,huniq⟩ := unique_triple_subset H h
  exact ⟨a,b,s,one_interior_graft_order H a b s hB htri huniq⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorSectorPartitionV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1 1dfedd8f1c83afe33cbfda60e259504fd1170eef; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma core_subset_of_grafted {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft (core : Fin 3 → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartition core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorSectorVerticesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 bc83686681cbc540f3f302505246c2e015913441; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOneInteriorActualPartitionV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 748d03d3d0b560aa0d94fc194f5b412c4c435c36; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

lemma coreCells_image (a b : ℤ) (s : Bool) :
    Finset.univ.image (coreCells a b s)=cellsOf (a,b,s) := by
  classical
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> cases s <;> simp [coreCells,cellsOf]
  · intro hc
    cases s
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

lemma coreCells_injective (a b : ℤ) (s : Bool) : Function.Injective (coreCells a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,Prod.mk.injEq] <;> omega

lemma coreCells_adj (a b : ℤ) (s : Bool) (i j : Fin 3) (hne : i≠j) :
    cellGraph.Adj (coreCells a b s i) (coreCells a b s j) := by
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega

theorem actual_one_interior_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    Nonempty (SectorPartition (coreCells a b s) H) := by
  have g := one_interior_graft_order H a b s hB htri huniq
  rw [←coreCells_image] at g
  exact sector_partition_of_graft _ (coreCells_injective a b s) H g

/-- No genuine sector contains a triple vertex: the unique original triple
    requires all three distinct core cells, in different sectors. -/
theorem actual_sector_no_triple (H : Finset Cell) (a b : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ∀ v∈verts (p.part i), (cellsOf v∩p.part i).card≤2 := by
  intro v hv
  by_contra hn
  have hcard : (cellsOf v∩p.part i).card=3 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left :
      cellsOf v∩p.part i⊆cellsOf v)
    rw [cells_card] at hc
    omega
  have he : cellsOf v∩p.part i=cellsOf v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have hsub : cellsOf v⊆p.part i := Finset.inter_eq_left.mp he
  have hv0 := huniq v (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hji⟩ := exists_ne i
  have hcore : coreCells a b s j∈cellsOf v := by
    rw [hv0,←coreCells_image]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hj : coreCells a b s j∈p.part j :=
    core_subset_of_grafted (p.graft j) (by simp)
  exact Finset.disjoint_left.mp (p.disj i j hji.symm) (hsub hcore) hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidTerminalCoordinatesDataV1 1e28c7fe5d994c03a31936f73ab5485c827548fe; all bodies unchanged. -/

/-! Exact local coordinate geometry from the pinned original physical
hexagonal lattice, isolated from the large spectral/topological imports.
The two neighbor identities are generic in the original already-proved
lace classification and do not duplicate that global prerequisite. -/
namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

abbrev UpClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false)

abbrev DownClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true)

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

/-- Translation of an actual lattice vertex from its origin coordinates. -/
def terminalTranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (a+v.1,b+v.2.1,v.2.2)

lemma terminalTranslate_injective (a b : ℤ) : Function.Injective (terminalTranslate a b) := by
  rintro ⟨x,y,s⟩ ⟨u,v,t⟩ h
  simp only [terminalTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩

lemma terminal_translate (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k=terminalTranslate a b (terminal 0 0 s k) := by
  fin_cases k <;> cases s
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

lemma terminalNext_translate (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminalNext a b s i k=terminalTranslate a b (terminalNext 0 0 s i k) := by
  fin_cases i <;> fin_cases k <;> cases s
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b-1,false)=(a+(1:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b-1,true)=(a+(1:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b+1,false)=(a+(-1:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b+1,true)=(a+(-1:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b+1,false)=(a+(0:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,true)=(a+(-1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,false)=(a+(1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,true)=(a+(0:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

/-- The six small finite facts are checked at the literal origin
inside the kernel and transported by the injective integer translation.
This avoids repeating symbolic arithmetic for every index combination. -/
lemma origins_terminal_injective :
    ∀ (s : Bool) (i j : Fin 3),terminal 0 0 s i=terminal 0 0 s j→i=j := by
  decide +kernel

lemma origins_terminal_color :
    ∀ (s : Bool) (k : Fin 3),(terminal 0 0 s k).2.2= !s := by
  decide +kernel

lemma origins_terminal_not_center :
    ∀ (s : Bool) (k : Fin 3),terminal 0 0 s k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_center :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_terminal :
    ∀ (s : Bool) (i k l : Fin 3),terminalNext 0 0 s i k≠terminal 0 0 s l := by
  decide +kernel

lemma origins_next_injective_offdiag :
    ∀ (s : Bool) (i k l : Fin 3),i≠k→i≠l→k≠l→
      terminalNext 0 0 s i k≠terminalNext 0 0 s i l := by
  decide +kernel

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  intro i j h
  rw [terminal_translate a b s i,terminal_translate a b s j] at h
  exact origins_terminal_injective s i j (terminalTranslate_injective a b h)

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  rw [terminal_translate]
  exact origins_terminal_color s k

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  rw [terminal_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_terminal_not_center s k (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  rw [terminalNext_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_next_not_center s i k hik (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  rw [terminalNext_translate,terminal_translate]
  intro h
  exact origins_next_not_terminal s i k l (terminalTranslate_injective a b h)

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  rw [terminalNext_translate a b s i k,terminalNext_translate a b s i l]
  intro h
  exact origins_next_injective_offdiag s i k l hik hil hkl (terminalTranslate_injective a b h)

end Astra2.BenzenoidTerminalCoordinates


/- Exact previously verified source BenzenoidTerminalCoordinatesCornersV1 167a358393a43615b18250c9fda479a28ba470fa; all bodies unchanged. -/

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

def terminalCellTranslate (a b : ℤ) (c : Cell) : Cell :=
  (a+c.1,b+c.2)

def terminalTranslateEmbedding (a b : ℤ) : Vertex ↪ Vertex :=
  ⟨terminalTranslate a b,terminalTranslate_injective a b⟩

lemma terminalCoreCells_translate (a b : ℤ) (s : Bool) (i : Fin 3) :
    coreCells a b s i=terminalCellTranslate a b (coreCells 0 0 s i) := by
  fin_cases i <;> cases s
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a+1,b+1)=(a+(1:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b)=(a+(0:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b=b+(0:ℤ); omega)

/-- All six corners translate by exactly the same injective physical
vertex map. Finite intersection of the original cell corners therefore
commutes with actual integer translation, not just their number. -/
lemma terminalCorners_translate (a b : ℤ) (c : Cell) :
    corners (terminalCellTranslate a b c)=(corners c).map (terminalTranslateEmbedding a b) := by
  rcases c with ⟨x,y⟩
  have hx : a+x-1=a+(x-1) := by omega
  have hy : b+y-1=b+(y-1) := by omega
  simp [terminalCellTranslate,corners,Finset.map_insert,Finset.map_singleton,
    terminalTranslateEmbedding,terminalTranslate,hx,hy]

lemma origins_core_corners_inter :
    ∀ (s : Bool) (i j k : Fin 3),i≠j→i≠k→j≠k→
      corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)={(0,0,s),terminal 0 0 s k} := by
  decide +kernel

lemma origins_core_terminal_mem :
    ∀ (s : Bool) (i k : Fin 3),terminal 0 0 s k∈corners (coreCells 0 0 s i)↔i≠k := by
  decide +kernel

lemma origins_core_center_mem :
    ∀ (s : Bool) (i : Fin 3),(0,0,s)∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  let E := terminalTranslateEmbedding a b
  have hc : E (0,0,s)=(a,b,s) := by simp [E,terminalTranslateEmbedding,terminalTranslate]
  have ht : E (terminal 0 0 s k)=terminal a b s k := (terminal_translate a b s k).symm
  calc
    _ = (corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)).map E := by
      rw [terminalCoreCells_translate a b s i,terminalCoreCells_translate a b s j,
        terminalCorners_translate a b (coreCells 0 0 s i),
        terminalCorners_translate a b (coreCells 0 0 s j),Finset.map_inter]
    _ = ({(0,0,s),terminal 0 0 s k} : Finset Vertex).map E := by
      rw [origins_core_corners_inter s i j k hij hik hjk]
    _ = _ := by rw [Finset.map_insert,Finset.map_singleton,hc,ht]

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  rw [terminal_translate a b s k,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i)]
  change terminalTranslateEmbedding a b (terminal 0 0 s k)∈
      (corners (coreCells 0 0 s i)).map (terminalTranslateEmbedding a b) ↔ i≠k
  rw [Finset.mem_map']
  exact origins_core_terminal_mem s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  have hc : terminalTranslateEmbedding a b (0,0,s)=(a,b,s) := by
    simp [terminalTranslateEmbedding,terminalTranslate]
  rw [←hc,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i),Finset.mem_map']
  exact origins_core_center_mem s i

end Astra2.BenzenoidTerminalCoordinates


/- Exact previously verified source BenzenoidTerminalCoordinatesNeighborsV1 cd8acd8c48c6f21e317b054b12f4aa9550cfebb7; all bodies unchanged. -/

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma terminalCellTranslate_injective (a b : ℤ) :
    Function.Injective (terminalCellTranslate a b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [terminalCellTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega⟩

def terminalCellTranslateEmbedding (a b : ℤ) : Cell ↪ Cell :=
  ⟨terminalCellTranslate a b,terminalCellTranslate_injective a b⟩

lemma terminalCellsOf_translate (a b : ℤ) (u : Vertex) :
    cellsOf (terminalTranslate a b u)=(cellsOf u).map (terminalCellTranslateEmbedding a b) := by
  rcases u with ⟨x,y,s⟩
  have hx : a+x+1=a+(x+1) := by omega
  have hy : b+y+1=b+(y+1) := by omega
  cases s <;>
    simp [terminalTranslate,cellsOf,Finset.map_insert,Finset.map_singleton,
      terminalCellTranslateEmbedding,terminalCellTranslate,hx,hy]

/-- The actual singleton physical edge relation, including the
intersection cardinality of the two incident-cell triangles, commutes
with integer translation. -/
lemma terminalEdge_translate (a b : ℤ) (c : Cell) (u v : Vertex) :
    IsEdge {terminalCellTranslate a b c} (terminalTranslate a b u) (terminalTranslate a b v) ↔
      IsEdge {c} u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  have hmem (w : Vertex) : terminalCellTranslate a b c∈
      (cellsOf w).map (terminalCellTranslateEmbedding a b) ↔ c∈cellsOf w :=
    Finset.mem_map' (terminalCellTranslateEmbedding a b)
  simp only [edge_singleton_lace_iff,lace,terminalCellsOf_translate,
    ←Finset.map_inter,Finset.card_map,heq,hmem]

def terminalUntranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (v.1-a,v.2.1-b,v.2.2)

lemma terminalTranslate_untranslate (a b : ℤ) (v : Vertex) :
    terminalTranslate a b (terminalUntranslate a b v)=v := by
  rcases v with ⟨x,y,t⟩
  simp [terminalTranslate,terminalUntranslate,Prod.mk.injEq] <;> omega

/-- The actual public corner-incidence equivalence, proved from
the same lattice definitions without importing the spectral graph. -/
lemma exact_corner_iff (c : Cell) (v : Vertex) : v∈corners c ↔ c∈cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

instance decidableSingletonEdge (H : Finset Cell) (u v : Vertex) :
    Decidable (IsEdge H u v) := by
  unfold IsEdge
  infer_instance

abbrev CoreOriginCorner (s : Bool) (i : Fin 3) :=
  {v : Vertex // v∈corners (coreCells 0 0 s i)}

/-- The exact literal six-corner kernel checks at the origin. A
non-corner cannot be a singleton cell edge, so these checks exhaust all
actual candidate neighbors without any arbitrary coordinate bound. -/
lemma origins_center_neighbors_check :
    ∀ (s : Bool) (i : Fin 3) (v : CoreOriginCorner s i),
      IsEdge {coreCells 0 0 s i} (0,0,s) v.val ↔
        ∃ k : Fin 3,i≠k ∧ v.val=terminal 0 0 s k := by
  decide +kernel

lemma origins_terminal_neighbors_check :
    ∀ (s : Bool) (i k : Fin 3),i≠k→∀ v : CoreOriginCorner s i,
      IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v.val ↔
        v.val=(0,0,s) ∨ v.val=terminalNext 0 0 s i k := by
  decide +kernel

lemma origins_next_mem :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma origins_core_center_neighbors (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (0,0,s) v ↔
      ∃ k : Fin 3,i≠k ∧ v=terminal 0 0 s k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_center_neighbors_check s i ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro ⟨k,hk,hv'⟩
      subst v
      exact False.elim (hv ((origins_core_terminal_mem s i k).mpr hk))

lemma origins_core_terminal_neighbors (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v ↔
      v=(0,0,s) ∨ v=terminalNext 0 0 s i k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_terminal_neighbors_check s i k hik ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro (rfl|rfl)
      · exact False.elim (hv (origins_core_center_mem s i))
      · exact False.elim (hv (origins_next_mem s i k hik))

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3,i≠k ∧ v=terminal a b s k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (0,0,s) w := by
      rw [terminalCoreCells_translate a b s i,←hc,←hv,terminalEdge_translate]
    _ ↔ ∃ k : Fin 3,i≠k ∧ w=terminal 0 0 s k :=
      origins_core_center_neighbors s i w
    _ ↔ _ := by
      constructor
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,?_⟩
        rw [terminal_translate a b s k,←hw,hv]
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,terminalTranslate_injective a b ?_⟩
        rw [hv,hw,terminal_translate a b s k]

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) w := by
      rw [terminalCoreCells_translate a b s i,terminal_translate a b s k,←hv,terminalEdge_translate]
    _ ↔ w=(0,0,s) ∨ w=terminalNext 0 0 s i k :=
      origins_core_terminal_neighbors s i k hik w
    _ ↔ _ := by
      constructor
      · rintro (hw|hw)
        · exact Or.inl (hv.symm.trans ((congrArg (terminalTranslate a b) hw).trans hc))
        · right
          rw [terminalNext_translate a b s i k,←hw,hv]
      · rintro (hw|hw)
        · left
          apply terminalTranslate_injective a b
          rw [hv,hw,hc]
        · right
          apply terminalTranslate_injective a b
          rw [hv,hw,terminalNext_translate a b s i k]

end Astra2.BenzenoidTerminalCoordinates


/- Exact previously verified source BenzenoidOneInteriorTerminalsV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 8e6fb2874326db593e91d7e8506c4919f7eb6fcf; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_injective a b s

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_color a b s k

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_ne_center a b s k

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  exact Astra2.BenzenoidTerminalCoordinates.core_corners_inter a b s i j k hij hik hjk

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_mem_iff a b s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_mem a b s i

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  exact Astra2.BenzenoidTerminalCoordinates.edge_singleton_lace_iff c u v

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_neighbors a b s i v

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_neighbors a b s i k hik v

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_center a b s i k hik

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_terminal a b s i k l

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_inj_offdiag a b s i k l hik hil hkl


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalPortCenterLacesFusedV2 51a0ed1ac9b474b8fc484b2ebbd8dfc163532062; all bodies unchanged. -/

/- Exact original source BenzenoidSixRingPhysicalPortLacesV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 cf0e26a04eeee5d0b8ef3821e039485101fa6f0e. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_port_center_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingCenter a b j) (sixRingPort a b i) ↔ i=j := by
  fin_cases i <;> fin_cases j <;> simp [sixRingCenter,sixRingPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma sixRing_port_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingPort a b i) (sixRingPort a b j) ↔ False := by
  fin_cases i <;> fin_cases j <;> simp [sixRingPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma sixRing_port_is_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3,sixRingPort a b i=
      terminal (sixRingCenter a b i).1 (sixRingCenter a b i).2.1 (sixRingCenter a b i).2.2 j := by
  fin_cases i <;> simp [sixRingPort,sixRingCenter,terminal,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original source BenzenoidSixRingPhysicalCenterLacesV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 60cd2a6433ed8a7061ffc3391799b52435b45460. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_center_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingCenter a b i) (sixRingCenter a b j) ↔ (i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=2)∨(i=2∧j=1)∨(i=2∧j=3)∨(i=3∧j=2)∨(i=3∧j=4)∨(i=4∧j=3)∨(i=4∧j=5)∨(i=5∧j=4)∨(i=5∧j=0)∨(i=0∧j=5) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidTwoAdjacentFillSupportV1GeometryOnlyV1 bdf98bede9ad245d4190d7a81370a023a35f08fb; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry


/- Exact previously verified source BenzenoidTwoAdjacentCycleSupportV1GeometryOnlyV1 05a6c3e2567632419c53e11e7fe3de27e4d4dec0; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the union of complete triangular faces. -/
theorem dual_cycle_edges_in_complete_triangles (H C : Finset Cell) (hB : IsBenzenoid H)
    (hcore : ∀ w : Vertex, cellsOf w⊆H → cellsOf w⊆C)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    x.val∈C ∧ y.val∈C := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : (a,b)∈C ∧ (a+1,b)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have VC (a b : ℤ) (hn : v a b≠0) : (a,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have DC (a b : ℤ) (hn : d a b≠0) : (a+1,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidCoreCombinatoricsNarrowV4 cf27ee5a2b95cd2473009ae97f3d690d07ae35d0; all bodies unchanged. -/

namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph

/-- An induced complete triple cannot straddle a unique cross edge. -/
theorem three_clique_one_bridge_side {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H L R T : Finset V) (hunion : L∪R=H)
    (hdisj : Disjoint L R) (hT : T⊆H) (hcard : T.card=3)
    (hadj : ∀ c∈T,∀ d∈T,c≠d→G.Adj c d)
    (x y : V) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,G.Adj c d→c=x∧d=y) :
    T⊆L∨T⊆R := by
  classical
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  obtain ⟨c,hcT,hcn⟩ := Finset.not_subset.mp hr
  obtain ⟨d,hdT,hdn⟩ := Finset.not_subset.mp hl
  have HC := hT hcT
  have HD := hT hdT
  rw [←hunion] at HC HD
  have hc : c∈L := (Finset.mem_union.mp HC).resolve_right hcn
  have hd : d∈R := (Finset.mem_union.mp HD).resolve_left hdn
  have hsub : T⊆({x,y}:Finset V) := by
    intro z hz
    have HZ := hT hz
    rw [←hunion] at HZ
    rcases Finset.mem_union.mp HZ with HZ|HZ
    · have hzd : z≠d := fun e=>Finset.disjoint_left.mp hdisj HZ (e.symm ▸ hd)
      have hz0 := (hcross z HZ d hd (hadj z hz d hdT hzd)).1
      simp [hz0]
    · have hcz : c≠z := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ HZ)
      have hz0 := (hcross c hc z HZ (hadj c hcT z hz hcz)).2
      simp [hz0]
  have hle := Finset.card_le_card hsub
  have hxy : x≠y := fun e=>Finset.disjoint_left.mp hdisj hx (e.symm ▸ hy)
  rw [hcard,Finset.card_pair hxy] at hle
  omega

/-- The two two-cell intersections of a possible common physical
terminal cover its three cells whenever their original cores intersect
in at most one cell. This uses only finite set cardinalities. -/
theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)

/-- If every point of the original set has an edge to its connected
outside, removing arbitrary additional points from the set cannot
disconnect the complement. This is the actual hole-free inheritance
used by edge-disjoint dual core subsets. -/
theorem complement_connected_of_external_neighbor {V : Type*}
    (G : SimpleGraph V) (H S : Set V) (hs : S⊆H)
    (hc : (G.induce Hᶜ).Connected)
    (hout : ∀ c∈H, ∃ d, d∉H ∧ G.Adj c d) :
    (G.induce Sᶜ).Connected := by
  classical
  let L := G.induce Sᶜ
  let K := G.induce Hᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑Sᶜ) : ∃ v : ↑Hᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨d,hd,had⟩ := hout u.val hu
      let v : ↑Hᶜ := ⟨d,hd⟩
      have h : L.Adj u (f v) := had
      exact ⟨v,h.reachable⟩
    · let v : ↑Hᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hc.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hc x y).map f).trans hy.symm)

end Astra2.BenzenoidCoreCombinatorics


/- Exact previously verified source BenzenoidOriginalPureClosedClusterLaceCycleBaseV1 a7a45fb24110ebf29b96bbef2d1e1113acbb1d9c; retained declaration bodies only. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalClosedGeometryPureV1 da8f6ece9c4506ba6c922c32ea618494b4415200; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open FluxCycle Finset
open scoped SimpleGraph BigOperators

lemma sixRingVertex_injective (a b : ℤ) : Function.Injective (sixRingVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [sixRingVertex,sixRingPort,sixRingCenter,Prod.mk.injEq] <;> omega
lemma sixRingAllRoot_injective (a b : ℤ) : Function.Injective (sixRingAllRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sixRingAllRoot,Prod.mk.injEq] <;> omega
lemma sixRing_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (j : Fin 6) :
    cellsOf (sixRingCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
lemma sixRing_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (j : Fin 6) :
    ¬cellsOf (sixRingPort a b j)⊆H := by
  intro hf
  have hno : sixRingPort a b j ∉ sixRingCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := sixRingVertex_injective a b
      (show sixRingVertex a b (Sum.inr i)=sixRingVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : sixRingCenter a b j∈sixRingCluster a b := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (sixRing_port_center_lace_iff a b j j).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega
lemma sixRing_ends_zero (i : Fin 6) : sixRingEnds i 0=i := by
  fin_cases i <;> rfl
lemma sixRing_outer_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 6) :
    sixRingOuterRoot a b i∈H := by
  have h := (sixRing_center_outer_root_iff a b i i).mpr (by
    simpa only [sixRing_ends_zero] using Finset.mem_image_of_mem (sixRingEnds i) (Finset.mem_univ (0:Fin 2)))
  exact sixRing_center_full hC i h
lemma sixRing_all_root_zero (a b : ℤ) : sixRingAllRoot a b 0=(a+1,b+1) := rfl
lemma sixRing_all_root_succ (a b : ℤ)(i:Fin 6) :
    sixRingAllRoot a b i.succ=sixRingOuterRoot a b i := by
  fin_cases i <;> rfl
lemma sixRing_all_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 7) :
    sixRingAllRoot a b i∈H := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [sixRing_all_root_zero]
    exact sixRing_center_full hC 0 (sixRing_center_central_root a b 0)
  · rw [sixRing_all_root_succ]
    exact sixRing_outer_root_mem hC j
lemma sixRing_outer_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (sixRingOuterRoot a b i) d := by
  have hi : sixRingOuterRoot a b i∈cellsOf (sixRingPort a b i) :=
    (sixRing_port_outer_root_iff a b i i).mpr (by simpa only [sixRing_ends_zero] using Finset.mem_image_of_mem (sixRingEnds i) (Finset.mem_univ (0:Fin 2)))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (sixRing_no_full_port hC i)
  exact ⟨d,hout,sector_cells_adj hi hd (fun e=>hout (e ▸ sixRing_outer_root_mem hC i))⟩
lemma sixRing_core_to_outer_adj (a b : ℤ)(j:Fin 6) :
    cellGraph.Adj (sixRingAllRoot a b 0) (sixRingAllRoot a b j.succ) := by
  fin_cases j <;> simp [sixRingAllRoot,grid_neighbors,Prod.mk.injEq] <;> omega
lemma sixRing_root_path_adj (a b : ℤ)(j:Fin 6) :
    cellGraph.Adj (sixRingAllRoot a b j.castSucc) (sixRingAllRoot a b j.succ) := by
  fin_cases j <;> simp [sixRingAllRoot,grid_neighbors,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalCycleFlagsPureV1 859c2c8a1fcfd7ab90299103aea71e58d9698f04; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open FluxCycle Finset
open scoped SimpleGraph BigOperators
theorem sixRing_physical_path_cycle_zero (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (sixRingCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (h02 : flag p (sixRingAllRoot a b 0) (sixRingAllRoot a b 2)=0)
    (h03 : flag p (sixRingAllRoot a b 0) (sixRingAllRoot a b 3)=0)
    (h04 : flag p (sixRingAllRoot a b 0) (sixRingAllRoot a b 4)=0)
    (h05 : flag p (sixRingAllRoot a b 0) (sixRingAllRoot a b 5)=0)
    (h06 : flag p (sixRingAllRoot a b 0) (sixRingAllRoot a b 6)=0)
    (h61 : flag p (sixRingAllRoot a b 6) (sixRingAllRoot a b 1)=0)
    : ∀ i : Fin 6,flag p (sixRingAllRoot a b i.castSucc) (sixRingAllRoot a b i.succ)=0 := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hport0 : U a b=0 := Uout _ _ (sixRing_no_full_port hC 0)
  have hport1 : D (a-1) (b+1)=0 := Dout _ _ (sixRing_no_full_port hC 1)
  have hport2 : U a (b+2)=0 := Uout _ _ (sixRing_no_full_port hC 2)
  have hport3 : D (a+1) (b+1)=0 := Dout _ _ (sixRing_no_full_port hC 3)
  have hport4 : U (a+2) b=0 := Uout _ _ (sixRing_no_full_port hC 4)
  have hport5 : D (a+1) (b-1)=0 := Dout _ _ (sixRing_no_full_port hC 5)
  have z0 : d a b=0 := h61
  have z5 : v (a+1) b=0 := by
    change flag p (a+1,b) (a+1,b+1)=0
    rw [flag_symm p]
    exact h06
  have z4 : d (a+1) b=0 := by
    have H : flag p (a+2,b) (a+1,b+1)=0 := by
      rw [flag_symm p]
      exact h05
    simpa only [d,show a+1+1=a+2 by omega] using H
  have z3 : h (a+1) (b+1)=0 := by
    change flag p (a+1,b+1) (a+2,b+1)=0 at h04
    simpa only [show a+1+1=a+2 by omega,h] using h04
  have z2 : v (a+1) (b+1)=0 := by
    change flag p (a+1,b+1) (a+1,b+2)=0 at h03
    simpa only [v,show b+1+1=b+2 by omega] using h03
  have z1 : d a (b+1)=0 := by
    change flag p (a+1,b+1) (a,b+2)=0 at h02
    simpa only [d,show b+1+1=b+2 by omega] using h02
  have c0 : D a b=0 := by
    have E:=eD a b
    rw [z0,hport0,zero_add] at E
    exact E
  have c5 : U (a+1) b=0 := by
    have E:=eV (a+1) b
    rw [z5,show a+1-1=a by omega,c0,add_zero] at E
    exact E
  have c4 : D (a+1) b=0 := by
    have E:=eD (a+1) b
    rw [z4,c5,zero_add] at E
    exact E
  have c3 : U (a+1) (b+1)=0 := by
    have E:=eH (a+1) (b+1)
    rw [z3,show b+1-1=b by omega,c4,add_zero] at E
    exact E
  have c2 : D a (b+1)=0 := by
    have E:=eV (a+1) (b+1)
    rw [z2,show a+1-1=a by omega,c3,zero_add] at E
    exact E
  have c1 : U a (b+1)=0 := by
    have E:=eD a (b+1)
    rw [z1,c2,add_zero] at E
    exact E
  intro i
  fin_cases i
  · change flag p (a+1,b+1) (a,b+1)=0
    rw [flag_symm p]
    change h a (b+1)=0
    rw [←eH a (b+1),show b+1-1=b by omega,c1,c0,add_zero]
  · change flag p (a,b+1) (a,b+2)=0
    have E : v a (b+1)=0 := by rw [←eV a (b+1),c1,hport1,add_zero]
    simpa only [v,show b+1+1=b+2 by omega] using E
  · change h a (b+2)=0
    rw [←eH a (b+2),show b+2-1=b+1 by omega,hport2,c2,add_zero]
  · change flag p (a+1,b+2) (a+2,b+1)=0
    rw [flag_symm p]
    have E : d (a+1) (b+1)=0 := by rw [←eD (a+1) (b+1),c3,hport3,add_zero]
    simpa only [d,show a+1+1=a+2 by omega,show b+1+1=b+2 by omega] using E
  · change flag p (a+2,b+1) (a+2,b)=0
    rw [flag_symm p]
    change v (a+2) b=0
    rw [←eV (a+2) b,show a+2-1=a+1 by omega,hport4,c4,add_zero]
  · change flag p (a+2,b) (a+1,b)=0
    rw [flag_symm p]
    have E : h (a+1) b=0 := by rw [←eH (a+1) b,c5,hport5,add_zero]
    simpa only [h,show a+1+1=a+2 by omega] using E
end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalPureRootSupportPathBridgeCutV1 add5a381fa96883810b12d1bdfaf64f7591dd52a; all bodies unchanged. -/
namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph
theorem root_supported_cut_cover {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j) :
    ∀ x : V,∃ i : Fin n,(G.deleteEdges E).Reachable (r i) x := by
  classical
  let F := G.deleteEdges E
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin n,F.Reachable (r i) x) → (∃ i : Fin n,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hc : s(x,y)∈E
      · obtain ⟨j,l,_,rfl⟩ := hcut x y hc
        exact ih ⟨l,SimpleGraph.Reachable.rfl⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r k) x
  exact lift p ⟨k,SimpleGraph.Reachable.rfl⟩

theorem connected_delete_root_edges_of_reachable {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hroot : ∀ i : Fin n,(G.deleteEdges E).Reachable (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (hroot i).trans (hroot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

theorem bridge_path_arbitrary_cut_separates {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (r : Fin (n+1)→V) (hr : Function.Injective r) (E : Set (Sym2 V))
    (hpath : ∀ i : Fin n,T.Adj (r i.castSucc) (r i.succ))
    (hbridge : ∀ i : Fin n,T.IsBridge s(r i.castSucc,r i.succ))
    (hcut : ∀ i : Fin n,s(r i.castSucc,r i.succ)∈E) :
    ∀ i j : Fin (n+1),i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  let e (i : Fin n) : Sym2 V := s(r i.castSucc,r i.succ)
  have he (i j : Fin n) (h : i≠j) : e i≠e j := by
    intro eq
    change s(r i.castSucc,r i.succ)=s(r j.castSucc,r j.succ) at eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨eq,_⟩|⟨eq,eq'⟩
    · have h' := congrArg Fin.val (hr eq)
      exact h (Fin.ext h')
    · have h' := congrArg Fin.val (hr eq)
      have h'' := congrArg Fin.val (hr eq')
      simp only [Fin.val_castSucc,Fin.val_succ] at h' h''
      omega
  have hother (i j : Fin n) (h : i≠j) :
      (T.deleteEdges {e i}).Reachable (r j.castSucc) (r j.succ) := by
    apply SimpleGraph.Adj.reachable
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hpath j,by simpa [e] using (he j i h.symm)⟩
  have hle (i : Fin n) : F≤T.deleteEdges {e i} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i))
  have after (i : Fin n) (j : Fin (n+1)) (hj : i.val+1≤j.val) :
      (T.deleteEdges {e i}).Reachable (r i.succ) (r j) := by
    induction j using Fin.induction with
    | zero => simp only [Fin.val_zero] at hj;omega
    | succ j ih =>
      by_cases h0 : i.val=j.val
      · have hh : i.succ=j.succ := Fin.ext (by simp [h0])
        rw [←hh]
      · have h' : i.val+1≤j.castSucc.val := by
          simp only [Fin.val_succ] at hj
          simp only [Fin.val_castSucc]
          omega
        have hn : i≠j := fun h=>h0 (congrArg Fin.val h)
        exact (ih h').trans (hother i j hn)
  have oneWay (i j : Fin (n+1)) (hij : i.val<j.val) (hp : F.Reachable (r i) (r j)) : False := by
    let k : Fin n := ⟨i.val,by omega⟩
    have hi : k.castSucc=i := Fin.ext rfl
    have hj : k.val+1≤j.val := by change i.val+1≤j.val;omega
    have hh := hp.mono (hle k)
    rw [←hi] at hh
    exact (SimpleGraph.isBridge_iff.mp (hbridge k)) (hh.trans (after k j hj).symm)
  intro i j hne hp
  change F.Reachable (r i) (r j) at hp
  have hnv : i.val≠j.val := fun h=>hne (Fin.ext h)
  by_cases hij : i.val<j.val
  · exact oneWay i j hij hp
  · exact oneWay j i (by omega) hp.symm
end Astra2.BenzenoidSeparated


/- Exact previously verified source BenzenoidSixRingBridgePhysicalPart02V1 2867633877a07a9ab007d9192c8987f251c2ec60; retained declaration bodies only. -/

/- Source component BenzenoidSeparatedComponentCellsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

noncomputable def componentCells (H : Finset Cell) (G : SimpleGraph ↑(H : Set Cell))
    (x : ↑(H : Set Cell)) : Finset Cell := by
  classical
  exact H.filter (fun c=>∃ h : c∈H,G.Reachable x ⟨c,h⟩)

lemma mem_componentCells {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    {x : ↑(H : Set Cell)} {c : Cell} :
    c∈componentCells H G x ↔ ∃ h : c∈H,G.Reachable x ⟨c,h⟩ := by
  classical
  simp only [componentCells,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h; exact ⟨h.choose,h⟩

lemma componentCells_connected {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    (hle : G≤cellGraph.induce (H : Set Cell)) (x : ↑(H : Set Cell)) :
    (cellGraph.induce (componentCells H G x : Set Cell)).Connected := by
  classical
  let C := G.connectedComponentMk x
  let f : C.toSimpleGraph →g cellGraph.induce (componentCells H G x : Set Cell) :=
    ⟨fun z=>⟨z.val.val,mem_componentCells.mpr ⟨z.val.property,
        (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,
      fun {_ _} h=>hle h⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨h,hh⟩ := mem_componentCells.mp z.property
    let a : C := ⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalCutPureV1 42f437965fe49c7471c0d1d9dc8b095114a090b0; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def selectedSixRingAllRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 7) : ↑(H : Set Cell) :=
  ⟨sixRingAllRoot a b i,sixRing_all_root_mem hC i⟩

def sixRingPhysicalChordCut {V : Type*} (r : Fin 7 → V) : Set (Sym2 V) :=
  {s(r 0,r 2),s(r 0,r 3),s(r 0,r 4),s(r 0,r 5),s(r 0,r 6),s(r 6,r 1)}
def sixRingPhysicalPathCut {V : Type*} (r : Fin 7 → V) : Set (Sym2 V) :=
  {e | ∃ i : Fin 6,e=s(r i.castSucc,r i.succ)}

lemma sixRingPhysicalChordCut_support {V : Type*} (r : Fin 7 → V) (x y : V)
    (h : s(x,y)∈sixRingPhysicalChordCut r) :
    ∃ i j : Fin 7,x=r i∧y=r j := by
  have H' : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 0,r 4)∨s(x,y)=s(r 0,r 5)∨s(x,y)=s(r 0,r 6)∨s(x,y)=s(r 6,r 1):= by
    simpa [sixRingPhysicalChordCut] using h
  rcases H' with H'|H'|H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨0,2,ex,ey⟩
  · exact ⟨2,0,ex,ey⟩
  · exact ⟨0,3,ex,ey⟩
  · exact ⟨3,0,ex,ey⟩
  · exact ⟨0,4,ex,ey⟩
  · exact ⟨4,0,ex,ey⟩
  · exact ⟨0,5,ex,ey⟩
  · exact ⟨5,0,ex,ey⟩
  · exact ⟨0,6,ex,ey⟩
  · exact ⟨6,0,ex,ey⟩
  · exact ⟨6,1,ex,ey⟩
  · exact ⟨1,6,ex,ey⟩
lemma sixRingPhysicalPathCut_support {V : Type*} (r : Fin 7 → V) (x y : V)
    (h : s(x,y)∈sixRingPhysicalPathCut r) :
    ∃ i j : Fin 7,x=r i∧y=r j := by
  obtain ⟨i,e⟩ := h
  rw [Sym2.eq_iff] at e
  rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨i.castSucc,i.succ,ex,ey⟩
  · exact ⟨i.succ,i.castSucc,ex,ey⟩

/-- Deleting six actual chord edges leaves a connected graph
with all six actual root path edges genuine bridges. -/
theorem sixRingPhysical_chord_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (sixRingCluster a b)) :
    let r := selectedSixRingAllRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges (sixRingPhysicalChordCut r)
    T.Connected ∧ ∀ i : Fin 6,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedSixRingAllRoot H a b hC
  let E := sixRingPhysicalChordCut r
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>sixRingAllRoot_injective a b (congrArg Subtype.val e)
  have heSupport := sixRingPhysicalChordCut_support r
  have hpath (i : Fin 6) : T.Adj (r i.castSucc) (r i.succ) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨sixRing_root_path_adj a b i,?_⟩
    intro h
    have H' : s(r i.castSucc,r i.succ)=s(r 0,r 2)∨s(r i.castSucc,r i.succ)=s(r 0,r 3)∨s(r i.castSucc,r i.succ)=s(r 0,r 4)∨s(r i.castSucc,r i.succ)=s(r 0,r 5)∨s(r i.castSucc,r i.succ)=s(r 0,r 6)∨s(r i.castSucc,r i.succ)=s(r 6,r 1):= by
      simpa [E,sixRingPhysicalChordCut] using h
    rcases H' with H'|H'|H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨e,e'⟩|⟨e,e'⟩ <;>
      have h := congrArg Fin.val (hr e) <;> have h' := congrArg Fin.val (hr e') <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h h' <;> omega
  have hroot (i : Fin 7) : T.Reachable (r i) (r 0) := by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact (hpath 0).reachable.symm
    · exact ((hpath 1).reachable.symm).trans ((hpath 0).reachable.symm)
    · exact (((hpath 2).reachable.symm).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm)
    · exact ((((hpath 3).reachable.symm).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm)
    · exact (((((hpath 4).reachable.symm).trans ((hpath 3).reachable.symm)).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm)
    · exact ((((((hpath 5).reachable.symm).trans ((hpath 4).reachable.symm)).trans ((hpath 3).reachable.symm)).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm)
  have hconn : T.Connected := connected_delete_root_edges_of_reachable G hB.2.1 r 0 E heSupport hroot
  refine ⟨hconn,fun i=>⟨hpath i,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hpath i))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hmap (i j : Fin 7) :
      c.toSubgraph.Adj (r i) (r j) ↔ 
      p.toSubgraph.Adj (sixRingAllRoot a b i) (sixRingAllRoot a b j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔ 
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hzero (i j : Fin 7) (hh : s(r i,r j)∈E) :
      flag p (sixRingAllRoot a b i) (sixRingAllRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn02 := hzero 0 2 (by simp [E,sixRingPhysicalChordCut])
  have hn03 := hzero 0 3 (by simp [E,sixRingPhysicalChordCut])
  have hn04 := hzero 0 4 (by simp [E,sixRingPhysicalChordCut])
  have hn05 := hzero 0 5 (by simp [E,sixRingPhysicalChordCut])
  have hn06 := hzero 0 6 (by simp [E,sixRingPhysicalChordCut])
  have hn61 := hzero 6 1 (by simp [E,sixRingPhysicalChordCut])
  have hflags := sixRing_physical_path_cycle_zero H hB a b hC p hp hsup hn02 hn03 hn04 hn05 hn06 hn61 i
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ((flag_nonzero p _ _).mpr ((hmap i.castSucc i.succ).mp ha)) hflags

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidRootedPartitionHoleFreeEscapeV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSPureRootDataV1af4ec99bc8 647c767218b5298f5226e781a648d02bbedae4c7; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
theorem rooted_partition_hole_free_escape {n : ℕ} (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin n → Finset Cell) (r : Fin n → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin n,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (i : Fin n)
    (hout : ∀ j,j≠i→∃ k,k≠i ∧ (r j=r k∨cellGraph.Adj (r j) (r k)) ∧
      ∃ d : Cell,d∉H ∧ cellGraph.Adj (r k) d) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by intro e; subst j; exact u.property hj
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨k,hki,hjk,d,hd,had⟩ := hout j hji
      let z : ↑(S : Set Cell)ᶜ := ⟨r k,fun hz=>Finset.disjoint_left.mp (hdis k i hki) (hroot k) hz⟩
      have hreachJ : L.Reachable (g y) z := by
        rcases hjk with h|h
        · have e : g y=z := Subtype.ext h
          rw [e]
        · exact (show L.Adj (g y) z from h).reachable
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj z (f v) := had
      exact ⟨v,hx.trans (hreachJ.trans h.reachable)⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalPureRootedSectorPartitionDataV2 d64e3322fc4c9489c497b5768f5a91ca549b6b93; all bodies unchanged. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
structure RootedSectorPartitionAny {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalSixRingPhysicalPartitionPureV1 92e31dce46c391e67860b0cd6d9716e661ec57cd; all bodies unchanged. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Removing the twelve actual dual edges of a selected closed
six-center ring separates the seven physical roots into disjoint
nonempty connected, hole-free and strictly smaller original
benzenoids. Other full clusters may be arbitrarily large. -/
theorem sixRingPhysical_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (sixRingCluster a b)) :
    ∃ p : RootedSectorPartitionAny (sixRingAllRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedSixRingAllRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>sixRingAllRoot_injective a b (congrArg Subtype.val e)
  let E := sixRingPhysicalChordCut r
  let T := G.deleteEdges E
  let E' := sixRingPhysicalPathCut r
  let F := T.deleteEdges E'
  have hdata := sixRingPhysical_chord_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 6,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) at hdata
  obtain ⟨hconnT,hpath⟩ := hdata
  have hsSupp := sixRingPhysicalPathCut_support r
  have hE := sixRingPhysicalChordCut_support r
  have hsep := bridge_path_arbitrary_cut_separates T r hr E'
    (fun i=>(hpath i).1) (fun i=>(hpath i).2) (fun i=>⟨i,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 0 E' hsSupp
  let part : Fin 7 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 7) : sixRingAllRoot a b i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 7) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 7) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 7,c=sixRingAllRoot a b l) : c=sixRingAllRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 7) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=sixRingAllRoot a b i ∧ v=sixRingAllRoot a b j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 7,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (sixRingAllRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 7) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_escape H hB part (sixRingAllRoot a b) hroot hall hd hconn i ?_,?_⟩
  · intro j hji
    fin_cases j
    · by_cases hi:i=1
      · refine ⟨2,by omega,Or.inr (sixRing_core_to_outer_adj a b 1),?_⟩
        exact sixRing_outer_root_outside_neighbor H a b hC 1
      · refine ⟨1,Ne.symm hi,Or.inr (sixRing_core_to_outer_adj a b 0),?_⟩
        exact sixRing_outer_root_outside_neighbor H a b hC 0
    · exact ⟨1,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 0⟩
    · exact ⟨2,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 1⟩
    · exact ⟨3,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 2⟩
    · exact ⟨4,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 3⟩
    · exact ⟨5,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 4⟩
    · exact ⟨6,hji,Or.inl rfl,sixRing_outer_root_outside_neighbor H a b hC 5⟩
  · apply Finset.card_lt_card
    obtain ⟨j,hji⟩ := exists_ne i
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro e
    change part i=H at e
    have hm : sixRingAllRoot a b j∈H := (r j).property
    rw [←e] at hm
    exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm


end Astra2.BenzenoidOneInterior.Geometry.FluxHex


/- Exact previously verified source BenzenoidOriginalClosedSixRingLocalPartitionLiteralH1V3 e207ff2af8a5d159e67148b0502bafa4555e16bf; all bodies unchanged. -/
namespace Astra2.ClosedSixRingPhysicalLocalPartitionJoin
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
/-- The actual literal geometrical seven-sector partition child. -/
theorem actual_original_ring_rooted_partition_H1 : H1 := by
  dsimp only [H1]
  intro H hb a b hC
  have hC' : closedFullCluster H (sixRingCluster a b) := by
    rw [sixRingCluster_literal]
    exact hC
  obtain ⟨p,hp⟩:=sixRingPhysical_actual_root_partition H hb a b hC'
  exact ⟨p.part,p.root_mem,p.cover,p.disj,p.cross,hp⟩
end Astra2.ClosedSixRingPhysicalLocalPartitionJoin


theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact Astra2.ClosedSixRingPhysicalLocalPartitionJoin.actual_original_ring_rooted_partition_H1
