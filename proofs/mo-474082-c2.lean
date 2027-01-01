import OMAStatements.S_mo_474082_c2

open Set TopologicalSpace OMA.S_mo_474082_c2
open scoped Topology

namespace Gluing
variable {X : Type} [TopologicalSpace X] (I : Interval X)

lemma inside (U : Opens X) (x : X → ℝ) : Region I U x ⊆ (U : Set X) :=
  union_subset (interior_subset.trans inter_subset_left)
    (interior_subset.trans inter_subset_left)

lemma localize {U V : Opens X} (h : V ≤ U) {x y : X → ℝ} (e : EqOn x y V) :
    Region I U x ∩ (V : Set X) = Region I V y := by
  have aux (P : X → ℝ → Prop) :
      interior ((U : Set X) ∩ {t | P t (x t)}) ∩ (V : Set X) =
      interior ((V : Set X) ∩ {t | P t (y t)}) := by
    have eq : ((U : Set X) ∩ {t | P t (x t)}) ∩ (V : Set X) =
        (V : Set X) ∩ {t | P t (y t)} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun a => ⟨a.2, e a.2 ▸ a.1.2⟩, fun a => ⟨⟨h a.1, (e a.1).symm ▸ a.2⟩, a.1⟩⟩
    rw [← eq]
    simp only [interior_inter, V.isOpen.interior_eq]
  unfold Region
  have dist (A B C : Set X) : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by ext; simp [or_and_right]
  rw [dist, aux (fun t r => r ≤ I.b t), aux (fun t r => I.b t ≤ r)]

def testMap : OMA.S_mo_474082_c2.Map I (Truth X) ⊤ where
  val U _ x _ := ⟨Region I U x, isOpen_interior.union isOpen_interior, inside I U x⟩
  natural _ _ _ _ _ h _ _ e := Subtype.ext (localize I h e)

def fullMap : OMA.S_mo_474082_c2.Map I (Truth X) ⊤ where
  val U _ _ _ := ⟨U, U.isOpen, Subset.rfl⟩
  natural _ _ _ _ _ h _ _ _ := Subtype.ext (inter_eq_self_of_subset_right h)

lemma necessary (a : Agreement I (Truth X)) : Cover I := by
  intro U x p
  have eq := a ⊤ (testMap I) (fullMap I)
    (fun V _ y _ hv => Subtype.ext (Subset.antisymm (inside I V y) hv)) U le_top x p
  exact (show Region I U x = (U : Set X) from congrArg Subtype.val eq).symm.subset

lemma sufficient (c : Cover I) (S : Target X) : Agreement I S :=
  fun _ _ _ h U d x p => h U d x p (c U x p)

lemma stable (S : Target X) (s : Stable S) : Agreement I S := by
  intro D f g a U d x p
  apply s U
  intro V h nv
  have step (W : Opens X) (k : W ≤ V) (_n : (W : Set X).Nonempty)
      (r : (W : Set X) ⊆ Region I W x) :
      S.res (k.trans h) (f.val U d x p) = S.res (k.trans h) (g.val U d x p) := by
    have l := k.trans h
    have q : Point I W x := ⟨p.1.mono l, fun t m => p.2 t (l m)⟩
    rw [f.natural U d x p W l x q (fun _ _ => rfl), g.natural U d x p W l x q (fun _ _ => rfl)]
    exact a W _ x q r
  by_cases b : ∀ t ∈ V, I.b t ≤ x t
  · refine ⟨V, h, le_rfl, nv, step V le_rfl nv ?_⟩
    apply Subset.trans _ subset_union_right
    exact interior_maximal (fun t m => ⟨m, b t m⟩) V.isOpen
  push Not at b
  obtain ⟨t, m, lt⟩ := b
  let A := (V : Set X) ∩ {z | x z ≤ I.b z}
  let W : Opens X := ⟨interior A, isOpen_interior⟩
  have k : W ≤ V := fun _ z => (interior_subset z).1
  have ct : ContinuousAt x t := (p.1 t (h m)).continuousAt (U.isOpen.mem_nhds (h m))
  have n : (W : Set X).Nonempty := by
    refine ⟨t, mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (V.isOpen.mem_nhds m) ?_)⟩
    obtain ⟨r, l, u⟩ := exists_between lt
    have cb : ContinuousAt I.b t := I.b.continuous.continuousAt
    filter_upwards [ct (Iio_mem_nhds l), cb (Ioi_mem_nhds u)] with z hz gz
    exact (show x z < r from hz).le.trans (show r < I.b z from gz).le
  refine ⟨W, k.trans h, k, n, step W k n ?_⟩
  apply Subset.trans _ subset_union_left
  exact interior_maximal (fun _ z => ⟨z, (interior_subset (s := A) z).2⟩) W.isOpen

end Gluing

open Gluing
theorem OMA.solution : type_of% @OMA.S_mo_474082_c2.main := by
  refine ⟨fun X _ I => ⟨stable I, ⟨necessary I, fun c => sufficient I c _⟩,
    ⟨fun a => necessary I (a _), sufficient I⟩⟩, ?_⟩
  intro a
  have p : Point crossing ⊤ id :=
    ⟨continuous_id.continuousOn, fun t _ => ⟨min_le_left t 0, le_max_left t 0⟩⟩
  have z := necessary crossing a ⊤ id p (show (0 : ℝ) ∈ (⊤ : Opens ℝ) from trivial)
  rcases z with l | r
  · have e : (0 : ℝ) ∈ interior (Iic (0 : ℝ)) :=
      interior_mono (fun _ h => h.2) l
    rw [interior_Iic] at e
    exact lt_irrefl (0 : ℝ) e
  · have e : (0 : ℝ) ∈ interior (Ici (0 : ℝ)) :=
      interior_mono (fun _ h => h.2) r
    rw [interior_Ici] at e
    exact lt_irrefl (0 : ℝ) e
