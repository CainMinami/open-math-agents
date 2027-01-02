import OMAStatements.S_mo_477503
import Mathlib

namespace OMA.S_mo_477503
open Set MeasureTheory

instance : Nonempty Box := ⟨⟨0,0,0,0⟩⟩

theorem snap_axis {l r l' r' a b x : ℝ} (hx : x∈Icc l' r') (hc : max l (min x r) ∈ Icc a b)
    (lo : a≤l → a≤l') (hi : r≤b → r'≤b) : x ∈ Icc a b :=
  ⟨(le_max_iff.1 hc.1).elim (fun h => (lo h).trans hx.1) fun h => h.trans (min_le_left ..),
    (min_le_iff.1 (max_le_iff.1 hc.2).2).elim id fun h => hx.2.trans (hi h)⟩

theorem low {α} [LinearOrder α] {s : Finset α} {t a : α} (ha : a∈s) (h : a≤t) :
    ∃ m∈s, m≤t ∧ ∀ c∈s, c≤t → c ≤ m := by
  simpa [and_assoc] using (s.filter (·≤t)).exists_max_image id ⟨a,Finset.mem_filter.2 ⟨ha,h⟩⟩

theorem snap {P : Finset Box} {b : Box} (hb : valid b) (hP : region b ⊆ shape P) :
    ∃ c, valid c ∧ aligned P c ∧ region b ⊆ region c ∧ region c ⊆ shape P := by
  obtain ⟨u,hu,hpt⟩ := mem_iUnion₂.1 (@hP (b.left,b.bottom) ⟨⟨le_rfl,hb.1⟩,le_rfl,hb.2⟩)
  obtain ⟨v,hv,hpt'⟩ := mem_iUnion₂.1 (@hP (b.right,b.top) ⟨⟨hb.1,le_rfl⟩,hb.2,le_rfl⟩)
  obtain ⟨l,hl,l1,l2⟩ := low (Finset.mem_image_of_mem Box.left hu) hpt.1.1
  obtain ⟨r,hr,r1,r2⟩ := low (α:=ℝᵒᵈ) (Finset.mem_image_of_mem Box.right hv) hpt'.1.2
  obtain ⟨d,hd,d1,d2⟩ := low (Finset.mem_image_of_mem Box.bottom hu) hpt.2.1
  obtain ⟨t,ht,t1,t2⟩ := low (α:=ℝᵒᵈ) (Finset.mem_image_of_mem Box.top hv) hpt'.2.2
  refine ⟨⟨l,r,d,t⟩,⟨l1.trans (hb.1.trans r1),d1.trans (hb.2.trans t1)⟩,⟨hl,hr,hd,ht⟩,
    prod_mono (Icc_subset_Icc l1 r1) (Icc_subset_Icc d1 t1),fun p hp => ?_⟩
  obtain ⟨w,hw,h⟩ := mem_iUnion₂.1 (@hP (max b.left (min p.1 b.right),max b.bottom (min p.2 b.top))
    ⟨⟨le_max_left ..,max_le hb.1 (min_le_right ..)⟩,le_max_left ..,max_le hb.2 (min_le_right ..)⟩)
  exact mem_iUnion₂.2 ⟨w,hw,
    snap_axis hp.1 h.1 (l2 _ (Finset.mem_image_of_mem _ hw)) (r2 _ (Finset.mem_image_of_mem _ hw)),
    snap_axis hp.2 h.2 (d2 _ (Finset.mem_image_of_mem _ hw)) (t2 _ (Finset.mem_image_of_mem _ hw))⟩

theorem sample_point {C : Finset ℝ} {l r x : ℝ} (hl : l∈C) (hr : r∈C) (hx : x∈Icc l r) :
    ∃ s ∈ samples C, ∀ z∈C, (z ≤ s ↔ z ≤ x) ∧ (s ≤ z ↔ x ≤ z) := by
  by_cases h : x∈C
  · exact ⟨x,Finset.mem_union_left _ h,by simp⟩
  obtain ⟨a,ha,a1,a2⟩ := low hl hx.1
  obtain ⟨b : ℝ,hb,b1,b2⟩ := low (α:=ℝᵒᵈ) hr hx.2
  have := a1.lt_of_ne (ne_of_mem_of_not_mem ha h)
  have : x<b := lt_of_le_of_ne' b1 (ne_of_mem_of_not_mem hb h)
  refine ⟨(a+b)/2,Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a,b),Finset.mk_mem_product ha hb,rfl⟩),fun z hz => ?_⟩
  have h' : z≤a ∨ b≤z := (le_total z x).imp (a2 z hz) (b2 z hz)
  rcases h' with h|h <;> constructor <;> constructor <;> intro <;> linarith

theorem test_iff {P : Finset Box} {b : Box} (h : aligned P b) :
    test P b ↔ region b ⊆ shape P := by
  refine ⟨fun H p hp => ?_,fun H x _ y _ hb => by simpa [shape] using H hb⟩
  obtain ⟨x,hx,x1⟩ := sample_point (Finset.mem_union_left _ h.1) (Finset.mem_union_right _ h.2.1) hp.1
  obtain ⟨y,hy,y1⟩ := sample_point (Finset.mem_union_left _ h.2.2.1) (Finset.mem_union_right _ h.2.2.2) hp.2
  have equiv (w : Box) (hw : aligned P w) : (x,y)∈region w ↔ p∈region w :=
    and_congr (and_congr (x1 _ (Finset.mem_union_left _ hw.1)).1 (x1 _ (Finset.mem_union_right _ hw.2.1)).2)
      (and_congr (y1 _ (Finset.mem_union_left _ hw.2.2.1)).1 (y1 _ (Finset.mem_union_right _ hw.2.2.2)).2)
  obtain ⟨w,hw,hm⟩ := H x hx y hy ((equiv b h).2 hp)
  refine mem_iUnion₂.2 ⟨w,hw,(equiv w ?_).1 hm⟩
  refine ⟨?_,?_,?_,?_⟩ <;> exact Finset.mem_image_of_mem _ hw

theorem compact_shape (P : Finset Box) : IsCompact (shape P) :=
  P.isCompact_biUnion fun _ _ => isCompact_Icc.prod isCompact_Icc

theorem score_eq (F : Finset Box) : areaScore F=volume.real (shape F) := by
  rw [shape,measureReal_biUnion_eq_sum_powerset (s:=region) (t:=F) (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)
    fun _ _ => (isCompact_Icc.prod isCompact_Icc).measure_ne_top,Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs with h
  · have e : (⋂ b∈G,region b)=region (common G h) := by
      ext; simp [region,common,Prod.le_def,forall_and]
    rw [e,region,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc]
    rfl
  · rfl

theorem mem_frames {P : Finset Box} {b : Box} : b∈frames P ↔ aligned P b := by
  refine Finset.mem_image.trans ⟨?_,fun h => ⟨((b.left,b.right),b.bottom,b.top),?_,rfl⟩⟩
  on_goal 1 => rintro ⟨z,h,rfl⟩
  all_goals simpa [aligned,and_assoc] using h

theorem best {S P : Finset Box} {k : ℕ} {Q : Box → Prop} {M : Finset (Finset Box)}
    (hM : M = S.powerset.filter (·.card ≤ k)) (hS : ∀ b∈S, valid b ∧ region b ⊆ shape P)
    (hQ : ∀ b, Q b → ∃ w∈S, region b ⊆ region w) :
    (∃ F∈M, ∀ H∈M, areaScore H ≤ areaScore F) ∧ ∀ F∈M, (∀ H∈M, areaScore H ≤ areaScore F) →
      F.card ≤ k ∧ (∀ b∈F, valid b ∧ region b ⊆ shape P) ∧ areaScore F = volume.real (shape F) ∧
      ∀ G : Finset Box, G.card ≤ k → (∀ b∈G, Q b) → volume.real (shape G) ≤ areaScore F := by
  have mem {G} : G∈M ↔ G⊆S ∧ G.card ≤ k := by simp [hM]
  refine ⟨M.exists_max_image areaScore ⟨∅,mem.2 ⟨S.empty_subset,k.zero_le⟩⟩,fun F hF hm => ?_⟩
  obtain ⟨hs,hk⟩ := mem.1 hF
  refine ⟨hk,fun b hb => hS b (hs hb),score_eq F,fun G hG hg => ?_⟩
  choose! f hf hc using fun b hb => hQ b (hg b hb)
  have sub : shape G ⊆ shape (G.image f) := iUnion₂_subset fun b hb =>
    (hc b hb).trans (Finset.subset_set_biUnion_of_mem (Finset.mem_image_of_mem f hb))
  exact (measureReal_mono sub (compact_shape _).measure_ne_top).trans ((score_eq _).ge.trans
    (hm _ (mem.2 ⟨Finset.image_subset_iff.2 hf,Finset.card_image_le.trans hG⟩)))

theorem row_options_dominate {P : Finset Box} (hr : rowLayout P) {b : Box} (hb : valid b)
    (hh : b.bottom<b.top) (hP : region b ⊆ shape P) : ∃ w∈rowOptions P, region b ⊆ region w := by
  classical
  obtain ⟨v,hv,grid,hsub,hs⟩ := snap hb hP
  have c := @hsub (b.left,b.bottom) ⟨⟨le_rfl,hb.1⟩,le_rfl,hb.2⟩
  have height : v.bottom<v.top := c.2.1.trans_lt (hh.trans_le (@hsub (b.right,b.top) ⟨⟨hb.1,le_rfl⟩,hb.2,le_rfl⟩).2.2)
  have atY (y) (hy : y∈Ioo v.bottom v.top) : ∃ r∈touching P v.bottom v.top, y∈Icc r.bottom r.top := by
    obtain ⟨r,hr,hm⟩ := mem_iUnion₂.1 (@hs (v.left,y) ⟨⟨le_rfl,hv.1⟩,Ioo_subset_Icc_self hy⟩)
    exact ⟨r,Finset.mem_filter.2 ⟨hr,hm.2.1.trans_lt hy.2,hy.1.trans_le hm.2.2⟩,hm.2⟩
  obtain ⟨y,hy⟩ := nonempty_Ioo.2 height
  obtain ⟨r,hrA,_⟩ := atY y hy
  have ne : (touching P v.bottom v.top).Nonempty := ⟨r,hrA⟩
  have bounds (w) (hw : w∈touching P v.bottom v.top) : w.left ≤ v.left ∧ v.right ≤ w.right := by
    obtain ⟨hwP,hlo,hhi⟩ := Finset.mem_filter.1 hw
    obtain ⟨y,h1,h2⟩ := exists_between (max_lt (lt_min (hr.1 w hwP) hlo) (lt_min hhi height))
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    have side (x) (hx : x∈Icc v.left v.right) : x∈Icc w.left w.right := by
      obtain ⟨t,ht,hm⟩ := mem_iUnion₂.1 (@hs (x,y) ⟨hx,h1.2.le,h2.2.le⟩)
      by_cases e : t=w
      · exact e ▸ hm.1
      · rcases hr.2 t ht w hwP e with h|h <;> linarith [hm.2.1,hm.2.2,h1.1,h2.1]
    exact ⟨(side _ ⟨le_rfl,hv.1⟩).1,(side _ ⟨hv.1,le_rfl⟩).2⟩
  have cover : region v ⊆ region (wide P v.bottom v.top) := by
    simp only [wide,dif_pos ne]
    exact prod_mono (Icc_subset_Icc (Finset.sup'_le ne _ fun w hw => (bounds w hw).1)
      (Finset.le_inf' ne _ fun w hw => (bounds w hw).2)) subset_rfl
  have al : aligned P (wide P v.bottom v.top) := by
    obtain ⟨i,hi,ei⟩ := Finset.exists_mem_eq_sup' ne Box.left
    obtain ⟨j,hj,ej⟩ := Finset.exists_mem_eq_inf' ne Box.right
    simp only [aligned,wide,dif_pos ne,ei,ej]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.1 hi).1,Finset.mem_image_of_mem _ (Finset.mem_filter.1 hj).1,grid.2.2⟩
  have ins : region (wide P v.bottom v.top) ⊆ shape P := by
    simp only [wide,dif_pos ne]
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [← closure_Ioo height.ne] at hy
    refine closure_minimal (fun z hz => ?_) ((compact_shape P).isClosed.preimage (Continuous.prodMk_right x)) hy
    obtain ⟨w,hw,hz'⟩ := atY z hz
    exact mem_iUnion₂.2 ⟨w,(Finset.mem_filter.1 hw).1,
      ⟨(Finset.le_sup' _ hw).trans hx.1,hx.2.trans (Finset.inf'_le _ hw)⟩,hz'⟩
  have c' := cover c
  exact ⟨_,Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(v.bottom,v.top),Finset.mk_mem_product grid.2.2.1 grid.2.2.2,rfl⟩,
    al,⟨c'.1.1.trans c'.1.2,c'.2.1.trans c'.2.2⟩,(test_iff al).2 ins⟩,hsub.trans cover⟩
end OMA.S_mo_477503

open OMA.S_mo_477503 in
theorem OMA.solution : type_of% @OMA.S_mo_477503.main := by
  intro P k
  simp only [winning,rowWinning,Finset.Nonempty,Finset.mem_filter,and_imp]
  refine ⟨best rfl (fun b hb => ?_) fun b h => ?_,fun hr =>
    ⟨?_,best rfl (fun b hb => ?_) fun b h => row_options_dominate hr h.1 h.2.1 h.2.2⟩⟩
  · simp only [pool,Finset.mem_filter,mem_frames] at hb
    exact ⟨hb.2.1,(test_iff hb.1).1 hb.2.2⟩
  · obtain ⟨c,hv,ha,hs,ht⟩ := snap h.1 h.2
    refine ⟨c,?_,hs⟩
    simp only [pool,Finset.mem_filter,mem_frames]
    exact ⟨ha,hv,(test_iff ha).2 ht⟩
  · unfold rowOptions rowFrames
    grw [Finset.card_filter_le,Finset.card_image_le,Finset.card_product,Finset.card_image_le,Finset.card_image_le,sq]
  · simp only [rowOptions,Finset.mem_filter] at hb
    exact ⟨hb.2.2.1,(test_iff hb.2.1).1 hb.2.2.2⟩
