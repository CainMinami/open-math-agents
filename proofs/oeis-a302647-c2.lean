import OMAStatements.S_oeis_a302647_c2

open OMA.S_oeis_a302647_c2
namespace Assembly
variable {m : ℕ} {D : Clique m}

lemma vertex (D : Clique m) (i) : D.v i ∈ traceSet D := Or.inl ⟨i,rfl⟩
lemma edge (D : Clique m) (i t) : D.e i t ∈ traceSet D := Or.inr ⟨i,t,rfl⟩
lemma hm {p} (h : hit D p) : p ∈ traceSet D := by
  obtain ⟨i,t,_,_,rfl⟩ := h
  exact edge D i t
lemma cm {p} (h : crossAt D p) : p ∈ traceSet D := by
  obtain ⟨i,_,_,hi,_⟩ := h
  exact hm ⟨i,hi⟩

lemma move (f : Pt → Pt) (hf : ContinuousOn f (traceSet D))
    (inj : Set.InjOn f (traceSet D)) :
    ∃ A : Clique m, A.v 0 = f (D.v 0) ∧ traceSet A ⊆ f '' traceSet D ∧
      ∀ p, crossAt A p → ∃ q, crossAt D q ∧ f q = p := by
  let A : Clique m := {
    v := f ∘ D.v
    e := fun i => f ∘ D.e i
    distinct := fun i j h => D.distinct (inj (vertex D i) (vertex D j) h)
    start := fun i => congrArg f (D.start i)
    finish := fun i => congrArg f (D.finish i)
    cont := fun i => hf.comp_continuous (D.cont i) (edge D i)
    simple := fun i t u h => D.simple i (inj (edge D i t) (edge D i u) h)
    avoids := by
      rintro i j ⟨t,h,g,w⟩
      exact D.avoids i j ⟨t,h,g,inj (edge D i t) (vertex D j) w⟩
    triple := by
      rintro i j k p ⟨t,a,b,rfl⟩ ⟨u,c,d,h⟩ ⟨v,l,r,g⟩
      exact D.triple i j k _ ⟨t,a,b,rfl⟩
        ⟨u,c,d,inj (edge D j u) (edge D i t) h⟩
        ⟨v,l,r,inj (edge D k v) (edge D i t) g⟩ }
  refine ⟨A,rfl,?_,?_⟩
  · rintro p (⟨i,rfl⟩ | ⟨i,t,rfl⟩)
    · exact ⟨_,vertex D i,rfl⟩
    · exact ⟨_,edge D i t,rfl⟩
  · rintro p ⟨i,j,ne,⟨t,a,b,rfl⟩,⟨u,c,d,h⟩⟩
    exact ⟨_,⟨i,j,ne,⟨t,a,b,rfl⟩,⟨u,c,d,inj (edge D j u) (edge D i t) h⟩⟩,rfl⟩

def flipP (p : Pt) : Pt := (1-p.1,p.2)
lemma fc : Continuous flipP := by unfold flipP; fun_prop
lemma fi : Function.Injective flipP := by
  have h : Function.LeftInverse flipP flipP := by intro p; simp [flipP]
  exact h.injective

lemma lower (B : Barbell m) (s : Finset Pt) (k : ℕ)
    (h : ∀ j, cliqueCost m j → k ≤ j)
    (l : ∀ p, crossAt B.L p → p ∈ s) (r : ∀ p, crossAt B.R p → p ∈ s) :
    k+k ≤ s.card := by
  classical
  let t := s.filter (crossAt B.L)
  have a : k ≤ t.card := h _ ⟨B.L,t,B.leftRoot,fun p hp =>
    Finset.mem_filter.mpr ⟨l p hp,hp⟩,rfl⟩
  have b : k ≤ (s \ t).card := by
    refine h _ ⟨B.R,_,B.rightRoot,?_,rfl⟩
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨r p hp,fun w =>
      (B.rc p hp).1 (cm (Finset.mem_filter.mp w).2)⟩
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at b
  have := Finset.card_le_card (show t ⊆ s from Finset.filter_subset _ _)
  unfold t at *
  omega

lemma upper {k} (h : cliqueCost m k) : ∃ j, barbellCost m j ∧ j ≤ k+k := by
  classical
  obtain ⟨D,s,⟨f,hf,hj,hz,hs⟩,cov,rfl⟩ := h
  obtain ⟨L,l0,ls,lc⟩ := move (D := D) f hf hj
  obtain ⟨R,r0,rs,rc⟩ := move (D := D) (flipP ∘ f) (fc.comp_continuousOn hf)
    (fun _ ha _ hb w => hj ha hb (fi w))
  simp only [Function.comp_apply,hz] at l0 r0
  have le : ∀ p ∈ traceSet L, p.1 ≤ 0 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := ls hp
    exact hs q hq
  have ge : ∀ p ∈ traceSet R, 1 ≤ p.1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := rs hp
    change 1 ≤ 1 - (f q).1
    linarith [hs q hq]
  have sep : ∀ p ∈ traceSet L, p ∉ traceSet R := by
    intro p a b
    linarith [le p a,ge p b]
  let b : Arc := fun t => (t.val,0)
  have mid : ∀ p, inside b p → 0 < p.1 ∧ p.1 < 1 := by
    rintro _ ⟨t,h0,h1,rfl⟩
    exact ⟨lt_of_le_of_ne t.property.1 (fun w => h0 (Subtype.ext w.symm)),
      lt_of_le_of_ne t.property.2 (fun w => h1 (Subtype.ext w))⟩
  have bl : ∀ p ∈ traceSet L, ¬ inside b p :=
    fun p hp w => (mid p w).1.not_ge (le p hp)
  have br : ∀ p ∈ traceSet R, ¬ inside b p :=
    fun p hp w => (mid p w).2.not_ge (ge p hp)
  let B : Barbell m := {
    L := L
    R := R
    b := b
    leftRoot := ⟨id,continuous_id.continuousOn,Function.injective_id.injOn,l0,le⟩
    rightRoot := ⟨flipP,fc.continuousOn,fi.injOn,by rw [r0]; simp [flipP],
      fun p hp => sub_nonpos.mpr (ge p hp)⟩
    start := l0.symm
    finish := by rw [r0]; simp [b,flipP]
    cont := by unfold b; fun_prop
    simple := fun _ _ w => Subtype.ext (congrArg Prod.fst w)
    lv := fun i => ⟨sep _ (vertex L i), bl _ (vertex L i)⟩
    rv := fun i => ⟨fun w => sep _ w (vertex R i), br _ (vertex R i)⟩
    lc := fun _ w => ⟨sep _ (cm w),bl _ (cm w)⟩
    rc := fun _ w => ⟨fun u => sep _ u (cm w),br _ (cm w)⟩
    triple := fun _ w _ => bl _ (hm w) }
  let t := s.image f ∪ s.image (flipP ∘ f)
  refine ⟨t.card,⟨B,t,?_,rfl⟩,(Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)⟩
  rintro p (w|w|⟨u,v⟩|⟨u,v|v⟩)
  · obtain ⟨q,a,g⟩ := lc p w
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q,cov q a,g⟩)
  · obtain ⟨q,a,g⟩ := rc p w
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,cov q a,g⟩)
  · exact (sep p (hm u) (hm v)).elim
  · exact (bl p (hm v) u).elim
  · exact (br p (hm v) u).elim

def prod4 (n : ℕ) := ((n+2)/2)*((n+1)/2)*(n/2)*((n-1)/2)

lemma factors (n : ℕ) (hn : 1 ≤ n) : ∃ q : ℕ, prod4 n = 4*q ∧
    2 * (n : ℤ)^2 * ((n : ℤ)^2 - 3) - (2 * (n : ℤ)^2 + 1) * (-1)^n + 1 =
    64 * ((q : ℤ)+q) := by
  unfold prod4
  let t := (n-1)/4
  have h : n = 4*t+1 ∨ n = 4*t+2 ∨ n = 4*t+3 ∨ n = 4*t+4 := by omega
  clear_value t
  rcases h with h|h|h|h
  · subst n
    rw [show (-1 : ℤ)^(4*t+1) = -1 by rw [pow_add,pow_mul]; norm_num]
    refine ⟨(2*t+1)^2*t^2, ?_, ?_⟩
    · rw [show ((4*t+1)+2)/2 = 2*t+1 by omega,
          show ((4*t+1)+1)/2 = 2*t+1 by omega,
          show ((4*t+1))/2 = 2*t+0 by omega,
          show ((4*t+1)-1)/2 = 2*t+0 by omega]
      ring
    · push_cast
      ring
  · subst n
    rw [show (-1 : ℤ)^(4*t+2) = 1 by rw [pow_add,pow_mul]; norm_num]
    refine ⟨(t+1)*(2*t+1)^2*t, ?_, ?_⟩
    · rw [show ((4*t+2)+2)/2 = 2*t+2 by omega,
          show ((4*t+2)+1)/2 = 2*t+1 by omega,
          show ((4*t+2))/2 = 2*t+1 by omega,
          show ((4*t+2)-1)/2 = 2*t+0 by omega]
      ring
    · push_cast
      ring
  · subst n
    rw [show (-1 : ℤ)^(4*t+3) = -1 by rw [pow_add,pow_mul]; norm_num]
    refine ⟨(t+1)^2*(2*t+1)^2, ?_, ?_⟩
    · rw [show ((4*t+3)+2)/2 = 2*t+2 by omega,
          show ((4*t+3)+1)/2 = 2*t+2 by omega,
          show ((4*t+3))/2 = 2*t+1 by omega,
          show ((4*t+3)-1)/2 = 2*t+1 by omega]
      ring
    · push_cast
      ring
  · subst n
    rw [show (-1 : ℤ)^(4*t+4) = 1 by rw [pow_add,pow_mul]; norm_num]
    refine ⟨(2*t+3)*(t+1)^2*(2*t+1), ?_, ?_⟩
    · rw [show ((4*t+4)+2)/2 = 2*t+3 by omega,
          show ((4*t+4)+1)/2 = 2*t+2 by omega,
          show ((4*t+4))/2 = 2*t+2 by omega,
          show ((4*t+4)-1)/2 = 2*t+1 by omega]
      ring
    · push_cast
      ring

end Assembly
open Assembly

theorem OMA.solution : type_of% @OMA.S_oeis_a302647_c2.main := by
  intro guy n hn
  have g := guy (n+1)
  rw [show n+1-1 = n by omega, show n+1-2 = n-1 by omega] at g
  change IsLeast {k | cliqueCost (n+1) k} (prod4 n / 4) at g
  obtain ⟨q,hq,eq⟩ := factors n hn
  rw [hq,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at g
  have lo : ∀ j, barbellCost (n+1) j → q+q ≤ j := by
    rintro _ ⟨B,s,c,rfl⟩
    exact lower B s q (fun _ w => g.2 w) (fun p w => c p (.inl w))
      (fun p w => c p (.inr (.inl w)))
  unfold a
  rw [eq,Int.mul_ediv_cancel_left _ (by decide : (64 : ℤ) ≠ 0)]
  constructor
  · obtain ⟨j,hj,h⟩ := upper g.1
    refine ⟨j,hj,?_⟩
    have := lo j hj
    omega
  · rintro _ ⟨j,hj,rfl⟩
    exact_mod_cast lo j hj
