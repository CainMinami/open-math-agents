import OMAStatements.S_oeis_a087444

namespace OMA.S_oeis_a087444

open Finset

private def H (b t : ℤ) (p : Pt) : Prop :=
  b≤p.1 ∧ p.1≤t ∧ b≤p.2 ∧ p.2≤t ∧ b≤p.1+p.2 ∧ p.1+p.2≤t

private lemma profiles (r : ℕ) (x y : ℤ) : ((ball r).1 x y ↔ H (-(r/2)) (r/2) (x,y)) ∧
    ((ball r).2 x y ↔ H (-((r+1)/2)) ((r-1)/2) (x,y)) := by
  induction r generalizing x y with
  | zero => simp [ball,H]; omega
  | succ r ih => simp [ball,ih,H]; omega

private def Patch (U D : Finset Pt) (b t : ℤ) : Prop :=
  (∀ p, p ∈ U ↔ H b t p) ∧ (∀ p, p ∈ D ↔ H b (t-1) p)

private lemma patches (r : ℕ) :
    Patch (centers r true) (centers r false) (-(r/2)) (r/2+r%2) := by
  constructor <;> rintro ⟨x,y⟩ <;>
    rcases Nat.mod_two_eq_zero_or_one r with h|h <;>
    simp [centers,profiles,H,h] <;> omega

private lemma all_down {U D b t} (h : Patch U D b t) (v : Pt) (hv : v ∈ D) (i : Dir) :
    v+sh i ∈ U := by
  rw [h.2] at hv
  rw [h.1]
  fin_cases i <;> simp [sh,H] at * <;> omega

private theorem mem_fullFaces {U D : Finset Pt} (p : Pt) :
    p ∈ fullFaces U D ↔ full U D p := by
  classical
  simp only [fullFaces,mem_filter,mem_biUnion,mem_image,mem_univ,true_and]
  exact ⟨And.right,fun z => ⟨⟨p-sh 0,z.1 0,0,by simp [upFace]⟩,z⟩⟩

private lemma edge {U D b t} (h : Patch U D b t) (hb : b≤0) (ht : 0≤t ∨ b=0 ∧ t = -1) :
    U.card = D.card + (t+1-2*b).toNat := by
  have sub : D ⊆ U := fun p => by simp [h.1,h.2,H]; omega
  have e : (U \ D).card = (Icc b (t-b)).card := by
    apply card_nbij' (fun p => if p.2<t then p.2 else t-p.1) (fun i => (min t (t-i), min i t)) <;>
      intro a ha <;> simp [h.1,h.2,H,Prod.ext_iff] at ha ⊢ <;> (try split_ifs) <;> omega
  rw [Int.card_Icc] at e
  have := card_sdiff_add_card_eq_card sub
  omega

private lemma counts {U D b t} (h : Patch U D b t) (hb : b≤0) (ht : 0≤t) (h0 : t=0 → b=0) :
    D.card = (fullFaces U D).card + (t-2*b).toNat := by
  have h' : Patch D ((fullFaces U D).map (Equiv.subRight base).toEmbedding) b (t-1) := by
    refine ⟨h.2, fun p => ?_⟩
    simp [mem_fullFaces,full,Fin.forall_fin_succ,h.1,h.2,H,base,sh]
    omega
  simpa using edge h' hb (by omega)

private abbrev route (ch : Bool) (U D : Finset Pt) := Relation.ReflTransGen (emptyStep ch U D)

variable {ch : Bool}

private lemma touch_up (u : Pt) (i : Dir) :
    upFace u (far i) = downFace (downAt u i) (near i) := by
  fin_cases i <;> ext <;> simp [far,near,upFace,downFace,downAt,base,sh]

private lemma neighbor_route {U D : Finset Pt} (u : Pt) (i : Dir)
    (hu : u ∉ U) (hd : downAt u i ∉ D) :
    route ch U D (.up u) (.down (downAt u i)) ∧ route ch U D (.down (downAt u i)) (.up u) := by
  let f := upFace u (far i)
  have a : incidence ch (.up u) (.face f) := ⟨far i,rfl⟩
  have b : incidence ch (.down (downAt u i)) (.face f) := ⟨near i,(touch_up u i).symm⟩
  have nf : ¬covered U D (.face f) := id
  constructor
  · exact (Relation.ReflTransGen.single ⟨hu,nf,Or.inl a⟩).tail ⟨nf,hd,Or.inr b⟩
  · exact (Relation.ReflTransGen.single ⟨hd,nf,Or.inl b⟩).tail ⟨nf,hu,Or.inr a⟩

private lemma exterior_pre {U D a b}
    (h : emptyStep ch U D a b) (hb : Exterior ch U D b) : Exterior ch U D a := by
  refine ⟨h.1,fun M => ?_⟩
  obtain ⟨t,r,z⟩ := hb.2 M
  exact ⟨t,r.head h,z⟩

-- Each horizontal slice is an interval centred at (b+t-y)/2.
-- From a missing triangle, move away from that centre along the same row.
private lemma up_out {U D b t} (h : Patch U D b t) (p : Pt) (hp : p ∉ U) :
    Exterior ch U D (.up p) := by
  rcases p with ⟨x,y⟩
  have step (v : ℤ) (hv : (v,y) ∉ U) (hw : (v+1,y) ∉ U) :
      route ch U D (.up (v,y)) (.up (v+1,y)) ∧ route ch U D (.up (v+1,y)) (.up (v,y)) := by
    have hd : (v,y) ∉ D := fun m => hv (by simpa [sh] using all_down h _ m 0)
    have a := neighbor_route (ch:=ch) (v,y) 0 hv (by simpa [downAt,sh] using hd)
    have c := neighbor_route (ch:=ch) (v+1,y) 1 hw (by simpa [downAt,sh] using hd)
    simp [downAt,sh] at a c
    exact ⟨a.1.trans c.2,c.1.trans a.2⟩
  let g (v : ℤ) := |2*v+y-b-t|
  have go (n : ℕ) : ∃ v, (v,y) ∉ U ∧ (n : ℤ) ≤ g v ∧ route ch U D (.up (x,y)) (.up (v,y)) := by
    induction n with
    | zero => exact ⟨x,hp,by simp [g],.refl⟩
    | succ n ih =>
      obtain ⟨v,hv,hn,r⟩ := ih
      have : (v-1,y) ∉ U ∧ g v < g (v-1) ∨ (v+1,y) ∉ U ∧ g v < g (v+1) := by
        simp [h.1,H,g,abs_eq_max_neg] at hv ⊢
        omega
      rcases this with ⟨w,e⟩|⟨w,e⟩
      · refine ⟨v-1,w,by omega,r.trans ?_⟩
        simpa using (step (v-1) w (by simpa using hv)).2
      exact ⟨v+1,w,by omega,r.trans (step v hv w).1⟩
  refine ⟨hp,fun M => ?_⟩
  obtain ⟨v,_,a,r⟩ := go (2*M+|b+t|.toNat+1)
  refine ⟨_,r,?_⟩
  change (M:ℤ) < |v|+|y|
  simp only [g,abs_eq_max_neg] at a ⊢
  omega

private lemma down_out {U D b t} (h : Patch U D b t) (v : Pt) :
    Exterior ch U D (.down v) ↔ v ∉ D := by
  refine ⟨fun e => e.1,fun hv => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, v+sh i ∉ U := by
    by_contra! z
    simp [h.1,h.2,Fin.forall_fin_succ,sh,H] at z hv
    omega
  have a := (neighbor_route (ch:=ch) _ i hi (by simpa [downAt] using hv)).2
  simp only [downAt,add_sub_cancel_right] at a
  refine ⟨hv,fun M => ?_⟩
  obtain ⟨w,r,m⟩ := (up_out (ch:=ch) h _ hi).2 M
  exact ⟨w,a.trans r,m⟩

private lemma face_blocked {U D f} (hf : full U D f) (t : Cell) :
    ¬ emptyStep ch U D (.face f) t := by
  rintro ⟨_,hn,h|h⟩
  · cases t <;> cases h
  · rcases t with p|p|p <;> obtain ⟨j,rfl⟩ := h
    · exact hn (show p ∈ U by simpa [upFace] using hf.1 j)
    · exact hn (show p ∈ D by convert hf.2 j using 1; unfold downFace; abel)

private lemma face_out {U D b t} (h : Patch U D b t) (f : Pt) :
    Exterior ch U D (.face f) ↔ ¬full U D f := by
  constructor
  · intro he hf
    obtain ⟨w,hw,hm⟩ := he.2 (|f.1|+|f.2|).toNat
    rcases hw.cases_head with rfl | ⟨c,s,_⟩
    · exact (Int.self_le_toNat _).not_gt hm
    · exact face_blocked hf _ s
  · intro hf
    by_cases hup : ∀ i : Dir, f-sh i ∈ U
    · obtain ⟨i,hi⟩ := not_forall.1 fun e => hf ⟨hup,e⟩
      exact exterior_pre (b:=.down (f-base+sh i)) ⟨id,hi,Or.inr ⟨i,by unfold downFace; abel⟩⟩ ((down_out h _).2 hi)
    · obtain ⟨i,hi⟩ := not_forall.1 hup
      exact exterior_pre (b:=.up (f-sh i)) ⟨id,hi,Or.inr ⟨i,by simp [upFace]⟩⟩ (up_out h _ hi)

private noncomputable def mark (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

private theorem mark_ite (p : Prop) [Decidable p] : mark p = (if p then 1 else 0) := by
  by_cases h : p <;> simp [mark,h]

private theorem hitMarks {α : Type} [Fintype α] (p : α → Prop) :
    hits p = ∑ i : α, mark (p i) := by
  classical exact card_filter _ _

private theorem tagShift (S T : Finset Pt) (t : Pt) (h : ∀ w ∈ T, w-t ∈ S) :
    (∑ w ∈ S, mark (w+t ∉ T))+T.card = S.card := by
  classical
  have e : (S.filter fun u => u+t ∈ T).card = T.card :=
    card_nbij' (·+t) (·-t) (fun _ a => (mem_filter.1 a).2)
      (fun w a => mem_filter.2 ⟨h w a, by simpa using a⟩)
      (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)
  simp only [mark_ite]
  rw [← card_filter, ← e, add_comm, card_filter_add_card_filter_not]

private theorem long_short {a b : Prop} (h : a → b) :
    mark (mark a + mark b = 2) = mark a ∧
    mark (mark a + mark b = 2) + mark (mark a + mark b = 1) = mark b := by
  by_cases ha : a
  · simp [mark,ha,h ha]
  · by_cases hb : b <;> simp [mark,ha,hb]

private theorem boundary_counts {U D b t} (h : Patch U D b t) :
    kagome U D + 6*(fullFaces U D).card = 3*(U.card+D.card) ∧
    chiralSides 2 U D + 3*D.card = 3*U.card ∧
    chiralSides 2 U D + chiralSides 1 U D = kagome U D := by
  classical
  let F := fullFaces U D
  have fe (c : Bool) (p : Pt) : Exterior c U D (.face p) ↔ p ∉ F :=
    (face_out h p).trans (not_congr (mem_fullFaces p).symm)
  have up (i : Dir) : (∑ u ∈ U, mark (upFace u i ∉ F)) + F.card = U.card :=
    tagShift U F (sh i) fun f hf => ((mem_fullFaces f).1 hf).1 i
  have dn (i : Dir) : (∑ v ∈ D, mark (downFace v i ∉ F)) + F.card = D.card := by
    simp only [downFace,add_sub_assoc]
    exact tagShift D F _ fun f hf => by convert ((mem_fullFaces f).1 hf).2 i using 1; abel
  have sq (i : Dir) : (∑ u ∈ U, mark (downAt u i ∉ D)) + D.card = U.card := by
    simp only [downAt,sub_eq_add_neg]
    exact tagShift U D _ fun v hv => by simpa using all_down h v hv i
  have upm (u i) : mark (upBonds U D u i=2) = mark (downAt u i ∉ D) ∧
      mark (upBonds U D u i=2) + mark (upBonds U D u i=1) = mark (upFace u (far i) ∉ F) := by
    have e : upBonds U D u i = mark (downAt u i ∉ D) + mark (upFace u (far i) ∉ F) := by
      unfold upBonds; simp only [← mark_ite,down_out h,fe]
    rw [e]
    refine long_short fun hd hf => hd ?_
    convert ((mem_fullFaces _).1 hf).2 (near i) using 1
    rw [touch_up u i]; unfold downFace; abel
  have dm (v) (hv : v ∈ D) (i : Dir) : mark (downBonds U D v i=2) = 0 ∧
      mark (downBonds U D v i=1) = mark (downFace v (far i) ∉ F) := by
    have n : ¬Exterior true U D (.up (v+sh i)) := fun e => e.1 (all_down h v hv i)
    have e : downBonds U D v i = mark (downFace v (far i) ∉ F) := by
      unfold downBonds; simp only [← mark_ite,n,fe]; simp [mark]
    rw [e]; by_cases h : downFace v (far i) ∈ F <;> simp [mark,h]
  refine ⟨?_,?_,?_⟩
  · simp only [kagome,hitMarks,fe,Fin.sum_univ_three,sum_add_distrib]
    linarith [up 0,up 1,up 2,dn 0,dn 1,dn 2]
  · simp only [chiralSides,hitMarks,(upm _ _).1]
    rw [sum_eq_zero fun v hv => sum_eq_zero fun i _ => (dm v hv i).1]
    simp only [add_zero,Fin.sum_univ_three,sum_add_distrib]
    linarith [sq 0,sq 1,sq 2]
  · simp only [chiralSides,kagome,hitMarks,fe]
    rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun v hv => ?_ <;> rw [← sum_add_distrib]
    · simp only [(upm _ _).2]
      exact Equiv.sum_comp (Equiv.addRight 2) fun i => mark (upFace v i ∉ F)
    · simp only [(dm v hv _).1,(dm v hv _).2,zero_add]
      exact Equiv.sum_comp (Equiv.addRight 2) fun i => mark (downFace v i ∉ F)

private theorem layout : BondGeometry := by
  refine ⟨fun u i => ?_,fun u i => ?_,fun v i => ?_,fun p q i z he => ?_,fun p q he => ?_⟩
  iterate 3 fin_cases i <;> ext <;> simp [downAt,downTip,upTip,lattice,corner,sideVec,sh,near] <;> omega
  · fin_cases i <;> simp [lattice,sideVec,Prod.ext_iff] at he <;> omega
  · simp [lattice,Prod.ext_iff] at he ⊢; omega

theorem result : Statement := by
  refine ⟨layout,fun r => ?_⟩
  have P := patches r
  have d := edge P (by omega) (by omega)
  have e := counts P (by omega) (by omega) (by omega)
  obtain ⟨a,b,c⟩ := boundary_counts P
  simp only [term,Nat.add_sub_cancel]
  split_ifs <;> omega

end OMA.S_oeis_a087444

theorem OMA.solution : type_of% @OMA.S_oeis_a087444.main := OMA.S_oeis_a087444.result
