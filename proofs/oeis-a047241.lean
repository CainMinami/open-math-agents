import OMAStatements.S_oeis_a047241

namespace OMA.S_oeis_a047241

open Finset

/- The description of the shells as clipped squares follows the earlier version of this proof, whose
   cardinality lemma was adapted from A253547, lefttosolve2/open-math-agents #52001 (first in #47315). -/
private noncomputable def H (b t : ℤ) : Finset Pt :=
  (Icc b t ×ˢ Icc b t).filter fun p => b≤p.1+p.2 ∧ p.1+p.2≤t

private def profile (r : ℕ) (u v : Finset Pt) : Prop :=
  (∀ x y, (ball r).1 x y ↔ (x,y) ∈ u) ∧ (∀ x y, (ball r).2 x y ↔ (x,y) ∈ v)

private lemma profiles (k : ℕ) :
    profile (2*k) (H (-k) k) (H (-k) (k-1)) ∧
    profile (2*k+1) (H (-k) k) (H (-k-1) k) := by
  have first (j : ℕ) (h : profile (2*j) (H (-j) j) (H (-j) (j-1))) :
      profile (2*j+1) (H (-j) j) (H (-j-1) j) := by
    constructor <;> intro x y <;> simp [ball,h.1,h.2,H] <;> omega
  suffices h : profile (2*k) (H (-k) k) (H (-k) (k-1)) from ⟨h,first k h⟩
  induction k with
  | zero => constructor <;> intro x y <;> simp [ball,H] <;> omega
  | succ k ih =>
    have h := first k ih
    change profile (2*k+1+1) _ _
    generalize 2*k+1 = r at h ⊢
    constructor <;> intro x y <;> simp [ball,h.1,h.2,H] <;> omega

private def Patch (U D : Finset Pt) (b t : ℤ) : Prop := U = H b t ∧ D = H b (t-1)

private lemma patches (k : ℕ) :
    Patch (centers (2*k) true) (centers (2*k) false) (-k) k ∧
    Patch (centers (2*k+1) true) (centers (2*k+1) false) (-k) (k+1) := by
  have a := (profiles k).1
  have b := (profiles k).2
  constructor <;> constructor <;> ext ⟨x,y⟩ <;>
    simp [centers,a.1,a.2,b.1,b.2,H] <;> omega

-- The outer edge of a shell is a path, in bijection with an interval.
private lemma step (b t : ℤ) (hb : b≤0) (ht : -1≤b+t) :
    (H b t).card = (H b (t-1)).card + (t+1-2*b).toNat := by
  rw [← card_sdiff_add_card_eq_card (show H b (t-1) ⊆ H b t from fun p => by simp [H]; omega),
    add_comm, show (t+1-2*b).toNat = (Icc b (t-b)).card by simp; omega]
  congr 1
  refine card_nbij' (fun p => if p.1=t then p.2 else if 0<p.1 then p.1 else t-p.1)
    (fun n => if n≤0 then (t,n) else if n<t then (n,t-n) else (t-n,t)) ?_ ?_ ?_ ?_ <;>
  intro p hp <;> simp [H] at hp ⊢ <;> split_ifs <;> (try simp [Prod.ext_iff]) <;> omega

private lemma mem_fullFaces {U D : Finset Pt} (p : Pt) : p ∈ fullFaces U D ↔ full U D p := by
  classical
  simp [fullFaces]
  exact fun z => ⟨_,_,z.1 0,0,sub_add_cancel p _⟩

private abbrev route (U D : Finset Pt) := Relation.ReflTransGen (emptyStep U D)

private lemma neighbor_route {U D : Finset Pt} {u v : Pt} (i : Dir) (e : downAt u i = v)
    (hu : u ∉ U) (hd : v ∉ D) : route U D (.up u) (.down v) ∧ route U D (.down v) (.up u) := by
  have sq : ¬covered U D (.square u i) := not_or.mpr ⟨hu,e ▸ hd⟩
  exact ⟨(Relation.ReflTransGen.single ⟨hu,sq,.inr rfl⟩).tail ⟨sq,hd,.inl e⟩,
    (Relation.ReflTransGen.single ⟨hd,sq,.inr e⟩).tail ⟨sq,hu,.inl rfl⟩⟩

private lemma exterior_pre {U D a b} (hb : Exterior U D b) (r : route U D a b)
    (ha : ¬covered U D a) : Exterior U D a :=
  ⟨ha,fun M => let ⟨t,s,z⟩ := hb.2 M; ⟨t,r.trans s,z⟩⟩

-- Each horizontal slice is an interval centred at (b+t-y)/2.
-- From a missing triangle, move away from that centre along the same row.
private lemma up_out {U D b t} (h : Patch U D b t) (p : Pt) (hp : p ∉ U) :
    Exterior U D (.up p) := by
  rcases p with ⟨x,y⟩
  have step (v : ℤ) (hv : (v,y) ∉ U) (hw : (v+1,y) ∉ U) :
      route U D (.up (v,y)) (.up (v+1,y)) ∧ route U D (.up (v+1,y)) (.up (v,y)) := by
    have hd : (v,y) ∉ D := by
      simp [h.1,h.2,H] at hv ⊢; omega
    have a := neighbor_route 0 (by simp [downAt,sh]) hv hd
    have c := neighbor_route 1 (by simp [downAt,sh]) hw hd
    exact ⟨a.1.trans c.2,c.1.trans a.2⟩
  refine ⟨hp,fun M => ?_⟩
  obtain ⟨v,a,c⟩ : ∃ v : ℤ, (∀ w, min x v ≤ w → w ≤ max x v → (w,y) ∉ U) ∧ (M:ℤ) < |v| := by
    simp [h.1,H,lt_abs] at hp ⊢
    rcases le_or_gt (b+t) (2*x+y) with c|c
    · exact ⟨x+x.natAbs+M+1,fun w _ _ => by omega,by omega⟩
    · exact ⟨x-x.natAbs-M-1,fun w _ _ => by omega,by omega⟩
  refine ⟨.up (v,y),(reflTransGen_of_succ (fun i j => route U D (.up (i,y)) (.up (j,y)))
    (fun i ⟨_,_⟩ => (step i (a _ (by omega) (by omega)) (a _ (by omega) (by omega))).1)
    (fun i ⟨_,_⟩ => (step i (a _ (by omega) (by omega)) (a _ (by omega) (by omega))).2)).lift'
    (fun i => Cell.up (i,y)) (fun _ _ => id),c.trans_le (le_add_of_nonneg_right (abs_nonneg _))⟩

private lemma down_out {U D b t} (h : Patch U D b t) (v : Pt) :
    Exterior U D (.down v) ↔ v ∉ D := by
  refine ⟨fun e => e.1,fun hv => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, v+sh i ∉ U := by
    by_contra! z
    simp [h.1,h.2,Fin.forall_fin_succ,sh,H] at z hv
    omega
  exact exterior_pre (up_out h _ hi) (neighbor_route i (add_sub_cancel_right _ _) hi hv).2 hv

private lemma face_out {U D b t} (h : Patch U D b t) (f : Pt) :
    Exterior U D (.dodec f) ↔ ¬full U D f := by
  constructor
  · intro he hf
    obtain ⟨w,hw,hm⟩ := he.2 (|f.1|+|f.2|).toNat
    rcases hw.cases_head with rfl | ⟨c,⟨_,hn,g|g⟩,_⟩
    · exact (Int.self_le_toNat _).not_gt hm
    · cases c <;> cases g
    rcases c with p|p|⟨u,i⟩|p
    · obtain ⟨j,rfl⟩ := g
      exact hn (by simpa [upFace,covered] using hf.1 j)
    · obtain ⟨j,rfl⟩ := g
      exact hn (by simpa [downFace,covered,add_sub_assoc] using hf.2 j)
    · obtain ⟨j,_,rfl⟩ := g
      exact hn (.inl (by simpa [upFace] using hf.1 j))
    · cases g
  · intro hf
    rcases not_and_or.mp hf with hf|hf <;> obtain ⟨i,hi⟩ := not_forall.mp hf
    · exact exterior_pre (up_out h _ hi) (.single ⟨id,hi,.inr ⟨i,sub_add_cancel _ _⟩⟩) id
    · exact exterior_pre ((down_out h _).2 hi) (.single ⟨id,hi,.inr ⟨i,by unfold downFace; abel⟩⟩) id

private lemma translated_out (S T : Finset Pt) (t : Pt) (h : ∀ w ∈ T, w-t ∈ S) :
    (∑ u ∈ S, if u+t ∈ T then 0 else 1) + T.card = S.card := by
  rw [← card_image_of_injective T (sub_left_injective (b:=t)),
    ← card_sdiff_add_card_eq_card (image_subset_iff.2 h), sum_ite, sum_const_zero, zero_add,
    ← card_eq_sum_ones]
  congr 2
  ext
  simp [sub_eq_iff_eq_add]

private lemma evaluate {U D b t} (h : Patch U D b t) (hb : b≤0) (ht : 0≤b+t) :
    outsideLength U D = 12*(2*t-4*b+1).toNat := by
  classical
  have fe (p) : Exterior U D (.dodec p) ↔ p ∉ fullFaces U D :=
    (face_out h p).trans (not_congr (mem_fullFaces p).symm)
  have up (i : Dir) := translated_out U (fullFaces U D) (sh i) fun f hf => ((mem_fullFaces f).1 hf).1 i
  have dn (i : Dir) := translated_out D (fullFaces U D) (base-sh i) fun f hf => by
    convert ((mem_fullFaces f).1 hf).2 i using 1; abel
  have sq (i : Dir) := translated_out U D (-sh i) fun v hv => by
    simp [h.1,h.2,H] at hv ⊢; fin_cases i <;> simp [sh] <;> omega
  simp only [← sub_eq_add_neg] at sq
  have F : (fullFaces U D).card = (H b (t-1-1)).card :=
    card_equiv (Equiv.subRight base) fun p => by
      simp [mem_fullFaces,full,Fin.forall_fin_succ,h.1,h.2,H,sh,base]; omega
  have := step b t hb (by omega)
  have := step b (t-1) hb (by omega)
  have := congrArg card h.1
  have A : U.card = (fullFaces U D).card + (2*t-4*b+1).toNat := by omega
  unfold outsideLength hits
  simp [card_filter,Fin.sum_univ_three,sum_add_distrib,fe,down_out h,upFace,downFace,downAt,
    add_sub_assoc,-sum_boole]
  linarith [up 0,up 1,up 2,dn 0,dn 1,dn 2,sq 0,sq 1,sq 2]

theorem result : Statement := by
  intro r
  rcases Nat.even_or_odd' r with ⟨k,rfl|rfl⟩
  · rw [evaluate (patches k).1 (by omega) (by omega)]
    simp [term]; omega
  · rw [evaluate (patches k).2 (by omega) (by omega)]
    simp [term]; omega

end OMA.S_oeis_a047241

theorem OMA.solution : type_of% @OMA.S_oeis_a047241.main := OMA.S_oeis_a047241.result
