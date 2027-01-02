import OMAStatements.S_oeis_a087446

namespace OMA.S_oeis_a087446

open Finset

private noncomputable def H (b t : ℤ) : Finset Pt := (Icc b t ×ˢ Icc b t).filter fun p => p.1+p.2 ∈ Icc b t

private lemma balls (r : ℕ) :
    (∀ x y, (ball r).1 x y ↔ (x,y) ∈ H (-(r/2)) (r/2)) ∧
    ∀ x y, (ball r).2 x y ↔ (x,y) ∈ H (-((r+1)/2)) ((r+1)/2-1) := by
  induction r <;> constructor <;> intro x y <;> simp [ball,H, *] <;> omega

private lemma patches (r : ℕ) :
    centers r true = H (-(r/2 : ℕ)) ((r+1)/2 : ℕ) ∧
    centers r false = H (-(r/2 : ℕ)) (((r+1)/2 : ℕ)-1) := by
  constructor <;> ext ⟨x,y⟩ <;> simp [centers,balls,H] <;> split_ifs <;> omega

private lemma all_down {b t} {v : Pt} (hv : v ∈ H b (t-1)) (i : Dir) : v+sh i ∈ H b t := by
  fin_cases i <;> simp [sh,H] at * <;> omega

private instance (U D : Finset Pt) : Std.Symm (emptyStep U D) := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

private abbrev route (U D : Finset Pt) := Relation.ReflTransGen (emptyStep U D)

private lemma neighbor {U D : Finset Pt} {v : Pt} {i : Dir} (hu : v+sh i ∉ U) (hd : v ∉ D) :
    route U D (.down v) (.up (v+sh i)) := by
  have sq : ¬covered U D (.passage (v+sh i) i) := fun m => hu m.1
  exact (Relation.ReflTransGen.single ⟨hd,sq,.inr (add_sub_cancel_right ..)⟩).tail ⟨sq,hu,.inl rfl⟩

private lemma pre {U D a b} (hb : Exterior U D b) (h : route U D a b) (ha : ¬covered U D a) :
    Exterior U D a := ⟨ha,fun M => (hb.2 M).imp fun _ z => ⟨h.trans z.1,z.2⟩⟩

-- From a missing triangle, move along its row away from the region; every cell passed is missing.
private lemma up_out {b t} (p : Pt) (hp : p ∉ H b t) : Exterior (H b t) (H b (t-1)) (.up p) := by
  obtain ⟨x,y⟩ := p
  have step (v : ℤ) (hv : (v,y) ∉ H b t) (hw : (v+1,y) ∉ H b t) :
      route (H b t) (H b (t-1)) (.up (v,y)) (.up (v+1,y)) := by
    have hd : (v,y) ∉ H b (t-1) := fun m => hv (by simpa [sh] using all_down m 0)
    have a := neighbor (U := H b t) (v := (v,y)) (i := 0) (by simpa [sh]) hd
    have c := neighbor (U := H b t) (v := (v,y)) (i := 1) (by simpa [sh]) hd
    simp [sh] at a c
    exact (Std.Symm.symm _ _ a).trans c
  refine ⟨hp,fun M => ?_⟩
  by_cases e : x < b ∨ x+y < b
  · have far : ∀ w ≤ x, (w,y) ∉ H b t := fun w _ => by simp [H] at hp ⊢; omega
    have go : ∀ w ≤ x, route (H b t) (H b (t-1)) (.up (x,y)) (.up (w,y)) :=
      Int.leInductionDown .refl fun n _ ih => ih.trans <| Std.Symm.symm _ _ <| by
        simpa using step (n-1) (far _ (by omega)) (by simpa using far n (by omega))
    exact ⟨_,go (x-M-x.natAbs-1) (by omega),by simp [anchor,abs_eq_max_neg]; omega⟩
  · have far : ∀ w, x ≤ w → (w,y) ∉ H b t := fun w _ => by simp [H] at hp ⊢; omega
    have go : ∀ w, x ≤ w → route (H b t) (H b (t-1)) (.up (x,y)) (.up (w,y)) :=
      Int.leInduction .refl fun n _ ih => ih.trans (step n (far _ (by omega)) (far _ (by omega)))
    exact ⟨_,go (x+M+x.natAbs+1) (by omega),by simp [anchor,abs_eq_max_neg]; omega⟩

private lemma down_out {b t v} (hv : v ∉ H b (t-1)) : Exterior (H b t) (H b (t-1)) (.down v) := by
  obtain ⟨i,hi⟩ : ∃ i, v+sh i ∉ H b t := by
    by_contra! z
    simp [Fin.forall_fin_succ,sh,H] at z hv
    omega
  exact pre (up_out _ hi) (neighbor hi hv) hv

private lemma face_out {b t} (f : Pt) :
    Exterior (H b t) (H b (t-1)) (.dodec f) ↔ ¬full (H b t) (H b (t-1)) f := by
  constructor
  · intro he hf
    have dn (p) : (∃ j, downFace p j = f) → p ∈ H b (t-1) := fun ⟨j,e⟩ => by
      have d := hf.2 j
      rwa [← e, show downFace p j - base + sh j = p by unfold downFace; abel] at d
    obtain ⟨w,hw,hm⟩ := he.2 (f.1.natAbs+f.2.natAbs)
    obtain rfl|⟨w,⟨_,hn,inc|inc⟩,_⟩ := hw.cases_head
    · simp [anchor,abs_eq_max_neg] at hm
    · cases w <;> cases inc
    cases w with
    | up p => obtain ⟨j,rfl⟩ := inc; exact hn (by simpa [upFace,covered] using hf.1 j)
    | down p => exact hn (dn p inc)
    | passage u i =>
      obtain ⟨j,_,hj⟩ := inc
      have hd := dn _ ⟨j,hj⟩
      exact hn ⟨by simpa [downAt] using all_down hd i,hd⟩
    | dodec p => cases inc
  · intro hf
    by_cases hup : ∀ i : Dir, f-sh i ∈ H b t
    · obtain ⟨i,hi⟩ := not_forall.mp fun e => hf ⟨hup,e⟩
      exact pre (down_out hi) (.single ⟨id,hi,.inr ⟨i,by unfold downFace; abel⟩⟩) id
    · obtain ⟨i,hi⟩ := not_forall.mp hup
      exact pre (up_out _ hi) (.single ⟨id,hi,.inr ⟨i,by simp [upFace]⟩⟩) id

private lemma mem_fullFaces {U D : Finset Pt} (p : Pt) : p ∈ fullFaces U D ↔ full U D p := by
  classical
  simpa [fullFaces,upFace] using fun z : full U D p => ⟨_,_,z.1 0,0,sub_add_cancel ..⟩

private lemma bdry (U D : Finset Pt) (inside : ∀ v ∈ D, ∀ i : Dir, v+sh i ∈ U)
    (faces : ∀ f, Exterior U D (.dodec f) ↔ ¬full U D f) :
    outsideLength U D + 12*(fullFaces U D).card = 3*U.card+9*D.card := by
  classical
  have tr (S : Finset Pt) (g : Pt → Pt) (c : Pt) (hg : ∀ u, g u = u+c)
      (h : ∀ f ∈ fullFaces U D, f-c ∈ S) :
      (∑ u ∈ S, if Exterior U D (.dodec (g u)) then 1 else 0) + (fullFaces U D).card = S.card := by
    rw [← card_equiv (s := S.filter fun u => u+c ∈ fullFaces U D) (t := fullFaces U D)
      (Equiv.addRight c) fun u => by simpa using fun hu => by simpa using h _ hu]
    simp only [hg,faces,← mem_fullFaces,← card_filter]
    rw [add_comm]
    exact card_filter_add_card_filter_not _
  have up (i) := tr U (upFace · i) (sh i) (fun _ => rfl) fun f hf => ((mem_fullFaces f).1 hf).1 i
  have dn (i) := tr D (downFace · i) (base-sh i) (fun _ => add_sub_assoc ..) fun f hf =>
    sub_add f base (sh i) ▸ ((mem_fullFaces f).1 hf).2 i
  unfold outsideLength hits
  simp only [card_filter]
  simp +contextual [Fin.sum_univ_three,inside,sum_add_distrib,-sum_boole]
  linarith [up 0,up 1,up 2,dn 0,dn 1,dn 2]

/- The clipped-square cardinality lemma is adapted from the proof of A253547,
   lefttosolve2/open-math-agents #52001, originally submitted in #47315. -/
private lemma tri {s : Finset Pt} (e : Pt ≃ Pt) (b : ℤ) (j : ℕ)
    (h : ∀ p, p ∈ s ↔ b ≤ (e p).1 ∧ (e p).1 < (e p).2 ∧ (e p).2 ≤ b+j) : s.card*2 = (j+1)*j := by
  rw [card_equiv (t := (Icc b (b+j) ×ˢ Icc b (b+j)).filter fun p => p.1<p.2) e
    fun p => by simp [h]; omega, card_product_filter_lt, Int.card_Icc,
    show (b+j+1-b).toNat = j+1 by omega]
  simpa using (Nat.add_one_mul_choose_eq j 1).symm

private lemma cnt (k n : ℕ) (t : ℤ) (h : t+1 = n) : (H (-k) t).card*2+k = k^2+4*k*n+n^2+n := by
  let S := Icc (-(k:ℤ)) t ×ˢ Icc (-(k:ℤ)) t
  have a : (S.filter fun p => p.1+p.2 < -(k:ℤ)).card*2 = (k+1)*k :=
    tri ((Equiv.refl _).prodCongr (Equiv.subLeft (-(k:ℤ)))) (-k) k fun p => by simp [S]; omega
  have c : (S.filter fun p => t < p.1+p.2).card*2 = (n-1+1)*(n-1) :=
    tri ((Equiv.subLeft (t-k)).prodCongr (Equiv.subRight (k:ℤ))) (-k) (n-1) fun p => by
      simp [S]; omega
  have e : (H (-k) t).card + (S.filter fun p => p.1+p.2 < -(k:ℤ)).card
      + (S.filter fun p => t < p.1+p.2).card = S.card := by
    change (S.filter fun p => p.1+p.2 ∈ Icc (-(k:ℤ)) t).card + _ + _ = _
    simp only [card_filter,← sum_add_distrib]
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun p _ => by simp; split_ifs <;> omega
  simp only [S,card_product,Int.card_Icc,show (t+1- -(k:ℤ)).toNat = n+k by omega] at a c e
  have : (n-1+1)*(n-1)+n = n^2 := by cases n <;> simp <;> ring
  nlinarith

theorem result : Statement := by
  refine ⟨fun r => ?_,fun x y => ⟨2*(x.natAbs+y.natAbs)+2,fun r _ => by simp [balls,H]; omega⟩⟩
  dsimp only
  rw [(patches r).1,(patches r).2,show term (r+1) = 5*(2*(r/2)+(r+1)/2)+1 by
    simp [term]; split_ifs <;> omega, show r/2+r%2 = (r+1)/2 by omega]
  have hm : (r+1)/2 = r/2 ∨ (r+1)/2 = r/2+1 := by omega
  generalize r/2 = k, (r+1)/2 = m at hm ⊢
  have B := bdry _ _ (fun _ => all_down) (face_out (b := -k) (t := m))
  have U := cnt k (m+1) m (by simp)
  have D := cnt k m (m-1) (by simp)
  have F : (fullFaces (H (-k) m) (H (-k) (m-1))).card + 3*k = 3*k*m := by
    rw [card_equiv (t := H (-k) (m-2)) (Equiv.subRight base) fun p => by
      simp [mem_fullFaces,full,Fin.forall_fin_succ,sh,base,H]; omega]
    rcases m with _|n
    · obtain rfl : k = 0 := by omega
      rfl
    · have := cnt k n ((n+1 : ℕ)-2) (by omega)
      rcases (show k = n+1 ∨ k = n by omega) with rfl|rfl <;> nlinarith
  refine ⟨?_,face_out,?_⟩
  · rcases hm with rfl|rfl <;> nlinarith
  · rw [Nat.mul_sub_one]; omega

end OMA.S_oeis_a087446

theorem OMA.solution : type_of% @OMA.S_oeis_a087446.main := OMA.S_oeis_a087446.result
