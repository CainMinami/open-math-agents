import OMAReductions.R_oeis_a194693_R1_H3_R1

-- Reduction oeis-a194693.R1.H3.R1.H1.R1
-- Credit: @kumagi

/-!
At the northwest boundary the odd intermediate sites receive either zero,
one or two edges. Precisely the single arrivals advance on the next diagonal.
This gives Pascal parity on a sloping line, including its two endpoints.
The lower tip alternates between one and two neighbors. A bound on the
locations of new vertices at the first update propagates to give all the
clearance needed in these two arguments.
-/
namespace OMA.R_oeis_a194693_R1_H3_R1_H1_R1

open OMA.S_oeis_a194693 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386810
-- The local edge and wave arguments in motion are adapted from the parent.

set_option maxHeartbeats 1600000 in
lemma motion (j : ℕ) (a : Bool) (S : Finset Edge)
    (hs : S = structureAt (2*j + if a then 1 else 2)) (v u : Point)
    (hv : neighbors S v = ∅) :
    (u ∈ neighbors (step S) v →
      (if a then (u.1 = v.1+1 ∨ u.1 = v.1-1) ∧ (u.2 = v.2+1 ∨ u.2 = v.2-1)
       else (u.1 = v.1 ∧ (u.2 = v.2+1 ∨ u.2 = v.2-1)) ∨
         (u.2 = v.2 ∧ (u.1 = v.1+1 ∨ u.1 = v.1-1))) ∧
      ∃ w, neighbors S u = {w} ∧
        (v.1-u.1,v.2-u.2) ∈ branchDirs (u.1-w.1,u.2-w.2) ∧
        ∀ l : ℕ, S = structureAt (l+2) → neighbors (structureAt (l+1)) u = ∅) ∧
    (∀ w, neighbors S u = {w} → u ≠ (0,0) → 2*|u.1| ≤ u.2 →
      (v.1-u.1,v.2-u.2) ∈ branchDirs (u.1-w.1,u.2-w.2) →
      (u.1 = v.1 ∨ u.2 = v.2 ∨ neighbors S (v.1,u.2) = ∅) →
      u ∈ neighbors (step S) v) := by
  have raw_spec (S : Finset Edge) (e : Edge) :
      e ∈ rawCandidates S ↔ ∃ v ∈ vertices S, ∃ u : Point,
        neighbors S v = {u} ∧ v ≠ (0,0) ∧ 2*|v.1| ≤ v.2 ∧
        ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+d.1,v.2+d.2) = e := by
    unfold rawCandidates
    rw [mem_biUnion]
    apply exists_congr
    intro v
    apply and_congr_right
    intro _
    dsimp only
    split
    · rename_i test
      obtain ⟨u,hu⟩ := card_eq_one.mp test.1
      rw [hu,mem_biUnion]
      simp only [mem_singleton,exists_eq_left,mem_image,List.mem_toFinset,
        singleton_inj,test.2.2,true_and]
      constructor
      · exact fun h => ⟨u,rfl,test.2.1,h⟩
      · rintro ⟨w,rfl,_,h⟩
        exact h
    · rename_i test
      simp only [notMem_empty,false_iff]
      rintro ⟨u,hu,hv,hx,_⟩
      exact test ⟨card_eq_one.mpr ⟨u,hu⟩,hv,hx⟩

  have near_iff (S : Finset Edge) (u v : Point) :
      u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
    simp only [neighbors,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,hv⟩,eq⟩
      dsimp only at hv eq
      by_cases ha : a=v
      · rw [if_pos ha] at eq
        exact Or.inl (ha ▸ eq ▸ h)
      · rw [if_neg ha] at eq
        have hb := hv.resolve_left ha
        exact Or.inr (eq ▸ hb ▸ h)
    · rintro (h|h)
      · exact ⟨(v,u),⟨h,Or.inl rfl⟩,if_pos rfl⟩
      · refine ⟨(u,v),⟨h,Or.inr rfl⟩,?_⟩
        simp only
        split <;> simp_all

  have source_vertex {S : Finset Edge} {v u : Point} (e : neighbors S v = {u}) :
      v ∈ vertices S := by
    rcases (near_iff S u v).mp (by rw [e]; simp) with d|d
    · exact mem_biUnion.mpr ⟨(v,u),d,by simp⟩
    · exact mem_biUnion.mpr ⟨(u,v),d,by simp⟩

  let ready (S : Finset Edge) (v u w : Point) : Prop :=
    neighbors S v = {u} ∧ v ≠ (0,0) ∧ 2*|v.1| ≤ v.2 ∧
      (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2)

  have raw_ready (S : Finset Edge) (e : Edge) :
      e ∈ rawCandidates S ↔ ∃ v u w, ready S v u w ∧ mkEdge v w=e := by
    rw [raw_spec]
    constructor
    · rintro ⟨v,_,u,n,z,b,d,k,rfl⟩
      exact ⟨v,u,(v.1+d.1,v.2+d.2),⟨n,z,b,by simpa using k⟩,rfl⟩
    · rintro ⟨v,u,w,⟨n,z,b,k⟩,rfl⟩
      exact ⟨v,source_vertex n,u,n,z,b,(w.1-v.1,w.2-v.2),k,by simp⟩

  have join_near {S : Finset Edge} {v w : Point} (m : mkEdge v w ∈ S) :
      w ∈ neighbors S v ∧ v ∈ neighbors S w := by
    rw [near_iff,near_iff]
    unfold mkEdge at m
    split at m
    · exact ⟨Or.inl m,Or.inr m⟩
    · exact ⟨Or.inr m,Or.inl m⟩

  let axial (v u : Point) : Prop :=
    (v.1=u.1 ∧ (v.2=u.2+1 ∨ v.2=u.2-1)) ∨
    (v.2=u.2 ∧ (v.1=u.1+1 ∨ v.1=u.1-1))

  let slant (v u : Point) : Prop :=
    (v.1=u.1+1 ∨ v.1=u.1-1) ∧ (v.2=u.2+1 ∨ v.2=u.2-1)

  let wave (S : Finset Edge) (p : ℤ) (a : Bool) : Prop :=
    ∀ v u w, ready S v u w → mkEdge v w ∈ freeCandidates S →
      (v.1+v.2)%2 = p%2 ∧ (if a then axial v u else slant v u)

  have turn {v u w : Point} {a : Bool} (k : if a then axial v u else slant v u)
      (t : (w.1-v.1,w.2-v.2) ∈ branchDirs (v.1-u.1,v.2-u.2)) :
      if !a then axial w v else slant w v := by
    cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true,axial,slant] at k ⊢ <;>
      unfold branchDirs at t <;> split_ifs at t <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t <;> omega

  /- The sources of opposite diagonals would have different checkerboard colours. -/
  have wave_pass {S : Finset Edge} {p : ℤ} {a : Bool} (g : wave S p a)
      {v u w : Point} (r : ready S v u w) (m : mkEdge v w ∈ freeCandidates S) :
      mkEdge v w ∈ addedEdges S := by
    refine mem_filter.mpr ⟨m,?_⟩
    rintro ⟨dg,op⟩
    obtain ⟨x,y,z,r',e⟩ := (raw_ready _ _).mp (mem_filter.mp op).1
    rw [←e] at op
    have hx := (g _ _ _ r' op).1
    obtain ⟨hv,hk⟩ := g _ _ _ r m
    have sl : slant w v := by
      have d := turn hk r.2.2.2
      cases a
      · change axial w v at d
        rcases d with ⟨j,_⟩|⟨j,_⟩ <;> unfold mkEdge at dg <;> split at dg <;> simp [isDiag,j] at dg
      · exact d
    have coord : x=(v.1,w.2) ∨ x=(w.1,v.2) := by
      unfold oppDiag mkEdge at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
        first | exact Or.inl e.1 | exact Or.inr e.1 | exact Or.inl e.2 | exact Or.inr e.2
    unfold slant at sl
    rcases coord with rfl|rfl <;> dsimp only at hx <;> omega

  have prev {S : Finset Edge} {p : ℤ} {a : Bool} (g : wave S p a) {v u w : Point}
      (r : ready (step S) v u w) (m : mkEdge v w ∈ freeCandidates (step S)) :
      neighbors S v = ∅ := by
      by_contra t
      have eq : neighbors S v = {u} := by
        have sub : neighbors S v ⊆ neighbors (step S) v := by
          intro y q
          rw [near_iff] at q ⊢
          exact q.imp (mem_union_left _) (mem_union_left _)
        rw [r.1] at sub
        exact (subset_singleton_iff.mp sub).resolve_left t
      have r' : ready S v u w := ⟨eq,r.2⟩
      obtain ⟨_,b,c⟩ := mem_filter.mp m
      have m' : mkEdge v w ∈ freeCandidates S := mem_filter.mpr
        ⟨(raw_ready _ _).mpr ⟨v,u,w,r',rfl⟩,
         fun j => b (mem_union_left _ j),fun j => c ⟨j.1,mem_union_left _ j.2⟩⟩
      exact b (mem_union_right _ (wave_pass g r' m'))

  /- Every unblocked source is newly reached, so the colour and orientation advance together. -/
  have wave_next {S : Finset Edge} {p : ℤ} {a : Bool} (g : wave S p a) :
      wave (step S) (if a then p else p+1) (!a) := by
    intro v u w r m
    have empty' := prev g r m
    have source : ∃ y, ready S u y v ∧ mkEdge u v ∈ freeCandidates S := by
      have n : u ∈ neighbors (step S) v := by rw [r.1];simp
      have hit : ∃ e ∈ addedEdges S, e=(v,u) ∨ e=(u,v) := by
        have f : u ∉ neighbors S v := by simp [empty']
        rw [near_iff] at n f
        rcases n with n|n
        · exact ⟨_,(mem_union.mp n).resolve_left (fun j => f (Or.inl j)),Or.inl rfl⟩
        · exact ⟨_,(mem_union.mp n).resolve_left (fun j => f (Or.inr j)),Or.inr rfl⟩
      obtain ⟨e,b,d⟩ := hit
      have f := (mem_filter.mp b).1
      obtain ⟨x,y,z,k,rfl⟩ := (raw_ready _ _).mp (mem_filter.mp f).1
      have no (y z : Point) (i : ready S v y z) : False := by
        have h := i.1
        simp [empty'] at h
      unfold mkEdge at d
      split at d <;> simp only [Prod.mk.injEq] at d <;>
        rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact ⟨y,k,f⟩ | exact (no _ _ k).elim
    obtain ⟨y,k,f⟩ := source
    obtain ⟨b,d⟩ := g _ _ _ k f
    have t := turn d k.2.2.2
    refine ⟨?_,t⟩
    cases a <;> simp [axial,slant] at t ⊢ <;> omega

  have odd_wave (j : ℕ) : wave (structureAt (2*j+1)) (j+1) true := by
    induction j with
    | zero =>
      intro v u w r _
      have n : u ∈ neighbors (structureAt (2*0+1)) v := by rw [r.1];simp
      norm_num [near_iff,structureAt,seed,mkEdge,ptLe] at n
      rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [axial]
      exact r.2.1 rfl
    | succ j ih =>
      rw [show 2*(j+1)+1=2*j+1+2 by omega,structureAt,structureAt,Nat.cast_succ]
      exact wave_next (wave_next ih)

  have g : wave S (if a then j+1 else (j:ℤ)+1) a := by
    rw [hs]
    cases a
    · exact wave_next (odd_wave j)
    · exact odd_wave j
  constructor
  · intro h
    have hit : ∃ e ∈ addedEdges S, e=(v,u) ∨ e=(u,v) := by
      have f : u ∉ neighbors S v := by simp [hv]
      rw [near_iff] at h f
      rcases h with h|h
      · exact ⟨_,(mem_union.mp h).resolve_left (fun z => f (Or.inl z)),Or.inl rfl⟩
      · exact ⟨_,(mem_union.mp h).resolve_left (fun z => f (Or.inr z)),Or.inr rfl⟩
    obtain ⟨e,b,d⟩ := hit
    have f := (mem_filter.mp b).1
    obtain ⟨x,y,z,k,rfl⟩ := (raw_ready _ _).mp (mem_filter.mp f).1
    have no (y z : Point) (i : ready S v y z) : False := by
      have h := i.1
      simp [hv] at h
    have ed : x=u ∧ z=v := by
      unfold mkEdge at d
      split at d <;> simp only [Prod.mk.injEq] at d <;>
        rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          first | exact ⟨rfl,rfl⟩ | exact (no _ _ k).elim
    obtain ⟨rfl,rfl⟩ := ed
    refine ⟨?_, y,k.1,k.2.2.2,?_⟩
    · have t := turn (g _ _ _ k f).2 k.2.2.2
      cases a <;> simp [axial,slant] at t ⊢ <;> omega
    · intro l hl
      rw [hl,structureAt] at k f
      obtain ⟨b,p,hb⟩ : ∃ b p, wave (structureAt (l+1)) p b := by
        obtain ⟨i, e|e⟩ := Nat.even_or_odd' l
        · rw [e]
          exact ⟨_,_,odd_wave i⟩
        · rw [e,structureAt]
          exact ⟨_,_,wave_next (odd_wave i)⟩
      exact prev hb k f
  · intro w hn hz hw hd hc
    have r : ready S u w v := ⟨hn,hz,hw,hd⟩
    have fr : mkEdge u v ∈ freeCandidates S := by
      refine mem_filter.mpr ⟨(raw_ready _ _).mpr ⟨u,w,v,r,rfl⟩, ?_, ?_⟩
      · intro m
        have := (join_near m).2
        simp [hv] at this
      · rintro ⟨dg,op⟩
        rcases hc with e|e|e
        · unfold mkEdge at dg
          split at dg <;> simp [isDiag,e] at dg
        · unfold mkEdge at dg
          split at dg <;> simp [isDiag,e] at dg
        · unfold oppDiag mkEdge at op
          split at op <;> dsimp only at op
          · have h := (join_near op).2
            simp [e] at h
          · have h := (join_near op).1
            simp [e] at h
    exact (join_near (S := step S) (mem_union_right _ (wave_pass g r fr))).2

lemma prior (n : ℕ) (v : Point)
    (old : neighbors (structureAt (n+1)) v = ∅)
    (new : neighbors (structureAt (n+2)) v ≠ ∅) :
    ∃ u : Point, neighbors (structureAt (n+1)) u ≠ ∅ ∧
      (0 < n → neighbors (structureAt n) u = ∅) ∧
      u.1-1 ≤ v.1 ∧ v.1 ≤ u.1+1 ∧ v.2 ≤ u.2+1 ∧
      v.2-v.1 ≤ u.2-u.1+1+↑((n+1)%2) := by
  rw [structureAt] at new
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr new
  obtain ⟨i, e|e⟩ := Nat.even_or_odd' n
  · obtain ⟨dir,w,h,_,pre⟩ := (motion i true _ (by rw [e];rfl) v u old).1 hu
    refine ⟨u,by simp [h],?_,?_⟩
    · intro hn
      simpa only [Nat.sub_add_cancel hn] using pre (n-1) (by congr 1;omega)
    · simp only [if_true] at dir
      omega
  · obtain ⟨dir,w,h,_,pre⟩ := (motion i false _ (by rw [e];rfl) v u old).1 hu
    refine ⟨u,by simp [h],?_,?_⟩
    · intro hn
      simpa only [Nat.sub_add_cancel hn] using pre (n-1) (by congr 1;omega)
    · simp only [Bool.false_eq_true, if_false] at dir
      omega

lemma roof (n : ℕ) (v : Point) (h : neighbors (structureAt n) v ≠ ∅) : v.2 ≤ n := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => simp [structureAt,neighbors] at h
  | one =>
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨e, he,_⟩ := mem_image.mp hu
    obtain ⟨he, h'⟩ := mem_filter.mp he
    simp [structureAt,seed,mkEdge,ptLe] at he
    subst e
    rcases h' with h'|h' <;> rw [← h'] <;> norm_num
  | more n _ ih =>
    by_cases old : neighbors (structureAt (n+1)) v = ∅
    · obtain ⟨u,hu,_,_,_,le,_⟩ := prior n v old h
      have := ih u hu
      omega
    · have := ih v old
      omega

/-- Propagate the first layer of new vertices, without hypotheses on
any later layers. The northwest propagation speed alternates between
one and two units of y-x per step. -/
lemma cone {C d : ℕ} (big : 8*d ≤ C) (dp : 4 ≤ d)
    (initial : ∀ v : Point, neighbors (structureAt (2*C)) v = ∅ →
      neighbors (structureAt (2*C+1)) v ≠ ∅ → 2*(C:ℤ)-2*d < v.2 →
      (C:ℤ) ≤ v.1 ∨ v.1 ≤ -(C:ℤ))
    (r : ℕ) (hr : r ≤ 2*d) (x y : ℤ) (hx : 0 < x) (hy : 2*(C:ℤ) < y)
    (why : x < (C:ℤ)+1-r ∨ 2*(C:ℤ)+r < y ∨ (C:ℤ)+r+↑(r/2) < y-x) :
    neighbors (structureAt (2*C+r)) (x,y) = ∅ := by
  have prop (s : ℕ) (v : Point)
      (old : neighbors (structureAt (2*C+s)) v = ∅)
      (new : neighbors (structureAt (2*C+s+1)) v ≠ ∅)
      (height : 2*(C:ℤ)-2*d+s < v.2) :
      v.1 ≤ -(C:ℤ)+s ∨
        ((C:ℤ)-s ≤ v.1 ∧ v.2-v.1 ≤ (C:ℤ)+(s+1)+↑((s+1)/2)) := by
    induction s generalizing v with
    | zero =>
      simp only [Nat.add_zero] at old new
      have := initial v old new (by omega)
      have := roof _ _ new
      omega
    | succ s ih =>
      rw [← Nat.add_assoc] at old new
      obtain ⟨u,hu,hu',le,ge,yu,hg⟩ := prior (2*C+s) v old new
      have := ih u (hu' (by omega)) hu (by omega)
      omega
  induction r with
  | zero =>
    by_contra h
    have := roof _ _ h
    omega
  | succ s ih =>
    by_contra h
    rw [← Nat.add_assoc] at h
    have old := ih (by omega) (by omega)
    have := prop s (x,y) old h (by dsimp;omega)
    have top := roof _ _ h
    dsimp only at this top
    omega

lemma empty_back {S : Finset Edge} {v : Point} (h : neighbors (step S) v = ∅) :
    neighbors S v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_image.mp hp
  obtain ⟨he,hv⟩ := mem_filter.mp he
  have h' : p ∈ neighbors (step S) v :=
    mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_union_left _ he,hv⟩,hp⟩
  simp [h] at h'

set_option maxHeartbeats 900000 in
lemma meet_at (j : ℕ) (S : Finset Edge) (hs : S = structureAt (2*j+2))
    (x y : ℤ) (hx : 2 ≤ x) (hy : 2*(x+1) ≤ y)
    (fresh : neighbors S (x,y) = ∅)
    (north : neighbors S (x,y+1) = ∅) (west : neighbors S (x-1,y) = ∅)
    (r : neighbors S (x+1,y) = {(x+2,y-1)} ∨ neighbors S (x+1,y) = ∅)
    (b : neighbors S (x,y-1) = {(x+1,y-2)} ∨ neighbors S (x,y-1) = ∅) :
    neighbors (step S) (x,y) =
      (if neighbors S (x+1,y) = {(x+2,y-1)} then {(x+1,y)} else ∅) ∪
      (if neighbors S (x,y-1) = {(x+1,y-2)} then {(x,y-1)} else ∅) := by
  ext u
  have m := motion j false S hs (x,y) u fresh
  simp only [Bool.false_eq_true, if_false] at m
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨dir,w,hw,_⟩ := m.1 h
    obtain ⟨a,c⟩ := u
    have cases' : (a,c)=(x+1,y) ∨ (a,c)=(x,y-1) ∨ (a,c)=(x-1,y) ∨ (a,c)=(x,y+1) := by
      simp only [Prod.mk.injEq] at dir ⊢
      omega
    rcases cases' with e|e|e|e <;> rw [e] at hw ⊢
    · left
      rcases r with hr|hr
      · simp [hr]
      · simp [hr] at hw
    · right
      rcases b with hb|hb
      · simp [hb]
      · simp [hb] at hw
    · simp [west] at hw
    · simp [north] at hw
  · rintro (h|h)
    · split at h
      · rename_i hr
        rw [mem_singleton.mp h] at m ⊢
        apply m.2 _ hr
        · simp; omega
        · dsimp; rw [abs_of_nonneg (by omega)]; omega
        · simp [branchDirs]
        · exact Or.inr (Or.inl rfl)
      · simp at h
    · split at h
      · rename_i hb
        rw [mem_singleton.mp h] at m ⊢
        apply m.2 _ hb
        · simp; omega
        · dsimp; rw [abs_of_nonneg (by omega)]; omega
        · simp [branchDirs]
        · exact Or.inl rfl
      · simp at h

set_option maxHeartbeats 900000 in
lemma relay (j : ℕ) (S : Finset Edge) (hs : S = structureAt (2*j+1))
    (x y : ℤ) (hx : 2 ≤ x) (hy : 2*x ≤ y)
    (fresh : neighbors S (x-1,y+1) = ∅) (cross : neighbors S (x-1,y) = ∅)
    (clear : ∀ p q : ℤ, (p=x ∨ p=x-2) → (q=y ∨ q=y+2) →
      (p,q) ≠ (x,y) → neighbors S (p,q) = ∅)
    (A B : Prop) [Decidable A] [Decidable B]
    (h : neighbors S (x,y) =
      (if A then {(x+1,y)} else ∅) ∪ (if B then {(x,y-1)} else ∅)) :
    neighbors (step S) (x-1,y+1) =
      @ite (Finset Point) (¬(A ↔ B)) (Classical.propDecidable _) {(x,y)} ∅ := by
  classical
  have key (u : Point) (hu : u ∈ neighbors (step S) (x-1,y+1)) :
      u=(x,y) ∧ ¬(A ↔ B) := by
    obtain ⟨dir,w,hw,_⟩ := (motion j true S hs _ u fresh).1 hu
    obtain ⟨p,q⟩ := u
    simp only [if_true] at dir
    have e : (p,q)=(x,y) := by
      by_contra ne
      have f := clear p q (by omega) (by omega) ne
      simp [f] at hw
    rw [e,h] at hw
    refine ⟨e, ?_⟩
    intro equiv
    by_cases ha : A
    · have hb := equiv.mp ha
      have hr : (x+1,y) ∈ ({w} : Finset Point) := by rw [← hw];simp [ha]
      have hd : (x,y-1) ∈ ({w} : Finset Point) := by rw [← hw];simp [hb]
      have bad := (mem_singleton.mp hr).trans (mem_singleton.mp hd).symm
      simp at bad
    · have hb := mt equiv.mpr ha
      simp [ha,hb] at hw
  by_cases yes : ¬ (A ↔ B)
  · rw [if_pos yes]
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨?_, fun u hu => (key u hu).1⟩
    have k := (motion j true S hs _ (x,y) fresh).2
    by_cases ha : A
    · have hb : ¬B := by tauto
      apply k (x+1,y) (by simpa [ha,hb] using h) (by simp;omega)
        (by dsimp;rw [abs_of_nonneg (by omega)];omega) _ (Or.inr (Or.inr cross))
      simp [branchDirs]
    · have hb : B := by tauto
      apply k (x,y-1) (by simpa [ha,hb] using h) (by simp;omega)
        (by dsimp;rw [abs_of_nonneg (by omega)];omega) _ (Or.inr (Or.inr cross))
      simp [branchDirs]
  · rw [if_neg yes]
    exact eq_empty_of_forall_notMem fun u hu => yes (key u hu).2

/-- One-sided Pascal parity has a full row just before every dyadic jump. -/
lemma binary (P : ℕ → ℤ → Prop)
    (base : ∀ i : ℤ, P 0 i ↔ i=1)
    (recP : ∀ t i, P (t+1) i ↔ ¬(P t i ↔ P t (i-1))) :
    (∀ t i, P t i → 1 ≤ i ∧ i ≤ (t:ℤ)+1) ∧
    (∀ t, P t 1) ∧
    ∀ n t : ℕ, t+1 = 2^n → ∀ i : ℤ, 1 ≤ i → i ≤ 2^n → P t i := by
  have lim (t : ℕ) (i : ℤ) (h : P t i) : 1 ≤ i ∧ i ≤ (t:ℤ)+1 := by
    induction t generalizing i with
    | zero => rw [base] at h; omega
    | succ t ih =>
      rw [recP] at h
      rcases OMA.R_oeis_a194693_R1_H3_R1.disj_ne h with p|p
      · have := ih _ p; omega
      · have := ih _ p; omega
  have one (t : ℕ) : P t 1 := by
    induction t with
    | zero => exact (base _).mpr rfl
    | succ t ih =>
      rw [recP]
      intro h
      have := lim _ _ (h.mp ih)
      omega
  have jump (n t : ℕ) (i : ℤ) : P (t+2^n) i ↔ ¬(P t i ↔ P t (i-2^n)) := by
    induction n generalizing t i with
    | zero => simp [recP]
    | succ n ih =>
      rw [show t+2^(n+1) = t+2^n+2^n by ring, ih, ih, ih,
        show i-2^n-2^n = i-2^(n+1) by ring]
      exact OMA.R_oeis_a194693_R1_H3_R1.cancel_mid _ _ _
  refine ⟨lim,one,?_⟩
  intro n t ht i hl hu
  induction i, hl using Int.leInduction with
  | base => exact one t
  | succ i hi ih =>
    have zero : ¬P (t+1) (i+1) := by
      rw [ht, ← Nat.zero_add (2^n), jump, base, base]
      omega
    rw [recP,not_not,add_sub_cancel_right] at zero
    exact zero.mpr (ih (by omega))

set_option maxHeartbeats 900000 in
lemma west_send (j : ℕ) (S : Finset Edge) (hs : S = structureAt (2*j+2))
    (x y : ℤ) (hx : 3 ≤ x) (hy : 2*(x+1) ≤ y-2)
    (clear : ∀ p q : ℤ, x-1 ≤ p → p ≤ x → y-3 ≤ q → q ≤ y → neighbors S (p,q) = ∅)
    (A : Prop) [Decidable A]
    (h : neighbors S (x+1,y-2) =
      if A then {(x+2,y-1)} else {(x+2,y-1),(x+2,y-3)}) :
    neighbors (step S) (x,y-2) = if A then {(x+1,y-2)} else ∅ := by
  ext u
  have m := motion j false S hs (x,y-2) u (clear _ _ (by omega) (by omega) (by omega) (by omega))
  simp only [Bool.false_eq_true, if_false] at m
  constructor
  · intro hu
    obtain ⟨dir,w,hw,_⟩ := m.1 hu
    obtain ⟨p,q⟩ := u
    have eq : (p,q)=(x+1,y-2) := by
      by_contra ne
      simp only [Prod.mk.injEq] at ne
      have f := clear p q (by omega) (by omega) (by omega) (by omega)
      simp [f] at hw
    rw [eq,h] at hw
    rw [eq]
    split
    · simp
    · rename_i no
      rw [if_neg no] at hw
      have r : (x+2,y-1) ∈ ({w} : Finset Point) := by rw [← hw];simp
      have l : (x+2,y-3) ∈ ({w} : Finset Point) := by rw [← hw];simp
      have bad := (mem_singleton.mp r).trans (mem_singleton.mp l).symm
      simp at bad
  · intro hu
    split at hu
    · rename_i yes
      rw [mem_singleton.mp hu] at m ⊢
      rw [if_pos yes] at h
      apply m.2 _ h (by simp; omega) (by dsimp;rw [abs_of_nonneg (by omega)];omega) _
        (Or.inr (Or.inl rfl))
      simp [branchDirs]
    · simp at hu

set_option maxHeartbeats 900000 in
lemma west_toggle (j : ℕ) (S : Finset Edge) (hs : S = structureAt (2*j+1))
    (x y : ℤ) (hx : 3 ≤ x) (hy : 2*x ≤ y-2)
    (clear : ∀ p q : ℤ, x-2 ≤ p → p < x → y-2 ≤ q → q ≤ y → neighbors S (p,q) = ∅)
    (top : neighbors S (x,y) = {(x+1,y)})
    (A : Prop) [Decidable A]
    (bot : neighbors S (x,y-2) = if A then {(x+1,y-2)} else ∅) :
    neighbors (step S) (x-1,y-1) =
      if A then {(x,y),(x,y-2)} else {(x,y)} := by
  have send (z : ℤ) (hz : z=y ∨ z=y-2) (h : neighbors S (x,z) = {(x+1,z)}) :
      (x,z) ∈ neighbors (step S) (x-1,y-1) := by
    have r := (motion j true S hs (x-1,y-1) (x,z)
      (clear _ _ (by omega) (by omega) (by omega) (by omega))).2
    apply r _ h (by simp;omega) (by dsimp;rw [abs_of_nonneg (by omega)];omega) _
      (Or.inr (Or.inr (clear _ _ (by omega) (by omega) (by omega) (by omega))))
    rcases hz with rfl | rfl <;> simp [branchDirs]
  ext u
  constructor
  · intro hu
    obtain ⟨dir,w,hw,_⟩ := (motion j true S hs (x-1,y-1) u
      (clear _ _ (by omega) (by omega) (by omega) (by omega))).1 hu
    obtain ⟨p,q⟩ := u
    simp only [if_true] at dir
    have px : p=x := by
      by_contra ne
      have f := clear p q (by omega) (by omega) (by omega) (by omega)
      simp [f] at hw
    subst p
    have qy : q=y ∨ q=y-2 := by omega
    rcases qy with rfl|rfl
    · split <;> simp
    · split
      · simp
      · rename_i no
        simp [bot,no] at hw
  · intro hu
    split at hu
    · rename_i yes
      rw [if_pos yes] at bot
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact send y (Or.inl rfl) top
      · exact send _ (Or.inr rfl) bot
    · rw [mem_singleton.mp hu]
      exact send y (Or.inl rfl) top

/-- A fixed initial patch, two and six stages after the corner time. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let C : ℕ := 2^(2^(n+1)+3)
  let c : ℤ := C
  neighbors (structureAt (2*C+2)) (c-1,2*c+2) = {(c,2*c+1)} ∧
  neighbors (structureAt (2*C+6)) (c-5,2*c+2) = {(c-4,2*c+3),(c-4,2*c+1)}

/-- In the band immediately below and above the old roof, new vertices
at the first update occur only at or outside the two corner abscissas. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let C : ℕ := 2^(2^(n+1)+3)
  ∀ v : Point, neighbors (structureAt (2*C)) v = ∅ →
    neighbors (structureAt (2*C+1)) v ≠ ∅ → 2*(C:ℤ)-2*↑(2^n : ℕ) < v.2 →
    (C:ℤ) ≤ v.1 ∨ v.1 ≤ -(C:ℤ)

set_option maxHeartbeats 3800000 in
theorem main : H1 → H2 → OMA.R_oeis_a194693_R1_H3_R1.H1 := by
  classical
  intro start boundary n hn
  let C : ℕ := 2^(2^(n+1)+3)
  let c : ℤ := C
  let d : ℕ := 2^n
  have hd : 4 ≤ d := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hn
  have big : 8*d ≤ C := by
    have lt := Nat.lt_two_pow_self (n := n+1)
    dsimp only [C, d]
    rw [pow_add 2 (2^(n+1)) 3, mul_comm 8]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega))
  have room : 8*(d:ℤ) ≤ c := by unfold c;exact_mod_cast big
  have clear (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 2*d)
      (x y : ℤ) (hx : 0 < x) (hy : 2*c < y)
      (why : x < c+1-r ∨ 2*c+r < y ∨ c+r+↑(r/2) < y-x) :
      neighbors (structureAt (2*C+r)) (x,y) = ∅ := by
    exact cone big hd (boundary n hn) r hr' x y hx hy why
  let S := fun t : ℕ => structureAt (2*C+2*t)
  let P : ℕ → ℤ → Prop := Nat.rec (motive := fun _ => ℤ → Prop) (fun i : ℤ => i=1)
    (fun _ f i => ¬(f i ↔ f (i-1)))
  obtain ⟨lim,one,full⟩ := binary P (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let row := fun t : ℕ => ∀ i : ℤ, 1 ≤ i → i ≤ t →
    let x := c-2*t+i
    let y := 2*c+t+i
    neighbors (S t) (x,y) = @ite (Finset Point) (P (t-1) i) (Classical.propDecidable _) {(x+1,y-1)} ∅
  have even (t : ℕ) (ht : 1 ≤ t) : S t = structureAt (2*(C+t-1)+2) := by
    unfold S
    congr 1
    omega
  have odd (t : ℕ) (ht : 1 ≤ t) : step (S t) = structureAt (2*(C+t)+1) := by
    rw [show 2*(C+t)+1 = (2*C+2*t-1)+2 by omega,structureAt,
      show 2*C+2*t-1+1 = 2*C+2*t by omega]
  have twice (t : ℕ) : S (t+1) = step (step (S t)) := by
    unfold S
    rw [show 2*C+2*(t+1)=2*C+2*t+2 by omega,structureAt]
    have : 0 < 2*C+2*t := by omega
    rw [show 2*C+2*t+1 = (2*C+2*t-1)+2 by omega,structureAt,
      show 2*C+2*t-1+1 = 2*C+2*t by omega]
  have meet (t : ℕ) (ht : 1 ≤ t) (td : t < d) (hrow : row t)
      (i : ℤ) (il : 1 ≤ i) (iu : i ≤ (t:ℤ)+1) :
      let x := c-2*t+i-1
      let y := 2*c+t+i
      neighbors (step (S t)) (x,y) =
        (@ite (Finset Point) (P (t-1) i) (Classical.propDecidable _) {(x+1,y)} ∅) ∪
        (@ite (Finset Point) (P (t-1) (i-1)) (Classical.propDecidable _) {(x,y-1)} ∅) := by
    intro x y
    have extrow (l : ℤ) (hl : 0 ≤ l) (hu : l ≤ (t:ℤ)+1) :
        let a := c-2*t+l
        let b := 2*c+t+l
        neighbors (S t) (a,b) = @ite (Finset Point) (P (t-1) l) (Classical.propDecidable _) {(a+1,b-1)} ∅ := by
      intro a b
      by_cases h : 1 ≤ l ∧ l ≤ t
      · exact hrow l h.1 h.2
      rw [if_neg (show ¬P (t-1) l from fun m => by have := lim _ _ m; omega)]
      exact clear (2*t) (by omega) (by omega) a b (by unfold a;omega)
        (by unfold b;omega) (by unfold a b;omega)
    have right : neighbors (S t) (x+1,y) =
        @ite (Finset Point) (P (t-1) i) (Classical.propDecidable _) {(x+2,y-1)} ∅ := by
      have h := extrow i (by omega) iu
      dsimp only at h
      rw [show c-2*t+i=x+1 by unfold x;omega, show x+1+1=x+2 by omega] at h
      exact h
    have down : neighbors (S t) (x,y-1) =
        @ite (Finset Point) (P (t-1) (i-1)) (Classical.propDecidable _) {(x+1,y-2)} ∅ := by
      have h := extrow (i-1) (by omega) (by omega)
      dsimp only at h
      rw [show c-2*t+(i-1)=x by unfold x;omega,
          show 2*c+t+(i-1)=y-1 by unfold y;omega, show y-1-1=y-2 by omega] at h
      exact h
    have cl (p q : ℤ) (px : x-1 ≤ p) (px' : p ≤ x) (qy : y ≤ q) :
        neighbors (S t) (p,q) = ∅ := by
      unfold x at px px'
      unfold y at qy
      exact clear (2*t) (by omega) (by omega) p q (by omega) (by omega) (by omega)
    rw [meet_at (C+t-1) (S t) (even t ht) x y (by unfold x;omega) (by unfold x y;omega)
      (cl _ _ (by omega) (by omega) (by omega)) (cl _ _ (by omega) (by omega) (by omega))
      (cl _ _ (by omega) (by omega) (by omega))
      (by rw [right]; split <;> simp) (by rw [down]; split <;> simp),right,down]
    cases Classical.em (P (t-1) i) with
    | inl ha => rcases Classical.em (P (t-1) (i-1)) with hb|hb <;> simp [ha,hb]
    | inr ha => rcases Classical.em (P (t-1) (i-1)) with hb|hb <;> simp [ha,hb]
  have clearOdd (t : ℕ) (ht : 1 ≤ t) (td : t < d)
      (p q : ℤ) (px : 0 < p) (qy : 2*c < q)
      (why : p < c-2*t ∨ c+3*t+1 < q-p) : neighbors (step (S t)) (p,q) = ∅ := by
    rw [odd t ht, show 2*(C+t)+1 = 2*C+(2*t+1) by omega]
    exact clear (2*t+1) (by omega) (by omega) p q px qy (by omega)
  have rows (t : ℕ) (ht : 1 ≤ t) (td : t ≤ d) : row t := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro i hil hiu x y
      rw [show i = 1 by omega, if_pos (one _)]
      have ex : x=c-1 := by unfold x;omega
      have ey : y=2*c+2 := by unfold y;omega
      rw [ex,ey, show c-1+1=c by omega, show 2*c+2-1=2*c+1 by omega]
      simpa only [S, mul_one] using (start n hn).1
    | succ t ht ih =>
      intro i il iu a b
      let x := c-2*t+i-1
      let y := 2*c+t+i
      have cl (p q : ℤ) (px : x-2 ≤ p) (px' : p ≤ x) (qy : y ≤ q) (ne : (p,q) ≠ (x,y)) :
          neighbors (step (S t)) (p,q) = ∅ := by
        simp only [ne_eq,Prod.mk.injEq] at ne
        unfold x at px px' ne
        unfold y at qy ne
        exact clearOdd t ht td p q (by omega) (by omega) (by omega)
      have h := @relay (C+t) (step (S t)) (odd t ht) x y (by unfold x;omega)
        (by unfold x y;omega)
        (cl _ _ (by omega) (by omega) (by omega) (by simp))
        (cl _ _ (by omega) (by omega) (by omega) (by simp))
        (fun p q hp hq ne => cl p q (by omega) (by omega) (by omega) ne)
        (P (t-1) i) (P (t-1) (i-1)) (Classical.propDecidable _) (Classical.propDecidable _) (meet t ht td (ih (by omega)) i il (by omega))
      have he : P t i ↔ ¬(P (t-1) i ↔ P (t-1) (i-1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht]
      rw [twice, show a=x-1 by unfold a x;omega, show b=y+1 by unfold b y;omega,
        sub_add_cancel, add_sub_cancel_right, Nat.add_sub_cancel, h]
      rcases Classical.em (P t i) with yes|yes
      · rw [if_pos (he.mp yes), if_pos yes]
      · rw [if_neg (mt he.mpr yes), if_neg yes]
  have toe (t : ℕ) (ht : 3 ≤ t) (td : t ≤ d) :
      let x := c-2*t+1
      let y := 2*c+t-1
      neighbors (S t) (x,y) =
        if t%2 = 0 then {(x+1,y+1)} else {(x+1,y+1),(x+1,y-1)} := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      rw [if_neg (by decide : ¬(3:ℕ)%2=0), show x=c-5 by unfold x;omega,
          show y=2*c+2 by unfold y;omega, show c-5+1=c-4 by omega,
          show 2*c+2+1=2*c+3 by omega, show 2*c+2-1=2*c+1 by omega]
      exact (start n hn).2
    | succ t ht ih =>
      intro a b
      let x := c-2*t
      let y := 2*c+t+1
      have hi : neighbors (S t) (x+1,y-2) =
          if t%2=0 then {(x+2,y-1)} else {(x+2,y-1),(x+2,y-3)} := by
        have h := ih (by omega)
        dsimp only at h
        rw [show 2*c+t-1=y-2 by unfold y;omega, show y-2+1=y-1 by omega,
          show y-2-1=y-3 by omega, show c-2*t+1+1=x+2 by unfold x;omega] at h
        exact h
      have bot := west_send (C+t-1) (S t) (even t (by omega)) x y (by unfold x;omega)
        (by unfold x y;omega) (by
          intro p q l u g h
          unfold x at l u
          unfold y at g h
          exact clear (2*t) (by omega) (by omega) p q (by omega) (by omega) (by omega))
        (t%2=0) hi
      have top : neighbors (step (S t)) (x,y) = {(x+1,y)} := by
        have h := meet t (by omega) td (rows t (by omega) (by omega)) 1 le_rfl (by omega)
        dsimp only at h
        have no : ¬P (t-1) (1-1) := fun f => by have := lim _ _ f;omega
        rw [if_pos (one _), if_neg no, union_empty, add_sub_cancel_right] at h
        exact h
      have h := west_toggle (C+t) (step (S t)) (odd t (by omega)) x y (by unfold x;omega)
        (by unfold x y;omega) (by
          intro p q l u g h
          unfold x at l u
          unfold y at g h
          exact clearOdd t (by omega) td p q (by omega) (by omega) (by omega))
        top (t%2=0) bot
      rw [twice, show a=x-1 by unfold a x;omega, show b=y-1 by unfold b y;omega,
        sub_add_cancel, sub_add_cancel, show y-1-1=y-2 by omega, h]
      by_cases eq : t%2=0
      · rw [if_pos eq, if_neg (by omega)]
      · rw [if_neg eq, if_pos (by omega)]
  have eqC : (2:ℤ)^(2^(n+1)+3 : ℕ) = c := by simp [c,C]
  have eqd : (2:ℤ)^n = (d:ℤ) := by simp [d]
  dsimp only
  rw [eqC,eqd, show (2:ℕ)*(2^(2^(n+1)+3)+2^n) = 2*C+2*d by unfold C d;ring]
  constructor
  · have h := toe d (by omega) le_rfl
    dsimp only at h
    have evenD : d%2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega : n ≠ 0))
    rw [if_pos evenD, sub_add_cancel] at h
    rw [show c-2*d+2=c-2*d+1+1 by omega]
    exact h
  · intro i il iu
    have h := rows d (by omega) le_rfl i il iu
    dsimp only at h
    rw [if_pos (full n (d-1) (by change d-1+1=d;omega) i il (by rw [eqd];exact iu))] at h
    exact h
end OMA.R_oeis_a194693_R1_H3_R1_H1_R1

