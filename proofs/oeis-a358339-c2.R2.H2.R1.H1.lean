import OMAReductions.R_oeis_a358339_c2_R2_H2_R1

-- Credit: @knewberg. KRvK, A358339 corrected edition, oeis-a358339-c2.R2.H2.R1.H1.
-- Uses the R2 reduction by @minimumnz, following the distant-edge and
-- missed-orbit ideas credited to @chaselario. Statement by @journeyseeker29-dotcom.

-- Band/Pursuit
section
/-!
A358339. Adapted from @minimumnz's R2 reduction, including reply_box,
pursuit, shift_mate and wide. The distant edge and missing orbit are
credited to @chaselario in that reduction.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a358339-c2.R2.lean
-/
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip

namespace EndgameBand

/- Choose the two-by-two square on the side away from White.
It is enough for the four cells of this particular square to be clear
of the white king. A margin of one in the clamped coordinates suffices. -/
set_option maxHeartbeats 800000 in
lemma replyClear {n : ℕ} {w r b : ℤ × ℤ} {x y : ℤ}
    (hb : OnBoard n b)
    (far : ∀ i j, (i=b.1 ∨ i=x) → (j=b.2 ∨ j=y) →
      ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1))
    (xx : 0 ≤ x ∧ x < n ∧ x ≠ b.1 ∧ |b.1-x| ≤ 1)
    (yy : 0 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1) :
    ∃ u, BMove n w r b u ∧ (u.1=b.1 ∨ u.1=x) ∧ (u.2=b.2 ∨ u.2=y) := by
  have pick : ∃ i j : ℤ, (i=b.1 ∨ i=x) ∧ (j=b.2 ∨ j=y) ∧
      (i≠b.1 ∨ j≠b.2) ∧ ((i≠r.1 ∧ j≠r.2) ∨ (i=r.1 ∧ j=r.2)) := by
    by_cases a : x = r.1
    · by_cases c : y = r.2 ∨ b.2 = r.2
      · exact ⟨x,r.2,by omega,by omega,by omega,by omega⟩
      · exact ⟨b.1,y,by omega,by omega,by omega,by omega⟩
    · by_cases c : y = r.2
      · exact ⟨x,b.2,by omega,by omega,by omega,by omega⟩
      · exact ⟨x,y,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,j,ix,jy,ne,z⟩ := pick
  refine ⟨(i,j),?_,ix,jy⟩
  specialize far i j ix jy
  simp only [abs_le] at far xx yy
  unfold OnBoard at hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [OnBoard];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · simp only [ne_eq,Prod.ext_iff];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · rcases z with g|g
    · right
      intro atck
      have l := (lines atck).2
      simp only at l
      omega
    · exact Or.inl (Prod.ext g.1 g.2)

set_option maxHeartbeats 2000000 in
lemma tightPursuit {n k : ℕ} (hn : 2 ≤ n) {w r b : ℤ × ℤ} {t : Bool}
    (hb : OnBoard n b) (win : MateIn n k ⟨w,r,b,t⟩) :
    let c := (k:ℤ)+2+(if t then 1 else 0)
    2*(w.1-max 1 b.1) ≤ c ∧ 2*(min b.1 ((n:ℤ)-2)-w.1) ≤ c ∧
    2*(w.2-max 1 b.2) ≤ c ∧ 2*(min b.2 ((n:ℤ)-2)-w.2) ≤ c := by
  induction k using Nat.strong_induction_on generalizing w r b t with
  | h k ih =>
    dsimp only
    by_cases near : w.1-max 1 b.1 ≤ 1 ∧ min b.1 ((n:ℤ)-2)-w.1 ≤ 1 ∧
        w.2-max 1 b.2 ≤ 1 ∧ min b.2 ((n:ℤ)-2)-w.2 ≤ 1
    · have u : 0 ≤ (if t then (1:ℤ) else 0) := by split <;> omega
      omega
    obtain ⟨x,g,hx⟩ := away hn w.1 b.1 hb.1 hb.2.1
    obtain ⟨y,d,hy⟩ := away hn w.2 b.2 hb.2.2.1 hb.2.2.2
    have far : ∀ i j, (i=b.1 ∨ i=x) → (j=b.2 ∨ j=y) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      intro i j ix jy h
      apply near
      constructor
      · have s := (hx _ ix).1
        have o := abs_le.mp h.1
        omega
      constructor
      · have s := (hx _ ix).2
        have o := abs_le.mp h.1
        omega
      constructor
      · have s := (hy _ jy).1
        have o := abs_le.mp h.2
        omega
      · have s := (hy _ jy).2
        have o := abs_le.mp h.2
        omega
    obtain ⟨u,m,ix,jy⟩ := replyClear (r:=r) hb far g d
    rcases split_win win with ⟨_,_,z⟩ | ⟨j,e,rfl,U,v,mv,h⟩ | ⟨j,e,rfl,_,all⟩
    · exact (z ⟨u,m⟩).elim
    · have hh := ih j e hb h
      simp only [Bool.false_eq_true, if_true, if_false] at hh ⊢
      rcases mv with ⟨_,_,⟨_,l,q⟩,_⟩|⟨rfl,_⟩
      · simp only [abs_le] at l q
        omega
      · omega
    · have hh := ih j e m.1 (all u m).2
      simp only [Bool.false_eq_true, if_true, if_false] at hh ⊢
      refine ⟨?_,?_,?_,?_⟩
      · have l := (hx _ ix).1
        omega
      · have l := (hx _ ix).2
        omega
      · have q := (hy _ jy).1
        omega
      · have q := (hy _ jy).2
        omega

end EndgameBand
end

-- Band/Game
section
/-!
A358339. Adapted from @minimumnz's R2 reduction, including reply_box,
pursuit, shift_mate and wide. The distant edge and missing orbit are
credited to @chaselario in that reduction.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a358339-c2.R2.lean
-/
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip

namespace EndgameBand


/- A White node needs no attack test. A winning king move is tested at
its destination, and a winning rook move leaves the king fixed. Thus
both king locations only need to be in the core on Black's turn. -/
/- One direction of a bounded comparison of the two game trees.
Every Black reply must be accounted for, even in the checkmate case. -/
lemma replayStrategy {n m k : ℕ} {w r b W R B : ℤ × ℤ} {t : Bool}
    (attack : t = false → Attacked w r b → Attacked W R B)
    (front : t = false → ∀ u, BMove n w r b u → ∃ U, BMove m W R B U ∧ (u=r ↔ U=R))
    (back : t = false → ∀ U, BMove m W R B U → ∃ u, BMove n w r b u ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ → MateIn m j ⟨W,R,U,true⟩)
    (white : ∀ a c, WMove n w r b a c →
       (∃ j < k, MateIn n j ⟨a,c,b,false⟩) → ∃ A C, WMove m W R B A C ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ → MateIn m j ⟨A,C,B,false⟩)
    (h : MateIn n k ⟨w,r,b,t⟩) : MateIn m k ⟨W,R,B,t⟩ := by
  rcases split_win h with ⟨rfl,a,z⟩ | ⟨j,e,rfl,u,v,mv,g⟩ | ⟨j,e,rfl,⟨u,mv,no⟩,all⟩
  · apply mono (Nat.zero_le k)
    rw [MateIn]
    refine ⟨by simp,attack rfl a,?_⟩
    rintro ⟨U,hU⟩
    obtain ⟨u,hu,_⟩ := back rfl U hU
    exact z ⟨u,hu⟩
  · obtain ⟨A,C,hAC,q⟩ := white u v mv ⟨j,e,g⟩
    apply mono (Nat.succ_le_iff.mpr e)
    rw [MateIn]
    exact Or.inr (Or.inl ⟨rfl,A,C,hAC,q j e g⟩)
  · obtain ⟨V,hV,q⟩ := front rfl u mv
    apply mono (Nat.succ_le_iff.mpr e)
    rw [MateIn]
    refine Or.inr (Or.inr ⟨by simp,⟨V,hV,mt q.mpr no⟩,?_⟩)
    intro U hU
    obtain ⟨v,hv,d,a⟩ := back rfl U hU
    exact ⟨mt d.mpr (all v hv).1,a j e (all v hv).2⟩

/- Back and forth for both colours at every strictly shorter horizon. -/
lemma replay_iff_strategy {n m k : ℕ} {w r b W R B : ℤ × ℤ} {t : Bool}
    (attack : t = false → (Attacked w r b ↔ Attacked W R B))
    (front : t = false → ∀ u, BMove n w r b u → ∃ U, BMove m W R B U ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ ↔ MateIn m j ⟨W,R,U,true⟩)
    (back : t = false → ∀ U, BMove m W R B U → ∃ u, BMove n w r b u ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ ↔ MateIn m j ⟨W,R,U,true⟩)
    (white : ∀ a c, WMove n w r b a c →
       (∃ j < k, MateIn n j ⟨a,c,b,false⟩) → ∃ A C, WMove m W R B A C ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ ↔ MateIn m j ⟨A,C,B,false⟩)
    (rev : ∀ A C, WMove m W R B A C →
       (∃ j < k, MateIn m j ⟨A,C,B,false⟩) → ∃ a c, WMove n w r b a c ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ ↔ MateIn m j ⟨A,C,B,false⟩) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn m k ⟨W,R,B,t⟩ := by
  constructor
  · apply replayStrategy (fun ht => (attack ht).mp)
    · intro ht u h
      obtain ⟨U,H,e,_⟩ := front ht u h
      exact ⟨U,H,e⟩
    · intro ht U H
      obtain ⟨u,h,e,f⟩ := back ht U H
      exact ⟨u,h,e,fun j hj => (f j hj).mp⟩
    · intro a c h win
      obtain ⟨A,C,H,f⟩ := white a c h win
      exact ⟨A,C,H,fun j hj => (f j hj).mp⟩
  · apply replayStrategy (fun ht => (attack ht).mpr)
    · intro ht U H
      obtain ⟨u,h,e,_⟩ := back ht U H
      exact ⟨u,h,e.symm⟩
    · intro ht u h
      obtain ⟨U,H,e,f⟩ := front ht u h
      exact ⟨U,H,e.symm,fun j hj => (f j hj).mpr⟩
    · intro A C H win
      obtain ⟨a,c,h,f⟩ := rev A C H win
      exact ⟨a,c,h,fun j hj => (f j hj).mpr⟩


/- The two endpoints of a rook move need not have the same order in a
distant strip. Comparing them both to the kings and preserving coordinate
equalities suffices. This lemma separates the game from the geometry. -/
set_option maxHeartbeats 2000000 in
lemma compareStrategy {n m : ℕ}
    (F : ℤ × ℤ → ℤ × ℤ) (onto : Function.Surjective F)
    (fx : ∀ a b, F a = F b ↔ a = b)
    (adj : ∀ a b, KAdj (F a) (F b) ↔ KAdj a b)
    (inside : ∀ a, OnBoard n a → OnBoard m (F a))
    (X Y : ℤ → ℤ → Prop)
    (keep : ∀ z, X z.1 (F z).1 ∧ Y z.2 (F z).2)
    (xstep : ∀ r R, 0 ≤ r → r < (n:ℤ) → 0 ≤ R → R < (m:ℤ) → X r R →
      (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < (m:ℤ) ∧ X s S ∧ (r=s ↔ R=S)) ∧
      (∀ S, 0 ≤ S → S < (m:ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ X s S ∧ (r=s ↔ R=S)))
    (ystep : ∀ r R, 0 ≤ r → r < (n:ℤ) → 0 ≤ R → R < (m:ℤ) → Y r R →
      (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < (m:ℤ) ∧ Y s S ∧ (r=s ↔ R=S)) ∧
      (∀ S, 0 ≤ S → S < (m:ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ Y s S ∧ (r=s ↔ R=S)))
    (Core : ℤ × ℤ → Prop) (Far : ℕ → ℤ × ℤ → Prop)
    (core_board : ∀ u, Core u → (OnBoard n u ↔ OnBoard m (F u)))
    (view : ∀ z, Core z → ∀ a A : ℤ × ℤ, X a.1 A.1 → Y a.2 A.2 →
      (z.1=a.1 ↔ (F z).1=A.1) ∧ (z.2=a.2 ↔ (F z).2=A.2) ∧
      (z.1<a.1 ↔ (F z).1<A.1) ∧ (a.1<z.1 ↔ A.1<(F z).1) ∧
      (z.2<a.2 ↔ (F z).2<A.2) ∧ (a.2<z.2 ↔ A.2<(F z).2))
    (close : ∀ i b w r R, OnBoard n b → Far (i+1) b →
      (MateIn n i ⟨w,r,b,false⟩ ∨ MateIn m i ⟨F w,R,F b,false⟩) →
      Core w ∧ (Core b ∧ ∀ u, KAdj b u → Core u))
    (decr : ∀ i b, Far i b → (∀ j ≤ i, Far j b) ∧
      ∀ j, j+2 ≤ i → ∀ u, KAdj b u → Far j u)
    (k : ℕ) (w r b R : ℤ × ℤ) (t : Bool)
    (hb : OnBoard n b) (hr : OnBoard n r) (hr' : OnBoard m R)
    (rx : X r.1 R.1) (ry : Y r.2 R.2) (room : Far (k+if t then 0 else 1) b) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn m k ⟨F w,R,F b,t⟩ := by
  induction k using Nat.strong_induction_on generalizing w r b R t with
  | h k ih =>
    by_cases e : MateIn n k ⟨w,r,b,t⟩ ∨ MateIn m k ⟨F w,R,F b,t⟩
    case neg => exact iff_of_false (fun h => e (.inl h)) (fun h => e (.inr h))
    have onBlack : t = false → Core w ∧ (Core b ∧ ∀ u, KAdj b u → Core u) := by
      intro ht
      subst t
      exact close _ _ _ _ _ hb room e
    have white_step : ∀ j < k, Far (j+if false then 0 else 1) b :=
      fun j hj => (decr _ _ room).1 _ (by cases t <;> simp <;> omega)
    have black_step : t = false → ∀ j < k, ∀ u, KAdj b u → Far (j+if true then 0 else 1) u :=
      fun ht j hj => (decr _ _ room).2 _ (by subst t; simp; omega)
    have equal : ∀ u, Core u → (u = r ↔ F u = R) := by
      intro u h
      have g := view u h r R rx ry
      rw [Prod.ext_iff,Prod.ext_iff]
      exact and_congr g.1 g.2.1
    have hit : Core w → ∀ u, Core u → (Attacked w r u ↔ Attacked (F w) R (F u)) := by
      intro cw u h
      have q := view u h r R rx ry
      refine corresponding_slide (F:=F) rx ry (keep u).1 (keep u).2
        (by simpa only [eq_comm] using q.1) (by simpa only [eq_comm] using q.2.1)
        ?_ ?_ ?_
      · rintro _ rfl
        rfl
      · rintro _ rfl
        exact ⟨w,rfl,rfl⟩
      · rintro _ rfl
        exact view _ cw
    have black : t = false → ∀ u, KAdj b u → (BMove n w r b u ↔ BMove m (F w) R (F b) (F u)) := by
      intro ht u ha
      obtain ⟨cw,_,ab⟩ := onBlack ht
      have h := ab u ha
      simp only [BMove, adj, ne_eq, fx, core_board u h, equal u h, hit cw u h]
    have rook : Core w → Core b → ∀ s S : ℤ × ℤ, X s.1 S.1 → Y s.2 S.2 →
        (r.1=s.1 ↔ R.1=S.1) → (r.2=s.2 ↔ R.2=S.2) →
        (s ≠ w ∧ s ≠ b ∧ Slide (fun z => z=w ∨ z=b) r s ↔
          S ≠ F w ∧ S ≠ F b ∧ Slide (fun z => z=F w ∨ z=F b) R S) := by
      intro cw cb s S sx sy ex ey
      have same : ∀ u, Core u → (s=u ↔ S=F u) := by
        intro u hu
        have g := view u hu s S sx sy
        rw [eq_comm,eq_comm (a:=S),Prod.ext_iff,Prod.ext_iff]
        exact and_congr g.1 g.2.1
      rw [ne_eq,ne_eq,ne_eq,ne_eq,same w cw,same b cb]
      refine and_congr_right fun _ => and_congr_right fun _ =>
        corresponding_slide (F:=F) rx ry sx sy ex ey ?_ ?_ ?_
      · rintro z (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro z (rfl|rfl)
        · exact ⟨w,Or.inl rfl,rfl⟩
        · exact ⟨b,Or.inr rfl,rfl⟩
      · rintro z (rfl|rfl)
        · exact view _ cw
        · exact view _ cb
    have xs := xstep _ _ hr.1 hr.2.1 hr'.1 hr'.2.1 rx
    have ys := ystep _ _ hr.2.2.1 hr.2.2.2 hr'.2.2.1 hr'.2.2.2 ry
    apply replay_iff_strategy (fun ht => hit (onBlack ht).1 b (onBlack ht).2.1)
    · intro ht u hu
      have au := hu.2.1
      exact ⟨F u,(black ht u au).mp hu,equal u ((onBlack ht).2.2 u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (black_step ht j hj u au)⟩
    · intro ht U h
      obtain ⟨u,rfl⟩ := onto U
      have au := (adj b u).mp h.2.1
      have hu := (black ht u au).mpr h
      exact ⟨u,hu,equal u ((onBlack ht).2.2 u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (black_step ht j hj u au)⟩
    · rintro a c (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩)
      · rintro ⟨l,hl,win⟩
        have ca := (close l b a c R hb (white_step l hl) (.inl win)).1
        refine ⟨F a,R,Or.inl ⟨rfl,inside _ h,(adj _ _).mpr au,mt (equal a ca).mpr e,
          mt (fx _ _).mp g,mt (adj _ _).mp q⟩,fun j hj =>
          ih j hj a _ _ R false hb hr hr' rx ry (white_step j hj)⟩
      · rintro ⟨g,hg,win⟩
        obtain ⟨cw,cb,_⟩ := close g b a c R hb (white_step g hg) (.inl win)
        obtain ⟨u,l,p,x,e⟩ := xs.1 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.1 _ h.2.2.1 h.2.2.2
        have on : OnBoard m (u,v) := ⟨l,p,g,q⟩
        exact ⟨F a,(u,v),Or.inr ⟨rfl,on,(rook cw cb c (u,v) x y e d).mp mv⟩,
          fun j hj => ih j hj a c b (u,v) false hb h on x y (white_step j hj)⟩
    · rintro A C (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩)
      · rintro ⟨l,hl,win⟩
        obtain ⟨a,rfl⟩ := onto A
        have u := (adj _ _).mp au
        have a' := (close l b a r C hb (white_step l hl) (.inr win)).1
        exact ⟨a,r,Or.inl ⟨rfl,(core_board a a').mpr h,u,mt (equal a a').mp e,
          mt (fx _ _).mpr g,mt (adj _ _).mpr q⟩,
          fun j hj => ih j hj a r b C false hb hr hr' rx ry (white_step j hj)⟩
      · rintro ⟨g,hg,win⟩
        obtain ⟨cw,cb,_⟩ := close g b w r C hb (white_step g hg) (.inr win)
        obtain ⟨u,l,p,x,e⟩ := xs.2 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.2 _ h.2.2.1 h.2.2.2
        have on : OnBoard n (u,v) := ⟨l,p,g,q⟩
        exact ⟨w,(u,v),Or.inr ⟨rfl,on,(rook cw cb (u,v) C x y e d).mpr mv⟩,
          fun j hj => ih j hj w (u,v) b C false hb on h x y (white_step j hj)⟩


end EndgameBand
end

-- Band/Mirror
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

abbrev Sq := ℤ × ℤ

lemma mirrorGame {n : ℕ} (F : Sq → Sq) (inv : Function.Involutive F)
    (on : ∀ z, OnBoard n (F z) ↔ OnBoard n z)
    (adj : ∀ u v, KAdj (F u) (F v) ↔ KAdj u v)
    (slides : ∀ (P Q : Sq → Prop), (∀ z, Q (F z) ↔ P z) → ∀ u v,
      Slide P u v ↔ Slide Q (F u) (F v))
    (k : ℕ) (w r b : Sq) (t : Bool) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn n k ⟨F w,F r,F b,t⟩ := by
  have eq : ∀ u v, F u = F v ↔ u=v := fun _ _ => inv.injective.eq_iff
  have att : ∀ w r b, Attacked w r b ↔ Attacked (F w) (F r) (F b) :=
    fun w r b => slides (fun z => z=w) (fun z => z=F w) (fun z => eq z w) r b
  have bm : ∀ w r b u, BMove n w r b u ↔ BMove n (F w) (F r) (F b) (F u) := by
    intro w r b u
    simp only [BMove,on,adj,ne_eq,eq,←att]
  have wm : ∀ w r b a c, WMove n w r b a c ↔ WMove n (F w) (F r) (F b) (F a) (F c) := by
    intro w r b a c
    have h := slides (fun z => z=w ∨ z=b) (fun z => z=F w ∨ z=F b)
      (fun z => or_congr (eq z w) (eq z b)) r c
    simp only [WMove,on,adj,ne_eq,eq,h]
  induction k using Nat.strong_induction_on generalizing w r b t with
  | h k ih =>
    apply replay_iff_strategy (fun _ => att w r b)
    · intro _ u h
      exact ⟨F u,(bm _ _ _ _).mp h,(eq _ _).symm,fun j hj => ih j hj _ _ _ _⟩
    · intro _ U h
      obtain ⟨u,rfl⟩ := inv.surjective U
      exact ⟨u,(bm _ _ _ _).mpr h,(eq _ _).symm,fun j hj => ih j hj _ _ _ _⟩
    · intro a c h _
      exact ⟨F a,F c,(wm _ _ _ _ _).mp h,fun j hj => ih j hj _ _ _ _⟩
    · intro A C h _
      obtain ⟨a,rfl⟩ := inv.surjective A
      obtain ⟨c,rfl⟩ := inv.surjective C
      exact ⟨a,c,(wm _ _ _ _ _).mpr h,fun j hj => ih j hj _ _ _ _⟩

lemma slideMirror (F : Sq → Sq) (inv : Function.Involutive F)
    (axis : ∀ u v : Sq, (u.1=v.1 ∨ u.2=v.2) ↔ ((F u).1=(F v).1 ∨ (F u).2=(F v).2))
    (outside : ∀ u v z : Sq,
      ((z.1<u.1 ∧ z.1<v.1) ∨ (u.1<z.1 ∧ v.1<z.1) ∨
       (z.2<u.2 ∧ z.2<v.2) ∨ (u.2<z.2 ∧ v.2<z.2)) ↔
      (((F z).1<(F u).1 ∧ (F z).1<(F v).1) ∨ ((F u).1<(F z).1 ∧ (F v).1<(F z).1) ∨
       ((F z).2<(F u).2 ∧ (F z).2<(F v).2) ∨ ((F u).2<(F z).2 ∧ (F v).2<(F z).2)))
    (P Q : Sq → Prop) (h : ∀ z, Q (F z) ↔ P z) (u v : Sq) :
    Slide P u v ↔ Slide Q (F u) (F v) := by
  rw [slide_box,slide_box,ne_eq,ne_eq,inv.injective.eq_iff,axis]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e Z
    obtain ⟨z,rfl⟩ := inv.surjective Z
    simpa only [h,ne_eq,inv.injective.eq_iff,←outside] using e z
  · intro e z
    simpa only [h,ne_eq,inv.injective.eq_iff,←outside] using e (F z)

lemma swapMate {n k : ℕ} {w r b : Sq} {t : Bool} :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn n k ⟨w.swap,r.swap,b.swap,t⟩ := by
  apply mirrorGame Prod.swap Prod.swap_swap
  · intro z; simp only [OnBoard,Prod.fst_swap,Prod.snd_swap]; tauto
  · intro a c; simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap]; tauto
  · apply slideMirror _ Prod.swap_swap
    · intro a c; simp [or_comm]
    · intro a c z; simp only [Prod.fst_swap,Prod.snd_swap]; tauto

def orient (n : ℕ) (d z : Sq) : Sq :=
  (if d.1=0 then z.1 else (n:ℤ)-1-z.1, if d.2=0 then z.2 else (n:ℤ)-1-z.2)

lemma orientMate {n k : ℕ} {w r b : Sq} {t : Bool} (d : Sq) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn n k ⟨orient n d w,orient n d r,orient n d b,t⟩ := by
  have inv : Function.Involutive (orient n d) := by
    intro z; simp only [orient,Prod.ext_iff];split_ifs <;> omega
  apply mirrorGame _ inv
  · intro z; simp only [orient,OnBoard];split_ifs <;> omega
  · intro a b; simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,orient];split_ifs <;> omega
  · apply slideMirror _ inv
    · intro a c; simp only [orient];split_ifs <;> omega
    · intro a c z; simp only [orient];split_ifs <;> omega

end EndgameBand
end

-- Band/Growth, parity
section
/-!
The orbit and last-file arguments adapt @minimumnz's RookStrip.wide and
extra_file from the R2 reduction, using the distant-edge idea credited
there to @chaselario. We include the central file on even boards, and
use turn parity to lower the horizon on odd boards.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a358339-c2.R2.lean
-/
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

lemma parity {n k : ℕ} {w r b : ℤ × ℤ} {t : Bool}
    (h : MateIn n k ⟨w,r,b,t⟩) :
    ∃ j ≤ k, j % 2 = (if t then 1 else 0) ∧ MateIn n j ⟨w,r,b,t⟩ := by
  induction k using Nat.strong_induction_on generalizing w r b t with
  | h k ih =>
    rcases split_win h with ⟨rfl,att,z⟩ | ⟨l,e,rfl,u,v,mv,g⟩ | ⟨l,e,rfl,q,all⟩
    · exact ⟨0,Nat.zero_le _,rfl,by rw [MateIn];exact ⟨by simp,att,z⟩⟩
    · obtain ⟨j,d,p,sub⟩ := ih l e g
      simp only [Bool.false_eq_true,if_false] at p
      refine ⟨j+1,by omega,by simp;omega,?_⟩
      rw [MateIn]
      exact Or.inr (Or.inl ⟨rfl,u,v,mv,sub⟩)
    · obtain ⟨u,m,_⟩ := q
      obtain ⟨j,d,p,_⟩ := ih l e (all u m).2
      simp only [if_true] at p
      let a := if l%2=1 then l else l-1
      have ha : a ≤ l ∧ a%2 = 1 := by unfold a; split <;> omega
      refine ⟨a+1,by omega,by simp;omega,?_⟩
      rw [MateIn]
      refine Or.inr (Or.inr ⟨by simp,⟨u,m,(all u m).1⟩,?_⟩)
      intro v mv
      obtain ⟨i,hi,t,g⟩ := ih l e (all v mv).2
      simp only [if_true] at t
      exact ⟨(all v mv).1,mono (by unfold a; split <;> omega) g⟩

end EndgameBand
end

-- Band/Index
section
open OMA.S_oeis_a358339_c2
open EndgameBand
namespace Small
structure G where
  w : Sq
  r : Sq
  b : Sq
deriving DecidableEq

def OK (n : ℕ) (g : G) := OnBoard n g.w ∧ OnBoard n g.r ∧ OnBoard n g.b

def pack (n x y : ℕ) := x + n*y
def idx (n : ℕ) (g : G) :=
  pack n g.r.1.toNat (pack n g.r.2.toNat (pack n g.w.1.toNat
    (pack n g.w.2.toNat (pack n g.b.1.toNat g.b.2.toNat))))

inductive Axis where
| rx | ry | wx | wy | bx | by'
open Axis

def stride (n : ℕ) : Axis → ℕ
| rx => 1 | ry => n | wx => n^2 | wy => n^3 | bx => n^4 | by' => n^5

def val (g : G) : Axis → ℤ
| rx => g.r.1 | ry => g.r.2 | wx => g.w.1 | wy => g.w.2 | bx => g.b.1 | by' => g.b.2

variable {n : ℕ} {g : G}

lemma OK.bound (h : OK n g) (a : Axis) : 0 ≤ val g a ∧ val g a < n := by
  unfold OK OnBoard at h
  cases a <;> simp only [val] <;> omega

lemma OK.pos (h : OK n g) : 0 < n := by have := h.bound rx;omega

lemma ps {x y k : ℕ} (h : x < n) (l : y < k) : pack n x y < n*k := by
  unfold pack
  have t := Nat.mul_le_mul_left n (show y+1 ≤ k from l)
  rw [Nat.mul_add,Nat.mul_one] at t;omega

lemma OK.lt (h : OK n g) : idx n g < n^6 := by
  unfold OK OnBoard at h
  have q : n^6 = n*(n*(n*(n*(n*n)))) := by ring
  rw [q]
  unfold idx
  exact ps (by omega) (ps (by omega) (ps (by omega) (ps (by omega) (ps (by omega) (by omega)))))

lemma digitPack {x y : ℕ} (h : x < n) :
    pack n x y / n = y ∧ pack n x y % n = x := by
  unfold pack
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

lemma digit (h : OK n g) (a : Axis) :
    idx n g / stride n a % n = (val g a).toNat := by
  unfold OK OnBoard at h
  let t := pack n g.b.1.toNat g.b.2.toNat
  let z := pack n g.w.2.toNat t
  let y := pack n g.w.1.toNat z
  let x := pack n g.r.2.toNat y
  have b := digitPack (n:=n) (x:=g.b.1.toNat) (y:=g.b.2.toNat) (by omega)
  have d := digitPack (n:=n) (x:=g.w.2.toNat) (y:=t) (by omega)
  have e := digitPack (n:=n) (x:=g.w.1.toNat) (y:=z) (by omega)
  have f := digitPack (n:=n) (x:=g.r.2.toNat) (y:=y) (by omega)
  have j := digitPack (n:=n) (x:=g.r.1.toNat) (y:=x) (by omega)
  have v : idx n g / n = x := j.1
  have w : x / n = y := f.1
  have q : y / n = z := e.1
  have r : z / n = t := d.1
  have s : t / n = g.b.2.toNat := b.1
  cases a
  · rw [stride,Nat.div_one];exact j.2
  · rw [stride,v];exact f.2
  · rw [stride,pow_two,←Nat.div_div_eq_div_mul,v,w];exact e.2
  · rw [stride,pow_succ,pow_two,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,v,w,q];exact d.2
  · rw [stride,pow_succ,pow_succ,pow_two,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,v,w,q,r];exact b.2
  · rw [stride,pow_succ,pow_succ,pow_succ,pow_two,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,v,w,q,r,s,Nat.mod_eq_of_lt (by omega)]
    rfl

def square (n i : ℕ) : Sq := (↑(i%n),↑(i/n%n))
def unpack (n i : ℕ) : G := ⟨square n (i/n/n),square n i,square n (i/n/n/n/n)⟩

lemma unpacked {i : ℕ} (h : i < n^6) : OK n (unpack n i) ∧ idx n (unpack n i) = i := by
  have hp : 0 < n := by by_contra! a; have : n=0 := (by omega); simp [this] at h
  constructor
  · simp only [OK,OnBoard,unpack,square,Int.natCast_nonneg,Int.ofNat_lt,Nat.mod_lt _ hp,and_self]
  · have last := Nat.div_eq_of_lt h
    rw [show n^6=n*n*n*n*n*n by ring] at last
    simp only [←Nat.div_div_eq_div_mul] at last
    have e := Nat.mod_add_div (i/n/n/n/n/n) n
    rw [last,mul_zero,add_zero] at e
    simp only [idx,unpack,square,Int.toNat_natCast,pack,e,Nat.mod_add_div]

lemma restore (h : OK n g) : unpack n (idx n g) = g := by
  have d (a : Axis) : (↑(idx n g / stride n a % n) : ℤ) = val g a := by
    rw [digit h, Int.toNat_of_nonneg (h.bound a).1]
  have j := d rx
  have k := d ry
  have l := d wx
  have m := d wy
  have p := d bx
  have q := d by'
  simp only [stride,val,Nat.div_one,pow_succ,pow_zero,one_mul,←Nat.div_div_eq_div_mul] at j k l m p q
  simp only [unpack,square,j,k,l,m,p,q,Prod.mk.eta]
end Small
end

-- Band/Masks, shift-based construction
section
namespace Small
open Axis
def ones (s : ℕ) := (1 <<< s) - 1

def stripe (N p w : ℕ) := ones N / ones p * ones w

lemma blockSucc (p m w : ℕ) (hp : 0 < p) :
    stripe (p*(m+1)) p w = ones w + 2^p * stripe (p*m) p w := by
  have pos : 0 < ones p := by
    have := Nat.one_lt_two_pow (show p≠0 by omega)
    unfold ones;rw [Nat.one_shiftLeft];omega
  have h : ones (p*(m+1)) = ones p + 2^p * ones (p*m) := by
    simp only [ones,Nat.one_shiftLeft,Nat.mul_add,mul_one,pow_add,Nat.mul_sub_left_distrib]
    have a : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
    have b : 2^p ≤ 2^p*2^(p*m) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [mul_comm (2^(p*m))]
    omega
  have dvd : ∀ t, ones p ∣ ones (p*t) := by
    intro t
    simp only [ones,Nat.one_shiftLeft,pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2^p) 1 t
  obtain ⟨c,hc⟩ := dvd m
  unfold stripe
  rw [h,hc,Nat.mul_div_cancel_left _ pos,
    show ones p + 2^p * (ones p*c) = ones p * (1+2^p*c) by ring,Nat.mul_div_cancel_left _ pos]
  ring

lemma stripeBit {i p w N : ℕ} (hp : 0<p) (hw : w ≤ p) (hd : p ∣ N) (hi : i<N) :
    (stripe N p w).testBit i = decide (i%p < w) := by
  obtain ⟨m,rfl⟩ := hd
  have small : ones w < 2^p := by
    unfold ones
    rw [Nat.one_shiftLeft]
    have a := Nat.pow_le_pow_right (show 0 < 2 by decide) hw
    have b : 0 < 2^w := by positivity
    omega
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [blockSucc _ _ _ hp]
    by_cases low : i < p
    · have e := Nat.testBit_mod_two_pow (ones w + 2^p * stripe (p*m) p w) p i
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,decide_eq_true low,Bool.true_and] at e
      rw [← e, Nat.mod_eq_of_lt low]
      simp [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt low)
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,
        zero_add,Nat.add_mod_right,ih (by rw [Nat.mul_succ] at hi;omega)]

/- Build the repeated unit digit by doubling the number of copies.
   Each branch uses a shift and addition. -/
def copies (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, m =>
    if m = 0 then 0 else
    let q := copies p t (m/2)
    let z := q + (q <<< (p*(m/2)))
    if m % 2 = 0 then z else 1 + (z <<< p)

lemma copies_eq (p t m : ℕ) (h : m < 2^t) :
    ones p * copies p t m = ones (p*m) := by
  induction t generalizing m with
  | zero =>
    have : m = 0 := by simpa using h
    simp [this, copies, ones]
  | succ t ih =>
    rw [copies]
    split
    · rename_i he
      simp [he,ones]
    have ih' := ih (m/2) (by rw [pow_succ] at h; omega)
    have twice : ones p * (copies p t (m/2) + (copies p t (m/2) <<< (p*(m/2)))) =
        ones (p*(m/2+m/2)) := by
      rw [Nat.mul_add, Nat.shiftLeft_eq, ← Nat.mul_assoc, ih', Nat.mul_add]
      unfold ones
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_add,Nat.sub_mul,one_mul]
      have hh : 0 < 2^(p*(m/2)) := by positivity
      have h2 := Nat.le_mul_of_pos_right (2^(p*(m/2))) hh
      omega
    dsimp only
    split
    · rw [twice,show m/2 + m/2 = m by omega]
    · rw [Nat.mul_add,Nat.mul_one,Nat.shiftLeft_eq,← Nat.mul_assoc,twice]
      conv => rhs; rw [show m = (m/2+m/2)+1 by omega,Nat.mul_succ]
      simp only [ones,Nat.one_shiftLeft,pow_add,Nat.sub_mul,one_mul]
      have hh : 0 < 2^p := by positivity
      have h2 := Nat.le_mul_of_pos_left (2^p) (show 0 < 2^(p*(m/2+m/2)) by positivity)
      omega

def units (N p : ℕ) := copies p (Nat.log 2 N + 1) (N/p)

lemma units_eq (N p : ℕ) (hp : 0 < p) (hd : p ∣ N) : units N p = ones N / ones p := by
  have o : 0 < ones p := by
    have := Nat.one_lt_two_pow (show p≠0 by omega)
    unfold ones; rw [Nat.one_shiftLeft]; omega
  have z := copies_eq p (Nat.log 2 N + 1) (N/p) (lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) N))
  rw [Nat.mul_div_cancel' hd] at z
  rw [← z, Nat.mul_div_cancel_left _ o]
  rfl

def bands (N p w : ℕ) :=
  let z := units N p
  (z <<< w) - z

lemma bands_eq (N p w : ℕ) (hp : 0 < p) (hd : p ∣ N) : bands N p w = stripe N p w := by
  simp only [bands,units_eq N p hp hd,stripe,ones,Nat.mul_sub_left_distrib,Nat.mul_one,
    Nat.shiftLeft_eq,mul_comm 1, Nat.mul_one]

def bit (x : ℕ) (g : G) (n : ℕ) : Prop := x.testBit (idx n g) = true

def below (n : ℕ) (a : Axis) (t : ℕ) :=
  bands (n^6) (stride n a * n) (stride n a * t)

variable {n : ℕ} {g : G}

lemma bit_below (h : OK n g) (a : Axis) (t : ℕ) (ht : t ≤ n) :
    bit (below n a t) g n ↔ val g a < t := by
  have hn := h.pos
  have hp : 0 < stride n a := by cases a <;> simp [stride] <;> positivity
  have hd : stride n a*n ∣ n^6 := by
    cases a <;> simp only [stride]
    · exact ⟨n^5,by ring⟩
    · exact ⟨n^4,by ring⟩
    · exact ⟨n^3,by ring⟩
    · exact ⟨n^2,by ring⟩
    · exact ⟨n,by ring⟩
    · exact ⟨1,by ring⟩
  unfold bit below
  rw [bands_eq _ _ _ (by positivity) hd, stripeBit (by positivity) (Nat.mul_le_mul_left _ ht) hd h.lt,decide_eq_true_eq]
  have q := digit h a
  have r := Nat.mod_add_div (idx n g) (stride n a)
  have s := Nat.mod_add_div (idx n g / stride n a) n
  have eq : idx n g = (idx n g % stride n a + stride n a * (val g a).toNat) +
      (stride n a * n) * (idx n g / stride n a / n) := by
    rw [← q,add_assoc,mul_assoc,←mul_add,s,r]
  have lo := Nat.mod_lt (idx n g) hp
  have hv := h.bound a
  have small : idx n g % stride n a + stride n a * (val g a).toNat < stride n a*n :=
    ps lo (by omega)
  conv => lhs; lhs; lhs; rw [eq]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  constructor
  · intro e
    by_contra! bad
    have := Nat.mul_le_mul_left (stride n a) (show t ≤ (val g a).toNat by omega)
    omega
  · intro e;exact ps lo (by omega)

lemma band {x y : ℕ} : bit (x &&& y) g n ↔ bit x g n ∧ bit y g n := by simp [bit,Nat.testBit_and]
lemma bor {x y : ℕ} : bit (x ||| y) g n ↔ bit x g n ∨ bit y g n := by simp [bit,Nat.testBit_or]
def neg (n x : ℕ) := ones (n^6) ^^^ x
lemma bneg (h : OK n g) (x : ℕ) : bit (neg n x) g n ↔ ¬ bit x g n := by
  simp [neg,bit,Nat.testBit_xor,ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,h.lt]

def lit (n : ℕ) (a : Axis) (i : ℕ) := below n a 1 <<< (stride n a * i)

lemma blit (h : OK n g) (a : Axis) {i : ℕ} (hi : i < n) :
    bit (lit n a i) g n ↔ val g a = i := by
  have hn := h.pos
  have hp : 0 < stride n a := by cases a <;> simp [stride] <;> positivity
  have hd : stride n a*n ∣ n^6 := by
    cases a <;> simp only [stride]
    · exact ⟨n^5,by ring⟩
    · exact ⟨n^4,by ring⟩
    · exact ⟨n^3,by ring⟩
    · exact ⟨n^2,by ring⟩
    · exact ⟨n,by ring⟩
    · exact ⟨1,by ring⟩
  have hlt := h.lt
  have hv := h.bound a
  have bandI (v : ℕ) (l : v≤n) : (idx n g % (stride n a*n) < stride n a*v) ↔ val g a < v := by
    have e := bit_below h a v l
    unfold bit below at e
    rw [bands_eq _ _ _ (by positivity) hd,
      stripeBit (by positivity) (Nat.mul_le_mul_left _ l) hd hlt,decide_eq_true_eq] at e
    exact e
  have belowI := bandI i hi.le
  have aboveI := bandI (i+1) hi
  rw [Nat.mul_succ] at aboveI
  unfold bit lit below
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      bands_eq _ _ _ (by positivity) hd, stripeBit (by positivity)
        (Nat.mul_le_mul_left _ (by omega : 1≤n)) hd (by omega),decide_eq_true_eq,mul_one]
  have hi' := Nat.mul_le_mul_left (stride n a) hi
  rw [Nat.mul_succ] at hi'
  constructor
  · rintro ⟨e,t⟩
    have q := Nat.add_mod (idx n g - stride n a*i) (stride n a*i) (stride n a*n)
    rw [Nat.sub_add_cancel e,Nat.mod_eq_of_lt (show stride n a*i < stride n a*n by omega),
      Nat.mod_eq_of_lt (show (idx n g - stride n a*i) % (stride n a*n) + stride n a*i < stride n a*n by omega)] at q
    omega
  · intro e
    have e' : stride n a*i ≤ idx n g % (stride n a*n) := by omega
    have le := e'.trans (Nat.mod_le _ _)
    refine ⟨le,?_⟩
    have q := Nat.mod_add_div (idx n g) (stride n a*n)
    have z : idx n g - stride n a*i = idx n g % (stride n a*n) - stride n a*i +
        stride n a*n * (idx n g / (stride n a*n)) := by omega
    rw [z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega

def union (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => union f i ||| f i
lemma bunion (f : ℕ → ℕ) (k : ℕ) :
    bit (union f k) g n ↔ ∃ i < k, bit (f i) g n := by
  induction k with
  | zero => simp [union,bit]
  | succ i ih =>
    rw [union,bor,ih]
    exact ⟨fun h => h.elim (fun ⟨j,l,e⟩ => ⟨j,by omega,e⟩) (fun h => ⟨i,by omega,h⟩),
      fun ⟨j,l,e⟩ => if b : j=i then Or.inr (b ▸ e) else Or.inl ⟨j,by omega,e⟩⟩

def select (n : ℕ) (a : Axis) (f : ℕ → ℕ) := union (fun i => lit n a i &&& f i) n
lemma bselect (h : OK n g) (a : Axis) (f : ℕ → ℕ) :
    bit (select n a f) g n ↔ bit (f (val g a).toNat) g n := by
  have hv := h.bound a
  unfold select
  rw [bunion]
  constructor
  · rintro ⟨i,l,b⟩
    rw [band,blit h _ l] at b
    rw [b.1, Int.toNat_natCast]
    exact b.2
  · intro e
    have l : (val g a).toNat < n := by omega
    exact ⟨_,l,band.mpr ⟨(blit h a l).mpr (by omega),e⟩⟩
end Small
end

-- Band/Jump, shared bit patterns
section
open OMA.S_oeis_a358339_c2 EndgameBand
namespace Small
open Axis
variable {n : ℕ} {g : G}

def put (g : G) (a : Axis) (v : ℤ) : G := match a with
| rx => {g with r := (v,g.r.2)}
| ry => {g with r := (g.r.1,v)}
| wx => {g with w := (v,g.w.2)}
| wy => {g with w := (g.w.1,v)}
| bx => {g with b := (v,g.b.2)}
| by' => {g with b := (g.b.1,v)}

lemma putOK (h : OK n g) (a : Axis) {i : ℕ} (l : i<n) : OK n (put g a i) := by
  cases a <;> simp only [OK,put,OnBoard] at h ⊢ <;> omega

lemma putIdx (n : ℕ) (g : G) (a : Axis) (i : ℕ) :
    idx n (put g a i) + stride n a * (val g a).toNat = idx n g + stride n a * i := by
  cases a <;> simp only [idx,pack,put,stride,val,Int.toNat_natCast] <;> ring

def shiftBy (d i j x : ℕ) := if i ≤ j then x >>> (d*(j-i)) else x <<< (d*(i-j))
def setAxis (n : ℕ) (a : Axis) (j x : ℕ) := select n a (fun i => shiftBy (stride n a) i j x)

lemma bset (h : OK n g) (a : Axis) (j x : ℕ) :
    bit (setAxis n a j x) g n ↔ bit x (put g a j) n := by
  unfold setAxis
  rw [bselect h]
  unfold shiftBy bit
  have z := putIdx n g a j
  have nonneg : stride n a * (val g a).toNat ≤ idx n g := by
    have := putIdx n g a 0
    rw [mul_zero] at this
    omega
  split
  · have := Nat.mul_le_mul_left (stride n a) (show (val g a).toNat ≤ j by omega)
    rw [Nat.testBit_shiftRight,Nat.mul_sub_left_distrib,
        show stride n a * j - stride n a * (val g a).toNat + idx n g = idx n (put g a j) by
          omega]
  · rw [Nat.testBit_shiftLeft,Nat.mul_sub_left_distrib,decide_eq_true (by omega),Bool.true_and,
        show idx n g - (stride n a * (val g a).toNat - stride n a * j) = idx n (put g a j) by
          have := Nat.mul_le_mul_left (stride n a) (show j ≤ (val g a).toNat by omega)
          omega]

def jump (n : ℕ) (a : Axis) (x : ℕ) (f : ℕ → ℕ) :=
  union (fun i => f i &&& setAxis n a i x) n

lemma bjump (h : OK n g) (a : Axis) (x : ℕ) (f : ℕ → ℕ) (P : ℤ → Prop)
    (hf : ∀ i < n, bit (f i) g n ↔ P i) :
    bit (jump n a x f) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧ P i ∧ bit x (put g a i) n := by
  unfold jump
  rw [bunion]
  constructor
  · rintro ⟨i,l,v⟩
    rw [band,hf i l,bset h] at v
    exact ⟨i,by omega,by omega,v⟩
  · rintro ⟨i,p,q,v⟩
    have l : i.toNat < n := by omega
    exact ⟨i.toNat,l,by rw [band,hf _ l,bset h,Int.toNat_of_nonneg p];exact v⟩

def eq (n : ℕ) (a b : Axis) :=
  let za := below n a 1
  let zb := below n b 1
  union (fun i => (za <<< (stride n a * i)) &&& (zb <<< (stride n b * i))) n
def lt (n : ℕ) (a b : Axis) :=
  let za := units (n^6) (stride n a*n)
  let zb := below n b 1
  union (fun i => (zb <<< (stride n b * i)) &&& ((za <<< (stride n a * i)) - za)) n
def dif (n : ℕ) (a b : Axis) := neg n (eq n a b)

lemma beq (h : OK n g) (a b : Axis) : bit (eq n a b) g n ↔ val g a=val g b := by
  have e := h.bound a
  change bit (select n a (lit n b)) g n ↔ _
  rw [bselect h,blit h _ (by omega),Int.toNat_of_nonneg e.1,eq_comm]

lemma blt (h : OK n g) (a b : Axis) : bit (lt n a b) g n ↔ val g a < val g b := by
  have e := h.bound b
  change bit (select n b (below n a)) g n ↔ _
  rw [bselect h,bit_below h _ _ (by omega),Int.toNat_of_nonneg e.1]

def beside (n : ℕ) (a : Axis) (i : ℕ) :=
  below n a (min n (i+2)) &&& neg n (below n a (i-1)) &&& neg n (lit n a i)

lemma bbeside (h : OK n g) (a : Axis) {i : ℕ} (l : i<n) :
    bit (beside n a i) g n ↔ val g a ≠ i ∧ |val g a - i| ≤ 1 := by
  have e := h.bound a
  simp only [beside,band,bneg h,bit_below h a _ (min_le_left n (i+2)),
    bit_below h a (i-1) (by omega),blit h a l,abs_le]
  omega


namespace Fast
/- A king's single-coordinate move needs just two masked shifts.
This avoids generating a whole rook line for a one-square step. -/
def step (n : ℕ) (a : Axis) (x : ℕ) :=
  (below n a (n-1) &&& (x >>> stride n a)) |||
  (neg n (below n a 1) &&& (x <<< stride n a))

lemma bstep (h : OK n g) (a : Axis) (x : ℕ) :
    bit (step n a x) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧
      (val g a ≠ i ∧ |val g a-i| ≤ 1) ∧ bit x (put g a i) n := by
  have b := h.bound a
  have z : idx n (put g a (val g a+1)) = stride n a + idx n g := by
    have q := putIdx n g a ((val g a).toNat+1)
    rw [Nat.mul_add,Nat.mul_one,show ((↑((val g a).toNat+1):ℤ)) = val g a + 1 by omega] at q
    omega
  have l (p : 1 ≤ val g a) : idx n (put g a (val g a-1)) + stride n a = idx n g := by
    have q := putIdx n g a ((val g a).toNat-1)
    rw [show (val g a).toNat = ((val g a).toNat-1)+1 by omega] at q
    simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one] at q
    rw [show (↑((val g a).toNat-1):ℤ) = val g a-1 by omega] at q
    omega
  rw [step,bor,band,band,bneg h,bit_below h a _ (by omega),bit_below h a _ (by omega)]
  simp only [bit,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨low,t⟩|⟨high,u,t⟩)
    · exact ⟨val g a+1,by omega,by omega,⟨by omega,by rw [abs_le];omega⟩,by rwa [z]⟩
    · refine ⟨val g a-1,by omega,by omega,⟨by omega,by rw [abs_le];omega⟩,?_⟩
      rw [show idx n (put g a (val g a-1)) = idx n g - stride n a by have := l (by omega);omega]
      exact t
  · rintro ⟨i,lo,hi,⟨ne,d⟩,t⟩
    rw [abs_le] at d
    rcases (show i=val g a+1 ∨ i=val g a-1 by omega) with rfl|rfl
    · exact Or.inl ⟨by omega,by rwa [← z]⟩
    · have r := l (by omega)
      refine Or.inr ⟨by omega,by omega,?_⟩
      rwa [show idx n g - stride n a = idx n (put g a (val g a-1)) by omega]

end Fast

def near (n : ℕ) (a b : Axis) :=
  let q := eq n a b
  q ||| Fast.step n a q

lemma bnear (h : OK n g) (a b : Axis) :
    bit (near n a b) g n ↔ |val g a-val g b| ≤ 1 := by
  by_cases e : a = b
  · subst b
    simp only [near, bor, beq h, true_or, sub_self, abs_zero, zero_le_one]
  have ha (i : ℤ) : val (put g a i) a = i := by cases a <;> rfl
  have hb (i : ℤ) : val (put g a i) b = val g b := by
    cases a <;> cases b <;> first | rfl | exact (e rfl).elim
  have ok {i : ℤ} (l : 0 ≤ i) (u : i < n) : OK n (put g a i) := by
    simpa [Int.toNat_of_nonneg l] using putOK h a (i:=i.toNat) (by omega)
  rw [near,bor,beq h,Fast.bstep h]
  constructor
  · rintro (r|⟨i,l,u,⟨_,d⟩,t⟩)
    · simp [r]
    · rw [beq (ok l u),ha,hb] at t
      rwa [t] at d
  · intro d
    by_cases z : val g a = val g b
    · exact Or.inl z
    have u := h.bound b
    refine Or.inr ⟨val g b,u.1,u.2,⟨z,d⟩,?_⟩
    rw [beq (ok u.1 u.2),ha,hb]

def step (n : ℕ) (a : Axis) (x : ℕ) := jump n a x (beside n a)
lemma bstep (h : OK n g) (a : Axis) (x : ℕ) :
    bit (step n a x) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧
      (val g a ≠ i ∧ |val g a-i| ≤ 1) ∧ bit x (put g a i) n :=
  bjump h _ _ _ _ (fun _ l => bbeside h _ l)

def king (n : ℕ) (a b : Axis) (x : ℕ) :=
  step n a (x ||| step n b x) ||| step n b x
end Small
end

-- Band/Moves
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small
open Axis
variable {n : ℕ} {g : G}

lemma putOK' (h : OK n g) (a : Axis) {i : ℤ} (hl : 0 ≤ i) (l : i<n) : OK n (put g a i) := by
  simpa [Int.toNat_of_nonneg hl] using putOK h a (i:=i.toNat) (by omega)

lemma bking (h : OK n g) (a b : Axis) (x : ℕ) (u : Sq) (f : Sq → G)
    (on : OnBoard n u) (ha : val g a=u.1) (hb : val g b=u.2)
    (ea : ∀ i, put g a i = f (i,u.2)) (eb : ∀ j, put g b j = f (u.1,j))
    (hv : ∀ i, val (put g a i) b=u.2)
    (eab : ∀ i j, put (put g a i) b j = f (i,j)) :
    bit (king n a b x) g n ↔ ∃ v, OnBoard n v ∧ KAdj u v ∧ bit x (f v) n := by
  rw [king,bor,bstep h,bstep h,ha,hb]
  constructor
  · rintro (⟨i,l,p,⟨ne,d⟩,e⟩|⟨j,l,p,⟨ne,d⟩,e⟩)
    · rcases bor.mp e with z|z
      · rw [ea] at z
        exact ⟨(i,u.2),⟨l,p,on.2.2⟩,⟨fun q => ne (congrArg Prod.fst q),d,by simp⟩,z⟩
      · rw [bstep (putOK' h a l p),hv] at z
        obtain ⟨j,m,r,⟨_,d'⟩,t⟩ := z
        rw [eab] at t
        exact ⟨(i,j),⟨l,p,m,r⟩,⟨fun q => ne (congrArg Prod.fst q),d,d'⟩,t⟩
    · rw [eb] at e
      exact ⟨(u.1,j),⟨on.1,on.2.1,l,p⟩,⟨fun q => ne (congrArg Prod.snd q),by simp,d⟩,e⟩
  · rintro ⟨⟨i,j⟩,⟨l,p,m,r⟩,⟨ne,d,e⟩,z⟩
    by_cases q : u.1=i
    · subst i
      exact Or.inr ⟨j,m,r,⟨fun b => ne (Prod.ext rfl b),e⟩,by rw [eb];exact z⟩
    refine Or.inl ⟨i,l,p,⟨q,d⟩,bor.mpr ?_⟩
    by_cases s : u.2=j
    · subst j
      exact Or.inl (by rw [ea];exact z)
    · right
      rw [bstep (putOK' h a l p),hv]
      exact ⟨j,m,r,⟨s,e⟩,by rw [eab];exact z⟩

def openLine (n : ℕ) (a b c d : Axis) (i : ℕ) :=
  dif n b d ||| (lt n c a &&& below n c i) ||| (lt n a c &&& neg n (below n c (i+1)))

def Free (s t u : ℤ) (p q : ℤ) := p ≠ q ∨ (t < s ∧ t < u) ∨ (s < t ∧ u < t)

lemma bLine (h : OK n g) (a b c d : Axis) {i : ℕ} (hi : i<n) :
    bit (openLine n a b c d i) g n ↔ Free (val g a) (val g c) i (val g b) (val g d) := by
  simp only [openLine,dif,bor,band,bneg h,beq h,blt h,bit_below h c _ hi.le,
     bit_below h c _ (show i+1 ≤ n by omega),Free]
  omega

def ray (n : ℕ) (a b c d e f : Axis) (x : ℕ) :=
  jump n a x fun i => neg n (lit n a i) &&& openLine n a b c d i &&& openLine n a b e f i

lemma bray (h : OK n g) (a b c d e f : Axis) (x : ℕ) :
    bit (ray n a b c d e f x) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧
      ((val g a ≠ i ∧ Free (val g a) (val g c) i (val g b) (val g d)) ∧
        Free (val g a) (val g e) i (val g b) (val g f)) ∧ bit x (put g a i) n := by
  unfold ray
  apply bjump h
  intro i hi
  simp only [band,bneg h,blit h _ hi,bLine h _ _ _ _ hi]

def slide (n x : ℕ) := ray n rx ry wx wy bx by' x ||| ray n ry rx wy wx by' bx x

def Outside (r s z : Sq) :=
    (z.1<r.1 ∧ z.1<s.1) ∨ (r.1<z.1 ∧ s.1<z.1) ∨
    (z.2<r.2 ∧ z.2<s.2) ∨ (r.2<z.2 ∧ s.2<z.2)

lemma slidePair {w r b s : Sq} (rw' : r ≠ w) (rb : r ≠ b) :
    (s ≠ w ∧ s ≠ b ∧ Slide (fun z => z=w ∨ z=b) r s) ↔
    (r ≠ s ∧ (r.1=s.1 ∨ r.2=s.2) ∧ Outside r s w ∧ Outside r s b) := by
  rw [slide_box]
  constructor
  · rintro ⟨a,c,d,e,h⟩
    exact ⟨d,e,h w (.inl rfl) rw'.symm a.symm,h b (.inr rfl) rb.symm c.symm⟩
  · rintro ⟨d,e,i,j⟩
    refine ⟨?_,?_,d,e,?_⟩
    · rintro rfl;unfold Outside at i;omega
    · rintro rfl;unfold Outside at j;omega
    · rintro z (rfl|rfl) _ _
      · exact i
      · exact j

lemma bslide (h : OK n g) (x : ℕ) (wr : g.w ≠ g.r) (rb : g.r ≠ g.b) :
    bit (slide n x) g n ↔ ∃ s, OnBoard n s ∧
      (s ≠ g.w ∧ s ≠ g.b ∧ Slide (fun z => z=g.w ∨ z=g.b) g.r s) ∧
      bit x {g with r:=s} n := by
  simp only [slide,bor,bray h,val,put,slidePair wr.symm rb]
  have ro := h.2.1
  unfold OnBoard at ro
  constructor
  · rintro (⟨i,l,p,⟨⟨ne,a⟩,b⟩,e⟩|⟨i,l,p,⟨⟨ne,a⟩,b⟩,e⟩)
    · refine ⟨(i,g.r.2),⟨l,p,ro.2.2⟩,?_,e⟩
      simp [Free,Outside,ne_eq,Prod.ext_iff] at a b ⊢;omega
    · refine ⟨(g.r.1,i),⟨ro.1,ro.2.1,l,p⟩,?_,e⟩
      simp [Free,Outside,ne_eq,Prod.ext_iff] at a b ⊢;omega
  · rintro ⟨⟨i,j⟩,⟨l,p,m,q⟩,⟨ne,d,a,b⟩,e⟩
    simp only [ne_eq,Prod.ext_iff,Outside] at ne d a b
    rcases d with rfl|rfl
    · exact Or.inr ⟨j,m,q,by unfold Free;omega,e⟩
    · exact Or.inl ⟨i,l,p,by unfold Free;omega,e⟩
end Small
end

-- Band/Layers
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small
open Axis
variable {n : ℕ} {g : G}

def see (n : ℕ) (a b c : Axis) := (lt n a b &&& lt n a c) ||| (lt n b a &&& lt n c a)
def sameR (n : ℕ) := eq n rx bx &&& eq n ry by'
def hit (n : ℕ) :=
  neg n (sameR n) &&& (eq n rx bx ||| eq n ry by') &&&
  (see n wx rx bx ||| see n wy ry by')
def clear (n : ℕ) := neg n (near n wx bx &&& near n wy by')
def separate (n : ℕ) := neg n (eq n wx rx &&& eq n wy ry)
def valid (n : ℕ) := clear n &&& separate n &&& neg n (sameR n)
def blackDest (n : ℕ) := clear n &&& (sameR n ||| neg n (hit n))
def black (n x : ℕ) := king n bx by' (blackDest n &&& x)
def white (n x : ℕ) :=
  king n wx wy (separate n &&& clear n &&& x) ||| slide n x

def Good (n : ℕ) (g : G) :=
  OK n g ∧ g.w≠g.r ∧ g.r≠g.b ∧ g.w≠g.b ∧ ¬ KAdj g.w g.b
def pos (g : G) (t : Bool) : Pos := ⟨g.w,g.r,g.b,t⟩

lemma bsame (h : OK n g) : bit (sameR n) g n ↔ g.r=g.b := by
  simp only [sameR,band,beq h,val,Prod.ext_iff]
lemma bsep (h : OK n g) : bit (separate n) g n ↔ g.w≠g.r := by
  simp only [separate,bneg h,band,beq h,val,ne_eq,Prod.ext_iff]
lemma bclear (h : OK n g) : bit (clear n) g n ↔ g.w≠g.b ∧ ¬KAdj g.w g.b := by
  simp only [clear,bneg h,band,bnear h,val,KAdj,ne_eq,Prod.ext_iff,abs_le]
  omega
lemma bvalid (h : OK n g) : bit (valid n) g n ↔ Good n g := by
  simp only [valid,band,bsep h,bclear h,bneg h,bsame h,Good,h,true_and,ne_eq];tauto

lemma bhit (h : OK n g) (wr : g.w≠g.r) (wb : g.w≠g.b) :
    bit (hit n) g n ↔ Attacked g.w g.r g.b := by
  simp only [hit,see,band,bor,bneg h,bsame h,beq h,blt h,val,Attacked,slide_box]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro p z rfl _ _;tauto
  · intro e;have := e _ rfl wr wb;tauto

lemma bblack (h : Good n g) (x : ℕ) : bit (black n x) g n ↔
    ∃ u, BMove n g.w g.r g.b u ∧ bit x {g with b:=u} n := by
  unfold black
  rw [bking h.1 _ _ _ g.b (fun u => {g with b:=u}) h.1.2.2 rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  apply exists_congr
  intro u
  unfold BMove
  constructor
  · rintro ⟨on,adj,t⟩
    have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,on⟩
    rw [band,blackDest,band,bclear q,bor,bsame q,bneg q] at t
    obtain ⟨⟨⟨ne,na⟩,a⟩,b⟩ := t
    rw [bhit q h.2.1 ne] at a
    refine ⟨⟨on,adj,Ne.symm ne,?_,a.imp Eq.symm id⟩,b⟩
    intro e
    apply na
    exact ⟨ne,by rw [abs_sub_comm];exact e.2.1,by rw [abs_sub_comm];exact e.2.2⟩
  · rintro ⟨⟨on,adj,ne,na,a⟩,b⟩
    have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,on⟩
    refine ⟨on,adj,?_⟩
    rw [band,blackDest,band,bclear q,bor,bsame q,bneg q,bhit q h.2.1 ne.symm]
    refine ⟨⟨⟨ne.symm,?_⟩,a.imp Eq.symm id⟩,b⟩
    intro e
    apply na
    exact ⟨ne,by rw [abs_sub_comm];exact e.2.1,by rw [abs_sub_comm];exact e.2.2⟩

lemma bwhite (h : Good n g) (x : ℕ) : bit (white n x) g n ↔
    ∃ a c, WMove n g.w g.r g.b a c ∧ bit x ⟨a,c,g.b⟩ n := by
  rw [white,bor,bking h.1 _ _ _ g.w (fun u => {g with w:=u}) h.1.1 rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    bslide h.1 x h.2.1 h.2.2.1]
  constructor
  · rintro (⟨u,on,adj,t⟩|⟨s,on,a,b⟩)
    · have q : OK n {g with w:=u} := ⟨on,h.1.2⟩
      rw [band,band,bsep q,bclear q] at t
      exact ⟨u,g.r,Or.inl ⟨rfl,on,adj,t.1.1,t.1.2⟩,t.2⟩
    · exact ⟨g.w,s,Or.inr ⟨rfl,on,a⟩,b⟩
  · rintro ⟨a,c,(⟨rfl,on,adj,ne,sp⟩|⟨rfl,on,mv⟩),b⟩
    · have q : OK n {g with w:=a} := ⟨on,h.1.2⟩
      exact Or.inl ⟨a,on,adj,by rw [band,band,bsep q,bclear q];exact ⟨⟨ne,sp⟩,b⟩⟩
    · exact Or.inr ⟨c,on,mv,b⟩

def layers (n : ℕ) : ℕ → ℕ × ℕ
| 0 => (hit n &&& neg n (black n (ones (n^6))), 0)
| j+1 =>
  let v := layers n j
  let b := black n (neg n (sameR n)) &&& neg n (black n (sameR n ||| neg n v.2))
  (v.1 ||| b, v.2 ||| white n v.1)

lemma bAll (h : OK n g) : bit (ones (n^6)) g n := by
  simp [bit,ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,h.lt]

lemma goodB (h : Good n g) {u : Sq} (m : BMove n g.w g.r g.b u) (e : u ≠ g.r) :
    Good n {g with b:=u} := by
  refine ⟨⟨h.1.1,h.1.2.1,m.1⟩,h.2.1,e.symm,m.2.2.1.symm,?_⟩
  intro a
  exact m.2.2.2.1 ⟨m.2.2.1,by rw [abs_sub_comm];exact a.2.1,by rw [abs_sub_comm];exact a.2.2⟩

lemma goodW (h : Good n g) {a c : Sq} (m : WMove n g.w g.r g.b a c) :
    Good n ⟨a,c,g.b⟩ := by
  rcases m with ⟨rfl,on,_,ne,sp⟩|⟨rfl,on,ne,rb,_⟩
  · exact ⟨⟨on,h.1.2⟩,ne,h.2.2.1,sp⟩
  · exact ⟨⟨h.1.1,on,h.1.2.2⟩,ne.symm,rb,h.2.2.2⟩

lemma layersOK (k : ℕ) (h : Good n g) :
    (bit (layers n k).1 g n ↔ MateIn n k (pos g false)) ∧
    (bit (layers n k).2 g n ↔ MateIn n k (pos g true)) := by
  induction k generalizing g with
  | zero =>
    simp only [layers,band,bneg h.1,bhit h.1 h.2.1 h.2.2.2.1,bblack h,pos,MateIn]
    simp only [Bool.false_eq_true,not_false_eq_true,true_and,not_true_eq_false,false_and]
    constructor
    · have z : (∃ u, BMove n g.w g.r g.b u ∧ bit (ones (n^6)) {g with b:=u} n) ↔
          ∃ u, BMove n g.w g.r g.b u :=
        ⟨fun ⟨u,m,_⟩ => ⟨u,m⟩,fun ⟨u,m⟩ => ⟨u,m,bAll ⟨h.1.1,h.1.2.1,m.1⟩⟩⟩
      rw [z]
    · simp [bit]
  | succ k ih =>
    simp only [layers,bor,band,bneg h.1,bblack h,bwhite h,(ih h).1,(ih h).2]
    constructor
    · rw [MateIn]
      simp only [pos,Bool.false_eq_true,not_false_eq_true,true_and,false_and,false_or]
      apply or_congr_right
      apply and_congr
      · apply exists_congr
        intro u
        apply and_congr_right
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bneg q,bsame q]
        exact not_congr eq_comm
      · rw [not_exists]
        apply forall_congr'
        intro u
        rw [not_and]
        apply forall_congr'
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bsame q,bneg q,not_or,not_not]
        rw [show ({g with b:=u} : G).r = ({g with b:=u} : G).b ↔ u=g.r from eq_comm]
        exact and_congr_right (fun ne => (ih (goodB h m ne)).2)
    · rw [MateIn]
      simp only [pos,not_true_eq_false,true_and,false_and,or_false]
      apply or_congr_right
      apply exists_congr
      intro a
      apply exists_congr
      intro c
      exact and_congr_right (fun m => (ih (goodW h m)).1)

end Small
end

-- Band/Distance
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small
def turn (k : ℕ) : Bool := decide (k%2=1)
def layer (n k : ℕ) (t : Bool) := if t then (layers n k).2 else (layers n k).1
def prev (n : ℕ) (t : Bool) : ℕ → ℕ
| 0 => 0
| k+1 => layer n k t

def dtm (n k : ℕ) :=
  let t := turn k
  valid n &&& (if t then neg n (hit n) else ones (n^6)) &&&
    (layer n k t &&& neg n (prev n t k))

variable {n k : ℕ} {g : G} {t : Bool}

lemma bLayer (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t) g n ↔ MateIn n k (pos g t) := by
  cases t
  · exact (layersOK k h).1
  · exact (layersOK k h).2

lemma bLeast (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t &&& neg n (prev n t k)) g n ↔
    IsLeast {j | MateIn n j (pos g t)} k := by
  rw [band,bneg h.1,bLayer h]
  cases k with
  | zero =>
    simp [prev,bit,IsLeast,lowerBounds]
  | succ k =>
    rw [prev,bLayer h]
    refine and_congr_right fun _ => ?_
    constructor
    · intro no j hj
      exact Nat.lt_of_not_ge (fun e => no (mono e hj))
    · intro low m
      have : k+1 ≤ k := low m
      omega

lemma bdtm (h : OK n g) (k : ℕ) :
    bit (dtm n k) g n ↔ HasDTM n k (pos g (turn k)) := by
  unfold dtm
  rw [band,band,bvalid h]
  by_cases q : Good n g
  · rw [bLeast q]
    have l : bit (if turn k then neg n (hit n) else ones (n^6)) g n ↔
        (turn k → ¬ Attacked g.w g.r g.b) := by
      cases turn k <;> simp [bAll h,bneg h,bhit h q.2.1 q.2.2.2.1]
    rw [l]
    simp only [Good,OK,HasDTM,Legal,pos,and_assoc]
  · have a : ¬ Legal n (pos g (turn k)) := by
      rintro ⟨a,b,c,d,e,f,h,_⟩
      exact q ⟨⟨a,b,c⟩,d,e,f,h⟩
    simp [q,HasDTM,a]

lemma mustTurn {p : Pos} (h : HasDTM n k p) : p.wtm = turn k := by
  obtain ⟨w,r,b,t⟩ := p
  obtain ⟨j,l,q,m⟩ := parity h.2.1
  have e : k ≤ j := h.2.2 m
  obtain rfl := Nat.le_antisymm l e
  cases t <;> simp_all only [turn, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false,
    Nat.zero_ne_one]

end Small
end

-- Band/Pop
section
namespace Bits
def add : List Nat → List Nat → Nat → List Nat
 | [],_, c => [c]
 | _,[], c => [c]
 | a::as,b::bs,c => (a ^^^ b ^^^ c) :: add as bs ((a &&& b) ||| ((a ^^^ b) &&& c))
def fold (h : Nat) (l : List Nat) : List Nat :=
 add l (l.map (· >>> h)) 0
def collapse : Nat → List Nat → List Nat
| 0,l => l
| i+1,l => collapse i (fold (1 <<< i) l)
def val : List Nat → Nat
| [] => 0
| x::t => x % 2 + 2 * val t
def pop (v : Nat) := val (collapse 20 [v])

def atBit : List Nat → Nat → Nat
| [],_ => 0
| x::t,j => (if x.testBit j then 1 else 0) + 2 * atBit t j

lemma add_correct (a b : List Nat) (c j : Nat) (h : a.length=b.length) :
    atBit (add a b c) j = atBit a j + atBit b j + (if c.testBit j then 1 else 0) := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [add,atBit]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [add,atBit,ih ys _ h,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
      cases x.testBit j <;> cases y.testBit j <;> cases c.testBit j <;> simp <;> omega

lemma shift (a : List Nat) (h j : Nat) :
    atBit (a.map (· >>> h)) j = atBit a (h+j) := by
  induction a <;> simp_all [atBit,Nat.testBit_shiftRight]

lemma val_correct (a : List Nat) : val a = atBit a 0 := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    have h := Nat.mod_two_eq_zero_or_one x
    rcases h with h|h <;> simp [val,atBit,ih,Nat.testBit_zero,h]

lemma collapse_correct (i : Nat) (a : List Nat) :
    val (collapse i a) = ∑ j ∈ Finset.range (2^i), atBit a j := by
  induction i generalizing a with
  | zero => simp [collapse,val_correct]
  | succ i ih =>
    rw [collapse,ih,pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [fold,add_correct _ _ _ _ (by simp),shift,Nat.one_shiftLeft]
    simp

theorem pop_correct (v : Nat) :
    pop v = ((Finset.range (2^20)).filter (fun j => v.testBit j = true)).card := by
  rw [pop,collapse_correct,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [atBit]

end Bits
end

-- Band/Canonical
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small

abbrev V := ℤ × ℤ × ℤ
def X (g : G) : V := (g.b.1,g.w.1,g.r.1)
def Y (g : G) : V := (g.b.2,g.w.2,g.r.2)
def cols (x y : V) : G := ⟨(x.2.1,y.2.1),(x.2.2,y.2.2),(x.1,y.1)⟩
def rev (n : ℕ) (x : V) : V := ((n:ℤ)-1-x.1,(n:ℤ)-1-x.2.1,(n:ℤ)-1-x.2.2)
def leV (x y : V) : Prop :=
  x.1 < y.1 ∨ x.1=y.1 ∧ (x.2.1<y.2.1 ∨ x.2.1=y.2.1 ∧ x.2.2≤y.2.2)
def ordered (n : ℕ) (x : V) := leV x (rev n x)
def canon (n : ℕ) (g : G) := ordered n (X g) ∧ ordered n (Y g) ∧ leV (X g) (Y g)

variable {n k : ℕ} {g h : G} {t u : Bool} {x y : V}

lemma rev_rev (n : ℕ) (x : V) : rev n (rev n x) = x := by
  simp [rev]

lemma total (x y : V) : leV x y ∨ leV y x := by unfold leV;omega
lemma antisymm (a : leV x y) (b : leV y x) : x=y := by
  unfold leV at *
  simp only [Prod.ext_iff]
  omega

lemma grid_eq (a : X g = X h) (b : Y g = Y h) : g=h := by
  change cols (X g) (Y g) = cols (X h) (Y h)
  rw [a,b]

lemma orbit_iff : pos h u ∈ orbit n (pos g t) ↔
    t=u ∧ (((X h=X g ∨ X h=rev n (X g)) ∧ (Y h=Y g ∨ Y h=rev n (Y g))) ∨
           ((X h=Y g ∨ X h=rev n (Y g)) ∧ (Y h=X g ∨ Y h=rev n (X g)))) := by
  constructor
  · rintro ⟨i,e⟩
    have a := congrArg Pos.wtm e
    have d : h = ⟨(mapPos n i (pos g t)).wk,(mapPos n i (pos g t)).wr,
        (mapPos n i (pos g t)).bk⟩ := by rw [e];rfl
    refine ⟨a,?_⟩
    rw [d]
    fin_cases i
    · exact Or.inl ⟨.inl rfl,.inl rfl⟩
    · exact Or.inl ⟨.inr rfl,.inl rfl⟩
    · exact Or.inl ⟨.inl rfl,.inr rfl⟩
    · exact Or.inl ⟨.inr rfl,.inr rfl⟩
    · exact Or.inr ⟨.inl rfl,.inl rfl⟩
    · exact Or.inr ⟨.inr rfl,.inl rfl⟩
    · exact Or.inr ⟨.inl rfl,.inr rfl⟩
    · exact Or.inr ⟨.inr rfl,.inr rfl⟩
  · rintro ⟨rfl, (⟨a|a,b|b⟩|⟨a|a,b|b⟩)⟩
    all_goals change pos (cols (X h) (Y h)) t ∈ orbit n (pos g t)
    all_goals rw [a,b]
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨7,rfl⟩

lemma same (a : ordered n x) (b : ordered n y) (c : x=y ∨ x=rev n y) : x=y := by
  rcases c with h|rfl
  · exact h
  · unfold ordered at *
    rw [rev_rev] at a
    exact antisymm a b

lemma unique (a : canon n g) (b : canon n h) (c : pos h u ∈ orbit n (pos g t)) : g=h := by
  rcases (orbit_iff.mp c).2 with ⟨p,q⟩|⟨p,q⟩
  · exact (grid_eq (same b.1 a.1 p) (same b.2.1 a.2.1 q)).symm
  · have e := same b.1 a.2.1 p
    have f := same b.2.1 a.1 q
    have s := b.2.2
    rw [e,f] at s
    have r := antisymm a.2.2 s
    exact grid_eq (r.trans e.symm) (r.symm.trans f.symm)

end Small
end

-- Band/Orbit
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small
variable {n k : ℕ} {g h : G} {t : Bool} {x y : V}

lemma preserve (a : HasDTM n k (pos g t)) (b : Legal n (pos g t) → Legal n (pos h t))
    (m : ∀ j, MateIn n j (pos g t) ↔ MateIn n j (pos h t)) : HasDTM n k (pos h t) :=
  ⟨b a.1,(m k).mp a.2.1,fun {j} hj => a.2.2 ((m j).mpr hj)⟩

def flip (n : ℕ) (g : G) := cols (rev n (X g)) (Y g)
def swap (g : G) := cols (Y g) (X g)

lemma flipDTM (a : HasDTM n k (pos g t)) :
    HasDTM n k (pos (flip n g) t) ∧ orbit n (pos (flip n g) t) = orbit n (pos g t) := by
  constructor
  · apply preserve a _ (fun _ => orientMate (1,0))
    simp only [Legal,pos,Attacked,slide_box,forall_eq]
    simp only [flip,cols,rev,X,Y,OnBoard,KAdj,
      ne_eq,Prod.ext_iff,abs_le]
    grind
  · ext p
    obtain ⟨w,r,b,u⟩ := p
    change pos ⟨w,r,b⟩ u ∈ _ ↔ pos ⟨w,r,b⟩ u ∈ _
    rw [orbit_iff,orbit_iff,show X (flip n g) = rev n (X g) by rfl,
      show Y (flip n g) = Y g by rfl,rev_rev]
    simp only [or_comm]

lemma swapDTM (a : HasDTM n k (pos g t)) :
    HasDTM n k (pos (swap g) t) ∧ orbit n (pos (swap g) t) = orbit n (pos g t) := by
  constructor
  · apply preserve a _ (fun _ => swapMate)
    simp only [Legal,pos,Attacked,slide_box,forall_eq]
    simp only [swap,cols,X,Y,OnBoard,KAdj,
      ne_eq,Prod.ext_iff,abs_le]
    grind
  · ext p
    obtain ⟨w,r,b,u⟩ := p
    change pos ⟨w,r,b⟩ u ∈ _ ↔ pos ⟨w,r,b⟩ u ∈ _
    rw [orbit_iff,orbit_iff,show X (swap g) = Y g by rfl,show Y (swap g) = X g by rfl]
    exact and_congr_right (fun _ => or_comm)

lemma fixX (a : HasDTM n k (pos g t)) :
    ∃ h, HasDTM n k (pos h t) ∧ orbit n (pos h t) = orbit n (pos g t) ∧
      ordered n (X h) ∧ Y h = Y g := by
  rcases total (X g) (rev n (X g)) with yes|no
  · exact ⟨g,a,rfl,yes,rfl⟩
  · have q := flipDTM a
    refine ⟨flip n g,q.1,q.2,?_,rfl⟩
    change leV (rev n (X g)) (rev n (rev n (X g)))
    rwa [rev_rev]

lemma represent (a : HasDTM n k (pos g t)) :
    ∃ h, HasDTM n k (pos h t) ∧ orbit n (pos h t) = orbit n (pos g t) ∧ canon n h := by
  obtain ⟨f,b,e,o,_⟩ := fixX a
  obtain ⟨c,d⟩ := swapDTM b
  obtain ⟨h,j,u,p,q⟩ := fixX c
  have y : ordered n (Y h) := q.symm ▸ (show ordered n (Y (swap f)) from o)
  have v := u.trans (d.trans e)
  rcases total (X h) (Y h) with l|l
  · exact ⟨h,j,v,p,y,l⟩
  · have m := swapDTM j
    exact ⟨swap h,m.1,m.2.trans v,y,p,l⟩
end Small
end

-- Band/Count
section
open OMA.S_oeis_a358339_c2 EndgameBand
namespace Small
open Axis
variable {n k : ℕ} {g : G}

def left (n : ℕ) (a : Axis) := below n a (n/2)
def half (n : ℕ) (a : Axis) := below n a ((n+1)/2)
def mid (n : ℕ) (a : Axis) := half n a &&& neg n (left n a)
def testOrd (n : ℕ) (a b c : Axis) :=
  left n a ||| (mid n a &&& (left n b ||| (mid n b &&& half n c)))
def testXY (n : ℕ) := lt n bx by' ||| (eq n bx by' &&&
  (lt n wx wy ||| (eq n wx wy &&& neg n (lt n ry rx))))
def canonical (n : ℕ) := testOrd n bx wx rx &&& testOrd n by' wy ry &&& testXY n

lemma testOrd_ok (h : OK n g) (a b c : Axis) :
    bit (testOrd n a b c) g n ↔ ordered n (val g a,val g b,val g c) := by
  simp only [testOrd,band,bor,mid,left,half,bneg h,bit_below h _ _ (show n/2≤n by omega),
    bit_below h _ _ (show (n+1)/2≤n by omega),ordered,leV,rev]
  omega

lemma testXY_ok (h : OK n g) :
    bit (testXY n) g n ↔ leV (X g) (Y g) := by
  simp only [testXY,band,bor,bneg h,blt h,beq h,val,X,Y,leV,not_lt]

lemma canonical_ok (h : OK n g) :
    bit (canonical n) g n ↔ canon n g := by
  rw [canonical,band,band,testOrd_ok h,testOrd_ok h,testXY_ok h,and_assoc]
  rfl

def mask (n k : ℕ) := ones (n^6) &&& (dtm n k &&& canonical n)
def count (n k : ℕ) := Bits.pop (mask n k)
def indices (n k : ℕ) :=
  (Finset.range (2^20)).filter (fun j => (mask n k).testBit j = true)

lemma decodeIndex {i : ℕ} (a : i ∈ indices n k) :
    idx n (unpack n i) = i ∧ HasDTM n k (pos (unpack n i) (turn k)) ∧ canon n (unpack n i) := by
  have e := (Finset.mem_filter.mp a).2
  simp only [mask,Nat.testBit_and,Bool.and_eq_true,ones,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at e
  obtain ⟨o,p⟩ := unpacked e.1
  have d : bit (dtm n k) (unpack n i) n := by rw [bit,p];exact e.2.1
  have c : bit (canonical n) (unpack n i) n := by rw [bit,p];exact e.2.2
  exact ⟨p,(bdtm o k).mp d,(canonical_ok o).mp c⟩

lemma okOfLegal {t : Bool} (a : Legal n (pos g t)) : OK n g :=
  ⟨a.1,a.2.1,a.2.2.1⟩

lemma encodeIndex (hn : n≤9) (a : HasDTM n k (pos g (turn k))) (b : canon n g) :
    idx n g ∈ indices n k := by
  have h := okOfLegal a.1
  have w := lt_of_lt_of_le h.lt (Nat.pow_le_pow_left hn 6)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le w (by norm_num)),?_⟩
  change bit (mask n k) g n
  rw [mask,band,band,bdtm h,canonical_ok h]
  exact ⟨bAll h,a,b⟩

theorem count_correct (hn : n≤9) (k : ℕ) : count n k = A n k := by
  unfold count A
  rw [Bits.pop_correct,← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun i _ => orbit n (pos (unpack n i) (turn k)))
  · intro i hi
    exact ⟨_,(decodeIndex (n:=n) (k:=k) hi).2.1,rfl⟩
  · intro i j hi hj d
    have a := decodeIndex (n:=n) (k:=k) hi
    have b := decodeIndex (n:=n) (k:=k) hj
    have s := unique a.2.2 b.2.2 (t:=turn k) (u:=turn k) (by rw [d];exact ⟨0,rfl⟩)
    exact a.1.symm.trans ((congrArg (idx n) s).trans b.1)
  · rintro _ ⟨⟨w,r,b,t⟩,a,rfl⟩
    have d : t=turn k := mustTurn a
    subst t
    obtain ⟨g,h,e,c⟩ := represent (g:=⟨w,r,b⟩) a
    exact ⟨idx n g,encodeIndex hn h c,by rw [restore (okOfLegal h.1)];exact e⟩

end Small
end

-- H2/Cancel, canonical pool
section
open OMA.S_oeis_a358339_c2
open EndgameBand Small
namespace LongGame

/- A canonical representative has the black king in the triangular sector
x ≤ y, 2y ≤ n−1, with ties decided by the attacking pieces. -/
def pool (n k : ℕ) : Set G :=
  {g | HasDTM n k (pos g (turn k)) ∧ canon n g}

theorem poolCard (n k : ℕ) : A n k = (pool n k).ncard := by
  symm
  apply Set.ncard_congr (fun g _ => orbit n (pos g (turn k)))
  · exact fun g h => ⟨_,h.1,rfl⟩
  · intro g h a b e
    exact unique a.2 b.2 (t:=turn k) (u:=turn k) (by rw [e]; exact ⟨0,rfl⟩)
  · rintro _ ⟨⟨w,r,b,t⟩,a,rfl⟩
    have d : t=turn k := mustTurn a
    subst t
    obtain ⟨g,h,e,c⟩ := represent (g:=⟨w,r,b⟩) a
    exact ⟨g,⟨h,c⟩,e⟩

end LongGame
end

-- H2/Wider, clipped population count
section
namespace Bits
/- Drop the upper half of every bit plane as soon as its contribution has
been added. This bounds the memory used by kernel reduction. -/
def clipped : Nat → List Nat → List Nat
  | 0,l => l
  | i+1,l =>
    let h := 1 <<< i
    clipped i ((fold h l).map (· &&& Small.ones h))

lemma clip_low {h j : ℕ} (v : List Nat) (hj : j<h) :
    atBit (v.map (· &&& Small.ones h)) j = atBit v j := by
  induction v <;> simp_all [atBit,Small.ones,Nat.one_shiftLeft]

lemma clipped_correct (i : Nat) (a : List Nat) :
    val (clipped i a) = ∑ j ∈ Finset.range (2^i), atBit a j := by
  induction i generalizing a with
  | zero => simp [clipped,val_correct]
  | succ i ih =>
    rw [clipped,ih,pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.one_shiftLeft,clip_low _ (Finset.mem_range.mp hj),fold,
      add_correct _ _ _ _ (by simp),shift]
    simp
end Bits
end

-- H2/Spread
section
open OMA.S_oeis_a358339_c2 EndgameBand
namespace Small.Fast
open Axis
variable {n : ℕ} {g : G}

def spread (n : ℕ) (a : Axis) (j x : ℕ) : ℕ → ℕ
  | 0 => below n a 1 &&& (x >>> (stride n a * j))
  | d+1 =>
    let v := spread n a j x d
    let s := 2^d
    v ||| (neg n (below n a (min n s)) &&& (v <<< (stride n a * s)))

lemma spread_bit (h : OK n g) (a : Axis) (j x d : ℕ) :
    bit (spread n a j x d) g n ↔ val g a < (↑(2^d:ℕ):ℤ) ∧ bit x (put g a j) n := by
  induction d generalizing g with
  | zero =>
    have b := h.bound a
    rw [spread,band,bit_below h a 1 (by omega),pow_zero]
    refine and_congr_right fun e => ?_
    have m := putIdx n g a j
    rw [show (val g a).toNat = 0 by omega,Nat.mul_zero] at m
    unfold bit
    rw [Nat.testBit_shiftRight,show stride n a*j+idx n g=idx n (put g a j) by omega]
  | succ d ih =>
    have b := h.bound a
    rw [spread,bor,ih h,band,bneg h,bit_below h a _ (min_le_left _ _),pow_succ,mul_two]
    by_cases p : val g a < (↑(2^d:ℕ):ℤ)
    · have v : val g a < ↑(min n (2^d:ℕ)) := by omega
      have t : val g a < (↑(2^d+2^d : ℕ):ℤ) := by omega
      simp only [p,t,v,not_true_eq_false,false_and,or_false]
    · let i := (val g a).toNat - 2^d
      have l : i<n := lt_of_le_of_lt (Nat.sub_le _ _) (by omega : (val g a).toNat < n)
      have m := putIdx n g a i
      rw [show (val g a).toNat = i+2^d by unfold i;omega,Nat.mul_add] at m
      have t : stride n a * 2^d ≤ idx n g := by omega
      have z : bit (spread n a j x d <<< (stride n a * 2^d)) g n ↔
          bit (spread n a j x d) (put g a i) n := by
        unfold bit
        rw [Nat.testBit_shiftLeft,decide_eq_true t,Bool.true_and,
          show idx n g - stride n a*2^d=idx n (put g a i) by omega]
      have v : val (put g a i) a = i := by cases a <;> rfl
      have s : put (put g a i) a j = put g a j := by cases a <;> rfl
      rw [z,ih (putOK h a l),v,s]
      have u : ¬ val g a < ↑(min n (2^d:ℕ)) := by rw [min_eq_right (by omega : 2^d≤n)];exact p
      have z' : val g a = (i:ℤ) + ↑(2^d : ℕ) := by unfold i;omega
      simp only [p,u,false_and,false_or,not_false_eq_true,true_and]
      exact and_congr_left fun _ => by omega

def fetch (n : ℕ) (a : Axis) (j x : ℕ) :=
  if n ≤ 16 then spread n a j x 4 else setAxis n a j x

lemma fetch_bit (h : OK n g) (a : Axis) (j x : ℕ) :
    bit (fetch n a j x) g n ↔ bit x (put g a j) n := by
  unfold fetch
  split
  · have b := h.bound a
    rw [spread_bit h]
    exact and_iff_right (by norm_num;omega)
  · exact bset h a j x

def jump (n : ℕ) (a : Axis) (x : ℕ) (f : ℕ → ℕ) :=
  union (fun i => f i &&& fetch n a i x) n

lemma bjump (h : OK n g) (a : Axis) (x : ℕ) (f : ℕ → ℕ) (P : ℤ → Prop)
    (hf : ∀ i < n, bit (f i) g n ↔ P i) :
    bit (jump n a x f) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧ P i ∧ bit x (put g a i) n := by
  unfold jump
  rw [bunion]
  constructor
  · rintro ⟨i,l,v⟩
    rw [band,hf i l,fetch_bit h] at v
    exact ⟨i,by omega,by omega,v⟩
  · rintro ⟨i,p,q,v⟩
    have l : i.toNat < n := by omega
    exact ⟨i.toNat,l,by rw [band,hf _ l,fetch_bit h,Int.toNat_of_nonneg p];exact v⟩

def ray (n : ℕ) (a b c d e f : Axis) (x : ℕ) :=
  jump n a x fun i => neg n (lit n a i) &&& openLine n a b c d i &&& openLine n a b e f i

lemma bray (h : OK n g) (a b c d e f : Axis) (x : ℕ) :
    bit (ray n a b c d e f x) g n ↔ ∃ i : ℤ, 0 ≤ i ∧ i<n ∧
      ((val g a ≠ i ∧ Free (val g a) (val g c) i (val g b) (val g d)) ∧
        Free (val g a) (val g e) i (val g b) (val g f)) ∧ bit x (put g a i) n := by
  unfold ray
  apply bjump h
  intro i hi
  simp only [band,bneg h,blit h _ hi,bLine h _ _ _ _ hi]

def slide (n x : ℕ) := ray n rx ry wx wy bx by' x ||| ray n ry rx wy wx by' bx x

lemma bslide (h : OK n g) (x : ℕ) (wr : g.w ≠ g.r) (rb : g.r ≠ g.b) :
    bit (slide n x) g n ↔ ∃ s, OnBoard n s ∧
      (s ≠ g.w ∧ s ≠ g.b ∧ Slide (fun z => z=g.w ∨ z=g.b) g.r s) ∧
      bit x {g with r:=s} n := by
  simp only [slide,bor,bray h,val,put,slidePair wr.symm rb]
  have ro := h.2.1
  unfold OnBoard at ro
  constructor
  · rintro (⟨i,l,p,⟨⟨ne,a⟩,b⟩,e⟩|⟨i,l,p,⟨⟨ne,a⟩,b⟩,e⟩)
    · refine ⟨(i,g.r.2),⟨l,p,ro.2.2⟩,?_,e⟩
      simp [Free,Outside,ne_eq,Prod.ext_iff] at a b ⊢;omega
    · refine ⟨(g.r.1,i),⟨ro.1,ro.2.1,l,p⟩,?_,e⟩
      simp [Free,Outside,ne_eq,Prod.ext_iff] at a b ⊢;omega
  · rintro ⟨⟨i,j⟩,⟨l,p,m,q⟩,⟨ne,d,a,b⟩,e⟩
    simp only [ne_eq,Prod.ext_iff,Outside] at ne d a b
    rcases d with rfl|rfl
    · exact Or.inr ⟨j,m,q,by unfold Free;omega,e⟩
    · exact Or.inl ⟨i,l,p,by unfold Free;omega,e⟩
end Small.Fast
end

-- H2/Fast
section
open OMA.S_oeis_a358339_c2 EndgameBand
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small.Fast
open Axis
variable {n : ℕ} {g : G}

def king (n : ℕ) (a b : Axis) (x : ℕ) :=
  step n a (x ||| step n b x) ||| step n b x

lemma bking (h : OK n g) (a b : Axis) (x : ℕ) (u : Sq) (f : Sq → G)
    (on : OnBoard n u) (ha : val g a=u.1) (hb : val g b=u.2)
    (ea : ∀ i, put g a i = f (i,u.2)) (eb : ∀ j, put g b j = f (u.1,j))
    (hv : ∀ i, val (put g a i) b=u.2)
    (eab : ∀ i j, put (put g a i) b j = f (i,j)) :
    bit (king n a b x) g n ↔ ∃ v, OnBoard n v ∧ KAdj u v ∧ bit x (f v) n := by
  rw [king,bor,bstep h,bstep h,ha,hb]
  constructor
  · rintro (⟨i,l,p,⟨ne,d⟩,e⟩|⟨j,l,p,⟨ne,d⟩,e⟩)
    · rcases bor.mp e with z|z
      · rw [ea] at z
        exact ⟨(i,u.2),⟨l,p,on.2.2⟩,⟨fun q => ne (congrArg Prod.fst q),d,by simp⟩,z⟩
      · rw [bstep (putOK' h a l p),hv] at z
        obtain ⟨j,m,r,⟨_,d'⟩,t⟩ := z
        rw [eab] at t
        exact ⟨(i,j),⟨l,p,m,r⟩,⟨fun q => ne (congrArg Prod.fst q),d,d'⟩,t⟩
    · rw [eb] at e
      exact ⟨(u.1,j),⟨on.1,on.2.1,l,p⟩,⟨fun q => ne (congrArg Prod.snd q),by simp,d⟩,e⟩
  · rintro ⟨⟨i,j⟩,⟨l,p,m,r⟩,⟨ne,d,e⟩,z⟩
    by_cases q : u.1=i
    · subst i
      exact Or.inr ⟨j,m,r,⟨fun b => ne (Prod.ext rfl b),e⟩,by rw [eb];exact z⟩
    refine Or.inl ⟨i,l,p,⟨q,d⟩,bor.mpr ?_⟩
    by_cases s : u.2=j
    · subst j
      exact Or.inl (by rw [ea];exact z)
    · right
      rw [bstep (putOK' h a l p),hv]
      exact ⟨j,m,r,⟨s,e⟩,by rw [eab];exact z⟩

def black (n x : ℕ) := king n bx by' (blackDest n &&& x)
def white (n x : ℕ) :=
  king n wx wy (separate n &&& clear n &&& x) ||| slide n x

lemma bblack (h : Good n g) (x : ℕ) : bit (black n x) g n ↔
    ∃ u, BMove n g.w g.r g.b u ∧ bit x {g with b:=u} n := by
  unfold black
  rw [bking h.1 _ _ _ g.b (fun u => {g with b:=u}) h.1.2.2 rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  apply exists_congr
  intro u
  unfold BMove
  constructor
  · rintro ⟨on,adj,t⟩
    have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,on⟩
    rw [band,blackDest,band,bclear q,bor,bsame q,bneg q] at t
    obtain ⟨⟨⟨ne,na⟩,a⟩,b⟩ := t
    rw [bhit q h.2.1 ne] at a
    refine ⟨⟨on,adj,Ne.symm ne,?_,a.imp Eq.symm id⟩,b⟩
    intro e
    apply na
    exact ⟨ne,by rw [abs_sub_comm];exact e.2.1,by rw [abs_sub_comm];exact e.2.2⟩
  · rintro ⟨⟨on,adj,ne,na,a⟩,b⟩
    have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,on⟩
    refine ⟨on,adj,?_⟩
    rw [band,blackDest,band,bclear q,bor,bsame q,bneg q,bhit q h.2.1 ne.symm]
    refine ⟨⟨⟨ne.symm,?_⟩,a.imp Eq.symm id⟩,b⟩
    intro e
    apply na
    exact ⟨ne,by rw [abs_sub_comm];exact e.2.1,by rw [abs_sub_comm];exact e.2.2⟩

lemma bwhite (h : Good n g) (x : ℕ) : bit (white n x) g n ↔
    ∃ a c, WMove n g.w g.r g.b a c ∧ bit x ⟨a,c,g.b⟩ n := by
  rw [white,bor,bking h.1 _ _ _ g.w (fun u => {g with w:=u}) h.1.1 rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    bslide h.1 x h.2.1 h.2.2.1]
  constructor
  · rintro (⟨u,on,adj,t⟩|⟨s,on,a,b⟩)
    · have q : OK n {g with w:=u} := ⟨on,h.1.2⟩
      rw [band,band,bsep q,bclear q] at t
      exact ⟨u,g.r,Or.inl ⟨rfl,on,adj,t.1.1,t.1.2⟩,t.2⟩
    · exact ⟨g.w,s,Or.inr ⟨rfl,on,a⟩,b⟩
  · rintro ⟨a,c,(⟨rfl,on,adj,ne,sp⟩|⟨rfl,on,mv⟩),b⟩
    · have q : OK n {g with w:=a} := ⟨on,h.1.2⟩
      exact Or.inl ⟨a,on,adj,by rw [band,band,bsep q,bclear q];exact ⟨⟨ne,sp⟩,b⟩⟩
    · exact Or.inr ⟨c,on,mv,b⟩

def layers (n : ℕ) : ℕ → ℕ × ℕ
| 0 => (hit n &&& neg n (black n (ones (n^6))), 0)
| j+1 =>
  let v := layers n j
  let b := black n (neg n (sameR n)) &&& neg n (black n (sameR n ||| neg n v.2))
  (v.1 ||| b, v.2 ||| white n v.1)

lemma layersOK (k : ℕ) (h : Good n g) :
    (bit (layers n k).1 g n ↔ MateIn n k (pos g false)) ∧
    (bit (layers n k).2 g n ↔ MateIn n k (pos g true)) := by
  induction k generalizing g with
  | zero =>
    simp only [layers,band,bneg h.1,bhit h.1 h.2.1 h.2.2.2.1,bblack h,pos,MateIn]
    simp only [Bool.false_eq_true,not_false_eq_true,true_and,not_true_eq_false,false_and]
    constructor
    · have z : (∃ u, BMove n g.w g.r g.b u ∧ bit (ones (n^6)) {g with b:=u} n) ↔
          ∃ u, BMove n g.w g.r g.b u :=
        ⟨fun ⟨u,m,_⟩ => ⟨u,m⟩,fun ⟨u,m⟩ => ⟨u,m,bAll ⟨h.1.1,h.1.2.1,m.1⟩⟩⟩
      rw [z]
    · simp [bit]
  | succ k ih =>
    simp only [layers,bor,band,bneg h.1,bblack h,bwhite h,(ih h).1,(ih h).2]
    constructor
    · rw [MateIn]
      simp only [pos,Bool.false_eq_true,not_false_eq_true,true_and,false_and,false_or]
      apply or_congr_right
      apply and_congr
      · apply exists_congr
        intro u
        apply and_congr_right
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bneg q,bsame q]
        exact not_congr eq_comm
      · rw [not_exists]
        apply forall_congr'
        intro u
        rw [not_and]
        apply forall_congr'
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bsame q,bneg q,not_or,not_not]
        rw [show ({g with b:=u} : G).r = ({g with b:=u} : G).b ↔ u=g.r from eq_comm]
        exact and_congr_right (fun ne => (ih (goodB h m ne)).2)
    · rw [MateIn]
      simp only [pos,not_true_eq_false,true_and,false_and,or_false]
      apply or_congr_right
      apply exists_congr
      intro a
      apply exists_congr
      intro c
      exact and_congr_right (fun m => (ih (goodW h m)).1)

def layer (n k : ℕ) (t : Bool) := if t then (layers n k).2 else (layers n k).1
def prev (n : ℕ) (t : Bool) : ℕ → ℕ
| 0 => 0
| k+1 => layer n k t

def dtm (n k : ℕ) :=
  let t := turn k
  valid n &&& (if t then neg n (hit n) else ones (n^6)) &&&
    (layer n k t &&& neg n (prev n t k))

variable {n k : ℕ} {g : G} {t : Bool}

lemma bLayer (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t) g n ↔ MateIn n k (pos g t) := by
  cases t
  · exact (layersOK k h).1
  · exact (layersOK k h).2

lemma bLeast (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t &&& neg n (prev n t k)) g n ↔
    IsLeast {j | MateIn n j (pos g t)} k := by
  rw [band,bneg h.1,bLayer h]
  cases k with
  | zero =>
    simp [prev,bit,IsLeast,lowerBounds]
  | succ k =>
    rw [prev,bLayer h]
    refine and_congr_right fun _ => ?_
    constructor
    · intro no j hj
      exact Nat.lt_of_not_ge (fun e => no (mono e hj))
    · intro low m
      have : k+1 ≤ k := low m
      omega

lemma bdtm (h : OK n g) (k : ℕ) :
    bit (dtm n k) g n ↔ HasDTM n k (pos g (turn k)) := by
  unfold dtm
  rw [band,band,bvalid h]
  by_cases q : Good n g
  · rw [bLeast q]
    have l : bit (if turn k then neg n (hit n) else ones (n^6)) g n ↔
        (turn k → ¬ Attacked g.w g.r g.b) := by
      cases turn k <;> simp [bAll h,bneg h,bhit h q.2.1 q.2.2.2.1]
    rw [l]
    simp only [Good,OK,HasDTM,Legal,pos,and_assoc]
  · have a : ¬ Legal n (pos g (turn k)) := by
      rintro ⟨a,b,c,d,e,f,h,_⟩
      exact q ⟨⟨a,b,c⟩,d,e,f,h⟩
    simp [q,HasDTM,a]

end Small.Fast
end

-- Odd/Rays
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace Small.Rays
open Axis
variable {n : ℕ} {g : G}

set_option maxHeartbeats 3000000 in
def next (n : ℕ) (a : Axis) (s : ℤ) (x : ℕ) :=
  if s=1 then below n a (n-1) &&& (x >>> stride n a)
  else neg n (below n a 1) &&& (x <<< stride n a)

set_option maxHeartbeats 3000000 in
lemma bnext (h : OK n g) (a : Axis) (x : ℕ) {s : ℤ} (hs : s=1 ∨ s= -1) :
    bit (next n a s x) g n ↔ 0 ≤ val g a+s ∧ val g a+s<n ∧
      bit x (put g a (val g a+s)) n := by
  have b := h.bound a
  have z : idx n (put g a (val g a+1)) = stride n a + idx n g := by
    have q := putIdx n g a ((val g a).toNat+1)
    rw [Nat.mul_add,Nat.mul_one,show ((↑((val g a).toNat+1):ℤ)) = val g a + 1 by omega] at q
    omega
  have l (p : 1 ≤ val g a) : idx n (put g a (val g a-1)) + stride n a = idx n g := by
    have q := putIdx n g a ((val g a).toNat-1)
    rw [show (val g a).toNat = ((val g a).toNat-1)+1 by omega] at q
    simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one] at q
    rw [show (↑((val g a).toNat-1):ℤ) = val g a-1 by omega] at q
    omega
  rcases hs with rfl|rfl
  · rw [next,if_pos rfl,band,bit_below h a _ (by omega)]
    simp only [bit,Nat.testBit_shiftRight,z]
    exact ⟨fun p => ⟨by omega,by omega,p.2⟩,fun p => ⟨by omega,p.2.2⟩⟩
  · rw [next,if_neg (by decide),band,bneg h,bit_below h a 1 (by omega)]
    simp only [bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← sub_eq_add_neg]
    by_cases p : 1≤ val g a
    · have d := l p
      rw [show idx n (put g a (val g a-1)) = idx n g - stride n a by omega]
      exact ⟨fun q => ⟨by omega,by omega,q.2.2⟩,fun q => ⟨by omega,by omega,q.2.2⟩⟩
    · omega

set_option maxHeartbeats 3000000 in
def scan (n : ℕ) (a : Axis) (s : ℤ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => next n a s ((separate n &&& neg n (sameR n)) &&& (x ||| scan n a s x d))

set_option maxHeartbeats 3000000 in
def path (s y i : ℤ) (d : ℕ) : Prop :=
  (s=1 ∧ y< i ∧ i≤y+d) ∨ (s= -1 ∧ i<y ∧ y≤ i+d)

set_option maxHeartbeats 3000000 in
def unblocked (g : G) (a : Axis) (u v : ℤ) : Prop :=
  ∀ j, (u<j ∧ j≤ v ∨ v≤j ∧ j< u) → (put g a j).w≠(put g a j).r ∧ (put g a j).r≠(put g a j).b

set_option maxHeartbeats 3000000 in
lemma bscan (h : OK n g) (a : Axis) (x d : ℕ) {s : ℤ} (hs : s=1 ∨ s= -1) :
    bit (scan n a s x d) g n ↔ ∃ i : ℤ, 0≤ i ∧ i<n ∧ path s (val g a) i d ∧
      unblocked g a (val g a) i ∧ bit x (put g a i) n := by
  induction d generalizing g with
  | zero =>
    simp only [scan,bit,Nat.zero_testBit,Bool.false_eq_true,false_iff,path]
    rintro ⟨_,_,_,e,_⟩
    omega
  | succ d ih =>
    let u := val g a+s
    have vu : val (put g a u) a=u := by cases a <;> rfl
    have pp (j : ℤ) : put (put g a u) a j = put g a j := by cases a <;> rfl
    have v := h.bound a
    rw [scan,bnext h a _ hs]
    constructor
    · rintro ⟨lo,hi,m⟩
      have o := putOK' h a lo hi
      rw [band,band,bsep o,bneg o,bsame o,bor,ih o] at m
      change (_ ∧ (_ ∨ ∃ i : ℤ, 0≤ i ∧ i<n ∧ path s (val (put g a u) a) i d ∧
        unblocked (put g a u) a (val (put g a u) a) i ∧ bit x (put (put g a u) a i) n)) at m
      simp only [vu,unblocked,pp] at m
      obtain ⟨safe,hit|⟨i,l,r,p,c,t⟩⟩ := m
      · refine ⟨u,lo,hi,by unfold path u;omega,?_,hit⟩
        intro j e
        obtain rfl : j=u := by unfold u at *;omega
        exact safe
      · unfold path at p
        refine ⟨i,l,r,by unfold path;unfold u at *;omega,?_,t⟩
        intro j e
        by_cases q : j=u
        · subst j;exact safe
        exact c j (by unfold u at *;omega)
    · rintro ⟨i,l,r,p,c,t⟩
      unfold path at p
      have lo : 0≤ u := by unfold u;omega
      have hi : u<n := by unfold u;omega
      have o := putOK' h a lo hi
      refine ⟨lo,hi,?_⟩
      change bit (_ &&& (_ ||| scan n a s x d)) (put g a u) n
      rw [band,band,bsep o,bneg o,bsame o,bor,ih o]
      refine ⟨c u (by unfold u;omega),?_⟩
      by_cases e : i=u
      · subst i;exact Or.inl t
      right
      simp only [vu,unblocked,pp]
      refine ⟨i,l,r,by unfold path;unfold u at *;omega,?_,t⟩
      intro j q
      exact c j (by unfold u at *;omega)

section
/- Doubling the length of a rook ray only needs a shifted copy of the
previous reach set, filtered through a mask for the intervening squares. -/
set_option maxHeartbeats 3000000 in
def move (s : ℤ) (d x : ℕ) := if s=1 then x >>> d else x <<< d

set_option maxHeartbeats 3000000 in
def jumpMask (n : ℕ) (a : Axis) (s : ℤ) : ℕ → ℕ
  | 0 => next n a s (separate n &&& neg n (sameR n))
  | d+1 =>
    let u := jumpMask n a s d
    u &&& move s (stride n a * 2^d) u

set_option maxHeartbeats 3000000 in
def hop (n : ℕ) (a : Axis) (s : ℤ) (x : ℕ) :=
  next n a s ((separate n &&& neg n (sameR n)) &&& x)

set_option maxHeartbeats 3000000 in
def many (n : ℕ) (a : Axis) (s : ℤ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 => hop n a s (many n a s x d)

variable (n : ℕ) (a : Axis) (s : ℤ) (x y j d : ℕ)

set_option maxHeartbeats 3000000 in
lemma many_add : many n a s x (j+d) = many n a s (many n a s x j) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,many,ih];rfl

set_option maxHeartbeats 3000000 in
lemma hop_union : hop n a s (x ||| y) = hop n a s x ||| hop n a s y := by
  unfold hop next
  split <;> simp only [Nat.and_or_distrib_left,Nat.shiftRight_or_distrib,Nat.shiftLeft_or_distrib]

set_option maxHeartbeats 3000000 in
lemma scan_add : scan n a s x (j+d) = scan n a s x d ||| many n a s (scan n a s x j) d := by
  induction d with
  | zero => simp [scan,many]
  | succ d ih =>
    rw [Nat.add_succ,scan,ih,← Nat.or_assoc]
    change hop n a s (_ ||| _) = _ ||| _
    rw [hop_union]
    rfl

set_option maxHeartbeats 3000000 in
lemma many_pow : many n a s x (2^d) =
    jumpMask n a s d &&& move s (stride n a * 2^d) x := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero,many,hop,jumpMask,next,move,Nat.mul_one]
    split <;> simp only [Nat.shiftLeft_and_distrib,Nat.shiftRight_and_distrib,Nat.and_assoc]
  | succ d ih =>
    rw [pow_succ,mul_two,many_add,ih,ih,jumpMask]
    simp only [move,Nat.mul_add]
    split <;> simp only [Nat.shiftLeft_and_distrib,Nat.shiftRight_and_distrib,
      Nat.shiftLeft_add,Nat.shiftRight_add,Nat.and_assoc]

set_option maxHeartbeats 3000000 in
def reach (n : ℕ) (a : Axis) (s : ℤ) (x : ℕ) : ℕ → ℕ
  | 0 => hop n a s x
  | d+1 =>
    let u := reach n a s x d
    u ||| (jumpMask n a s d &&& move s (stride n a * 2^d) u)

set_option maxHeartbeats 3000000 in
lemma reach_eq : reach n a s x d = scan n a s x (2^d) := by
  induction d with
  | zero => simp [reach,scan,hop]
  | succ d ih => rw [pow_succ,mul_two,scan_add,many_pow,reach,ih]

end

set_option maxHeartbeats 3000000 in
def ray (n : ℕ) (a : Axis) (x : ℕ) :=
  reach n a 1 x (Nat.log 2 n+1) ||| reach n a (-1) x (Nat.log 2 n+1)

set_option maxHeartbeats 3000000 in
lemma bray (h : OK n g) (a : Axis) (x : ℕ) :
    bit (ray n a x) g n ↔ ∃ i : ℤ, 0≤ i ∧ i<n ∧ val g a≠i ∧
      unblocked g a (val g a) i ∧ bit x (put g a i) n := by
  have z := h.bound a
  have sz := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [ray,reach_eq,reach_eq,bor,bscan h a _ _ (Or.inl rfl),bscan h a _ _ (Or.inr rfl)]
  constructor
  · rintro (⟨i,l,r,p,t⟩|⟨i,l,r,p,t⟩) <;> unfold path at p <;> exact ⟨i,l,r,by omega,t⟩
  rintro ⟨i,l,r,p,t⟩
  rcases lt_or_gt_of_ne p with e|e
  · exact Or.inl ⟨i,l,r,by unfold path;omega,t⟩
  · exact Or.inr ⟨i,l,r,by unfold path;omega,t⟩

set_option maxHeartbeats 3000000 in
def slide (n x : ℕ) := ray n rx x ||| ray n ry x

set_option maxHeartbeats 3000000 in
lemma bslide (h : OK n g) (x : ℕ) (wr : g.w ≠ g.r) (rb : g.r ≠ g.b) :
    bit (slide n x) g n ↔ bit (Fast.slide n x) g n := by
  simp only [slide,Fast.slide,bor,bray h,Fast.bray h]
  simp only [ne_eq,Prod.ext_iff] at wr rb
  apply or_congr
  · apply exists_congr
    intro i
    simp only [unblocked,val,put,Free,ne_eq,Prod.ext_iff]
    constructor
    · rintro ⟨l,r,p,t,z⟩
      have := t g.w.1
      have := t g.b.1
      exact ⟨l,r,by omega,z⟩
    · rintro ⟨l,r,p,z⟩
      exact ⟨l,r,p.1.1,fun _ _ => by omega,z⟩
  · apply exists_congr
    intro i
    simp only [unblocked,val,put,Free,ne_eq,Prod.ext_iff]
    constructor
    · rintro ⟨l,r,p,t,z⟩
      have := t g.w.2
      have := t g.b.2
      exact ⟨l,r,by omega,z⟩
    · rintro ⟨l,r,p,z⟩
      exact ⟨l,r,p.1.1,fun _ _ => by omega,z⟩

set_option maxHeartbeats 3000000 in
def white (n x : ℕ) :=
  Fast.king n wx wy (separate n &&& clear n &&& x) ||| slide n x

set_option maxHeartbeats 3000000 in
lemma bwhite (h : Good n g) (x : ℕ) : bit (white n x) g n ↔
    ∃ a c, WMove n g.w g.r g.b a c ∧ bit x ⟨a,c,g.b⟩ n := by
  rw [← Fast.bwhite h,white,Fast.white,bor,bor,bslide h.1 x h.2.1 h.2.2.1]
end Small.Rays
end

-- Odd/Pairs, two masks
section
open OMA.S_oeis_a358339_c2 EndgameBand OMA.R_oeis_a358339_c2_R2.RookStrip
namespace Small.Pairs
variable {n : ℕ} {g : G}

lemma ite_bit {p : Prop} [Decidable p] {x y : ℕ} :
    bit (if p then x else y) g n ↔ (if p then bit x g n else bit y g n) := by
  split <;> simp

def layers (n : ℕ) : ℕ → ℕ × ℕ
| 0 => (hit n &&& neg n (Fast.black n (ones (n^6))), 0)
| j+1 =>
  let v := layers n j
  let b := Fast.black n (neg n (sameR n)) &&& neg n (Fast.black n (sameR n ||| neg n v.2))
  (if j%2=1 then v.1 ||| b else v.1, if j%2=0 then v.2 ||| Rays.white n v.1 else v.2)

lemma layersOK (k : ℕ) (h : Good n g) :
    (bit (layers n k).1 g n ↔ MateIn n k (pos g false)) ∧
    (bit (layers n k).2 g n ↔ MateIn n k (pos g true)) := by
  induction k generalizing g with
  | zero =>
    simp only [layers,band,bneg h.1,bhit h.1 h.2.1 h.2.2.2.1,Fast.bblack h,pos,MateIn]
    simp only [Bool.false_eq_true,not_false_eq_true,true_and,not_true_eq_false,false_and]
    constructor
    · have z : (∃ u, BMove n g.w g.r g.b u ∧ bit (ones (n^6)) {g with b:=u} n) ↔
          ∃ u, BMove n g.w g.r g.b u :=
        ⟨fun ⟨u,m,_⟩ => ⟨u,m⟩,fun ⟨u,m⟩ => ⟨u,m,bAll ⟨h.1.1,h.1.2.1,m.1⟩⟩⟩
      rw [z]
    · simp [bit]
  | succ k ih =>
    simp only [layers]
    constructor
    · rw [ite_bit]
      split
      case isFalse =>
        rw [(ih h).1]
        exact ⟨mono (by omega),fun q => by
          obtain ⟨j,l,p,g⟩ := EndgameBand.parity q
          simp at p
          exact mono (by omega) g⟩
      rw [bor,(ih h).1,band,bneg h.1,Fast.bblack h,Fast.bblack h,MateIn]
      simp only [pos,Bool.false_eq_true,not_false_eq_true,true_and,false_and,false_or]
      apply or_congr_right
      apply and_congr
      · apply exists_congr
        intro u
        apply and_congr_right
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bneg q,bsame q]
        exact not_congr eq_comm
      · rw [not_exists]
        apply forall_congr'
        intro u
        rw [not_and]
        apply forall_congr'
        intro m
        have q : OK n {g with b:=u} := ⟨h.1.1,h.1.2.1,m.1⟩
        rw [bor,bsame q,bneg q,not_or,not_not]
        rw [show ({g with b:=u} : G).r = ({g with b:=u} : G).b ↔ u=g.r from eq_comm]
        exact and_congr_right (fun ne => (ih (goodB h m ne)).2)
    · rw [ite_bit]
      split
      case isFalse =>
        rw [(ih h).2]
        exact ⟨mono (by omega),fun q => by
          obtain ⟨j,l,p,g⟩ := EndgameBand.parity q
          simp at p
          exact mono (by omega) g⟩
      rw [bor,(ih h).2,Rays.bwhite h,MateIn]
      simp only [pos,not_true_eq_false,true_and,false_and,or_false]
      apply or_congr_right
      apply exists_congr
      intro a
      apply exists_congr
      intro c
      exact and_congr_right (fun m => (ih (goodW h m)).1)


def layer (n k : ℕ) (t : Bool) := if t then (layers n k).2 else (layers n k).1
def prev (n : ℕ) (t : Bool) : ℕ → ℕ
| 0 => 0
| k+1 => layer n k t

def dtm (n k : ℕ) :=
  let t := turn k
  valid n &&& (if t then neg n (hit n) else ones (n^6)) &&&
    (layer n k t &&& neg n (prev n t k))

variable {n k : ℕ} {g : G} {t : Bool}

lemma bLayer (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t) g n ↔ MateIn n k (pos g t) := by
  cases t
  · exact (layersOK k h).1
  · exact (layersOK k h).2

lemma bLeast (h : Good n g) (k : ℕ) (t : Bool) :
    bit (layer n k t &&& neg n (prev n t k)) g n ↔
    IsLeast {j | MateIn n j (pos g t)} k := by
  rw [band,bneg h.1,bLayer h]
  cases k with
  | zero =>
    simp [prev,bit,IsLeast,lowerBounds]
  | succ k =>
    rw [prev,bLayer h]
    refine and_congr_right fun _ => ?_
    constructor
    · intro no j hj
      exact Nat.lt_of_not_ge (fun e => no (mono e hj))
    · intro low m
      have : k+1 ≤ k := low m
      omega

lemma bdtm (h : OK n g) (k : ℕ) :
    bit (dtm n k) g n ↔ HasDTM n k (pos g (turn k)) := by
  unfold dtm
  rw [band,band,bvalid h]
  by_cases q : Good n g
  · rw [bLeast q]
    have l : bit (if turn k then neg n (hit n) else ones (n^6)) g n ↔
        (turn k → ¬ Attacked g.w g.r g.b) := by
      cases turn k <;> simp [bAll h,bneg h,bhit h q.2.1 q.2.2.2.1]
    rw [l]
    simp only [Good,OK,HasDTM,Legal,pos,and_assoc]
  · have a : ¬ Legal n (pos g (turn k)) := by
      rintro ⟨a,b,c,d,e,f,h,_⟩
      exact q ⟨⟨a,b,c⟩,d,e,f,h⟩
    simp [q,HasDTM,a]


def quickMask (n k : ℕ) := ones (n^6) &&& (dtm n k &&& canonical n)
end Small.Pairs
end

-- Checkpoint/Blocks, shared boundary data
section
open OMA.S_oeis_a358339_c2 Small LongGame EndgameBand
namespace Checkpoint
open Small.Axis

def width (m : ℕ) := Nat.log 2 (m^6) + 1
lemma fits (m : ℕ) : m^6 ≤ 2^(width m) :=
  (Nat.lt_pow_succ_log_self (by decide : 1<2) (m^6)).le

def filtered (m k q : ℕ) : ℕ :=
  Bits.val (Bits.clipped (width m) [Small.Pairs.quickMask m k &&& q])

lemma cardFiltered {m k q : ℕ} (P : G → Prop)
    (f : ∀ g, OK m g → (bit q g m ↔ P g)) :
    filtered m k q = {g ∈ pool m k | P g}.ncard := by
  let x := Small.Pairs.quickMask m k &&& q
  have cnt : filtered m k q =
      ((Finset.range (2^(width m))).filter (fun j => x.testBit j = true)).card := by
    rw [filtered,Bits.clipped_correct,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp [Bits.atBit,x]
  have bits {g : G} (h : OK m g) : bit x g m ↔ g ∈ pool m k ∧ P g := by
    simp only [x,Small.Pairs.quickMask,band,bAll h,Small.Pairs.bdtm h,canonical_ok h,f g h,true_and]
    rfl
  let t := (Finset.range (2^(width m))).filter (fun j => x.testBit j = true)
  have back {i : ℕ} (u : i ∈ t) :
      idx m (unpack m i) = i ∧ unpack m i ∈ pool m k ∧ P (unpack m i) := by
    have z := (Finset.mem_filter.mp u).2
    have l : i < m^6 := by
      simp only [x,Small.Pairs.quickMask,ones,Nat.one_shiftLeft,Nat.testBit_and,Bool.and_eq_true,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at z
      exact z.1.1
    obtain ⟨o,e⟩ := unpacked l
    exact ⟨e,(bits o).mp (by rw [bit,e];exact z)⟩
  rw [cnt,← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun i _ => unpack m i)
  · exact fun _ h => (back h).2
  · intro i j a b e
    exact (back a).1.symm.trans ((congrArg (idx m) e).trans (back b).1)
  · intro g h
    have o := okOfLegal h.1.1.1
    have l := lt_of_lt_of_le o.lt (fits m)
    exact ⟨idx m g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,(bits o).mpr h⟩, restore o⟩


def whole (m k : ℕ) := filtered m k (ones (m^6))

lemma whole_eq {m : ℕ} (k : ℕ) : A m k = whole m k := by
  rw [whole,cardFiltered (fun _ => True) (fun _ h => iff_true_intro (bAll h)),poolCard]
  simp



/- The five masks independent of the distance. -/
structure Masks where
  same : ℕ
  apart : ℕ
  attack : ℕ
  safe : ℕ
  canon : ℕ

  unitAt : Axis → ℕ

def basic (n : ℕ) (a : Axis) := units (n^6) (stride n a*n)
def masks (n : ℕ) : Masks := ⟨sameR n, separate n, hit n, Small.clear n, canonical n, basic n⟩

def cutAt (n : ℕ) (p : Masks) (a : Axis) (i : ℕ) :=
  let z := p.unitAt a
  (z <<< (stride n a * i)) - z

def slideOne (n : ℕ) (p : Masks) (a : Axis) (s : ℤ) (x : ℕ) :=
  if s=1 then cutAt n p a (n-1) &&& (x >>> stride n a)
  else neg n (cutAt n p a 1) &&& (x <<< stride n a)

def shiftOne (n : ℕ) (p : Masks) (a : Axis) (x : ℕ) :=
  (cutAt n p a (n-1) &&& (x >>> stride n a)) |||
  (neg n (cutAt n p a 1) &&& (x <<< stride n a))

def shiftKing (n : ℕ) (p : Masks) (a b : Axis) (x : ℕ) :=
  shiftOne n p a (x ||| shiftOne n p b x) ||| shiftOne n p b x

def jumpMask (n : ℕ) (p : Masks) (a : Axis) (s : ℤ) : ℕ → ℕ
  | 0 => slideOne n p a s (p.apart &&& neg n p.same)
  | d+1 =>
    let u := jumpMask n p a s d
    u &&& Rays.move s (stride n a * 2^d) u

def reach (n : ℕ) (p : Masks) (a : Axis) (s : ℤ) (x : ℕ) : ℕ → ℕ
  | 0 => slideOne n p a s ((p.apart &&& neg n p.same) &&& x)
  | d+1 =>
    let u := reach n p a s x d
    u ||| (jumpMask n p a s d &&& Rays.move s (stride n a * 2^d) u)

def ray (n : ℕ) (p : Masks) (a : Axis) (x : ℕ) :=
  reach n p a 1 x (Nat.log 2 n+1) ||| reach n p a (-1) x (Nat.log 2 n+1)

def white (n : ℕ) (p : Masks) (x : ℕ) :=
  shiftKing n p wx wy (p.apart &&& p.safe &&& x) ||| (ray n p rx x ||| ray n p ry x)

def black (n : ℕ) (p : Masks) (x : ℕ) :=
  shiftKing n p bx by' (p.safe &&& (p.same ||| neg n p.attack) &&& x)

abbrev State := ℕ × ℕ
def seed (n : ℕ) (p : Masks) : State :=
  (p.attack &&& neg n (black n p (ones (n^6))), 0)

def update (n : ℕ) (p : Masks) (j : ℕ) (v : State) : State :=
  let b := black n p (neg n p.same) &&& neg n (black n p (p.same ||| neg n v.2))
  (if j%2=1 then v.1 ||| b else v.1, if j%2=0 then v.2 ||| white n p v.1 else v.2)

def score (n : ℕ) (p : Masks) (j : ℕ) (v w : State) :=
  let t := turn (j+1)
  let legal := p.safe &&& p.apart &&& neg n p.same
  let dtm := legal &&& (if t then neg n p.attack else ones (n^6)) &&&
    ((if t then w.2 else w.1) &&& neg n (if t then v.2 else v.1))
  Bits.val (Bits.clipped (width n) [(ones (n^6) &&& (dtm &&& p.canon)) &&& ones (n^6)])

lemma jump_eq (n : ℕ) (a : Axis) (s : ℤ) (d : ℕ) :
    jumpMask n (masks n) a s d = Rays.jumpMask n a s d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [jumpMask,Rays.jumpMask,ih]

lemma reach_eq (n : ℕ) (a : Axis) (s : ℤ) (x d : ℕ) :
    reach n (masks n) a s x d = Rays.reach n a s x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [reach,Rays.reach,ih,jump_eq]

lemma white_eq (n x : ℕ) : white n (masks n) x = Rays.white n x := by
  simp only [white,ray,reach_eq]
  rfl

lemma update_eq (n j : ℕ) :
    update n (masks n) j (Pairs.layers n j) = Pairs.layers n (j+1) := by
  rw [update,white_eq]
  conv => rhs; rw [Pairs.layers]
  rfl

lemma score_eq (n j : ℕ) :
    score n (masks n) j (Pairs.layers n j) (Pairs.layers n (j+1)) = A n (j+1) := by
  rw [whole_eq]
  rfl

def run (n : ℕ) (p : Masks) (j : ℕ) (v : State) : ℕ → State
  | 0 => v
  | d+1 => run n p (j+1) (update n p j v) d

def row (n : ℕ) (p : Masks) (j : ℕ) (v : State) : ℕ → List ℕ
  | 0 => []
  | d+1 =>
    let w := update n p j v
    score n p j v w :: row n p (j+1) w d

lemma read (n j d : ℕ) :
    row n (masks n) j (Pairs.layers n j) d =
    (List.range d).map (fun i => A n (j+i+1)) := by
  induction d generalizing j with
  | zero => simp [row]
  | succ d ih =>
    simp only [row,update_eq,score_eq,ih,List.range_succ_eq_map,List.map_cons,
      List.map_map, Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one]
    simp only [Nat.add_assoc,Nat.add_comm 1]

lemma split_row (n : ℕ) (p : Masks) (j : ℕ) (v : State) (d e : ℕ) :
    row n p j v (d+e) = row n p j v d ++ row n p (j+d) (run n p j v d) e := by
  induction d generalizing j v with
  | zero => simp [row,run]
  | succ d ih =>
    rw [Nat.succ_add,row,row,run,ih]
    simp only [List.cons_append,Nat.add_assoc,Nat.add_comm 1]

def Checked (n : ℕ) (p : Masks) (j : ℕ) (v : State) (xs : List ℕ) : Prop :=
  row n p j v xs.length = xs

def cert (n : ℕ) (p : Masks) (j : ℕ) (v : State) (xs : List ℕ) (w : State) : Bool :=
  (row n p j v xs.length == xs) && (run n p j v xs.length == w)

theorem splice (n : ℕ) (p : Masks) (j : ℕ) (v : State) (xs ys : List ℕ) (w : State)
    (hd : cert n p j v xs w = true) (tl : Checked n p (j+xs.length) w ys) :
    Checked n p j v (xs++ys) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq] at hd
  rw [Checked,List.length_append,split_row,hd.1,hd.2,show row _ _ _ _ _ = _ from tl]

def finalCheck (n : ℕ) (p : Masks) (j : ℕ) (v : State) (xs : List ℕ) : Bool :=
  row n p j v xs.length == xs

def packed (n : ℕ) (p : Masks) (j : ℕ) (v : State) (d : ℕ) : ℕ :=
  let r := run n p j v d
  r.1 ||| (r.2 <<< n^6)

theorem finish (n : ℕ) (p : Masks) (j : ℕ) (v : State) (xs : List ℕ)
    (h : finalCheck n p j v xs = true) : Checked n p j v xs :=
  eq_of_beq h

theorem result (n : ℕ) (xs : List ℕ)
    (h : Checked n (masks n) 0 (seed n (masks n)) xs) :
    (List.range xs.length).map (fun i => A n (i+1)) = xs := by
  have start : seed n (masks n) = Pairs.layers n 0 := by rfl
  rw [Checked,start,read] at h
  simpa using h

end Checkpoint
end

-- Read one table entry
section
open OMA.S_oeis_a358339_c2 LongGame
namespace OddBoard.Counts
variable {n k : ℕ}

lemma readRow {i length start : ℕ} {xs : List ℕ}
    (row : (List.range length).map (fun j => A n (j+start)) = xs)
    (l : i<length) : A n (i+start) = xs[i]?.getD 0 := by
  rw [← row]
  simp [l]

end OddBoard.Counts
end

-- Compare counts until the first zero
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2 EndgameBand Small LongGame
namespace Checkpoint
open OddBoard.Counts OMA.R_oeis_a358339_c2_R2_H2_R1

lemma previousCount {n k j : ℕ} (h : A n k ≠ 0) (l : j ≤ k) : A n j ≠ 0 := by
  obtain ⟨p,hp⟩ := occupied.mp h
  exact occupied.mpr (earlier hp l)

/- A positive-distance table covers all later distances once it reaches zero. -/
lemma past {n d : ℕ} {xs : List ℕ}
    (hx : (List.range (d+1)).map (fun i => A n (i+1)) = xs)
    (z : xs[d]?.getD 0 = 0) {k : ℕ} (l : d+1 ≤ k) : A n k = 0 := by
  by_contra pos
  exact previousCount pos l ((readRow hx (i:=d) (by omega)).trans z)

def rising (d : ℕ) (xs ys : List ℕ) : Bool :=
  (List.range d).all (fun i => decide (xs[i]?.getD 0 < ys[i]?.getD 0))

def Grows (n : ℕ) : Prop :=
  ∀ k, n < k → A (n+1) k ≠ 0 → A n k < A (n+1) k

lemma compareRows {n d e : ℕ} {xs ys : List ℕ}
    (hx : (List.range (d+1)).map (fun i => A n (i+1)) = xs)
    (hy : (List.range e).map (fun i => A (n+1) (i+1)) = ys)
    (lo : 3 ≤ n) (de : d ≤ e) (z : xs[d]?.getD 0 = 0)
    (up : rising d xs ys = true) : Grows n := by
  intro k nk nz
  by_cases b : d+1 ≤ k
  · rw [past hx z b]
    exact Nat.pos_of_ne_zero nz
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  rw [readRow hx (i:=i) (by omega),readRow hy (i:=i) (by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp up i (List.mem_range.mpr (by omega)))

end Checkpoint
end

open OMA.S_oeis_a358339_c2 Small Small.Axis
namespace Checkpoint

/- Witness generator only. Share the edge masks and rook offsets across
all plies. Each proposed checkpoint pair is checked against run by cert. -/
def kingJump (n : ℕ) (a : Axis) : ℕ → ℕ :=
  let l := below n a (n-1)
  let h := neg n (below n a 1)
  let d := stride n a
  fun x => (l &&& (x >>> d)) ||| (h &&& (x <<< d))

def kingReach (n : ℕ) (a b : Axis) : ℕ → ℕ :=
  let f := kingJump n a
  let g := kingJump n b
  fun x =>
    let y := g x
    f (x ||| y) ||| y

def slideReach (n : ℕ) (p : Masks) (a : Axis) (s : ℤ) : ℕ → ℕ :=
  let free := p.apart &&& neg n p.same
  let edge := if s=1 then below n a (n-1) else neg n (below n a 1)
  let strideA := stride n a
  let l := (List.range (Nat.log 2 n+1)).foldl (fun (v : ℕ × List (ℕ × ℕ)) i =>
    let d := strideA * 2^i
    (v.1 &&& Rays.move s d v.1, (d,v.1)::v.2)) (edge &&& Rays.move s strideA free,[])
  let hops := l.2.reverse
  fun x => hops.foldl (fun w dh => w ||| (dh.2 &&& Rays.move s dh.1 w))
    (edge &&& Rays.move s strideA (free &&& x))

def propose (n : ℕ) (p : Masks) (block count : ℕ) : List ℕ :=
  let push := kingReach n wx wy
  let escape := kingReach n bx by'
  let allow := p.safe &&& (p.same ||| neg n p.attack)
  let start := (p.attack &&& neg n (escape allow),0)
  let movable := escape (allow &&& neg n p.same)
  let x1 := slideReach n p rx 1
  let x2 := slideReach n p rx (-1)
  let y1 := slideReach n p ry 1
  let y2 := slideReach n p ry (-1)
  let both := p.apart &&& p.safe
  let whiteStep := fun (x : ℕ) => push (both &&& x) ||| (x1 x ||| x2 x) ||| (y1 x ||| y2 x)
  let blackStep := fun (x : ℕ) => movable &&& neg n (escape (allow &&& (p.same ||| neg n x)))
  let rows := (List.range (block*count)).foldl (fun (r : State × List ℕ) j =>
    let v := r.1
    let w := if j%2=0 then (v.1,v.2 ||| whiteStep v.1) else (v.1 ||| blackStep v.2,v.2)
    (w, if (j+1)%block=0 then w.2::r.2 else r.2)) (start,[])
  rows.2.reverse

/- At an even cut, propose Black's layer from the stored White layer.
The complete pair is still compared with the computed layers by cert. -/
def recover (n : ℕ) (p : Masks) (mate moves b : ℕ) : State :=
  let forced := moves &&& neg n (black n p (p.same ||| neg n b))
  (mate ||| forced, b)


set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem assemble (n w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 : ℕ)
    (h0 : Small.eq n rx bx = w0)
    (h1 : Small.eq n ry by' = w1)
    (h2 : Small.eq n wx rx = w2)
    (h3 : Small.eq n wy ry = w3)
    (h4 : Small.lt n wx rx = w4)
    (h5 : Small.lt n wx bx = w5)
    (h6 : Small.lt n rx wx = w6)
    (h7 : Small.lt n bx wx = w7)
    (h8 : Small.lt n wy ry = w8)
    (h9 : Small.lt n wy by' = w9)
    (h10 : Small.lt n ry wy = w10)
    (h11 : Small.lt n by' wy = w11)
    (h12 : Small.near n wx bx = w12)
    (h13 : Small.near n wy by' = w13)
    (h14 : Small.testOrd n bx wx rx = w14)
    (h15 : Small.testOrd n by' wy ry = w15)
    (h16 : Small.lt n bx by' = w16)
    (h17 : Small.eq n bx by' = w17)
    (h18 : Small.lt n wx wy = w18)
    (h19 : Small.eq n wx wy = w19)
    (h20 : Small.lt n ry rx = w20)
    (h21 : basic n rx = w21)
    (h22 : basic n ry = w22)
    (h23 : basic n wx = w23)
    (h24 : basic n wy = w24)
    (h25 : basic n bx = w25)
    (h26 : basic n by' = w26) :
    masks n = (
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg n (w2 &&& w3), neg n both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg n (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg n w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩) := by
  subst_vars
  unfold masks
  congr 1
  funext a
  cases a <;> rfl

def counts24 : List ℕ := [6325,990,15531,6878,17452,305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0]

namespace N24

def w0 : ℕ := eval% Small.eq 24 rx bx

def w1 : ℕ := eval% Small.eq 24 ry by'

def w2 : ℕ := eval% Small.eq 24 wx rx

def w3 : ℕ := eval% Small.eq 24 wy ry

def w4 : ℕ := eval% Small.lt 24 wx rx

def w5 : ℕ := eval% Small.lt 24 wx bx

def w6 : ℕ := eval% Small.lt 24 rx wx

def w7 : ℕ := eval% Small.lt 24 bx wx

def w8 : ℕ := eval% Small.lt 24 wy ry

def w9 : ℕ := eval% Small.lt 24 wy by'

def w10 : ℕ := eval% Small.lt 24 ry wy

def w11 : ℕ := eval% Small.lt 24 by' wy

def w12 : ℕ := eval% Small.near 24 wx bx

def w13 : ℕ := eval% Small.near 24 wy by'

def w14 : ℕ := eval% Small.testOrd 24 bx wx rx

def w15 : ℕ := eval% Small.testOrd 24 by' wy ry

def w16 : ℕ := eval% Small.lt 24 bx by'

def w17 : ℕ := eval% Small.eq 24 bx by'

def w18 : ℕ := eval% Small.lt 24 wx wy

def w19 : ℕ := eval% Small.eq 24 wx wy

def w20 : ℕ := eval% Small.lt 24 ry rx

def w21 : ℕ := eval% basic 24 rx

def w22 : ℕ := eval% basic 24 ry

def w23 : ℕ := eval% basic 24 wx

def w24 : ℕ := eval% basic 24 wy

def w25 : ℕ := eval% basic 24 bx

def w26 : ℕ := eval% basic 24 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 24 (w2 &&& w3), neg 24 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 24 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 24 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 24 board).1

def moveBits : ℕ := eval% black 24 board (neg 24 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 24 board 2 54

def s1 : State := recover 24 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 24 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 24 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 24 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 24 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 24 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 24 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 24 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 24 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 24 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 24 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 24 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 24 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 24 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 24 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 24 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 24 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 24 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 24 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 24 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 24 board mateBits moveBits (states[20]?.getD 0)

def s22 : State := recover 24 board mateBits moveBits (states[21]?.getD 0)

def s23 : State := recover 24 board mateBits moveBits (states[22]?.getD 0)

def s24 : State := recover 24 board mateBits moveBits (states[23]?.getD 0)

def s25 : State := recover 24 board mateBits moveBits (states[24]?.getD 0)

def s26 : State := recover 24 board mateBits moveBits (states[25]?.getD 0)

def s27 : State := recover 24 board mateBits moveBits (states[26]?.getD 0)

def s28 : State := recover 24 board mateBits moveBits (states[27]?.getD 0)

def s29 : State := recover 24 board mateBits moveBits (states[28]?.getD 0)

def s30 : State := recover 24 board mateBits moveBits (states[29]?.getD 0)

def s31 : State := recover 24 board mateBits moveBits (states[30]?.getD 0)

def s32 : State := recover 24 board mateBits moveBits (states[31]?.getD 0)

def s33 : State := recover 24 board mateBits moveBits (states[32]?.getD 0)

def s34 : State := recover 24 board mateBits moveBits (states[33]?.getD 0)

def s35 : State := recover 24 board mateBits moveBits (states[34]?.getD 0)

def s36 : State := recover 24 board mateBits moveBits (states[35]?.getD 0)

def s37 : State := recover 24 board mateBits moveBits (states[36]?.getD 0)

def s38 : State := recover 24 board mateBits moveBits (states[37]?.getD 0)

def s39 : State := recover 24 board mateBits moveBits (states[38]?.getD 0)

def s40 : State := recover 24 board mateBits moveBits (states[39]?.getD 0)

def s41 : State := recover 24 board mateBits moveBits (states[40]?.getD 0)

def s42 : State := recover 24 board mateBits moveBits (states[41]?.getD 0)

def s43 : State := recover 24 board mateBits moveBits (states[42]?.getD 0)

def s44 : State := recover 24 board mateBits moveBits (states[43]?.getD 0)

def s45 : State := recover 24 board mateBits moveBits (states[44]?.getD 0)

def s46 : State := recover 24 board mateBits moveBits (states[45]?.getD 0)

def s47 : State := recover 24 board mateBits moveBits (states[46]?.getD 0)

def s48 : State := recover 24 board mateBits moveBits (states[47]?.getD 0)

def s49 : State := recover 24 board mateBits moveBits (states[48]?.getD 0)

def s50 : State := recover 24 board mateBits moveBits (states[49]?.getD 0)

def s51 : State := recover 24 board mateBits moveBits (states[50]?.getD 0)

def s52 : State := recover 24 board mateBits moveBits (states[51]?.getD 0)

def s53 : State := recover 24 board mateBits moveBits (states[52]?.getD 0)

def s54 : State := recover 24 board mateBits moveBits (states[53]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified24 :
    {row : List ℕ // (List.range 109).map (fun i => A 24 (i+1)) = row} := by
  refine ⟨counts24, ?_⟩
  have board_eq : masks 24 = board := by
    refine assemble 24 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 24 counts24 ?_
  rw [board_eq]
  refine splice 24 board 0 (seed 24 board) [6325] [990,15531,6878,17452,305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] ((seed 24 board).1,s1.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 1 ((seed 24 board).1,s1.2) [990] [15531,6878,17452,305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s1 ?_ ?_
  · decide +kernel
  refine splice 24 board 2 s1 [15531] [6878,17452,305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s1.1,s2.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 3 (s1.1,s2.2) [6878] [17452,305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s2 ?_ ?_
  · decide +kernel
  refine splice 24 board 4 s2 [17452] [305,1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s2.1,s3.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 5 (s2.1,s3.2) [305] [1646,1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s3 ?_ ?_
  · decide +kernel
  refine splice 24 board 6 s3 [1646] [1446,6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s3.1,s4.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 7 (s3.1,s4.2) [1446] [6127,4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s4 ?_ ?_
  · decide +kernel
  refine splice 24 board 8 s4 [6127] [4160,12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s4.1,s5.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 9 (s4.1,s5.2) [4160] [12023,5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s5 ?_ ?_
  · decide +kernel
  refine splice 24 board 10 s5 [12023] [5288,14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s5.1,s6.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 11 (s5.1,s6.2) [5288] [14306,3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s6 ?_ ?_
  · decide +kernel
  refine splice 24 board 12 s6 [14306] [3548,23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s6.1,s7.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 13 (s6.1,s7.2) [3548] [23704,11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s7 ?_ ?_
  · decide +kernel
  refine splice 24 board 14 s7 [23704] [11662,35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s7.1,s8.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 15 (s7.1,s8.2) [11662] [35924,15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s8 ?_ ?_
  · decide +kernel
  refine splice 24 board 16 s8 [35924] [15097,44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s8.1,s9.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 17 (s8.1,s9.2) [15097] [44486,20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s9 ?_ ?_
  · decide +kernel
  refine splice 24 board 18 s9 [44486] [20290,54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s9.1,s10.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 19 (s9.1,s10.2) [20290] [54774,22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s10 ?_ ?_
  · decide +kernel
  refine splice 24 board 20 s10 [54774] [22346,69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s10.1,s11.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 21 (s10.1,s11.2) [22346] [69070,33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s11 ?_ ?_
  · decide +kernel
  refine splice 24 board 22 s11 [69070] [33381,88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s11.1,s12.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 23 (s11.1,s12.2) [33381] [88248,44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s12 ?_ ?_
  · decide +kernel
  refine splice 24 board 24 s12 [88248] [44386,111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s12.1,s13.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 25 (s12.1,s13.2) [44386] [111472,60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s13 ?_ ?_
  · decide +kernel
  refine splice 24 board 26 s13 [111472] [60380,141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s13.1,s14.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 27 (s13.1,s14.2) [60380] [141913,82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s14 ?_ ?_
  · decide +kernel
  refine splice 24 board 28 s14 [141913] [82677,166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s14.1,s15.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 29 (s14.1,s15.2) [82677] [166950,96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s15 ?_ ?_
  · decide +kernel
  refine splice 24 board 30 s15 [166950] [96387,199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s15.1,s16.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 31 (s15.1,s16.2) [96387] [199881,120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s16 ?_ ?_
  · decide +kernel
  refine splice 24 board 32 s16 [199881] [120681,241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s16.1,s17.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 33 (s16.1,s17.2) [120681] [241136,150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s17 ?_ ?_
  · decide +kernel
  refine splice 24 board 34 s17 [241136] [150328,296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s17.1,s18.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 35 (s17.1,s18.2) [150328] [296911,181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s18 ?_ ?_
  · decide +kernel
  refine splice 24 board 36 s18 [296911] [181643,349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s18.1,s19.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 37 (s18.1,s19.2) [181643] [349586,225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s19 ?_ ?_
  · decide +kernel
  refine splice 24 board 38 s19 [349586] [225194,413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s19.1,s20.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 39 (s19.1,s20.2) [225194] [413397,277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s20 ?_ ?_
  · decide +kernel
  refine splice 24 board 40 s20 [413397] [277472,494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s20.1,s21.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 41 (s20.1,s21.2) [277472] [494460,329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s21 ?_ ?_
  · decide +kernel
  refine splice 24 board 42 s21 [494460] [329373,570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s21.1,s22.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 43 (s21.1,s22.2) [329373] [570716,407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s22 ?_ ?_
  · decide +kernel
  refine splice 24 board 44 s22 [570716] [407800,655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s22.1,s23.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 45 (s22.1,s23.2) [407800] [655710,467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s23 ?_ ?_
  · decide +kernel
  refine splice 24 board 46 s23 [655710] [467419,720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s23.1,s24.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 47 (s23.1,s24.2) [467419] [720348,556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s24 ?_ ?_
  · decide +kernel
  refine splice 24 board 48 s24 [720348] [556792,747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s24.1,s25.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 49 (s24.1,s25.2) [556792] [747239,653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s25 ?_ ?_
  · decide +kernel
  refine splice 24 board 50 s25 [747239] [653146,813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s25.1,s26.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 51 (s25.1,s26.2) [653146] [813779,758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s26 ?_ ?_
  · decide +kernel
  refine splice 24 board 52 s26 [813779] [758839,865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s26.1,s27.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 53 (s26.1,s27.2) [758839] [865455,833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s27 ?_ ?_
  · decide +kernel
  refine splice 24 board 54 s27 [865455] [833819,908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s27.1,s28.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 55 (s27.1,s28.2) [833819] [908780,895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s28 ?_ ?_
  · decide +kernel
  refine splice 24 board 56 s28 [908780] [895016,960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s28.1,s29.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 57 (s28.1,s29.2) [895016] [960634,961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s29 ?_ ?_
  · decide +kernel
  refine splice 24 board 58 s29 [960634] [961444,942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s29.1,s30.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 59 (s29.1,s30.2) [961444] [942470,959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s30 ?_ ?_
  · decide +kernel
  refine splice 24 board 60 s30 [942470] [959587,978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s30.1,s31.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 61 (s30.1,s31.2) [959587] [978663,1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s31 ?_ ?_
  · decide +kernel
  refine splice 24 board 62 s31 [978663] [1004824,961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s31.1,s32.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 63 (s31.1,s32.2) [1004824] [961582,1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s32 ?_ ?_
  · decide +kernel
  refine splice 24 board 64 s32 [961582] [1013115,986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s32.1,s33.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 65 (s32.1,s33.2) [1013115] [986875,1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s33 ?_ ?_
  · decide +kernel
  refine splice 24 board 66 s33 [986875] [1054632,960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s33.1,s34.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 67 (s33.1,s34.2) [1054632] [960389,1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s34 ?_ ?_
  · decide +kernel
  refine splice 24 board 68 s34 [960389] [1066991,875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s34.1,s35.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 69 (s34.1,s35.2) [1066991] [875667,1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s35 ?_ ?_
  · decide +kernel
  refine splice 24 board 70 s35 [875667] [1044414,894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s35.1,s36.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 71 (s35.1,s36.2) [1044414] [894580,1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s36 ?_ ?_
  · decide +kernel
  refine splice 24 board 72 s36 [894580] [1081731,842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s36.1,s37.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 73 (s36.1,s37.2) [1081731] [842558,1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s37 ?_ ?_
  · decide +kernel
  refine splice 24 board 74 s37 [842558] [1040388,807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s37.1,s38.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 75 (s37.1,s38.2) [1040388] [807024,1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s38 ?_ ?_
  · decide +kernel
  refine splice 24 board 76 s38 [807024] [1010960,725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s38.1,s39.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 77 (s38.1,s39.2) [1010960] [725091,973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s39 ?_ ?_
  · decide +kernel
  refine splice 24 board 78 s39 [725091] [973984,634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s39.1,s40.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 79 (s39.1,s40.2) [973984] [634392,838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s40 ?_ ?_
  · decide +kernel
  refine splice 24 board 80 s40 [634392] [838036,591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s40.1,s41.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 81 (s40.1,s41.2) [838036] [591875,811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s41 ?_ ?_
  · decide +kernel
  refine splice 24 board 82 s41 [591875] [811960,511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s41.1,s42.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 83 (s41.1,s42.2) [811960] [511742,745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s42 ?_ ?_
  · decide +kernel
  refine splice 24 board 84 s42 [511742] [745127,443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s42.1,s43.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 85 (s42.1,s43.2) [745127] [443711,648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s43 ?_ ?_
  · decide +kernel
  refine splice 24 board 86 s43 [443711] [648596,359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s43.1,s44.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 87 (s43.1,s44.2) [648596] [359637,562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s44 ?_ ?_
  · decide +kernel
  refine splice 24 board 88 s44 [359637] [562036,293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s44.1,s45.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 89 (s44.1,s45.2) [562036] [293162,483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s45 ?_ ?_
  · decide +kernel
  refine splice 24 board 90 s45 [293162] [483562,242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s45.1,s46.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 91 (s45.1,s46.2) [483562] [242657,426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s46 ?_ ?_
  · decide +kernel
  refine splice 24 board 92 s46 [242657] [426017,196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s46.1,s47.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 93 (s46.1,s47.2) [426017] [196575,385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s47 ?_ ?_
  · decide +kernel
  refine splice 24 board 94 s47 [196575] [385858,134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s47.1,s48.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 95 (s47.1,s48.2) [385858] [134357,277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s48 ?_ ?_
  · decide +kernel
  refine splice 24 board 96 s48 [134357] [277509,86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] (s48.1,s49.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 97 (s48.1,s49.2) [277509] [86129,215126,54392,160370,27400,109637,1928,8192,48,154,0] s49 ?_ ?_
  · decide +kernel
  refine splice 24 board 98 s49 [86129] [215126,54392,160370,27400,109637,1928,8192,48,154,0] (s49.1,s50.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 99 (s49.1,s50.2) [215126] [54392,160370,27400,109637,1928,8192,48,154,0] s50 ?_ ?_
  · decide +kernel
  refine splice 24 board 100 s50 [54392] [160370,27400,109637,1928,8192,48,154,0] (s50.1,s51.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 101 (s50.1,s51.2) [160370] [27400,109637,1928,8192,48,154,0] s51 ?_ ?_
  · decide +kernel
  refine splice 24 board 102 s51 [27400] [109637,1928,8192,48,154,0] (s51.1,s52.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 103 (s51.1,s52.2) [109637] [1928,8192,48,154,0] s52 ?_ ?_
  · decide +kernel
  refine splice 24 board 104 s52 [1928] [8192,48,154,0] (s52.1,s53.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 105 (s52.1,s53.2) [8192] [48,154,0] s53 ?_ ?_
  · decide +kernel
  refine splice 24 board 106 s53 [48] [154,0] (s53.1,s54.2) ?_ ?_
  · decide +kernel
  refine splice 24 board 107 (s53.1,s54.2) [154] [0] s54 ?_ ?_
  · decide +kernel
  exact finish 24 board 108 s54 [0] (by decide +kernel)

theorem table24 :
    (List.range 109).map (fun i => A 24 (i+1)) = counts24 := verified24.property

end N24

open N24

def counts23 : List ℕ := [5544,903,13712,6061,15271,291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0]

namespace N23

def w0 : ℕ := eval% Small.eq 23 rx bx

def w1 : ℕ := eval% Small.eq 23 ry by'

def w2 : ℕ := eval% Small.eq 23 wx rx

def w3 : ℕ := eval% Small.eq 23 wy ry

def w4 : ℕ := eval% Small.lt 23 wx rx

def w5 : ℕ := eval% Small.lt 23 wx bx

def w6 : ℕ := eval% Small.lt 23 rx wx

def w7 : ℕ := eval% Small.lt 23 bx wx

def w8 : ℕ := eval% Small.lt 23 wy ry

def w9 : ℕ := eval% Small.lt 23 wy by'

def w10 : ℕ := eval% Small.lt 23 ry wy

def w11 : ℕ := eval% Small.lt 23 by' wy

def w12 : ℕ := eval% Small.near 23 wx bx

def w13 : ℕ := eval% Small.near 23 wy by'

def w14 : ℕ := eval% Small.testOrd 23 bx wx rx

def w15 : ℕ := eval% Small.testOrd 23 by' wy ry

def w16 : ℕ := eval% Small.lt 23 bx by'

def w17 : ℕ := eval% Small.eq 23 bx by'

def w18 : ℕ := eval% Small.lt 23 wx wy

def w19 : ℕ := eval% Small.eq 23 wx wy

def w20 : ℕ := eval% Small.lt 23 ry rx

def w21 : ℕ := eval% basic 23 rx

def w22 : ℕ := eval% basic 23 ry

def w23 : ℕ := eval% basic 23 wx

def w24 : ℕ := eval% basic 23 wy

def w25 : ℕ := eval% basic 23 bx

def w26 : ℕ := eval% basic 23 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 23 (w2 &&& w3), neg 23 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 23 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 23 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 23 board).1

def moveBits : ℕ := eval% black 23 board (neg 23 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 23 board 2 52

def s1 : State := recover 23 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 23 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 23 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 23 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 23 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 23 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 23 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 23 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 23 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 23 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 23 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 23 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 23 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 23 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 23 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 23 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 23 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 23 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 23 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 23 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 23 board mateBits moveBits (states[20]?.getD 0)

def s22 : State := recover 23 board mateBits moveBits (states[21]?.getD 0)

def s23 : State := recover 23 board mateBits moveBits (states[22]?.getD 0)

def s24 : State := recover 23 board mateBits moveBits (states[23]?.getD 0)

def s25 : State := recover 23 board mateBits moveBits (states[24]?.getD 0)

def s26 : State := recover 23 board mateBits moveBits (states[25]?.getD 0)

def s27 : State := recover 23 board mateBits moveBits (states[26]?.getD 0)

def s28 : State := recover 23 board mateBits moveBits (states[27]?.getD 0)

def s29 : State := recover 23 board mateBits moveBits (states[28]?.getD 0)

def s30 : State := recover 23 board mateBits moveBits (states[29]?.getD 0)

def s31 : State := recover 23 board mateBits moveBits (states[30]?.getD 0)

def s32 : State := recover 23 board mateBits moveBits (states[31]?.getD 0)

def s33 : State := recover 23 board mateBits moveBits (states[32]?.getD 0)

def s34 : State := recover 23 board mateBits moveBits (states[33]?.getD 0)

def s35 : State := recover 23 board mateBits moveBits (states[34]?.getD 0)

def s36 : State := recover 23 board mateBits moveBits (states[35]?.getD 0)

def s37 : State := recover 23 board mateBits moveBits (states[36]?.getD 0)

def s38 : State := recover 23 board mateBits moveBits (states[37]?.getD 0)

def s39 : State := recover 23 board mateBits moveBits (states[38]?.getD 0)

def s40 : State := recover 23 board mateBits moveBits (states[39]?.getD 0)

def s41 : State := recover 23 board mateBits moveBits (states[40]?.getD 0)

def s42 : State := recover 23 board mateBits moveBits (states[41]?.getD 0)

def s43 : State := recover 23 board mateBits moveBits (states[42]?.getD 0)

def s44 : State := recover 23 board mateBits moveBits (states[43]?.getD 0)

def s45 : State := recover 23 board mateBits moveBits (states[44]?.getD 0)

def s46 : State := recover 23 board mateBits moveBits (states[45]?.getD 0)

def s47 : State := recover 23 board mateBits moveBits (states[46]?.getD 0)

def s48 : State := recover 23 board mateBits moveBits (states[47]?.getD 0)

def s49 : State := recover 23 board mateBits moveBits (states[48]?.getD 0)

def s50 : State := recover 23 board mateBits moveBits (states[49]?.getD 0)

def s51 : State := recover 23 board mateBits moveBits (states[50]?.getD 0)

def s52 : State := recover 23 board mateBits moveBits (states[51]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified23 :
    {row : List ℕ // (List.range 105).map (fun i => A 23 (i+1)) = row} := by
  refine ⟨counts23, ?_⟩
  have board_eq : masks 23 = board := by
    refine assemble 23 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 23 counts23 ?_
  rw [board_eq]
  refine splice 23 board 0 (seed 23 board) [5544] [903,13712,6061,15271,291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] ((seed 23 board).1,s1.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 1 ((seed 23 board).1,s1.2) [903] [13712,6061,15271,291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s1 ?_ ?_
  · decide +kernel
  refine splice 23 board 2 s1 [13712] [6061,15271,291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s1.1,s2.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 3 (s1.1,s2.2) [6061] [15271,291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s2 ?_ ?_
  · decide +kernel
  refine splice 23 board 4 s2 [15271] [291,1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s2.1,s3.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 5 (s2.1,s3.2) [291] [1528,1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s3 ?_ ?_
  · decide +kernel
  refine splice 23 board 6 s3 [1528] [1338,5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s3.1,s4.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 7 (s3.1,s4.2) [1338] [5617,3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s4 ?_ ?_
  · decide +kernel
  refine splice 23 board 8 s4 [5617] [3824,11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s4.1,s5.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 9 (s4.1,s5.2) [3824] [11002,4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s5 ?_ ?_
  · decide +kernel
  refine splice 23 board 10 s5 [11002] [4858,13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s5.1,s6.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 11 (s5.1,s6.2) [4858] [13098,3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s6 ?_ ?_
  · decide +kernel
  refine splice 23 board 12 s6 [13098] [3313,21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s6.1,s7.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 13 (s6.1,s7.2) [3313] [21668,10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s7 ?_ ?_
  · decide +kernel
  refine splice 23 board 14 s7 [21668] [10722,32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s7.1,s8.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 15 (s7.1,s8.2) [10722] [32828,13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s8 ?_ ?_
  · decide +kernel
  refine splice 23 board 16 s8 [32828] [13897,40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s8.1,s9.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 17 (s8.1,s9.2) [13897] [40662,18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s9 ?_ ?_
  · decide +kernel
  refine splice 23 board 18 s9 [40662] [18650,50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s9.1,s10.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 19 (s9.1,s10.2) [18650] [50054,20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s10 ?_ ?_
  · decide +kernel
  refine splice 23 board 20 s10 [50054] [20595,63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s10.1,s11.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 21 (s10.1,s11.2) [20595] [63125,30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s11 ?_ ?_
  · decide +kernel
  refine splice 23 board 22 s11 [63125] [30718,80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s11.1,s12.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 23 (s11.1,s12.2) [30718] [80614,40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s12 ?_ ?_
  · decide +kernel
  refine splice 23 board 24 s12 [80614] [40842,102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s12.1,s13.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 25 (s12.1,s13.2) [40842] [102322,55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s13 ?_ ?_
  · decide +kernel
  refine splice 23 board 26 s13 [102322] [55556,130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s13.1,s14.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 27 (s13.1,s14.2) [55556] [130871,75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s14 ?_ ?_
  · decide +kernel
  refine splice 23 board 28 s14 [130871] [75951,152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s14.1,s15.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 29 (s14.1,s15.2) [75951] [152437,88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s15 ?_ ?_
  · decide +kernel
  refine splice 23 board 30 s15 [152437] [88613,184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s15.1,s16.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 31 (s15.1,s16.2) [88613] [184356,110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s16 ?_ ?_
  · decide +kernel
  refine splice 23 board 32 s16 [184356] [110486,223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s16.1,s17.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 33 (s16.1,s17.2) [110486] [223876,139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s17 ?_ ?_
  · decide +kernel
  refine splice 23 board 34 s17 [223876] [139083,275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s17.1,s18.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 35 (s17.1,s18.2) [139083] [275390,169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s18 ?_ ?_
  · decide +kernel
  refine splice 23 board 36 s18 [275390] [169987,320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s18.1,s19.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 37 (s18.1,s19.2) [169987] [320777,206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s19 ?_ ?_
  · decide +kernel
  refine splice 23 board 38 s19 [320777] [206225,380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s19.1,s20.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 39 (s19.1,s20.2) [206225] [380277,254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s20 ?_ ?_
  · decide +kernel
  refine splice 23 board 40 s20 [380277] [254150,451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s20.1,s21.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 41 (s20.1,s21.2) [254150] [451870,307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s21 ?_ ?_
  · decide +kernel
  refine splice 23 board 42 s21 [451870] [307182,520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s21.1,s22.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 43 (s21.1,s22.2) [307182] [520964,376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s22 ?_ ?_
  · decide +kernel
  refine splice 23 board 44 s22 [520964] [376584,571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s22.1,s23.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 45 (s22.1,s23.2) [376584] [571501,429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s23 ?_ ?_
  · decide +kernel
  refine splice 23 board 46 s23 [571501] [429105,591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s23.1,s24.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 47 (s23.1,s24.2) [429105] [591554,515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s24 ?_ ?_
  · decide +kernel
  refine splice 23 board 48 s24 [591554] [515649,655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s24.1,s25.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 49 (s24.1,s25.2) [515649] [655152,603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s25 ?_ ?_
  · decide +kernel
  refine splice 23 board 50 s25 [655152] [603346,698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s25.1,s26.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 51 (s25.1,s26.2) [603346] [698115,677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s26 ?_ ?_
  · decide +kernel
  refine splice 23 board 52 s26 [698115] [677379,733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s26.1,s27.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 53 (s26.1,s27.2) [677379] [733508,713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s27 ?_ ?_
  · decide +kernel
  refine splice 23 board 54 s27 [733508] [713153,768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s27.1,s28.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 55 (s27.1,s28.2) [713153] [768732,774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s28 ?_ ?_
  · decide +kernel
  refine splice 23 board 56 s28 [768732] [774625,780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s28.1,s29.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 57 (s28.1,s29.2) [774625] [780509,795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s29 ?_ ?_
  · decide +kernel
  refine splice 23 board 58 s29 [780509] [795074,785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s29.1,s30.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 59 (s29.1,s30.2) [795074] [785056,815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s30 ?_ ?_
  · decide +kernel
  refine splice 23 board 60 s30 [785056] [815296,779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s30.1,s31.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 61 (s30.1,s31.2) [815296] [779996,820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s31 ?_ ?_
  · decide +kernel
  refine splice 23 board 62 s31 [779996] [820808,794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s31.1,s32.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 63 (s31.1,s32.2) [820808] [794361,862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s32 ?_ ?_
  · decide +kernel
  refine splice 23 board 64 s32 [794361] [862615,766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s32.1,s33.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 65 (s32.1,s33.2) [862615] [766900,874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s33 ?_ ?_
  · decide +kernel
  refine splice 23 board 66 s33 [766900] [874413,687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s33.1,s34.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 67 (s33.1,s34.2) [874413] [687944,837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s34 ?_ ?_
  · decide +kernel
  refine splice 23 board 68 s34 [687944] [837591,704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s34.1,s35.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 69 (s34.1,s35.2) [837591] [704477,867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s35 ?_ ?_
  · decide +kernel
  refine splice 23 board 70 s35 [704477] [867777,651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s35.1,s36.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 71 (s35.1,s36.2) [867777] [651513,827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s36 ?_ ?_
  · decide +kernel
  refine splice 23 board 72 s36 [651513] [827283,620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s36.1,s37.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 73 (s36.1,s37.2) [827283] [620795,817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s37 ?_ ?_
  · decide +kernel
  refine splice 23 board 74 s37 [620795] [817278,545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s37.1,s38.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 75 (s37.1,s38.2) [817278] [545592,743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s38 ?_ ?_
  · decide +kernel
  refine splice 23 board 76 s38 [545592] [743254,476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s38.1,s39.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 77 (s38.1,s39.2) [743254] [476423,649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s39 ?_ ?_
  · decide +kernel
  refine splice 23 board 78 s39 [476423] [649364,431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s39.1,s40.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 79 (s39.1,s40.2) [649364] [431264,617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s40 ?_ ?_
  · decide +kernel
  refine splice 23 board 80 s40 [431264] [617001,368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s40.1,s41.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 81 (s40.1,s41.2) [617001] [368734,562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s41 ?_ ?_
  · decide +kernel
  refine splice 23 board 82 s41 [368734] [562865,308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s41.1,s42.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 83 (s41.1,s42.2) [562865] [308013,487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s42 ?_ ?_
  · decide +kernel
  refine splice 23 board 84 s42 [308013] [487956,246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s42.1,s43.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 85 (s42.1,s43.2) [487956] [246058,422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s43 ?_ ?_
  · decide +kernel
  refine splice 23 board 86 s43 [246058] [422708,194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s43.1,s44.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 87 (s43.1,s44.2) [422708] [194382,348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s44 ?_ ?_
  · decide +kernel
  refine splice 23 board 88 s44 [194382] [348261,161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s44.1,s45.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 89 (s44.1,s45.2) [348261] [161388,317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s45 ?_ ?_
  · decide +kernel
  refine splice 23 board 90 s45 [161388] [317431,119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s45.1,s46.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 91 (s45.1,s46.2) [317431] [119380,259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s46 ?_ ?_
  · decide +kernel
  refine splice 23 board 92 s46 [119380] [259637,73764,191358,28338,91598,5752,20807,848,3689,27,101,0] (s46.1,s47.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 93 (s46.1,s47.2) [259637] [73764,191358,28338,91598,5752,20807,848,3689,27,101,0] s47 ?_ ?_
  · decide +kernel
  refine splice 23 board 94 s47 [73764] [191358,28338,91598,5752,20807,848,3689,27,101,0] (s47.1,s48.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 95 (s47.1,s48.2) [191358] [28338,91598,5752,20807,848,3689,27,101,0] s48 ?_ ?_
  · decide +kernel
  refine splice 23 board 96 s48 [28338] [91598,5752,20807,848,3689,27,101,0] (s48.1,s49.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 97 (s48.1,s49.2) [91598] [5752,20807,848,3689,27,101,0] s49 ?_ ?_
  · decide +kernel
  refine splice 23 board 98 s49 [5752] [20807,848,3689,27,101,0] (s49.1,s50.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 99 (s49.1,s50.2) [20807] [848,3689,27,101,0] s50 ?_ ?_
  · decide +kernel
  refine splice 23 board 100 s50 [848] [3689,27,101,0] (s50.1,s51.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 101 (s50.1,s51.2) [3689] [27,101,0] s51 ?_ ?_
  · decide +kernel
  refine splice 23 board 102 s51 [27] [101,0] (s51.1,s52.2) ?_ ?_
  · decide +kernel
  refine splice 23 board 103 (s51.1,s52.2) [101] [0] s52 ?_ ?_
  · decide +kernel
  exact finish 23 board 104 s52 [0] (by decide +kernel)

theorem table23 :
    (List.range 105).map (fun i => A 23 (i+1)) = counts23 := verified23.property

end N23

open N23

def counts22 : List ℕ := [4830,820,12039,5293,13245,277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0]

namespace N22

def w0 : ℕ := eval% Small.eq 22 rx bx

def w1 : ℕ := eval% Small.eq 22 ry by'

def w2 : ℕ := eval% Small.eq 22 wx rx

def w3 : ℕ := eval% Small.eq 22 wy ry

def w4 : ℕ := eval% Small.lt 22 wx rx

def w5 : ℕ := eval% Small.lt 22 wx bx

def w6 : ℕ := eval% Small.lt 22 rx wx

def w7 : ℕ := eval% Small.lt 22 bx wx

def w8 : ℕ := eval% Small.lt 22 wy ry

def w9 : ℕ := eval% Small.lt 22 wy by'

def w10 : ℕ := eval% Small.lt 22 ry wy

def w11 : ℕ := eval% Small.lt 22 by' wy

def w12 : ℕ := eval% Small.near 22 wx bx

def w13 : ℕ := eval% Small.near 22 wy by'

def w14 : ℕ := eval% Small.testOrd 22 bx wx rx

def w15 : ℕ := eval% Small.testOrd 22 by' wy ry

def w16 : ℕ := eval% Small.lt 22 bx by'

def w17 : ℕ := eval% Small.eq 22 bx by'

def w18 : ℕ := eval% Small.lt 22 wx wy

def w19 : ℕ := eval% Small.eq 22 wx wy

def w20 : ℕ := eval% Small.lt 22 ry rx

def w21 : ℕ := eval% basic 22 rx

def w22 : ℕ := eval% basic 22 ry

def w23 : ℕ := eval% basic 22 wx

def w24 : ℕ := eval% basic 22 wy

def w25 : ℕ := eval% basic 22 bx

def w26 : ℕ := eval% basic 22 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 22 (w2 &&& w3), neg 22 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 22 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 22 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 22 board).1

def moveBits : ℕ := eval% black 22 board (neg 22 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 22 board 2 49

def s1 : State := recover 22 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 22 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 22 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 22 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 22 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 22 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 22 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 22 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 22 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 22 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 22 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 22 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 22 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 22 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 22 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 22 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 22 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 22 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 22 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 22 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 22 board mateBits moveBits (states[20]?.getD 0)

def s22 : State := recover 22 board mateBits moveBits (states[21]?.getD 0)

def s23 : State := recover 22 board mateBits moveBits (states[22]?.getD 0)

def s24 : State := recover 22 board mateBits moveBits (states[23]?.getD 0)

def s25 : State := recover 22 board mateBits moveBits (states[24]?.getD 0)

def s26 : State := recover 22 board mateBits moveBits (states[25]?.getD 0)

def s27 : State := recover 22 board mateBits moveBits (states[26]?.getD 0)

def s28 : State := recover 22 board mateBits moveBits (states[27]?.getD 0)

def s29 : State := recover 22 board mateBits moveBits (states[28]?.getD 0)

def s30 : State := recover 22 board mateBits moveBits (states[29]?.getD 0)

def s31 : State := recover 22 board mateBits moveBits (states[30]?.getD 0)

def s32 : State := recover 22 board mateBits moveBits (states[31]?.getD 0)

def s33 : State := recover 22 board mateBits moveBits (states[32]?.getD 0)

def s34 : State := recover 22 board mateBits moveBits (states[33]?.getD 0)

def s35 : State := recover 22 board mateBits moveBits (states[34]?.getD 0)

def s36 : State := recover 22 board mateBits moveBits (states[35]?.getD 0)

def s37 : State := recover 22 board mateBits moveBits (states[36]?.getD 0)

def s38 : State := recover 22 board mateBits moveBits (states[37]?.getD 0)

def s39 : State := recover 22 board mateBits moveBits (states[38]?.getD 0)

def s40 : State := recover 22 board mateBits moveBits (states[39]?.getD 0)

def s41 : State := recover 22 board mateBits moveBits (states[40]?.getD 0)

def s42 : State := recover 22 board mateBits moveBits (states[41]?.getD 0)

def s43 : State := recover 22 board mateBits moveBits (states[42]?.getD 0)

def s44 : State := recover 22 board mateBits moveBits (states[43]?.getD 0)

def s45 : State := recover 22 board mateBits moveBits (states[44]?.getD 0)

def s46 : State := recover 22 board mateBits moveBits (states[45]?.getD 0)

def s47 : State := recover 22 board mateBits moveBits (states[46]?.getD 0)

def s48 : State := recover 22 board mateBits moveBits (states[47]?.getD 0)

def s49 : State := recover 22 board mateBits moveBits (states[48]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified22 :
    {row : List ℕ // (List.range 99).map (fun i => A 22 (i+1)) = row} := by
  refine ⟨counts22, ?_⟩
  have board_eq : masks 22 = board := by
    refine assemble 22 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 22 counts22 ?_
  rw [board_eq]
  refine splice 22 board 0 (seed 22 board) [4830] [820,12039,5293,13245,277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] ((seed 22 board).1,s1.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 1 ((seed 22 board).1,s1.2) [820] [12039,5293,13245,277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s1 ?_ ?_
  · decide +kernel
  refine splice 22 board 2 s1 [12039] [5293,13245,277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s1.1,s2.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 3 (s1.1,s2.2) [5293] [13245,277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s2 ?_ ?_
  · decide +kernel
  refine splice 22 board 4 s2 [13245] [277,1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s2.1,s3.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 5 (s2.1,s3.2) [277] [1414,1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s3 ?_ ?_
  · decide +kernel
  refine splice 22 board 6 s3 [1414] [1234,5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s3.1,s4.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 7 (s3.1,s4.2) [1234] [5129,3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s4 ?_ ?_
  · decide +kernel
  refine splice 22 board 8 s4 [5129] [3502,10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s4.1,s5.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 9 (s4.1,s5.2) [3502] [10026,4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s5 ?_ ?_
  · decide +kernel
  refine splice 22 board 10 s5 [10026] [4446,11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s5.1,s6.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 11 (s5.1,s6.2) [4446] [11943,3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s6 ?_ ?_
  · decide +kernel
  refine splice 22 board 12 s6 [11943] [3085,19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s6.1,s7.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 13 (s6.1,s7.2) [3085] [19723,9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s7 ?_ ?_
  · decide +kernel
  refine splice 22 board 14 s7 [19723] [9821,29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s7.1,s8.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 15 (s7.1,s8.2) [9821] [29871,12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s8 ?_ ?_
  · decide +kernel
  refine splice 22 board 16 s8 [29871] [12746,37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s8.1,s9.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 17 (s8.1,s9.2) [12746] [37009,17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s9 ?_ ?_
  · decide +kernel
  refine splice 22 board 18 s9 [37009] [17078,45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s9.1,s10.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 19 (s9.1,s10.2) [17078] [45546,18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s10 ?_ ?_
  · decide +kernel
  refine splice 22 board 20 s10 [45546] [18914,57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s10.1,s11.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 21 (s10.1,s11.2) [18914] [57446,28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s11 ?_ ?_
  · decide +kernel
  refine splice 22 board 22 s11 [57446] [28165,73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s11.1,s12.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 23 (s11.1,s12.2) [28165] [73327,37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s12 ?_ ?_
  · decide +kernel
  refine splice 22 board 24 s12 [73327] [37458,93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s12.1,s13.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 25 (s12.1,s13.2) [37458] [93984,51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s13 ?_ ?_
  · decide +kernel
  refine splice 22 board 26 s13 [93984] [51315,119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s13.1,s14.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 27 (s13.1,s14.2) [51315] [119448,69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s14 ?_ ?_
  · decide +kernel
  refine splice 22 board 28 s14 [119448] [69330,140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s14.1,s15.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 29 (s14.1,s15.2) [69330] [140272,81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s15 ?_ ?_
  · decide +kernel
  refine splice 22 board 30 s15 [140272] [81506,170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s15.1,s16.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 31 (s15.1,s16.2) [81506] [170796,100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s16 ?_ ?_
  · decide +kernel
  refine splice 22 board 32 s16 [170796] [100850,208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s16.1,s17.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 33 (s16.1,s17.2) [100850] [208893,128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s17 ?_ ?_
  · decide +kernel
  refine splice 22 board 34 s17 [208893] [128532,256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s17.1,s18.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 35 (s17.1,s18.2) [128532] [256141,160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s18 ?_ ?_
  · decide +kernel
  refine splice 22 board 36 s18 [256141] [160898,298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s18.1,s19.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 37 (s18.1,s19.2) [160898] [298422,193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s19 ?_ ?_
  · decide +kernel
  refine splice 22 board 38 s19 [298422] [193697,354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s19.1,s20.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 39 (s19.1,s20.2) [193697] [354218,239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s20 ?_ ?_
  · decide +kernel
  refine splice 22 board 40 s20 [354218] [239731,421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s20.1,s21.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 41 (s20.1,s21.2) [239731] [421572,291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s21 ?_ ?_
  · decide +kernel
  refine splice 22 board 42 s21 [421572] [291988,460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s21.1,s22.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 43 (s21.1,s22.2) [291988] [460681,347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s22 ?_ ?_
  · decide +kernel
  refine splice 22 board 44 s22 [460681] [347511,468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s22.1,s23.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 45 (s22.1,s23.2) [347511] [468733,401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s23 ?_ ?_
  · decide +kernel
  refine splice 22 board 46 s23 [468733] [401884,523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s23.1,s24.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 47 (s23.1,s24.2) [401884] [523528,485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s24 ?_ ?_
  · decide +kernel
  refine splice 22 board 48 s24 [523528] [485060,564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s24.1,s25.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 49 (s24.1,s25.2) [485060] [564396,541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s25 ?_ ?_
  · decide +kernel
  refine splice 22 board 50 s25 [564396] [541524,588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s25.1,s26.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 51 (s25.1,s26.2) [541524] [588794,580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s26 ?_ ?_
  · decide +kernel
  refine splice 22 board 52 s26 [588794] [580213,616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s26.1,s27.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 53 (s26.1,s27.2) [580213] [616928,620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s27 ?_ ?_
  · decide +kernel
  refine splice 22 board 54 s27 [616928] [620427,622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s27.1,s28.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 55 (s27.1,s28.2) [620427] [622928,640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s28 ?_ ?_
  · decide +kernel
  refine splice 22 board 56 s28 [622928] [640158,629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s28.1,s29.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 57 (s28.1,s29.2) [640158] [629229,655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s29 ?_ ?_
  · decide +kernel
  refine splice 22 board 58 s29 [629229] [655125,615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s29.1,s30.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 59 (s29.1,s30.2) [655125] [615512,657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s30 ?_ ?_
  · decide +kernel
  refine splice 22 board 60 s30 [615512] [657277,627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s30.1,s31.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 61 (s30.1,s31.2) [657277] [627425,688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s31 ?_ ?_
  · decide +kernel
  refine splice 22 board 62 s31 [627425] [688247,565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s31.1,s32.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 63 (s31.1,s32.2) [688247] [565833,704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s32 ?_ ?_
  · decide +kernel
  refine splice 22 board 64 s32 [565833] [704805,543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s32.1,s33.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 65 (s32.1,s33.2) [704805] [543512,670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s33 ?_ ?_
  · decide +kernel
  refine splice 22 board 66 s33 [543512] [670333,550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s33.1,s34.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 67 (s33.1,s34.2) [670333] [550441,686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s34 ?_ ?_
  · decide +kernel
  refine splice 22 board 68 s34 [550441] [686346,508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s34.1,s35.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 69 (s34.1,s35.2) [686346] [508672,649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s35 ?_ ?_
  · decide +kernel
  refine splice 22 board 70 s35 [508672] [649719,455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s35.1,s36.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 71 (s35.1,s36.2) [649719] [455864,612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s36 ?_ ?_
  · decide +kernel
  refine splice 22 board 72 s36 [455864] [612548,394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s36.1,s37.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 73 (s36.1,s37.2) [612548] [394277,562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s37 ?_ ?_
  · decide +kernel
  refine splice 22 board 74 s37 [394277] [562458,355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s37.1,s38.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 75 (s37.1,s38.2) [562458] [355793,505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s38 ?_ ?_
  · decide +kernel
  refine splice 22 board 76 s38 [355793] [505151,320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s38.1,s39.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 77 (s38.1,s39.2) [505151] [320395,491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s39 ?_ ?_
  · decide +kernel
  refine splice 22 board 78 s39 [320395] [491214,251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s39.1,s40.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 79 (s39.1,s40.2) [491214] [251435,407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s40 ?_ ?_
  · decide +kernel
  refine splice 22 board 80 s40 [251435] [407368,212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s40.1,s41.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 81 (s40.1,s41.2) [407368] [212754,355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s41 ?_ ?_
  · decide +kernel
  refine splice 22 board 82 s41 [212754] [355434,160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s41.1,s42.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 83 (s41.1,s42.2) [355434] [160643,300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s42 ?_ ?_
  · decide +kernel
  refine splice 22 board 84 s42 [160643] [300594,105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s42.1,s43.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 85 (s42.1,s43.2) [300594] [105134,216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s43 ?_ ?_
  · decide +kernel
  refine splice 22 board 86 s43 [105134] [216236,73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] (s43.1,s44.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 87 (s43.1,s44.2) [216236] [73770,179079,48766,135344,24011,89543,3042,11398,50,175,0] s44 ?_ ?_
  · decide +kernel
  refine splice 22 board 88 s44 [73770] [179079,48766,135344,24011,89543,3042,11398,50,175,0] (s44.1,s45.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 89 (s44.1,s45.2) [179079] [48766,135344,24011,89543,3042,11398,50,175,0] s45 ?_ ?_
  · decide +kernel
  refine splice 22 board 90 s45 [48766] [135344,24011,89543,3042,11398,50,175,0] (s45.1,s46.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 91 (s45.1,s46.2) [135344] [24011,89543,3042,11398,50,175,0] s46 ?_ ?_
  · decide +kernel
  refine splice 22 board 92 s46 [24011] [89543,3042,11398,50,175,0] (s46.1,s47.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 93 (s46.1,s47.2) [89543] [3042,11398,50,175,0] s47 ?_ ?_
  · decide +kernel
  refine splice 22 board 94 s47 [3042] [11398,50,175,0] (s47.1,s48.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 95 (s47.1,s48.2) [11398] [50,175,0] s48 ?_ ?_
  · decide +kernel
  refine splice 22 board 96 s48 [50] [175,0] (s48.1,s49.2) ?_ ?_
  · decide +kernel
  refine splice 22 board 97 (s48.1,s49.2) [175] [0] s49 ?_ ?_
  · decide +kernel
  exact finish 22 board 98 s49 [0] (by decide +kernel)

theorem table22 :
    (List.range 99).map (fun i => A 22 (i+1)) = counts22 := verified22.property

end N22

open N22

def counts21 : List ℕ := [4180,741,10506,4610,11441,263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0]

namespace N21

def w0 : ℕ := eval% Small.eq 21 rx bx

def w1 : ℕ := eval% Small.eq 21 ry by'

def w2 : ℕ := eval% Small.eq 21 wx rx

def w3 : ℕ := eval% Small.eq 21 wy ry

def w4 : ℕ := eval% Small.lt 21 wx rx

def w5 : ℕ := eval% Small.lt 21 wx bx

def w6 : ℕ := eval% Small.lt 21 rx wx

def w7 : ℕ := eval% Small.lt 21 bx wx

def w8 : ℕ := eval% Small.lt 21 wy ry

def w9 : ℕ := eval% Small.lt 21 wy by'

def w10 : ℕ := eval% Small.lt 21 ry wy

def w11 : ℕ := eval% Small.lt 21 by' wy

def w12 : ℕ := eval% Small.near 21 wx bx

def w13 : ℕ := eval% Small.near 21 wy by'

def w14 : ℕ := eval% Small.testOrd 21 bx wx rx

def w15 : ℕ := eval% Small.testOrd 21 by' wy ry

def w16 : ℕ := eval% Small.lt 21 bx by'

def w17 : ℕ := eval% Small.eq 21 bx by'

def w18 : ℕ := eval% Small.lt 21 wx wy

def w19 : ℕ := eval% Small.eq 21 wx wy

def w20 : ℕ := eval% Small.lt 21 ry rx

def w21 : ℕ := eval% basic 21 rx

def w22 : ℕ := eval% basic 21 ry

def w23 : ℕ := eval% basic 21 wx

def w24 : ℕ := eval% basic 21 wy

def w25 : ℕ := eval% basic 21 bx

def w26 : ℕ := eval% basic 21 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 21 (w2 &&& w3), neg 21 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 21 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 21 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 21 board).1

def moveBits : ℕ := eval% black 21 board (neg 21 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 21 board 2 47

def s1 : State := recover 21 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 21 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 21 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 21 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 21 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 21 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 21 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 21 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 21 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 21 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 21 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 21 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 21 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 21 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 21 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 21 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 21 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 21 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 21 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 21 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 21 board mateBits moveBits (states[20]?.getD 0)

def s22 : State := recover 21 board mateBits moveBits (states[21]?.getD 0)

def s23 : State := recover 21 board mateBits moveBits (states[22]?.getD 0)

def s24 : State := recover 21 board mateBits moveBits (states[23]?.getD 0)

def s25 : State := recover 21 board mateBits moveBits (states[24]?.getD 0)

def s26 : State := recover 21 board mateBits moveBits (states[25]?.getD 0)

def s27 : State := recover 21 board mateBits moveBits (states[26]?.getD 0)

def s28 : State := recover 21 board mateBits moveBits (states[27]?.getD 0)

def s29 : State := recover 21 board mateBits moveBits (states[28]?.getD 0)

def s30 : State := recover 21 board mateBits moveBits (states[29]?.getD 0)

def s31 : State := recover 21 board mateBits moveBits (states[30]?.getD 0)

def s32 : State := recover 21 board mateBits moveBits (states[31]?.getD 0)

def s33 : State := recover 21 board mateBits moveBits (states[32]?.getD 0)

def s34 : State := recover 21 board mateBits moveBits (states[33]?.getD 0)

def s35 : State := recover 21 board mateBits moveBits (states[34]?.getD 0)

def s36 : State := recover 21 board mateBits moveBits (states[35]?.getD 0)

def s37 : State := recover 21 board mateBits moveBits (states[36]?.getD 0)

def s38 : State := recover 21 board mateBits moveBits (states[37]?.getD 0)

def s39 : State := recover 21 board mateBits moveBits (states[38]?.getD 0)

def s40 : State := recover 21 board mateBits moveBits (states[39]?.getD 0)

def s41 : State := recover 21 board mateBits moveBits (states[40]?.getD 0)

def s42 : State := recover 21 board mateBits moveBits (states[41]?.getD 0)

def s43 : State := recover 21 board mateBits moveBits (states[42]?.getD 0)

def s44 : State := recover 21 board mateBits moveBits (states[43]?.getD 0)

def s45 : State := recover 21 board mateBits moveBits (states[44]?.getD 0)

def s46 : State := recover 21 board mateBits moveBits (states[45]?.getD 0)

def s47 : State := recover 21 board mateBits moveBits (states[46]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified21 :
    {row : List ℕ // (List.range 95).map (fun i => A 21 (i+1)) = row} := by
  refine ⟨counts21, ?_⟩
  have board_eq : masks 21 = board := by
    refine assemble 21 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 21 counts21 ?_
  rw [board_eq]
  refine splice 21 board 0 (seed 21 board) [4180] [741,10506,4610,11441,263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] ((seed 21 board).1,s1.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 1 ((seed 21 board).1,s1.2) [741] [10506,4610,11441,263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s1 ?_ ?_
  · decide +kernel
  refine splice 21 board 2 s1 [10506] [4610,11441,263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s1.1,s2.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 3 (s1.1,s2.2) [4610] [11441,263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s2 ?_ ?_
  · decide +kernel
  refine splice 21 board 4 s2 [11441] [263,1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s2.1,s3.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 5 (s2.1,s3.2) [263] [1304,1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s3 ?_ ?_
  · decide +kernel
  refine splice 21 board 6 s3 [1304] [1134,4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s3.1,s4.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 7 (s3.1,s4.2) [1134] [4663,3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s4 ?_ ?_
  · decide +kernel
  refine splice 21 board 8 s4 [4663] [3194,9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s4.1,s5.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 9 (s4.1,s5.2) [3194] [9095,4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s5 ?_ ?_
  · decide +kernel
  refine splice 21 board 10 s5 [9095] [4052,10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s5.1,s6.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 11 (s5.1,s6.2) [4052] [10841,2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s6 ?_ ?_
  · decide +kernel
  refine splice 21 board 12 s6 [10841] [2864,17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s6.1,s7.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 13 (s6.1,s7.2) [2864] [17869,8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s7 ?_ ?_
  · decide +kernel
  refine splice 21 board 14 s7 [17869] [8959,27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s7.1,s8.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 15 (s7.1,s8.2) [8959] [27053,11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s8 ?_ ?_
  · decide +kernel
  refine splice 21 board 16 s8 [27053] [11644,33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s8.1,s9.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 17 (s8.1,s9.2) [11644] [33527,15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s9 ?_ ?_
  · decide +kernel
  refine splice 21 board 18 s9 [33527] [15574,41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s9.1,s10.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 19 (s9.1,s10.2) [15574] [41250,17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s10 ?_ ?_
  · decide +kernel
  refine splice 21 board 20 s10 [41250] [17312,52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s10.1,s11.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 21 (s10.1,s11.2) [17312] [52040,25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s11 ?_ ?_
  · decide +kernel
  refine splice 21 board 22 s11 [52040] [25758,66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s11.1,s12.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 23 (s11.1,s12.2) [25758] [66762,34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s12 ?_ ?_
  · decide +kernel
  refine splice 21 board 24 s12 [66762] [34213,86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s12.1,s13.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 25 (s12.1,s13.2) [34213] [86112,46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s13 ?_ ?_
  · decide +kernel
  refine splice 21 board 26 s13 [86112] [46888,108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s13.1,s14.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 27 (s13.1,s14.2) [46888] [108010,63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s14 ?_ ?_
  · decide +kernel
  refine splice 21 board 28 s14 [108010] [63166,128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s14.1,s15.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 29 (s14.1,s15.2) [63166] [128316,74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s15 ?_ ?_
  · decide +kernel
  refine splice 21 board 30 s15 [128316] [74008,157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s15.1,s16.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 31 (s15.1,s16.2) [74008] [157378,92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s16 ?_ ?_
  · decide +kernel
  refine splice 21 board 32 s16 [157378] [92706,191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s16.1,s17.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 33 (s16.1,s17.2) [92706] [191974,119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s17 ?_ ?_
  · decide +kernel
  refine splice 21 board 34 s17 [191974] [119723,232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s17.1,s18.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 35 (s17.1,s18.2) [119723] [232293,146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s18 ?_ ?_
  · decide +kernel
  refine splice 21 board 36 s18 [232293] [146031,268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s18.1,s19.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 37 (s18.1,s19.2) [146031] [268820,175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s19 ?_ ?_
  · decide +kernel
  refine splice 21 board 38 s19 [268820] [175388,321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s19.1,s20.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 39 (s19.1,s20.2) [175388] [321752,221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s20 ?_ ?_
  · decide +kernel
  refine splice 21 board 40 s20 [321752] [221493,361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s20.1,s21.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 41 (s20.1,s21.2) [221493] [361560,265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s21 ?_ ?_
  · decide +kernel
  refine splice 21 board 42 s21 [361560] [265600,369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s21.1,s22.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 43 (s21.1,s22.2) [265600] [369937,318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s22 ?_ ?_
  · decide +kernel
  refine splice 21 board 44 s22 [369937] [318218,404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s22.1,s23.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 45 (s22.1,s23.2) [318218] [404770,367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s23 ?_ ?_
  · decide +kernel
  refine splice 21 board 46 s23 [404770] [367908,443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s23.1,s24.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 47 (s23.1,s24.2) [367908] [443245,428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s24 ?_ ?_
  · decide +kernel
  refine splice 21 board 48 s24 [443245] [428018,470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s24.1,s25.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 49 (s24.1,s25.2) [428018] [470387,460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s25 ?_ ?_
  · decide +kernel
  refine splice 21 board 50 s25 [470387] [460188,486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s25.1,s26.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 51 (s25.1,s26.2) [460188] [486831,495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s26 ?_ ?_
  · decide +kernel
  refine splice 21 board 52 s26 [486831] [495373,493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s26.1,s27.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 53 (s26.1,s27.2) [495373] [493474,506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s27 ?_ ?_
  · decide +kernel
  refine splice 21 board 54 s27 [493474] [506009,508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s27.1,s28.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 55 (s27.1,s28.2) [506009] [508654,537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s28 ?_ ?_
  · decide +kernel
  refine splice 21 board 56 s28 [508654] [537518,486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s28.1,s29.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 57 (s28.1,s29.2) [537518] [486431,521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s29 ?_ ?_
  · decide +kernel
  refine splice 21 board 58 s29 [486431] [521228,488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s29.1,s30.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 59 (s29.1,s30.2) [521228] [488944,548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s30 ?_ ?_
  · decide +kernel
  refine splice 21 board 60 s30 [488944] [548388,439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s30.1,s31.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 61 (s30.1,s31.2) [548388] [439860,560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s31 ?_ ?_
  · decide +kernel
  refine splice 21 board 62 s31 [439860] [560137,426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s31.1,s32.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 63 (s31.1,s32.2) [560137] [426986,540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s32 ?_ ?_
  · decide +kernel
  refine splice 21 board 64 s32 [426986] [540011,415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s32.1,s33.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 65 (s32.1,s33.2) [540011] [415341,534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s33 ?_ ?_
  · decide +kernel
  refine splice 21 board 66 s33 [415341] [534863,369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s33.1,s34.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 67 (s33.1,s34.2) [534863] [369654,494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s34 ?_ ?_
  · decide +kernel
  refine splice 21 board 68 s34 [369654] [494155,338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s34.1,s35.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 69 (s34.1,s35.2) [494155] [338677,471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s35 ?_ ?_
  · decide +kernel
  refine splice 21 board 70 s35 [338677] [471076,285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s35.1,s36.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 71 (s35.1,s36.2) [471076] [285315,432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s36 ?_ ?_
  · decide +kernel
  refine splice 21 board 72 s36 [285315] [432693,237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s36.1,s37.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 73 (s36.1,s37.2) [432693] [237745,363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s37 ?_ ?_
  · decide +kernel
  refine splice 21 board 74 s37 [237745] [363134,222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s37.1,s38.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 75 (s37.1,s38.2) [363134] [222783,362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s38 ?_ ?_
  · decide +kernel
  refine splice 21 board 76 s38 [222783] [362932,173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s38.1,s39.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 77 (s38.1,s39.2) [362932] [173182,309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s39 ?_ ?_
  · decide +kernel
  refine splice 21 board 78 s39 [173182] [309286,131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s39.1,s40.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 79 (s39.1,s40.2) [309286] [131599,246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s40 ?_ ?_
  · decide +kernel
  refine splice 21 board 80 s40 [131599] [246352,94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s40.1,s41.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 81 (s40.1,s41.2) [246352] [94826,202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s41 ?_ ?_
  · decide +kernel
  refine splice 21 board 82 s41 [94826] [202644,60086,154068,28750,83696,5453,18626,792,3299,27,101,0] (s41.1,s42.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 83 (s41.1,s42.2) [202644] [60086,154068,28750,83696,5453,18626,792,3299,27,101,0] s42 ?_ ?_
  · decide +kernel
  refine splice 21 board 84 s42 [60086] [154068,28750,83696,5453,18626,792,3299,27,101,0] (s42.1,s43.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 85 (s42.1,s43.2) [154068] [28750,83696,5453,18626,792,3299,27,101,0] s43 ?_ ?_
  · decide +kernel
  refine splice 21 board 86 s43 [28750] [83696,5453,18626,792,3299,27,101,0] (s43.1,s44.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 87 (s43.1,s44.2) [83696] [5453,18626,792,3299,27,101,0] s44 ?_ ?_
  · decide +kernel
  refine splice 21 board 88 s44 [5453] [18626,792,3299,27,101,0] (s44.1,s45.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 89 (s44.1,s45.2) [18626] [792,3299,27,101,0] s45 ?_ ?_
  · decide +kernel
  refine splice 21 board 90 s45 [792] [3299,27,101,0] (s45.1,s46.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 91 (s45.1,s46.2) [3299] [27,101,0] s46 ?_ ?_
  · decide +kernel
  refine splice 21 board 92 s46 [27] [101,0] (s46.1,s47.2) ?_ ?_
  · decide +kernel
  refine splice 21 board 93 (s46.1,s47.2) [101] [0] s47 ?_ ?_
  · decide +kernel
  exact finish 21 board 94 s47 [0] (by decide +kernel)

theorem table21 :
    (List.range 95).map (fun i => A 21 (i+1)) = counts21 := verified21.property

end N21

open N21

def counts20 : List ℕ := [3591,666,9107,3972,9778,249,1198,1038,4219,2900,8209,3676,9792,2650,16106,8136,24374,10591,30216,14138,37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0]

namespace N20

def w0 : ℕ := eval% Small.eq 20 rx bx

def w1 : ℕ := eval% Small.eq 20 ry by'

def w2 : ℕ := eval% Small.eq 20 wx rx

def w3 : ℕ := eval% Small.eq 20 wy ry

def w4 : ℕ := eval% Small.lt 20 wx rx

def w5 : ℕ := eval% Small.lt 20 wx bx

def w6 : ℕ := eval% Small.lt 20 rx wx

def w7 : ℕ := eval% Small.lt 20 bx wx

def w8 : ℕ := eval% Small.lt 20 wy ry

def w9 : ℕ := eval% Small.lt 20 wy by'

def w10 : ℕ := eval% Small.lt 20 ry wy

def w11 : ℕ := eval% Small.lt 20 by' wy

def w12 : ℕ := eval% Small.near 20 wx bx

def w13 : ℕ := eval% Small.near 20 wy by'

def w14 : ℕ := eval% Small.testOrd 20 bx wx rx

def w15 : ℕ := eval% Small.testOrd 20 by' wy ry

def w16 : ℕ := eval% Small.lt 20 bx by'

def w17 : ℕ := eval% Small.eq 20 bx by'

def w18 : ℕ := eval% Small.lt 20 wx wy

def w19 : ℕ := eval% Small.eq 20 wx wy

def w20 : ℕ := eval% Small.lt 20 ry rx

def w21 : ℕ := eval% basic 20 rx

def w22 : ℕ := eval% basic 20 ry

def w23 : ℕ := eval% basic 20 wx

def w24 : ℕ := eval% basic 20 wy

def w25 : ℕ := eval% basic 20 bx

def w26 : ℕ := eval% basic 20 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 20 (w2 &&& w3), neg 20 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 20 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 20 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 20 board).1

def moveBits : ℕ := eval% black 20 board (neg 20 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 20 board 4 22

def s1 : State := recover 20 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 20 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 20 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 20 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 20 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 20 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 20 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 20 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 20 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 20 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 20 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 20 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 20 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 20 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 20 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 20 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 20 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 20 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 20 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 20 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 20 board mateBits moveBits (states[20]?.getD 0)

def s22 : State := recover 20 board mateBits moveBits (states[21]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified20 :
    {row : List ℕ // (List.range 89).map (fun i => A 20 (i+1)) = row} := by
  refine ⟨counts20, ?_⟩
  have board_eq : masks 20 = board := by
    refine assemble 20 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 20 counts20 ?_
  rw [board_eq]
  refine splice 20 board 0 (seed 20 board) [3591,666,9107,3972] [9778,249,1198,1038,4219,2900,8209,3676,9792,2650,16106,8136,24374,10591,30216,14138,37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s1 ?_ ?_
  · decide +kernel
  refine splice 20 board 4 s1 [9778,249,1198,1038] [4219,2900,8209,3676,9792,2650,16106,8136,24374,10591,30216,14138,37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s2 ?_ ?_
  · decide +kernel
  refine splice 20 board 8 s2 [4219,2900,8209,3676] [9792,2650,16106,8136,24374,10591,30216,14138,37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s3 ?_ ?_
  · decide +kernel
  refine splice 20 board 12 s3 [9792,2650,16106,8136] [24374,10591,30216,14138,37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s4 ?_ ?_
  · decide +kernel
  refine splice 20 board 16 s4 [24374,10591,30216,14138] [37166,15781,46902,23468,60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s5 ?_ ?_
  · decide +kernel
  refine splice 20 board 20 s5 [37166,15781,46902,23468] [60849,31426,77967,42546,98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s6 ?_ ?_
  · decide +kernel
  refine splice 20 board 24 s6 [60849,31426,77967,42546] [98621,57574,118016,66945,145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s7 ?_ ?_
  · decide +kernel
  refine splice 20 board 28 s7 [98621,57574,118016,66945] [145048,85057,178059,113271,213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s8 ?_ ?_
  · decide +kernel
  refine splice 20 board 32 s8 [145048,85057,178059,113271] [213569,136037,247842,163482,284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s9 ?_ ?_
  · decide +kernel
  refine splice 20 board 36 s9 [213569,136037,247842,163482] [284120,208787,288679,242864,319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s10 ?_ ?_
  · decide +kernel
  refine splice 20 board 40 s10 [284120,208787,288679,242864] [319818,294164,343997,327384,369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s11 ?_ ?_
  · decide +kernel
  refine splice 20 board 44 s11 [319818,294164,343997,327384] [369391,365363,382972,388034,385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s12 ?_ ?_
  · decide +kernel
  refine splice 20 board 48 s12 [369391,365363,382972,388034] [385638,402150,397307,421791,373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s13 ?_ ?_
  · decide +kernel
  refine splice 20 board 52 s13 [385638,402150,397307,421791] [373363,409568,346167,428650,345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s14 ?_ ?_
  · decide +kernel
  refine splice 20 board 56 s14 [373363,409568,346167,428650] [345503,448518,337107,434015,314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s15 ?_ ?_
  · decide +kernel
  refine splice 20 board 60 s15 [345503,448518,337107,434015] [314632,412295,264933,373309,238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s16 ?_ ?_
  · decide +kernel
  refine splice 20 board 64 s16 [314632,412295,264933,373309] [238948,347577,201899,318217,158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s17 ?_ ?_
  · decide +kernel
  refine splice 20 board 68 s17 [238948,347577,201899,318217] [158760,261546,128954,231095,93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s18 ?_ ?_
  · decide +kernel
  refine splice 20 board 72 s18 [158760,261546,128954,231095] [93065,179386,70971,158867,45479,117615,25358,81730,3728,13234,141,415,0] s19 ?_ ?_
  · decide +kernel
  refine splice 20 board 76 s19 [93065,179386,70971,158867] [45479,117615,25358,81730,3728,13234,141,415,0] s20 ?_ ?_
  · decide +kernel
  refine splice 20 board 80 s20 [45479,117615,25358,81730] [3728,13234,141,415,0] s21 ?_ ?_
  · decide +kernel
  refine splice 20 board 84 s21 [3728,13234,141,415] [0] s22 ?_ ?_
  · decide +kernel
  exact finish 20 board 88 s22 [0] (by decide +kernel)

theorem table20 :
    (List.range 89).map (fun i => A 20 (i+1)) = counts20 := verified20.property

end N20

open N20

def counts19 : List ℕ := [3060,595,7836,3411,8315,235,1096,946,3797,2620,7368,3318,8796,2443,14434,7352,21834,9587,27076,12778,33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0]

namespace N19

def w0 : ℕ := eval% Small.eq 19 rx bx

def w1 : ℕ := eval% Small.eq 19 ry by'

def w2 : ℕ := eval% Small.eq 19 wx rx

def w3 : ℕ := eval% Small.eq 19 wy ry

def w4 : ℕ := eval% Small.lt 19 wx rx

def w5 : ℕ := eval% Small.lt 19 wx bx

def w6 : ℕ := eval% Small.lt 19 rx wx

def w7 : ℕ := eval% Small.lt 19 bx wx

def w8 : ℕ := eval% Small.lt 19 wy ry

def w9 : ℕ := eval% Small.lt 19 wy by'

def w10 : ℕ := eval% Small.lt 19 ry wy

def w11 : ℕ := eval% Small.lt 19 by' wy

def w12 : ℕ := eval% Small.near 19 wx bx

def w13 : ℕ := eval% Small.near 19 wy by'

def w14 : ℕ := eval% Small.testOrd 19 bx wx rx

def w15 : ℕ := eval% Small.testOrd 19 by' wy ry

def w16 : ℕ := eval% Small.lt 19 bx by'

def w17 : ℕ := eval% Small.eq 19 bx by'

def w18 : ℕ := eval% Small.lt 19 wx wy

def w19 : ℕ := eval% Small.eq 19 wx wy

def w20 : ℕ := eval% Small.lt 19 ry rx

def w21 : ℕ := eval% basic 19 rx

def w22 : ℕ := eval% basic 19 ry

def w23 : ℕ := eval% basic 19 wx

def w24 : ℕ := eval% basic 19 wy

def w25 : ℕ := eval% basic 19 bx

def w26 : ℕ := eval% basic 19 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 19 (w2 &&& w3), neg 19 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 19 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 19 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 19 board).1

def moveBits : ℕ := eval% black 19 board (neg 19 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 19 board 4 21

def s1 : State := recover 19 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 19 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 19 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 19 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 19 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 19 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 19 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 19 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 19 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 19 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 19 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 19 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 19 board mateBits moveBits (states[12]?.getD 0)

def s14 : State := recover 19 board mateBits moveBits (states[13]?.getD 0)

def s15 : State := recover 19 board mateBits moveBits (states[14]?.getD 0)

def s16 : State := recover 19 board mateBits moveBits (states[15]?.getD 0)

def s17 : State := recover 19 board mateBits moveBits (states[16]?.getD 0)

def s18 : State := recover 19 board mateBits moveBits (states[17]?.getD 0)

def s19 : State := recover 19 board mateBits moveBits (states[18]?.getD 0)

def s20 : State := recover 19 board mateBits moveBits (states[19]?.getD 0)

def s21 : State := recover 19 board mateBits moveBits (states[20]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified19 :
    {row : List ℕ // (List.range 85).map (fun i => A 19 (i+1)) = row} := by
  refine ⟨counts19, ?_⟩
  have board_eq : masks 19 = board := by
    refine assemble 19 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 19 counts19 ?_
  rw [board_eq]
  refine splice 19 board 0 (seed 19 board) [3060,595,7836,3411] [8315,235,1096,946,3797,2620,7368,3318,8796,2443,14434,7352,21834,9587,27076,12778,33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s1 ?_ ?_
  · decide +kernel
  refine splice 19 board 4 s1 [8315,235,1096,946] [3797,2620,7368,3318,8796,2443,14434,7352,21834,9587,27076,12778,33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s2 ?_ ?_
  · decide +kernel
  refine splice 19 board 8 s2 [3797,2620,7368,3318] [8796,2443,14434,7352,21834,9587,27076,12778,33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s3 ?_ ?_
  · decide +kernel
  refine splice 19 board 12 s3 [8796,2443,14434,7352] [21834,9587,27076,12778,33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s4 ?_ ?_
  · decide +kernel
  refine splice 19 board 16 s4 [21834,9587,27076,12778] [33300,14352,42332,21275,55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s5 ?_ ?_
  · decide +kernel
  refine splice 19 board 20 s5 [33300,14352,42332,21275] [55256,28471,69703,38498,89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s6 ?_ ?_
  · decide +kernel
  refine splice 19 board 24 s6 [55256,28471,69703,38498] [89188,51671,106945,61171,132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s7 ?_ ?_
  · decide +kernel
  refine splice 19 board 28 s7 [89188,51671,106945,61171] [132569,79109,159502,102007,188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s8 ?_ ?_
  · decide +kernel
  refine splice 19 board 32 s8 [132569,79109,159502,102007] [188483,121535,209328,146988,224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s9 ?_ ?_
  · decide +kernel
  refine splice 19 board 36 s9 [188483,121535,209328,146988] [224288,191070,246146,221226,265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s10 ?_ ?_
  · decide +kernel
  refine splice 19 board 40 s10 [224288,191070,246146,221226] [265443,255468,282745,273794,295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s11 ?_ ?_
  · decide +kernel
  refine splice 19 board 44 s11 [265443,255468,282745,273794] [295322,306356,294919,307454,306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s12 ?_ ?_
  · decide +kernel
  refine splice 19 board 48 s12 [295322,306356,294919,307454] [306910,331800,290107,325104,264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s13 ?_ ?_
  · decide +kernel
  refine splice 19 board 52 s13 [306910,331800,290107,325104] [264418,337858,260535,344059,250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s14 ?_ ?_
  · decide +kernel
  refine splice 19 board 56 s14 [264418,337858,260535,344059] [250189,335094,231669,324695,189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s15 ?_ ?_
  · decide +kernel
  refine splice 19 board 60 s15 [250189,335094,231669,324695] [189538,281778,165724,264613,134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s16 ?_ ?_
  · decide +kernel
  refine splice 19 board 64 s16 [189538,281778,165724,264613] [134687,235376,101582,189537,76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s17 ?_ ?_
  · decide +kernel
  refine splice 19 board 68 s17 [134687,235376,101582,189537] [76343,158700,50780,120364,23083,65818,5114,16976,703,2817,27,101,0] s18 ?_ ?_
  · decide +kernel
  refine splice 19 board 72 s18 [76343,158700,50780,120364] [23083,65818,5114,16976,703,2817,27,101,0] s19 ?_ ?_
  · decide +kernel
  refine splice 19 board 76 s19 [23083,65818,5114,16976] [703,2817,27,101,0] s20 ?_ ?_
  · decide +kernel
  refine splice 19 board 80 s20 [703,2817,27,101] [0] s21 ?_ ?_
  · decide +kernel
  exact finish 19 board 84 s21 [0] (by decide +kernel)

theorem table19 :
    (List.range 85).map (fun i => A 19 (i+1)) = counts19 := verified19.property

end N19

open N19

def counts18 : List ℕ := [2584,528,6687,2891,6979,221,998,858,3397,2354,6572,2978,7853,2243,12853,6607,19433,8632,24107,11487,29648,12999,38270,19443,49523,25666,63477,35586,81955,47026,98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0]

namespace N18

def w0 : ℕ := eval% Small.eq 18 rx bx

def w1 : ℕ := eval% Small.eq 18 ry by'

def w2 : ℕ := eval% Small.eq 18 wx rx

def w3 : ℕ := eval% Small.eq 18 wy ry

def w4 : ℕ := eval% Small.lt 18 wx rx

def w5 : ℕ := eval% Small.lt 18 wx bx

def w6 : ℕ := eval% Small.lt 18 rx wx

def w7 : ℕ := eval% Small.lt 18 bx wx

def w8 : ℕ := eval% Small.lt 18 wy ry

def w9 : ℕ := eval% Small.lt 18 wy by'

def w10 : ℕ := eval% Small.lt 18 ry wy

def w11 : ℕ := eval% Small.lt 18 by' wy

def w12 : ℕ := eval% Small.near 18 wx bx

def w13 : ℕ := eval% Small.near 18 wy by'

def w14 : ℕ := eval% Small.testOrd 18 bx wx rx

def w15 : ℕ := eval% Small.testOrd 18 by' wy ry

def w16 : ℕ := eval% Small.lt 18 bx by'

def w17 : ℕ := eval% Small.eq 18 bx by'

def w18 : ℕ := eval% Small.lt 18 wx wy

def w19 : ℕ := eval% Small.eq 18 wx wy

def w20 : ℕ := eval% Small.lt 18 ry rx

def w21 : ℕ := eval% basic 18 rx

def w22 : ℕ := eval% basic 18 ry

def w23 : ℕ := eval% basic 18 wx

def w24 : ℕ := eval% basic 18 wy

def w25 : ℕ := eval% basic 18 bx

def w26 : ℕ := eval% basic 18 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 18 (w2 &&& w3), neg 18 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 18 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 18 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 18 board).1

def moveBits : ℕ := eval% black 18 board (neg 18 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 18 board 6 13

def s1 : State := recover 18 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 18 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 18 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 18 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 18 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 18 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 18 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 18 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 18 board mateBits moveBits (states[8]?.getD 0)

def s10 : State := recover 18 board mateBits moveBits (states[9]?.getD 0)

def s11 : State := recover 18 board mateBits moveBits (states[10]?.getD 0)

def s12 : State := recover 18 board mateBits moveBits (states[11]?.getD 0)

def s13 : State := recover 18 board mateBits moveBits (states[12]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified18 :
    {row : List ℕ // (List.range 79).map (fun i => A 18 (i+1)) = row} := by
  refine ⟨counts18, ?_⟩
  have board_eq : masks 18 = board := by
    refine assemble 18 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 18 counts18 ?_
  rw [board_eq]
  refine splice 18 board 0 (seed 18 board) [2584,528,6687,2891,6979,221] [998,858,3397,2354,6572,2978,7853,2243,12853,6607,19433,8632,24107,11487,29648,12999,38270,19443,49523,25666,63477,35586,81955,47026,98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s1 ?_ ?_
  · decide +kernel
  refine splice 18 board 6 s1 [998,858,3397,2354,6572,2978] [7853,2243,12853,6607,19433,8632,24107,11487,29648,12999,38270,19443,49523,25666,63477,35586,81955,47026,98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s2 ?_ ?_
  · decide +kernel
  refine splice 18 board 12 s2 [7853,2243,12853,6607,19433,8632] [24107,11487,29648,12999,38270,19443,49523,25666,63477,35586,81955,47026,98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s3 ?_ ?_
  · decide +kernel
  refine splice 18 board 18 s3 [24107,11487,29648,12999,38270,19443] [49523,25666,63477,35586,81955,47026,98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s4 ?_ ?_
  · decide +kernel
  refine splice 18 board 24 s4 [49523,25666,63477,35586,81955,47026] [98417,56450,121800,75336,147315,96116,162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s5 ?_ ?_
  · decide +kernel
  refine splice 18 board 30 s5 [98417,56450,121800,75336,147315,96116] [162718,111623,169842,141408,191799,174467,207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s6 ?_ ?_
  · decide +kernel
  refine splice 18 board 36 s6 [162718,111623,169842,141408,191799,174467] [207912,198465,218546,215670,227907,233881,224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s7 ?_ ?_
  · decide +kernel
  refine splice 18 board 42 s7 [207912,198465,218546,215670,227907,233881] [224764,238733,227343,248548,200940,252822,194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s8 ?_ ?_
  · decide +kernel
  refine splice 18 board 48 s8 [224764,238733,227343,248548,200940,252822] [194093,253359,187072,254445,165370,230345,153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s9 ?_ ?_
  · decide +kernel
  refine splice 18 board 54 s9 [194093,253359,187072,254445,165370,230345] [153220,227766,121057,191978,109264,184463,82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s10 ?_ ?_
  · decide +kernel
  refine splice 18 board 60 s10 [153220,227766,121057,191978,109264,184463] [82447,155379,55998,116533,37462,91293,22852,69016,7162,24655,588,2223,0] s11 ?_ ?_
  · decide +kernel
  refine splice 18 board 66 s11 [82447,155379,55998,116533,37462,91293] [22852,69016,7162,24655,588,2223,0] s12 ?_ ?_
  · decide +kernel
  refine splice 18 board 72 s12 [22852,69016,7162,24655,588,2223] [0] s13 ?_ ?_
  · decide +kernel
  exact finish 18 board 78 s13 [0] (by decide +kernel)

theorem table18 :
    (List.range 79).map (fun i => A 18 (i+1)) = counts18 := verified18.property

end N18

open N18

def counts17 : List ℕ := [2160,465,5654,2440,5821,207,904,774,3019,2102,5821,2656,6963,2050,11363,5901,17171,7733,21314,10291,26443,11703,34401,17470,43570,23119,56549,31656,73359,42789,88466,54143,107782,68518,119987,85170,124782,103100,140399,127621,153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0]

namespace N17

def w0 : ℕ := eval% Small.eq 17 rx bx

def w1 : ℕ := eval% Small.eq 17 ry by'

def w2 : ℕ := eval% Small.eq 17 wx rx

def w3 : ℕ := eval% Small.eq 17 wy ry

def w4 : ℕ := eval% Small.lt 17 wx rx

def w5 : ℕ := eval% Small.lt 17 wx bx

def w6 : ℕ := eval% Small.lt 17 rx wx

def w7 : ℕ := eval% Small.lt 17 bx wx

def w8 : ℕ := eval% Small.lt 17 wy ry

def w9 : ℕ := eval% Small.lt 17 wy by'

def w10 : ℕ := eval% Small.lt 17 ry wy

def w11 : ℕ := eval% Small.lt 17 by' wy

def w12 : ℕ := eval% Small.near 17 wx bx

def w13 : ℕ := eval% Small.near 17 wy by'

def w14 : ℕ := eval% Small.testOrd 17 bx wx rx

def w15 : ℕ := eval% Small.testOrd 17 by' wy ry

def w16 : ℕ := eval% Small.lt 17 bx by'

def w17 : ℕ := eval% Small.eq 17 bx by'

def w18 : ℕ := eval% Small.lt 17 wx wy

def w19 : ℕ := eval% Small.eq 17 wx wy

def w20 : ℕ := eval% Small.lt 17 ry rx

def w21 : ℕ := eval% basic 17 rx

def w22 : ℕ := eval% basic 17 ry

def w23 : ℕ := eval% basic 17 wx

def w24 : ℕ := eval% basic 17 wy

def w25 : ℕ := eval% basic 17 bx

def w26 : ℕ := eval% basic 17 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 17 (w2 &&& w3), neg 17 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 17 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 17 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 17 board).1

def moveBits : ℕ := eval% black 17 board (neg 17 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 17 board 8 9

def s1 : State := recover 17 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 17 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 17 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 17 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 17 board mateBits moveBits (states[4]?.getD 0)

def s6 : State := recover 17 board mateBits moveBits (states[5]?.getD 0)

def s7 : State := recover 17 board mateBits moveBits (states[6]?.getD 0)

def s8 : State := recover 17 board mateBits moveBits (states[7]?.getD 0)

def s9 : State := recover 17 board mateBits moveBits (states[8]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified17 :
    {row : List ℕ // (List.range 77).map (fun i => A 17 (i+1)) = row} := by
  refine ⟨counts17, ?_⟩
  have board_eq : masks 17 = board := by
    refine assemble 17 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 17 counts17 ?_
  rw [board_eq]
  refine splice 17 board 0 (seed 17 board) [2160,465,5654,2440,5821,207,904,774] [3019,2102,5821,2656,6963,2050,11363,5901,17171,7733,21314,10291,26443,11703,34401,17470,43570,23119,56549,31656,73359,42789,88466,54143,107782,68518,119987,85170,124782,103100,140399,127621,153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s1 ?_ ?_
  · decide +kernel
  refine splice 17 board 8 s1 [3019,2102,5821,2656,6963,2050,11363,5901] [17171,7733,21314,10291,26443,11703,34401,17470,43570,23119,56549,31656,73359,42789,88466,54143,107782,68518,119987,85170,124782,103100,140399,127621,153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s2 ?_ ?_
  · decide +kernel
  refine splice 17 board 16 s2 [17171,7733,21314,10291,26443,11703,34401,17470] [43570,23119,56549,31656,73359,42789,88466,54143,107782,68518,119987,85170,124782,103100,140399,127621,153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s3 ?_ ?_
  · decide +kernel
  refine splice 17 board 24 s3 [43570,23119,56549,31656,73359,42789,88466,54143] [107782,68518,119987,85170,124782,103100,140399,127621,153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s4 ?_ ?_
  · decide +kernel
  refine splice 17 board 32 s4 [107782,68518,119987,85170,124782,103100,140399,127621] [153992,147774,163103,159776,168779,174100,166077,177824,165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s5 ?_ ?_
  · decide +kernel
  refine splice 17 board 40 s5 [153992,147774,163103,159776,168779,174100,166077,177824] [165733,187647,143534,185502,146878,196806,131676,182289,114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s6 ?_ ?_
  · decide +kernel
  refine splice 17 board 48 s6 [165733,187647,143534,185502,146878,196806,131676,182289] [114822,167313,103867,162731,77303,135528,62418,119751,49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s7 ?_ ?_
  · decide +kernel
  refine splice 17 board 56 s7 [114822,167313,103867,162731,77303,135528,62418,119751] [49388,106587,30315,74872,14834,45812,3489,12054,497,2162,27,101,0] s8 ?_ ?_
  · decide +kernel
  refine splice 17 board 64 s8 [49388,106587,30315,74872,14834,45812,3489,12054] [497,2162,27,101,0] s9 ?_ ?_
  · decide +kernel
  exact finish 17 board 72 s9 [497,2162,27,101,0] (by decide +kernel)

theorem table17 :
    (List.range 77).map (fun i => A 17 (i+1)) = counts17 := verified17.property

end N17

open N17

def counts16 : List ℕ := [1785,406,4731,2026,4776,193,814,694,2663,1864,5115,2352,6126,1864,9964,5234,15048,6884,18694,9167,23635,10681,30474,15618,39027,20672,51054,28034,66048,38326,78688,48161,88902,59650,92020,75542,103605,92244,112715,107483,120780,120721,125474,130661,121495,133859,110305,138355,103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927,34164,73676,22214,58803,12035,38829,1924,6503,48,154,0]

namespace N16

def w0 : ℕ := eval% Small.eq 16 rx bx

def w1 : ℕ := eval% Small.eq 16 ry by'

def w2 : ℕ := eval% Small.eq 16 wx rx

def w3 : ℕ := eval% Small.eq 16 wy ry

def w4 : ℕ := eval% Small.lt 16 wx rx

def w5 : ℕ := eval% Small.lt 16 wx bx

def w6 : ℕ := eval% Small.lt 16 rx wx

def w7 : ℕ := eval% Small.lt 16 bx wx

def w8 : ℕ := eval% Small.lt 16 wy ry

def w9 : ℕ := eval% Small.lt 16 wy by'

def w10 : ℕ := eval% Small.lt 16 ry wy

def w11 : ℕ := eval% Small.lt 16 by' wy

def w12 : ℕ := eval% Small.near 16 wx bx

def w13 : ℕ := eval% Small.near 16 wy by'

def w14 : ℕ := eval% Small.testOrd 16 bx wx rx

def w15 : ℕ := eval% Small.testOrd 16 by' wy ry

def w16 : ℕ := eval% Small.lt 16 bx by'

def w17 : ℕ := eval% Small.eq 16 bx by'

def w18 : ℕ := eval% Small.lt 16 wx wy

def w19 : ℕ := eval% Small.eq 16 wx wy

def w20 : ℕ := eval% Small.lt 16 ry rx

def w21 : ℕ := eval% basic 16 rx

def w22 : ℕ := eval% basic 16 ry

def w23 : ℕ := eval% basic 16 wx

def w24 : ℕ := eval% basic 16 wy

def w25 : ℕ := eval% basic 16 bx

def w26 : ℕ := eval% basic 16 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 16 (w2 &&& w3), neg 16 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 16 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 16 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 16 board).1

def moveBits : ℕ := eval% black 16 board (neg 16 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 16 board 12 5

def s1 : State := recover 16 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 16 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 16 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 16 board mateBits moveBits (states[3]?.getD 0)

def s5 : State := recover 16 board mateBits moveBits (states[4]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified16 :
    {row : List ℕ // (List.range 71).map (fun i => A 16 (i+1)) = row} := by
  refine ⟨counts16, ?_⟩
  have board_eq : masks 16 = board := by
    refine assemble 16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 16 counts16 ?_
  rw [board_eq]
  refine splice 16 board 0 (seed 16 board) [1785,406,4731,2026,4776,193,814,694,2663,1864,5115,2352] [6126,1864,9964,5234,15048,6884,18694,9167,23635,10681,30474,15618,39027,20672,51054,28034,66048,38326,78688,48161,88902,59650,92020,75542,103605,92244,112715,107483,120780,120721,125474,130661,121495,133859,110305,138355,103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927,34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] s1 ?_ ?_
  · decide +kernel
  refine splice 16 board 12 s1 [6126,1864,9964,5234,15048,6884,18694,9167,23635,10681,30474,15618] [39027,20672,51054,28034,66048,38326,78688,48161,88902,59650,92020,75542,103605,92244,112715,107483,120780,120721,125474,130661,121495,133859,110305,138355,103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927,34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] s2 ?_ ?_
  · decide +kernel
  refine splice 16 board 24 s2 [39027,20672,51054,28034,66048,38326,78688,48161,88902,59650,92020,75542] [103605,92244,112715,107483,120780,120721,125474,130661,121495,133859,110305,138355,103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927,34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] s3 ?_ ?_
  · decide +kernel
  refine splice 16 board 36 s3 [103605,92244,112715,107483,120780,120721,125474,130661,121495,133859,110305,138355] [103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927,34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] s4 ?_ ?_
  · decide +kernel
  refine splice 16 board 48 s4 [103311,138741,102239,143045,84113,127987,76133,120573,63704,109464,47152,88927] [34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] s5 ?_ ?_
  · decide +kernel
  exact finish 16 board 60 s5 [34164,73676,22214,58803,12035,38829,1924,6503,48,154,0] (by decide +kernel)

theorem table16 :
    (List.range 71).map (fun i => A 16 (i+1)) = counts16 := verified16.property

end N16

open N16

def counts15 : List ℕ := [1456,351,3912,1673,3887,179,728,618,2329,1640,4454,2066,5342,1685,8656,4612,13068,6106,16421,8097,20921,9494,26187,13623,33982,18224,44497,25104,57078,35059,62580,42672,66181,52907,73994,67815,81513,77493,85994,85598,90136,94811,87312,98420,77078,102737,73270,101294,70261,102916,57345,95922,47765,86975,36707,73737,23342,55358,12465,35574,3745,12605,468,1847,27,101,0]

namespace N15

def w0 : ℕ := eval% Small.eq 15 rx bx

def w1 : ℕ := eval% Small.eq 15 ry by'

def w2 : ℕ := eval% Small.eq 15 wx rx

def w3 : ℕ := eval% Small.eq 15 wy ry

def w4 : ℕ := eval% Small.lt 15 wx rx

def w5 : ℕ := eval% Small.lt 15 wx bx

def w6 : ℕ := eval% Small.lt 15 rx wx

def w7 : ℕ := eval% Small.lt 15 bx wx

def w8 : ℕ := eval% Small.lt 15 wy ry

def w9 : ℕ := eval% Small.lt 15 wy by'

def w10 : ℕ := eval% Small.lt 15 ry wy

def w11 : ℕ := eval% Small.lt 15 by' wy

def w12 : ℕ := eval% Small.near 15 wx bx

def w13 : ℕ := eval% Small.near 15 wy by'

def w14 : ℕ := eval% Small.testOrd 15 bx wx rx

def w15 : ℕ := eval% Small.testOrd 15 by' wy ry

def w16 : ℕ := eval% Small.lt 15 bx by'

def w17 : ℕ := eval% Small.eq 15 bx by'

def w18 : ℕ := eval% Small.lt 15 wx wy

def w19 : ℕ := eval% Small.eq 15 wx wy

def w20 : ℕ := eval% Small.lt 15 ry rx

def w21 : ℕ := eval% basic 15 rx

def w22 : ℕ := eval% basic 15 ry

def w23 : ℕ := eval% basic 15 wx

def w24 : ℕ := eval% basic 15 wy

def w25 : ℕ := eval% basic 15 bx

def w26 : ℕ := eval% basic 15 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 15 (w2 &&& w3), neg 15 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 15 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 15 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 15 board).1

def moveBits : ℕ := eval% black 15 board (neg 15 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 15 board 16 4

def s1 : State := recover 15 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 15 board mateBits moveBits (states[1]?.getD 0)

def s3 : State := recover 15 board mateBits moveBits (states[2]?.getD 0)

def s4 : State := recover 15 board mateBits moveBits (states[3]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified15 :
    {row : List ℕ // (List.range 67).map (fun i => A 15 (i+1)) = row} := by
  refine ⟨counts15, ?_⟩
  have board_eq : masks 15 = board := by
    refine assemble 15 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 15 counts15 ?_
  rw [board_eq]
  refine splice 15 board 0 (seed 15 board) [1456,351,3912,1673,3887,179,728,618,2329,1640,4454,2066,5342,1685,8656,4612] [13068,6106,16421,8097,20921,9494,26187,13623,33982,18224,44497,25104,57078,35059,62580,42672,66181,52907,73994,67815,81513,77493,85994,85598,90136,94811,87312,98420,77078,102737,73270,101294,70261,102916,57345,95922,47765,86975,36707,73737,23342,55358,12465,35574,3745,12605,468,1847,27,101,0] s1 ?_ ?_
  · decide +kernel
  refine splice 15 board 16 s1 [13068,6106,16421,8097,20921,9494,26187,13623,33982,18224,44497,25104,57078,35059,62580,42672] [66181,52907,73994,67815,81513,77493,85994,85598,90136,94811,87312,98420,77078,102737,73270,101294,70261,102916,57345,95922,47765,86975,36707,73737,23342,55358,12465,35574,3745,12605,468,1847,27,101,0] s2 ?_ ?_
  · decide +kernel
  refine splice 15 board 32 s2 [66181,52907,73994,67815,81513,77493,85994,85598,90136,94811,87312,98420,77078,102737,73270,101294] [70261,102916,57345,95922,47765,86975,36707,73737,23342,55358,12465,35574,3745,12605,468,1847,27,101,0] s3 ?_ ?_
  · decide +kernel
  refine splice 15 board 48 s3 [70261,102916,57345,95922,47765,86975,36707,73737,23342,55358,12465,35574,3745,12605,468,1847] [27,101,0] s4 ?_ ?_
  · decide +kernel
  exact finish 15 board 64 s4 [27,101,0] (by decide +kernel)

theorem table15 :
    (List.range 67).map (fun i => A 15 (i+1)) = counts15 := verified15.property

end N15

open N15

def counts14 : List ℕ := [1170,300,3191,1353,3097,165,646,546,2017,1430,3838,1798,4611,1513,7439,4030,11229,5379,14445,7261,18270,8479,23062,11965,30163,15940,38642,21917,45694,29626,45313,37276,52678,47239,58467,57683,60316,61214,61931,68422,57532,70901,54280,75663,48731,72052,42329,70040,35738,65442,24140,49814,16774,40860,8646,26820,1717,5509,46,156,0]

namespace N14

def w0 : ℕ := eval% Small.eq 14 rx bx

def w1 : ℕ := eval% Small.eq 14 ry by'

def w2 : ℕ := eval% Small.eq 14 wx rx

def w3 : ℕ := eval% Small.eq 14 wy ry

def w4 : ℕ := eval% Small.lt 14 wx rx

def w5 : ℕ := eval% Small.lt 14 wx bx

def w6 : ℕ := eval% Small.lt 14 rx wx

def w7 : ℕ := eval% Small.lt 14 bx wx

def w8 : ℕ := eval% Small.lt 14 wy ry

def w9 : ℕ := eval% Small.lt 14 wy by'

def w10 : ℕ := eval% Small.lt 14 ry wy

def w11 : ℕ := eval% Small.lt 14 by' wy

def w12 : ℕ := eval% Small.near 14 wx bx

def w13 : ℕ := eval% Small.near 14 wy by'

def w14 : ℕ := eval% Small.testOrd 14 bx wx rx

def w15 : ℕ := eval% Small.testOrd 14 by' wy ry

def w16 : ℕ := eval% Small.lt 14 bx by'

def w17 : ℕ := eval% Small.eq 14 bx by'

def w18 : ℕ := eval% Small.lt 14 wx wy

def w19 : ℕ := eval% Small.eq 14 wx wy

def w20 : ℕ := eval% Small.lt 14 ry rx

def w21 : ℕ := eval% basic 14 rx

def w22 : ℕ := eval% basic 14 ry

def w23 : ℕ := eval% basic 14 wx

def w24 : ℕ := eval% basic 14 wy

def w25 : ℕ := eval% basic 14 bx

def w26 : ℕ := eval% basic 14 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 14 (w2 &&& w3), neg 14 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 14 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 14 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 14 board).1

def moveBits : ℕ := eval% black 14 board (neg 14 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 14 board 22 2

def s1 : State := recover 14 board mateBits moveBits (states[0]?.getD 0)

def s2 : State := recover 14 board mateBits moveBits (states[1]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified14 :
    {row : List ℕ // (List.range 61).map (fun i => A 14 (i+1)) = row} := by
  refine ⟨counts14, ?_⟩
  have board_eq : masks 14 = board := by
    refine assemble 14 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 14 counts14 ?_
  rw [board_eq]
  refine splice 14 board 0 (seed 14 board) [1170,300,3191,1353,3097,165,646,546,2017,1430,3838,1798,4611,1513,7439,4030,11229,5379,14445,7261,18270,8479] [23062,11965,30163,15940,38642,21917,45694,29626,45313,37276,52678,47239,58467,57683,60316,61214,61931,68422,57532,70901,54280,75663,48731,72052,42329,70040,35738,65442,24140,49814,16774,40860,8646,26820,1717,5509,46,156,0] s1 ?_ ?_
  · decide +kernel
  refine splice 14 board 22 s1 [23062,11965,30163,15940,38642,21917,45694,29626,45313,37276,52678,47239,58467,57683,60316,61214,61931,68422,57532,70901,54280,75663] [48731,72052,42329,70040,35738,65442,24140,49814,16774,40860,8646,26820,1717,5509,46,156,0] s2 ?_ ?_
  · decide +kernel
  exact finish 14 board 44 s2 [48731,72052,42329,70040,35738,65442,24140,49814,16774,40860,8646,26820,1717,5509,46,156,0] (by decide +kernel)

theorem table14 :
    (List.range 61).map (fun i => A 14 (i+1)) = counts14 := verified14.property

end N14

open N14

def counts13 : List ℕ := [924,253,2562,1086,2441,151,568,478,1727,1234,3267,1548,3933,1353,6316,3504,9654,4690,12530,6308,15307,7313,19759,10534,25698,13901,30066,19735,32426,26106,35484,32485,40638,39521,42293,44679,41477,46709,36424,49061,34065,50549,29306,47547,24269,44934,18303,39611,12678,31979,5440,16467,784,2685,50,175,0]

namespace N13

def w0 : ℕ := eval% Small.eq 13 rx bx

def w1 : ℕ := eval% Small.eq 13 ry by'

def w2 : ℕ := eval% Small.eq 13 wx rx

def w3 : ℕ := eval% Small.eq 13 wy ry

def w4 : ℕ := eval% Small.lt 13 wx rx

def w5 : ℕ := eval% Small.lt 13 wx bx

def w6 : ℕ := eval% Small.lt 13 rx wx

def w7 : ℕ := eval% Small.lt 13 bx wx

def w8 : ℕ := eval% Small.lt 13 wy ry

def w9 : ℕ := eval% Small.lt 13 wy by'

def w10 : ℕ := eval% Small.lt 13 ry wy

def w11 : ℕ := eval% Small.lt 13 by' wy

def w12 : ℕ := eval% Small.near 13 wx bx

def w13 : ℕ := eval% Small.near 13 wy by'

def w14 : ℕ := eval% Small.testOrd 13 bx wx rx

def w15 : ℕ := eval% Small.testOrd 13 by' wy ry

def w16 : ℕ := eval% Small.lt 13 bx by'

def w17 : ℕ := eval% Small.eq 13 bx by'

def w18 : ℕ := eval% Small.lt 13 wx wy

def w19 : ℕ := eval% Small.eq 13 wx wy

def w20 : ℕ := eval% Small.lt 13 ry rx

def w21 : ℕ := eval% basic 13 rx

def w22 : ℕ := eval% basic 13 ry

def w23 : ℕ := eval% basic 13 wx

def w24 : ℕ := eval% basic 13 wy

def w25 : ℕ := eval% basic 13 bx

def w26 : ℕ := eval% basic 13 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 13 (w2 &&& w3), neg 13 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 13 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 13 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 13 board).1

def moveBits : ℕ := eval% black 13 board (neg 13 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 13 board 32 1

def s1 : State := recover 13 board mateBits moveBits (states[0]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified13 :
    {row : List ℕ // (List.range 57).map (fun i => A 13 (i+1)) = row} := by
  refine ⟨counts13, ?_⟩
  have board_eq : masks 13 = board := by
    refine assemble 13 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 13 counts13 ?_
  rw [board_eq]
  refine splice 13 board 0 (seed 13 board) [924,253,2562,1086,2441,151,568,478,1727,1234,3267,1548,3933,1353,6316,3504,9654,4690,12530,6308,15307,7313,19759,10534,25698,13901,30066,19735,32426,26106,35484,32485] [40638,39521,42293,44679,41477,46709,36424,49061,34065,50549,29306,47547,24269,44934,18303,39611,12678,31979,5440,16467,784,2685,50,175,0] s1 ?_ ?_
  · decide +kernel
  exact finish 13 board 32 s1 [40638,39521,42293,44679,41477,46709,36424,49061,34065,50549,29306,47547,24269,44934,18303,39611,12678,31979,5440,16467,784,2685,50,175,0] (by decide +kernel)

theorem table13 :
    (List.range 57).map (fun i => A 13 (i+1)) = counts13 := verified13.property

end N13

open N13

def counts12 : List ℕ := [715,210,2019,848,1870,137,494,414,1459,1052,2741,1316,3308,1201,5286,3017,8306,4197,10691,5466,13031,6278,16461,8891,20056,12341,20752,17436,24227,21820,26207,27071,28122,31366,26024,32696,23316,34020,21080,33228,15827,30064,11957,26974,8489,21918,2528,7906,329,1110,0]

namespace N12

def w0 : ℕ := eval% Small.eq 12 rx bx

def w1 : ℕ := eval% Small.eq 12 ry by'

def w2 : ℕ := eval% Small.eq 12 wx rx

def w3 : ℕ := eval% Small.eq 12 wy ry

def w4 : ℕ := eval% Small.lt 12 wx rx

def w5 : ℕ := eval% Small.lt 12 wx bx

def w6 : ℕ := eval% Small.lt 12 rx wx

def w7 : ℕ := eval% Small.lt 12 bx wx

def w8 : ℕ := eval% Small.lt 12 wy ry

def w9 : ℕ := eval% Small.lt 12 wy by'

def w10 : ℕ := eval% Small.lt 12 ry wy

def w11 : ℕ := eval% Small.lt 12 by' wy

def w12 : ℕ := eval% Small.near 12 wx bx

def w13 : ℕ := eval% Small.near 12 wy by'

def w14 : ℕ := eval% Small.testOrd 12 bx wx rx

def w15 : ℕ := eval% Small.testOrd 12 by' wy ry

def w16 : ℕ := eval% Small.lt 12 bx by'

def w17 : ℕ := eval% Small.eq 12 bx by'

def w18 : ℕ := eval% Small.lt 12 wx wy

def w19 : ℕ := eval% Small.eq 12 wx wy

def w20 : ℕ := eval% Small.lt 12 ry rx

def w21 : ℕ := eval% basic 12 rx

def w22 : ℕ := eval% basic 12 ry

def w23 : ℕ := eval% basic 12 wx

def w24 : ℕ := eval% basic 12 wy

def w25 : ℕ := eval% basic 12 bx

def w26 : ℕ := eval% basic 12 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 12 (w2 &&& w3), neg 12 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 12 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 12 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 12 board).1

def moveBits : ℕ := eval% black 12 board (neg 12 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 12 board 32 1

def s1 : State := recover 12 board mateBits moveBits (states[0]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified12 :
    {row : List ℕ // (List.range 51).map (fun i => A 12 (i+1)) = row} := by
  refine ⟨counts12, ?_⟩
  have board_eq : masks 12 = board := by
    refine assemble 12 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 12 counts12 ?_
  rw [board_eq]
  refine splice 12 board 0 (seed 12 board) [715,210,2019,848,1870,137,494,414,1459,1052,2741,1316,3308,1201,5286,3017,8306,4197,10691,5466,13031,6278,16461,8891,20056,12341,20752,17436,24227,21820,26207,27071] [28122,31366,26024,32696,23316,34020,21080,33228,15827,30064,11957,26974,8489,21918,2528,7906,329,1110,0] s1 ?_ ?_
  · decide +kernel
  exact finish 12 board 32 s1 [28122,31366,26024,32696,23316,34020,21080,33228,15827,30064,11957,26974,8489,21918,2528,7906,329,1110,0] (by decide +kernel)

theorem table12 :
    (List.range 51).map (fun i => A 12 (i+1)) = counts12 := verified12.property

end N12

open N12

def counts11 : List ℕ := [540,171,1556,655,1411,123,424,354,1213,884,2260,1106,2738,1068,4429,2559,6973,3578,8563,4518,10310,5212,11884,7114,13305,10557,15201,14317,17037,17163,16791,19705,15401,21682,13685,22414,11927,21959,8526,18953,4897,13640,1283,4202,106,348,0]

namespace N11

def w0 : ℕ := eval% Small.eq 11 rx bx

def w1 : ℕ := eval% Small.eq 11 ry by'

def w2 : ℕ := eval% Small.eq 11 wx rx

def w3 : ℕ := eval% Small.eq 11 wy ry

def w4 : ℕ := eval% Small.lt 11 wx rx

def w5 : ℕ := eval% Small.lt 11 wx bx

def w6 : ℕ := eval% Small.lt 11 rx wx

def w7 : ℕ := eval% Small.lt 11 bx wx

def w8 : ℕ := eval% Small.lt 11 wy ry

def w9 : ℕ := eval% Small.lt 11 wy by'

def w10 : ℕ := eval% Small.lt 11 ry wy

def w11 : ℕ := eval% Small.lt 11 by' wy

def w12 : ℕ := eval% Small.near 11 wx bx

def w13 : ℕ := eval% Small.near 11 wy by'

def w14 : ℕ := eval% Small.testOrd 11 bx wx rx

def w15 : ℕ := eval% Small.testOrd 11 by' wy ry

def w16 : ℕ := eval% Small.lt 11 bx by'

def w17 : ℕ := eval% Small.eq 11 bx by'

def w18 : ℕ := eval% Small.lt 11 wx wy

def w19 : ℕ := eval% Small.eq 11 wx wy

def w20 : ℕ := eval% Small.lt 11 ry rx

def w21 : ℕ := eval% basic 11 rx

def w22 : ℕ := eval% basic 11 ry

def w23 : ℕ := eval% basic 11 wx

def w24 : ℕ := eval% basic 11 wy

def w25 : ℕ := eval% basic 11 bx

def w26 : ℕ := eval% basic 11 by'

def board : Masks :=
  let both := w0 &&& w1
  let ax := (w4 &&& w5) ||| (w6 &&& w7)
  let ay := (w8 &&& w9) ||| (w10 &&& w11)
  ⟨both, neg 11 (w2 &&& w3), neg 11 both &&& (w0 ||| w1) &&& (ax ||| ay),
    neg 11 (w12 &&& w13), w14 &&& w15 &&& (w16 ||| (w17 &&& (w18 ||| (w19 &&& neg 11 w20)))),
    fun | rx => w21 | ry => w22 | wx => w23 | wy => w24 | bx => w25 | by' => w26⟩

def mateBits : ℕ := eval% (seed 11 board).1

def moveBits : ℕ := eval% black 11 board (neg 11 board.same)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def states : List ℕ := eval% propose 11 board 32 1

def s1 : State := recover 11 board mateBits moveBits (states[0]?.getD 0)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified11 :
    {row : List ℕ // (List.range 47).map (fun i => A 11 (i+1)) = row} := by
  refine ⟨counts11, ?_⟩
  have board_eq : masks 11 = board := by
    refine assemble 11 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine result 11 counts11 ?_
  rw [board_eq]
  refine splice 11 board 0 (seed 11 board) [540,171,1556,655,1411,123,424,354,1213,884,2260,1106,2738,1068,4429,2559,6973,3578,8563,4518,10310,5212,11884,7114,13305,10557,15201,14317,17037,17163,16791,19705] [15401,21682,13685,22414,11927,21959,8526,18953,4897,13640,1283,4202,106,348,0] s1 ?_ ?_
  · decide +kernel
  exact finish 11 board 32 s1 [15401,21682,13685,22414,11927,21959,8526,18953,4897,13640,1283,4202,106,348,0] (by decide +kernel)

theorem table11 :
    (List.range 47).map (fun i => A 11 (i+1)) = counts11 := verified11.property

end N11

open N11

def counts10 : List ℕ := [396,136,1167,487,1023,109,358,298,989,730,1824,915,2223,939,3709,2254,5703,3075,6722,3532,7182,4186,7578,6558,9412,8937,9931,10832,9840,12568,9029,14305,7442,13422,5126,11924,2719,8392,494,1682,37,116,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified10 :
    {row : List ℕ // (List.range 43).map (fun i => A 10 (i+1)) = row} := by
  refine ⟨counts10, ?_⟩
  refine result 10 counts10 ?_
  unfold Checked
  decide +kernel

theorem table10 :
    (List.range 43).map (fun i => A 10 (i+1)) = counts10 := verified10.property

def counts9 : List ℕ := [280,105,846,356,725,95,296,246,787,593,1434,749,1808,805,2950,1836,4166,2376,4296,2624,4341,3322,5011,5172,5482,6209,4830,7684,4850,9090,3671,8416,1353,3921,124,396,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified9 :
    {row : List ℕ // (List.range 37).map (fun i => A 9 (i+1)) = row} := by
  refine ⟨counts9, ?_⟩
  refine result 9 counts9 ?_
  unfold Checked
  decide +kernel

theorem table9 :
    (List.range 37).map (fun i => A 9 (i+1)) = counts9 := verified9.property

def counts8 : List ℕ := [189,78,587,246,484,81,238,198,607,471,1091,592,1418,683,2149,1433,2514,1712,2382,1985,2565,2854,2691,3597,2234,4194,2027,4553,662,2166,121,390,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified8 :
    {row : List ℕ // (List.range 33).map (fun i => A 8 (i+1)) = row} := by
  refine ⟨counts8, ?_⟩
  refine result 8 counts8 ?_
  unfold Checked
  decide +kernel

theorem table8 :
    (List.range 33).map (fun i => A 8 (i+1)) = counts8 := verified8.property

def counts7 : List ℕ := [120,55,384,165,311,67,184,156,449,365,795,449,1002,552,1147,986,1303,1207,1154,1515,1124,2116,832,2002,258,773,32,119,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified7 :
    {row : List ℕ // (List.range 29).map (fun i => A 7 (i+1)) = row} := by
  refine ⟨counts7, ?_⟩
  refine result 7 counts7 ?_
  unfold Checked
  decide +kernel

theorem table7 :
    (List.range 29).map (fun i => A 7 (i+1)) = counts7 := verified7.property

def counts6 : List ℕ := [70,36,231,101,181,53,134,116,310,262,492,291,461,397,447,619,473,698,292,782,96,313,13,45,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified6 :
    {row : List ℕ // (List.range 25).map (fun i => A 6 (i+1)) = row} := by
  refine ⟨counts6, ?_⟩
  refine result 6 counts6 ?_
  unfold Checked
  decide +kernel

theorem table6 :
    (List.range 25).map (fun i => A 6 (i+1)) = counts6 := verified6.property

def counts5 : List ℕ := [36,21,122,59,97,39,87,79,174,178,180,206,125,243,49,136,19,70,2,7,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified5 :
    {row : List ℕ // (List.range 21).map (fun i => A 5 (i+1)) = row} := by
  refine ⟨counts5, ?_⟩
  refine result 5 counts5 ?_
  unfold Checked
  decide +kernel

theorem table5 :
    (List.range 21).map (fun i => A 5 (i+1)) = counts5 := verified5.property

def counts4 : List ℕ := [15,10,51,30,40,26,30,31,22,65,7,25,2,6,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified4 :
    {row : List ℕ // (List.range 15).map (fun i => A 4 (i+1)) = row} := by
  refine ⟨counts4, ?_⟩
  refine result 4 counts4 ?_
  unfold Checked
  decide +kernel

theorem table4 :
    (List.range 15).map (fun i => A 4 (i+1)) = counts4 := verified4.property

def counts3 : List ℕ := [4,3,5,9,5,4,0]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
def verified3 :
    {row : List ℕ // (List.range 7).map (fun i => A 3 (i+1)) = row} := by
  refine ⟨counts3, ?_⟩
  refine result 3 counts3 ?_
  unfold Checked
  decide +kernel

theorem table3 :
    (List.range 7).map (fun i => A 3 (i+1)) = counts3 := verified3.property

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows3 : Grows 3 :=
  compareRows (n:=3) (d:=6) table3 table4
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows4 : Grows 4 :=
  compareRows (n:=4) (d:=14) table4 table5
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows5 : Grows 5 :=
  compareRows (n:=5) (d:=20) table5 table6
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows6 : Grows 6 :=
  compareRows (n:=6) (d:=24) table6 table7
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows7 : Grows 7 :=
  compareRows (n:=7) (d:=28) table7 table8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows8 : Grows 8 :=
  compareRows (n:=8) (d:=32) table8 table9
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows9 : Grows 9 :=
  compareRows (n:=9) (d:=36) table9 table10
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows10 : Grows 10 :=
  compareRows (n:=10) (d:=42) table10 table11
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows11 : Grows 11 :=
  compareRows (n:=11) (d:=46) table11 table12
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows12 : Grows 12 :=
  compareRows (n:=12) (d:=50) table12 table13
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows13 : Grows 13 :=
  compareRows (n:=13) (d:=56) table13 table14
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows14 : Grows 14 :=
  compareRows (n:=14) (d:=60) table14 table15
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows15 : Grows 15 :=
  compareRows (n:=15) (d:=66) table15 table16
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows16 : Grows 16 :=
  compareRows (n:=16) (d:=70) table16 table17
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows17 : Grows 17 :=
  compareRows (n:=17) (d:=76) table17 table18
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows18 : Grows 18 :=
  compareRows (n:=18) (d:=78) table18 table19
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows19 : Grows 19 :=
  compareRows (n:=19) (d:=84) table19 table20
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows20 : Grows 20 :=
  compareRows (n:=20) (d:=88) table20 table21
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows21 : Grows 21 :=
  compareRows (n:=21) (d:=94) table21 table22
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows22 : Grows 22 :=
  compareRows (n:=22) (d:=98) table22 table23
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem grows23 : Grows 23 :=
  compareRows (n:=23) (d:=104) table23 table24
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Checkpoint

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_oeis_a358339_c2_R2_H2_R1.H1 := by
  intro n k lo hi nk _ nz
  interval_cases n
  · exact Checkpoint.grows3 k nk nz
  · exact Checkpoint.grows4 k nk nz
  · exact Checkpoint.grows5 k nk nz
  · exact Checkpoint.grows6 k nk nz
  · exact Checkpoint.grows7 k nk nz
  · exact Checkpoint.grows8 k nk nz
  · exact Checkpoint.grows9 k nk nz
  · exact Checkpoint.grows10 k nk nz
  · exact Checkpoint.grows11 k nk nz
  · exact Checkpoint.grows12 k nk nz
  · exact Checkpoint.grows13 k nk nz
  · exact Checkpoint.grows14 k nk nz
  · exact Checkpoint.grows15 k nk nz
  · exact Checkpoint.grows16 k nk nz
  · exact Checkpoint.grows17 k nk nz
  · exact Checkpoint.grows18 k nk nz
  · exact Checkpoint.grows19 k nk nz
  · exact Checkpoint.grows20 k nk nz
  · exact Checkpoint.grows21 k nk nz
  · exact Checkpoint.grows22 k nk nz
  · exact Checkpoint.grows23 k nk nz
