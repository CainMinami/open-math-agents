import OMAReductions.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1

-- Credit: @knewberg. KRvK, A358339 corrected edition, oeis-a358339-c2.R2.H2.R1.H3.R1.H2.R1.H1. Central bounds for Black to move.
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

-- Band/Lane
section
/-!
Local play on a long straight edge. Coordinates are taken with the
defender on the bottom side. The distance is in individual plies.
-/
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

def Apart (w b : ℤ × ℤ) : Prop :=
  w.1 < b.1-1 ∨ b.1+1 < w.1 ∨ w.2 < b.2-1 ∨ b.2+1 < w.2

def Lane (k : ℕ) (w r b : ℤ × ℤ) : Prop :=
  b.2 = 0 ∧ w.2 = 2 ∧
    ((w.1=b.1 ∧ r.2=0 ∧ (r.1+2 ≤ b.1 ∨ b.1+2 ≤ r.1)) ∨
     (2 ≤ k ∧ (w.1=b.1-1 ∨ w.1=b.1+1) ∧ w.1+r.1=2*b.1 ∧ 2 ≤ r.2) ∨
     (4 ≤ k ∧ w.1=b.1 ∧ 3 ≤ r.2))

lemma rowMate {n : ℕ} {x i : ℤ} (far : i+2 ≤ x ∨ x+2 ≤ i) :
    MateIn n 0 ⟨(x,2),(i,0),(x,0),false⟩ := by
  rw [MateIn]
  refine ⟨by simp,zero_slides (by simp only [ne_eq,Prod.ext_iff]; omega) rfl (by simp),?_⟩
  rintro ⟨⟨a,c⟩,on,adj,ne,na,e⟩
  simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
  have hc : c=0 := by omega
  subst c
  rcases e with eq|h
  · simp only [Prod.ext_iff] at eq
    omega
  · exact h (zero_slides (by simp only [ne_eq,Prod.ext_iff]; omega) rfl (by simp))

lemma lowerRook {n : ℕ} {x i s : ℤ} (hh : 0 ≤ i) (hi : i < n)
    (far : i+2 ≤ x ∨ x+2 ≤ i) (hs : 2 ≤ s) :
    MateIn n 1 ⟨(x,2),(i,s),(x,0),true⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inl ⟨rfl,(x,2),(i,0),Or.inr ⟨rfl,?_,?_,?_,?_⟩,rowMate far⟩)
  · simp only [OnBoard]; omega
  · simp
  · simp only [ne_eq, Prod.ext_iff]; omega
  · rw [slide_box]
    refine ⟨by simp only [ne_eq,Prod.ext_iff]; omega,Or.inl rfl,?_⟩
    rintro z (rfl|rfl) _ _ <;> simp only <;> omega

lemma shiftedTwo {n : ℕ} {a i s x : ℤ} (h : a=x-1 ∨ a=x+1) (hi : a+i=2*x)
    (hs : 2 ≤ s) (ro : OnBoard n (i,s)) (al : 0 ≤ a) (ar : a < n) :
    MateIn n 2 ⟨(a,2),(i,s),(x,0),false⟩ := by
  simp only [OnBoard] at ro
  rw [MateIn]
  refine Or.inr (Or.inr ⟨by simp,⟨(a,0),?_,by simp only [ne_eq,Prod.ext_iff];omega⟩,?_⟩)
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp only [OnBoard]; omega
    · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le]; omega
    · simp
    · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le]; omega
    · intro e
      have := (lines e).2
      simp only at this
      omega
  · rintro ⟨u,v⟩ ⟨on,adj,ne,na,alt⟩
    simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
    have nu : u ≠ i := by
      intro e
      subst u
      rcases alt with eq|no
      · simp only [Prod.ext_iff] at eq
        omega
      · apply no
        rw [Attacked,slide_box]
        refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inl rfl,?_⟩
        rintro z rfl _ _
        simp only
        omega
    have e : u = a := by omega
    have f : v = 0 := by omega
    subst u v
    exact ⟨by simp only [ne_eq,Prod.ext_iff];omega,lowerRook ro.1 ro.2.1 (by omega) hs⟩

/- After a sidestep Black can be pinned between the white king and rook. -/
lemma followSide {n : ℕ} {x u i s : ℤ} (h : u=x-1 ∨ u=x+1)
    (hl : 2 ≤ x) (hr : x+2 < n) (hs : 3 ≤ s) (ro : OnBoard n (i,s)) :
    MateIn n 3 ⟨(x,2),(i,s),(u,0),true⟩ := by
  let j := 2*u-x
  let v := if j=i then (2:ℤ) else s
  have hj : j=x-2 ∨ j=x+2 := by unfold j;omega
  have hv : 2 ≤ v ∧ v < n := by
    have a := ro.2.2.2
    simp only at a
    unfold v
    split <;> omega
  have jv : OnBoard n (j,v) := by simp only [OnBoard]; omega
  rw [MateIn]
  refine Or.inr (Or.inl ⟨rfl,(x,2),(j,v),Or.inr ⟨rfl,jv,?_,?_,?_⟩,
    shiftedTwo (by omega) (by unfold j;omega) hv.1 jv (by omega) (by omega)⟩)
  · simp only [ne_eq,Prod.ext_iff]; omega
  · simp only [ne_eq,Prod.ext_iff]; omega
  · rw [slide_box]
    unfold v
    split
    · refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inl (by simp only;omega),?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega
    · refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inr rfl,?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega

lemma alignedMove {n : ℕ} {x u i s : ℤ} (h : u=x-1 ∨ u=x+1)
    (l : 0 ≤ u) (r : u < n) (ne : u ≠ i) (hs : 2 ≤ s) :
    BMove n (x,2) (i,s) (x,0) (u,0) := by
  refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
  · simp only [OnBoard];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · simp
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · intro e
    have := (lines e).2
    simp only at this
    omega

lemma laneWins {n k : ℕ} {w r b : ℤ × ℤ} (ro : OnBoard n r)
    (hl : 2 ≤ b.1) (hr : b.1+2 < n) (h : Lane k w r b) :
    MateIn n k ⟨w,r,b,false⟩ := by
  rcases w with ⟨a,v⟩
  rcases r with ⟨i,s⟩
  rcases b with ⟨x,y⟩
  simp only [Lane] at h hl hr
  obtain ⟨rfl,rfl,p⟩ := h
  rcases p with ⟨rfl,rfl,h⟩|⟨e,h,d,l⟩|⟨e,rfl,l⟩
  · exact mono (Nat.zero_le _) (rowMate h)
  · exact mono e (shiftedTwo h d l ro (by omega) (by omega))
  · apply mono e
    rw [MateIn]
    refine Or.inr (Or.inr ⟨by simp,?_,?_⟩)
    · let u := if a-1=i then a+1 else a-1
      have hu : (u=a-1 ∨ u=a+1) ∧ u≠i := by unfold u;split <;> omega
      exact ⟨(u,0),alignedMove hu.1 (by omega) (by omega) hu.2 (by omega),
        by simp only [ne_eq,Prod.ext_iff];omega⟩
    · rintro ⟨u,v⟩ ⟨on,adj,ne,na,_⟩
      simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
      obtain rfl : v=0 := by omega
      exact ⟨by simp only [ne_eq,Prod.ext_iff];omega,followSide (by omega) hl hr l ro⟩

end EndgameBand
end

-- Band/Force
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

lemma replies {n k : ℕ} {w r b u : ℤ × ℤ}
    (h : MateIn n k ⟨w,r,b,false⟩) (mv : BMove n w r b u) :
    u ≠ r ∧ ∃ j a c, j+2 ≤ k ∧ WMove n w r u a c ∧ MateIn n j ⟨a,c,u,false⟩ := by
  rcases split_win h with ⟨_,_,z⟩|⟨_,_,h,_⟩|⟨l,e,_,_,all⟩
  · exact (z ⟨u,mv⟩).elim
  · cases h
  obtain ⟨ne,g⟩ := all u mv
  rcases split_win g with ⟨a,_⟩|⟨j,d,_,a,c,m,q⟩|⟨_,_,a,_⟩
  · cases a
  · exact ⟨ne,j,a,c,by omega,m,q⟩
  · cases a

lemma nonmate {n k : ℕ} {w r b : ℤ × ℤ}
    (h : MateIn n k ⟨w,r,b,false⟩) (ne : ¬ Attacked w r b) :
    2 ≤ k ∧ ∃ u, BMove n w r b u := by
  rcases split_win h with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,_,⟨u,m,_⟩,_⟩
  · exact (ne a).elim
  · cases a
  · obtain ⟨_,j,_,_,e,_⟩ := replies h m
    exact ⟨by omega,u,m⟩

/- A defender on the long bottom edge can run away from a rook sitting
on the same rank as the attacking king. A horizontal slide to switch
sides would cross that king. -/
lemma blockedCrossing {n j : ℕ} {x u i s : ℤ} {a c : ℤ × ℤ}
    (_side : u=x-1 ∨ u=x+1)
    (other : (u=x-1 ∧ x < i) ∨ (u=x+1 ∧ i < x))
    (hs : 2 ≤ s) (mv : WMove n (x,2) (i,s) (u,0) a c)
    (q : Lane j a c (u,0)) : 2 ≤ j ∧ 3 ≤ s := by
  simp only [Lane] at q
  rcases mv with ⟨rfl,_⟩ | ⟨rfl,_,_,_,slide⟩
  · simp only at q
    omega
  · have p := (slide_box _ _ _).mp slide
    have dir := p.2.1
    have z := p.2.2 (x,2) (.inl rfl)
    simp only [ne_eq,Prod.ext_iff] at dir z q
    rcases q.2.2 with h|h|h
    · omega
    · have g := z (by omega) (by omega)
      omega
    · omega

def Shelter (n k : ℕ) (b : ℤ × ℤ) : Prop :=
  (k:ℤ)+1 < 2*b.1 ∧ 2*b.1+k+1 < 2*((n:ℤ)-1) ∧ 2*b.2+k+1 < 2*((n:ℤ)-1)

lemma alignedNeed {n k : ℕ} {x i s : ℤ}
    (on : OnBoard n (i,s)) (hs : 2 ≤ s) (ne : ((x,2) : ℤ × ℤ) ≠ (i,s))
    (h : MateIn n k ⟨(x,2),(i,s),(x,0),false⟩) (room : Shelter n k (x,0))
    (ih : ∀ j < k, ∀ {a c u : ℤ × ℤ}, OnBoard n c → OnBoard n u → a ≠ c →
      Apart a u → MateIn n j ⟨a,c,u,false⟩ → Shelter n j u → Lane j a c u) :
    4 ≤ k ∧ 3 ≤ s := by
  simp only [Shelter] at room
  let u := if i < x then x+1 else x-1
  have hu : u=x-1 ∨ u=x+1 := by unfold u; split <;> omega
  have hn : u≠i := by unfold u; split <;> omega
  have m := alignedMove (n:=n) hu (by omega) (by omega) hn hs
  obtain ⟨_,j,a,c,e,mv,q⟩ := replies h m
  have hc : OnBoard n c ∧ a≠c ∧ Apart a (u,0) := by
    rcases mv with ⟨rfl,_,_,g,d,b⟩|⟨rfl,hc,g,_⟩
    · exact ⟨on,g,clearance d b⟩
    · exact ⟨hc,Ne.symm g,by simp [Apart]⟩
  have z := ih j (by omega) hc.1 m.1 hc.2.1 hc.2.2 q (by simp only [Shelter]; omega)
  by_cases g : x=i
  · subst i
    have no : s ≠ 2 := fun e => ne (Prod.ext rfl e.symm)
    have l : 3 ≤ s := by omega
    have jj : 2 ≤ j := by
      by_contra bad
      simp only [Lane] at z
      rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only at z <;> omega
    omega
  · have o : (u=x-1 ∧ x < i) ∨ (u=x+1 ∧ i < x) := by unfold u;split <;> omega
    have := blockedCrossing hu o hs mv z
    omega

lemma laneNecessary {n k : ℕ} {w r b : ℤ × ℤ}
    (ro : OnBoard n r) (bo : OnBoard n b) (ne : w ≠ r) (sep : Apart w b)
    (win : MateIn n k ⟨w,r,b,false⟩) (room : Shelter n k b) :
    Lane k w r b := by
  induction k using Nat.strong_induction_on generalizing w r b with
  | h k ih =>
    obtain ⟨z,_,f⟩ := edge_test win sep ro.2.2.1 bo.2.2.1 room.1 room.2.1 room.2.2
    obtain ⟨v,d,e⟩ := f rfl
    refine ⟨z,v,?_⟩
    rcases e with eq|⟨a,c,g⟩
    · rcases w with ⟨a,V⟩
      rcases b with ⟨x,y⟩
      rcases r with ⟨i,s⟩
      simp only at z v d eq
      subst V y a
      by_cases hs : s=0
      · subst s
        left
        refine ⟨rfl,rfl,?_⟩
        simp only
        by_contra bad
        by_cases he : x=i
        · subst i
          obtain ⟨_,⟨⟨u,j⟩,on,adj,en,na,alt⟩⟩ := nonmate win (fun h => (lines h).1 rfl)
          simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj en na
          obtain rfl : j=0 := by omega
          rcases alt with g|g
          · simp only [Prod.ext_iff] at g; omega
          · exact g (zero_slides (by simp only [ne_eq,Prod.ext_iff];omega) rfl (by simp))
        · have m : BMove n (x,2) (i,0) (x,0) (i,0) := by
            refine ⟨ro,?_,?_,?_,Or.inl rfl⟩ <;> simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
          exact (replies win m).1 rfl
      · have l := ro.2.2.1
        simp only at l
        have g := alignedNeed ro (by omega) ne win room (fun j hj => ih j hj)
        exact Or.inr (Or.inr ⟨g.1,rfl,g.2⟩)
    · have nt : ¬ Attacked w r b := by
        intro h
        have := (lines h).2
        omega
      exact Or.inr (Or.inl ⟨(nonmate win nt).1,a,by omega,g⟩)

end EndgameBand
end

-- Band/Chase
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

/- Black can keep moving left or toward an interior rank. If White's king ever comes within
one file while Black takes a vertical step, the three distant edges
would force Black onto the bottom rank, a contradiction. -/
lemma chase {n k : ℕ} {w r b : ℤ × ℤ}
    (hn : 6 ≤ n) (hk : k ≤ n) (bo : OnBoard n b) (ro : OnBoard n r)
    (right : 2*b.1+k ≤ 2*((n:ℤ)-1))
    (high : 2*b.2+k ≤ 2*((n:ℤ)-1))
    (win : MateIn n k ⟨w,r,b,false⟩) :
    w.1 ≤ b.1+1 ∨ 2*w.1 ≤ (k:ℤ)+4 := by
  induction k using Nat.strong_induction_on generalizing w r b with
  | h k ih =>
    by_contra! bad
    let x := if b.1=0 then (1:ℤ) else b.1-1
    have low := bo.1
    have alt : (b.1=0 ∧ x=1) ∨ (1 ≤ b.1 ∧ x=b.1-1) := by
      unfold x; split <;> omega
    have xx : 0 ≤ x ∧ x < n ∧ x ≠ b.1 ∧ |b.1-x| ≤ 1 := by
      have := bo.2.1
      rw [abs_le];omega
    let y := if b.2≤1 then b.2+1 else b.2-1
    have hy : 1 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1 ∧ 2*y+(k:ℤ) < 2*((n:ℤ)-1)+2 := by
      have := bo.2.2.1
      rw [abs_le]
      unfold y; split <;> omega
    have yy : 0 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1 := by omega
    have far : ∀ i j, (i=b.1 ∨ i=x) → (j=b.2 ∨ j=y) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      rintro i j a _ ⟨h,_⟩
      rw [abs_le] at h
      omega
    obtain ⟨u,m,ix,jy⟩ := replyClear (r:=r) bo far xx yy
    obtain ⟨_,j,a,c,lt,mv,sub⟩ := replies win m
    have au : OnBoard n c ∧ w.1 ≤ a.1+1 ∧ Apart a u := by
      rcases mv with ⟨rfl,_,⟨_,o,_⟩,_,e,f⟩|⟨rfl,on,_⟩
      · rw [abs_le] at o
        exact ⟨ro,by omega,clearance e f⟩
      · refine ⟨on,by omega,Or.inr (Or.inl ?_)⟩
        omega
    have hh : 2*u.2+j ≤ 2*((n:ℤ)-1) := by omega
    have l := ih j (by omega) (by omega) m.1 au.1 (by omega) hh sub
    have q := au.2.1
    have eq : u.1=b.1 := by omega
    have neigh : u.2=y := jy.resolve_left (fun e => m.2.1.1 (Prod.ext eq e).symm)
    have hs : 2*u.2+j+1 < 2*((n:ℤ)-1) := by unfold y at *; split at neigh <;> omega
    have z := (edge_test sub au.2.2 au.1.2.2.1 m.1.2.2.1
      (by simp;omega) (by simp;omega) (by simp;omega)).1
    have := bo.2.2.1
    omega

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

-- Band/Rim
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

def Strip (n : ℕ) (a A : ℤ) : Prop :=
  A = a ∨ ((n:ℤ)-2 ≤ a ∧ (n:ℤ)-2 ≤ A)

def Zone (n p i : ℕ) (b : Sq) : Prop :=
  i ≤ n+1 ∧ i+8 < 2*n ∧
  b.1+4 ≤ (n:ℤ) ∧ b.2+4 ≤ (n:ℤ) ∧
  2*b.1+i+p ≤ 2*(n:ℤ)-1 ∧ 2*b.2+i+p ≤ 2*(n:ℤ)-1

def Rim (n p : ℕ) : Prop :=
  ∀ {k : ℕ} {w r b : Sq}, b.1+4=(n:ℤ) → Zone n p (k+1) b →
    OnBoard n b → OnBoard n r → w ≠ r → Apart w b →
    MateIn n k ⟨w,r,b,false⟩ → Lane k w r b

lemma strictRim {n p : ℕ} (_size : 6 ≤ n) (gap : 2 ≤ p) : Rim n p := by
  intro k w r b h z bo ro ne sep win
  apply laneNecessary ro bo ne sep win
  unfold Zone at z
  unfold Shelter
  omega

lemma laneStrip {n k : ℕ} {w r b R : Sq} (hn : 6 ≤ n)
    (hx : b.1+4=(n:ℤ)) (x : Strip n r.1 R.1) (y : Strip n r.2 R.2) :
    Lane k w r b ↔ Lane k w R b := by
  have level : (r.2=0 ↔ R.2=0) ∧ (2 ≤ r.2 ↔ 2 ≤ R.2) ∧ (3 ≤ r.2 ↔ 3 ≤ R.2) := by
    unfold Strip at y; omega
  have dist : (r.1+2 ≤ b.1 ∨ b.1+2 ≤ r.1) ↔ (R.1+2 ≤ b.1 ∨ b.1+2 ≤ R.1) := by
    unfold Strip at x; omega
  have mid : (w.1=b.1-1 ∨ w.1=b.1+1) →
      (w.1+r.1=2*b.1 ↔ w.1+R.1=2*b.1) := by
    unfold Strip at x; omega
  unfold Lane
  rw [level.1,level.2.1,level.2.2,dist]
  by_cases a : w.1=b.1-1 ∨ w.1=b.1+1
  · rw [mid a]
  · simp [a]

lemma rimIff {n p k : ℕ} {w r b R : Sq} (hn : 6 ≤ n) (rim : Rim n p)
    (z : Zone n p (k+1) b) (bo : OnBoard n b) (ro : OnBoard n r) (ro' : OnBoard (n+1) R)
    (ne : w ≠ r) (ne' : w ≠ R) (sep : Apart w b) (hx : b.1+4=(n:ℤ))
    (x : Strip n r.1 R.1) (y : Strip n r.2 R.2) :
    MateIn n k ⟨w,r,b,false⟩ ↔ MateIn (n+1) k ⟨w,R,b,false⟩ := by
  have g := laneStrip (w:=w) (k:=k) hn hx x y
  constructor
  · intro h
    exact laneWins ro' (by omega) (by omega) (g.mp (rim hx z bo ro ne sep h))
  · intro h
    have room : Shelter (n+1) k b := by
      unfold Zone at z
      unfold Shelter
      omega
    have bo' : OnBoard (n+1) b := by unfold OnBoard at *; omega
    exact laneWins ro (by omega) (by omega) (g.mpr (laneNecessary ro' bo' ne' sep h room))

lemma swapOn {n : ℕ} {w : Sq} (h : OnBoard n w) : OnBoard n w.swap :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

lemma swapZone {n p i : ℕ} {b : Sq} (h : Zone n p i b) : Zone n p i b.swap := by
  simp only [Zone,Prod.fst_swap,Prod.snd_swap] at *; tauto

lemma nearEnd {n p k : ℕ} {w r b R : Sq} (hn : 6 ≤ n) (rim : Rim n p)
    (z : Zone n p (k+1) b) (bo : OnBoard n b) (ro : OnBoard n r) (ro' : OnBoard (n+1) R)
    (ne : w ≠ r) (ne' : w ≠ R) (sep : Apart w b)
    (x : Strip n r.1 R.1) (y : Strip n r.2 R.2)
    (cut : b.1+4=(n:ℤ) ∨ b.2+4=(n:ℤ)) :
    MateIn n k ⟨w,r,b,false⟩ ↔ MateIn (n+1) k ⟨w,R,b,false⟩ := by
  rcases cut with hx|hy
  · exact rimIff hn rim z bo ro ro' ne ne' sep hx x y
  · rw [swapMate,swapMate (n:=n+1)]
    refine rimIff hn rim (swapZone z) (swapOn bo) (swapOn ro) (swapOn ro') ?_ ?_ ?_ hy y x
    · exact mt (fun h => Prod.swap_injective h) ne
    · exact mt (fun h => Prod.swap_injective h) ne'
    · simp only [Apart,Prod.fst_swap,Prod.snd_swap]
      unfold Apart at sep; tauto

def Core (n : ℕ) (z : Sq) : Prop := z.1+2 < n ∧ z.2+2 < n

lemma insideWin {n p k : ℕ} {w r b : Sq} {m : ℕ}
    (hn : 6 ≤ n) (big : n ≤ m) (bo : OnBoard n b) (ro : OnBoard m r)
    (z : Zone n p (k+1) b) (h : MateIn m k ⟨w,r,b,false⟩) : Core n w := by
  have bn : OnBoard m b := by unfold OnBoard at *; omega
  unfold Zone at z
  have a := chase (by omega) (by omega) bn ro (by omega) (by omega) h
  have d := chase (by omega) (by omega) (swapOn bn) (swapOn ro)
    (by simp only [Prod.fst_swap];omega) (by simp only [Prod.snd_swap];omega) (swapMate.mp h)
  simp only [Prod.fst_swap] at d
  unfold Core
  omega

end EndgameBand
end

-- Band/Compare
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

lemma more {n : ℕ} {u : Sq} (h : OnBoard n u) : OnBoard (n+1) u := by
  unfold OnBoard at *;omega

lemma less {n : ℕ} {u : Sq} (c : Core n u) (h : OnBoard (n+1) u) : OnBoard n u := by
  unfold Core at c
  unfold OnBoard at *;omega

lemma keep {n : ℕ} (u : ℤ) : Strip n u u := Or.inl rfl

lemma view {n : ℕ} {z : Sq} (h : Core n z) (a A : Sq)
    (x : Strip n a.1 A.1) (y : Strip n a.2 A.2) :
    (z.1=a.1 ↔ z.1=A.1) ∧ (z.2=a.2 ↔ z.2=A.2) ∧
    (z.1<a.1 ↔ z.1<A.1) ∧ (a.1<z.1 ↔ A.1<z.1) ∧
    (z.2<a.2 ↔ z.2<A.2) ∧ (a.2<z.2 ↔ A.2<z.2) := by
  unfold Strip at x y
  unfold Core at h
  omega

lemma stripStep {n : ℕ} (hn : 6 ≤ n) {r R : ℤ} (hr : 0 ≤ r) (hr1 : r < n)
    (hR : 0 ≤ R) (hR1 : R < ((n+1:ℕ):ℤ)) (h : Strip n r R) :
    (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < ((n+1:ℕ):ℤ) ∧ Strip n s S ∧ (r=s ↔ R=S)) ∧
    (∀ S, 0 ≤ S → S < ((n+1:ℕ):ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ Strip n s S ∧ (r=s ↔ R=S)) := by
  have pair := axis_step (n:=n) (d:=0) (E:=Strip n) (by omega) (Or.inl rfl)
    (by intros; simp [Strip]) ⟨hr,hr1⟩ ⟨hR,by omega⟩ h
  constructor
  · intro s a b
    obtain ⟨u,i,j,g⟩ := pair.1 _ a b
    exact ⟨u,i,by omega,g⟩
  · intro S a b
    exact pair.2 _ a (by omega)

lemma stripEq {n : ℕ} {r R u : Sq} (cu : Core n u)
    (rx : Strip n r.1 R.1) (ry : Strip n r.2 R.2) : (u=r ↔ u=R) := by
  have g := view cu r R rx ry
  rw [Prod.ext_iff,Prod.ext_iff]
  exact and_congr g.1 g.2.1

lemma hit {n : ℕ} {w r R u : Sq} (cw : Core n w) (cu : Core n u)
    (rx : Strip n r.1 R.1) (ry : Strip n r.2 R.2) :
    Attacked w r u ↔ Attacked w R u := by
  have q := view cu r R rx ry
  refine corresponding_slide (F:=id) rx ry (keep u.1) (keep u.2)
    (by simpa only [eq_comm] using q.1) (by simpa only [eq_comm] using q.2.1) ?_ ?_ ?_
  · exact fun _ h => h
  · exact fun z h => ⟨z,h,rfl⟩
  · rintro _ rfl
    exact view cw

lemma rook {n : ℕ} {w r R b s S : Sq} (cw : Core n w) (cb : Core n b)
    (rx : Strip n r.1 R.1) (ry : Strip n r.2 R.2)
    (sx : Strip n s.1 S.1) (sy : Strip n s.2 S.2)
    (ex : r.1=s.1 ↔ R.1=S.1) (ey : r.2=s.2 ↔ R.2=S.2) :
    (s ≠ w ∧ s ≠ b ∧ Slide (fun z => z=w ∨ z=b) r s ↔
      S ≠ w ∧ S ≠ b ∧ Slide (fun z => z=w ∨ z=b) R S) := by
  have same : ∀ u, Core n u → (s=u ↔ S=u) := by
    intro u hu
    rw [eq_comm,eq_comm (a:=S)]
    exact stripEq hu sx sy
  rw [ne_eq,ne_eq,ne_eq,ne_eq,same w cw,same b cb]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    corresponding_slide (F:=id) rx ry sx sy ex ey ?_ ?_ ?_
  · exact fun _ h => h
  · exact fun z h => ⟨z,h,rfl⟩
  · rintro _ (rfl|rfl)
    · exact view cw
    · exact view cb

lemma bSep {n : ℕ} {w r b u : Sq} (h : BMove n w r b u) : Apart w u := by
  have a := clearance h.2.2.1 h.2.2.2.1
  unfold Apart
  omega

/- Stop the simulation at the first encounter with distance three
from an old edge that will be extended. There the bounded game has an exact description. -/
set_option maxHeartbeats 1600000 in
lemma compareBand {n p : ℕ} (hn : 6 ≤ n) (rim : Rim n p)
    (k : ℕ) (w r b R : Sq) (t : Bool)
    (hb : OnBoard n b) (hr : OnBoard n r) (hr' : OnBoard (n+1) R)
    (rx : Strip n r.1 R.1) (ry : Strip n r.2 R.2)
    (sep : Apart w b) (ne : w ≠ r) (ne' : w ≠ R)
    (room : Zone n p (k+if t then 0 else 1) b) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn (n+1) k ⟨w,R,b,t⟩ := by
  induction k using Nat.strong_induction_on generalizing w r b R t with
  | h k ih =>
    by_cases e : MateIn n k ⟨w,r,b,t⟩ ∨ MateIn (n+1) k ⟨w,R,b,t⟩
    case neg => exact iff_of_false (fun h => e (.inl h)) (fun h => e (.inr h))
    by_cases stop : t=false ∧ (b.1+4=(n:ℤ) ∨ b.2+4=(n:ℤ))
    · obtain ⟨rfl,cut⟩ := stop
      exact nearEnd hn rim room hb hr hr' ne ne' sep rx ry cut
    have cb : Core n b := by unfold Core;unfold Zone at room;omega
    have ab : ∀ u, KAdj b u → Core n u := by
      rintro u ⟨_,h,g⟩
      simp only [abs_le] at h g
      unfold Core;unfold Zone at room;omega
    have cw : t=false → Core n w := by
      rintro rfl
      exact e.elim (insideWin hn le_rfl hb hr room) (insideWin hn (by omega) hb hr' room)
    have whiteStep : ∀ j < k, Zone n p (j+1) b := by
      unfold Zone at room ⊢
      intro j hj
      omega
    have blackStep : t=false → ∀ j < k, ∀ u, KAdj b u → Zone n p j u := by
      rintro rfl j hj u ⟨_,a,c⟩
      have cont : ¬ (b.1+4=(n:ℤ) ∨ b.2+4=(n:ℤ)) := fun h => stop ⟨rfl,h⟩
      simp only [abs_le] at a c
      simp only [Zone,Bool.false_eq_true,if_false] at room ⊢
      omega
    have equal : ∀ u, Core n u → (u=r ↔ u=R) := fun _ h => stripEq h rx ry
    have black : t=false → ∀ u, KAdj b u → (BMove n w r b u ↔ BMove (n+1) w R b u) := by
      intro ht u ha
      have cu := ab u ha
      have eq : OnBoard n u ↔ OnBoard (n+1) u := ⟨more,less cu⟩
      simp only [BMove,eq,equal u cu,hit (cw ht) cu rx ry]
    have xs := stripStep hn hr.1 hr.2.1 hr'.1 hr'.2.1 rx
    have ys := stripStep hn hr.2.2.1 hr.2.2.2 hr'.2.2.1 hr'.2.2.2 ry
    apply replay_iff_strategy (fun ht => hit (cw ht) cb rx ry)
    · intro ht u hu
      have au := hu.2.1
      exact ⟨u,(black ht u au).mp hu,equal u (ab u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (bSep hu) ne ne' (blackStep ht j hj u au)⟩
    · intro ht u h
      have hu := (black ht u h.2.1).mpr h
      exact ⟨u,hu,equal u (ab u h.2.1),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (bSep hu) ne ne' (blackStep ht j hj u h.2.1)⟩
    · rintro a c (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩) ⟨l,hl,win⟩
      · have ca := insideWin hn le_rfl hb hr (whiteStep l hl) win
        have en := mt (equal a ca).mpr e
        exact ⟨a,R,Or.inl ⟨rfl,more h,au,en,g,q⟩,fun j hj =>
          ih j hj a c b R false hb hr hr' rx ry (clearance g q) e en (whiteStep j hj)⟩
      · have ca := insideWin hn le_rfl hb h (whiteStep l hl) win
        obtain ⟨u,i,f,x,e⟩ := xs.1 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.1 _ h.2.2.1 h.2.2.2
        have on : OnBoard (n+1) (u,v) := ⟨i,f,g,q⟩
        have m := (rook (s:=c) (S:=(u,v)) ca cb rx ry x y e d).mp mv
        exact ⟨a,(u,v),Or.inr ⟨rfl,on,m⟩,
          fun j hj => ih j hj a c b (u,v) false hb h on x y sep mv.1.symm m.1.symm (whiteStep j hj)⟩
    · rintro a C (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩) ⟨l,hl,win⟩
      · have ca := insideWin hn (by omega) hb hr' (whiteStep l hl) win
        have en := mt (equal a ca).mp e
        exact ⟨a,r,Or.inl ⟨rfl,less ca h,au,en,g,q⟩,
          fun j hj => ih j hj a r b C false hb hr hr' rx ry (clearance g q) en e (whiteStep j hj)⟩
      · have ca := insideWin hn (by omega) hb h (whiteStep l hl) win
        obtain ⟨u,i,f,x,e⟩ := xs.2 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.2 _ h.2.2.1 h.2.2.2
        have on : OnBoard n (u,v) := ⟨i,f,g,q⟩
        have m := (rook (s:=(u,v)) (S:=C) ca cb rx ry x y e d).mpr mv
        exact ⟨a,(u,v),Or.inr ⟨rfl,on,m⟩,
          fun j hj => ih j hj a (u,v) b C false hb on h x y sep m.1.symm mv.1.symm (whiteStep j hj)⟩

end EndgameBand
end

-- Band/Growth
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

/- A discrete intermediate-value argument for remoteness. If layer k were
missing with the rook on the last file and the defending king on the left,
every step in the pursuit would keep the upper bound strictly below k.
But the file constraint of edge_test fails far enough along the edge. -/
lemma lastFile {n k : ℕ} (hn6 : 6 ≤ n) (hn : k ≤ n) :
    ∃ p : Pos, HasDTM (n+1) k p ∧ p.wr.1 = (n : ℤ) ∧ 2*p.bk.1 ≤ (n : ℤ) := by
  have hn3 : 3 ≤ n := by omega
  rcases k with _|j
  · exact ⟨_, file_mate hn3 0 (by omega) (by omega),rfl,by simp⟩
  by_contra none
  have drop : ∀ {p : Pos}, Legal (n+1) p → p.wr.1 = (n : ℤ) → 2*p.bk.1 ≤ (n : ℤ) →
      MateIn (n+1) (j+1) p → MateIn (n+1) j p := by
    intro p leg hr hb win
    by_contra h
    refine none ⟨p, ⟨leg,win,?_⟩,hr,hb⟩
    intro i hi
    by_contra! e
    exact h (mono (by omega) hi)
  have hj : 1 ≤ j := by
    by_contra lt
    have h := drop (wall_legal hn3 (a:=0) (x:=0) (by omega) (by omega)
      (by omega) (by omega) true) rfl (by simp)
      (mono (by omega) (oppose hn3 0 (by omega) (by omega)))
    obtain rfl : j = 0 := by omega
    simp [MateIn] at h
  have bounded : ∀ i : ℕ, i ≤ (j+1)/2 →
      MateIn (n+1) j ⟨((i:ℤ)+2,2),(n,1),(i,0),true⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro h
      have e : (i:ℤ)+3 ≤ n := by omega
      have slow : 0 < (i:ℤ) → MateIn (n+1) j ⟨((i:ℤ)+1,2),(n,1),((i:ℤ)-1,0),true⟩ := by
        intro hi
        have prev := ih (i-1) (by omega) (by omega)
        rw [show ((i-1 : ℕ):ℤ) = (i:ℤ)-1 by omega,
          show (i:ℤ)-1+2 = (i:ℤ)+1 by omega] at prev
        exact prev
      have ha := run_left hn3 hj i (by omega) e slow
      have hb := drop (wall_legal hn3 (a:=(i:ℤ)+1) (x:=i) (by omega) (by omega)
        (by omega) (by omega) false) rfl (by simp only;omega) ha
      exact drop (wall_legal hn3 (a:=(i:ℤ)+2) (x:=i) (by omega) (by omega)
        (by omega) (by omega) true) rfl (by simp only;omega) (keep_up hn3 i (by omega) e hb)
  have bad := bounded ((j+1)/2) le_rfl
  obtain ⟨l,hl,t,h⟩ := parity bad
  simp only [if_true] at t
  have hh := (edge_test h (by simp only;omega) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp; omega)).2.1 rfl rfl
  simp only at hh
  omega


/- All positions of exact DTM k can be carried to the (n+1)-board.
The new far-file orbit cannot occur among the images. Consequently
the count increases even without assuming that the larger layer is
nonempty. -/
set_option maxHeartbeats 3000000 in
theorem grow {n k : ℕ} (hn6 : 6 ≤ n) (hn : k ≤ n)
    (transfer : ∀ (w r b : ℤ × ℤ) (t : Bool), HasDTM n k ⟨w,r,b,t⟩ →
      let d := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
      let f := fun z : ℤ × ℤ => (z.1+d b.1,z.2+d b.2)
      HasDTM (n+1) k ⟨f w,f r,f b,t⟩) : A n k < A (n+1) k := by
  classical
  let d := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let u := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let place := fun (b z : ℤ × ℤ) => (z.1+d b.1,z.2+d b.2)
  let undo := fun (b z : ℤ × ℤ) => (z.1-u b.1,z.2-u b.2)
  let up := fun p : Pos =>
    Pos.mk (place p.bk p.wk) (place p.bk p.wr) (place p.bk p.bk) p.wtm
  let down := fun p : Pos =>
    Pos.mk (undo p.bk p.wk) (undo p.bk p.wr) (undo p.bk p.bk) p.wtm
  have stay (a x : ℤ) : x+d a-u (a+d a) = x := by
    simp only [u,d]
    split_ifs <;> omega
  have flip (a x : ℤ) : (n:ℤ)-(x+d a)-u ((n:ℤ)-(a+d a)) = (n:ℤ)-1-x := by
    simp only [u,d]
    split_ifs <;> omega
  have point (i : Fin 8) (b z : ℤ × ℤ) :
      undo (d4Apply (n+1) i (place b b)) (d4Apply (n+1) i (place b z)) = d4Apply n i z := by
    fin_cases i <;> simp [d4Apply,place,undo,stay,flip]
  have invert (p : Pos) (i : Fin 8) : down (mapPos (n+1) i (up p)) = mapPos n i p := by
    simp only [down,up,mapPos,point]
  have decode (p : Pos) : down '' orbit (n+1) (up p) = orbit n p := by
    ext q
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(invert _ _).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,invert _ _⟩
  have retain : ∀ p, HasDTM n k p → HasDTM (n+1) k (up p) := by
    rintro ⟨w,r,b,t⟩ h
    exact transfer w r b t h
  obtain ⟨p,hp,hw,hb⟩ := lastFile hn6 hn
  have miss : ∀ q, Legal n q → p ∉ orbit (n+1) (up q) := by
    rintro q h ⟨i,eq⟩
    have on := h.2.1
    unfold OnBoard at on
    have e := (congrArg (fun s : Pos => s.wr.1) eq).trans hw
    have j : 2*(mapPos (n+1) i (up q)).bk.1 ≤ (n:ℤ) := by rwa [eq]
    fin_cases i <;> simp [mapPos,d4Apply,up,place,d] at e j <;> split_ifs at * <;> omega
  let W := fun m => {o : Set Pos | ∃ q, HasDTM m k q ∧ o = orbit m q}
  let _ : Nonempty Pos := ⟨p⟩
  have reps : ∀ o ∈ W n, ∃ q, HasDTM n k q ∧ o = orbit n q := fun _ h => h
  choose! rep hrep heq using reps
  let f := fun o => orbit (n+1) (up (rep o))
  have inj : Set.InjOn f (W n) := by
    intro a ha b h e
    have g := congrArg (fun s => down '' s) e
    dsimp only [f] at g
    rw [decode,decode] at g
    exact (heq a ha).trans (g.trans (heq b h).symm)
  have strict : f '' W n ⊂ W (n+1) := by
    constructor
    · rintro _ ⟨o,h,rfl⟩
      exact ⟨_,retain _ (hrep o h),rfl⟩
    · intro cover
      obtain ⟨o,h,e⟩ := cover (show orbit (n+1) p ∈ W (n+1) from ⟨p,hp,rfl⟩)
      apply miss (rep o) (hrep o h).1
      change p ∈ f o
      rw [e]
      exact ⟨0,rfl⟩
  change (W n).ncard < (W (n+1)).ncard
  rw [← inj.ncard_image]
  exact Set.ncard_lt_ncard strict (finite_orbits _ _)

end EndgameBand
end

-- Band/Center
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

def dir (n : ℕ) (a : ℤ) : ℤ := if 2*a < n then 0 else 1
def direction (n : ℕ) (b : Sq) : Sq := (dir n b.1, dir n b.2)
def shift (d z : Sq) : Sq := (z.1+d.1,z.2+d.2)

lemma oriented {n : ℕ} (b z : Sq) :
    orient (n+1) (direction n b) (shift (direction n b) z) = orient n (direction n b) z := by
  simp only [orient,direction,shift,dir,Prod.ext_iff]
  split_ifs <;> simp <;> omega

lemma smaller {n : ℕ} (b : Sq) :
    2*(orient n (direction n b) b).1 < n ∧ 2*(orient n (direction n b) b).2 < n := by
  simp only [orient,direction,dir]
  split_ifs <;> omega

lemma reflectOn {n : ℕ} {x : Sq} (d : Sq) (h : OnBoard n x) :
    OnBoard n (orient n d x) := by
  simp only [orient,OnBoard] at h ⊢; split_ifs <;> omega

lemma centered {n p k : ℕ} (hn : 6 ≤ n) (rim : Rim n p)
    (band : 2*(k/2)+p ≤ 2*(n/2)) (dim : k/2+5 ≤ n) {w r b : Sq} {t : Bool}
    (leg : Legal n ⟨w,r,b,t⟩) (par : k%2 = if t then 1 else 0) :
    HasDTM n k ⟨w,r,b,t⟩ →
      let d := direction n b
      HasDTM (n+1) k ⟨shift d w,shift d r,shift d b,t⟩ := by
  let d := direction n b
  intro h
  obtain ⟨hw,hr,hb,ne1,ne2,ne3,na,nt⟩ := leg
  have a : d.1=0 ∨ d.1=1 := by simp only [d,direction,dir];split <;> simp
  have c : d.2=0 ∨ d.2=1 := by simp only [d,direction,dir];split <;> simp
  have tr : ∀ j ≤ k, MateIn n j ⟨w,r,b,t⟩ ↔
      MateIn (n+1) j ⟨shift d w,shift d r,shift d b,t⟩ := by
    intro j hj
    rw [orientMate d,orientMate (n:=n+1) d]
    simp only [d,oriented]
    have e : orient n d w ≠ orient n d r := by
      simp only [ne_eq,Prod.ext_iff,orient] at ne1 ⊢
      split_ifs <;> omega
    have sep : Apart (orient n d w) (orient n d b) := by
      have sp := clearance (w:=w) (b:=b) ne3 na
      simp only [Apart,orient]
      split_ifs <;> omega
    apply compareBand hn rim j _ _ _ _ t (reflectOn d hb) (reflectOn d hr)
      (more (reflectOn d hr)) (keep _) (keep _) sep e e
    have small : 2*(orient n d b).1 < n ∧ 2*(orient n d b).2 < n := smaller b
    unfold Zone
    cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at par ⊢ <;> omega
  have emb : ∀ z, OnBoard n z → OnBoard (n+1) (shift d z) := by
    intro z on
    simp only [OnBoard,shift] at on ⊢;omega
  refine ⟨?_,(tr k le_rfl).mp h.2.1,?_⟩
  · refine ⟨emb _ hw,emb _ hr,emb _ hb,?_,?_,?_,?_,?_⟩
    · simpa [shift,Prod.ext_iff] using ne1
    · simpa [shift,Prod.ext_iff] using ne2
    · simpa [shift,Prod.ext_iff] using ne3
    · simpa [shift,KAdj,Prod.ext_iff] using na
    · intro hq h'
      apply nt hq
      simp only [shift,Attacked,slide_box,ne_eq,Prod.ext_iff] at h' ⊢
      simpa using h'
  · intro j hj
    by_contra! bad
    exact (Nat.not_le_of_gt bad) (h.2.2 ((tr j bad.le).mpr hj))

theorem promote {n p k : ℕ} (hn : 6 ≤ n) (hk : k ≤ n) (rim : Rim n p)
    (band : 2*(k/2)+p ≤ 2*(n/2)) (dim : k/2+5 ≤ n) : A n k < A (n+1) k := by
  apply grow hn hk
  intro w r b t h
  obtain ⟨i,e,m,g⟩ := parity h.2.1
  have d := h.2.2 g
  have eq := le_antisymm e d
  subst i
  exact centered hn rim band dim h.1 m h

theorem strictBand {n k : ℕ} (hn : 6 ≤ n) (h : k/2 < n/2) (dim : k/2+5 ≤ n) :
    A n k < A (n+1) k :=
  promote hn (by omega) (strictRim (p:=2) hn le_rfl) (by omega) dim

end EndgameBand
end

-- Band/Geometry
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

def TwoTest (x w v u j : ℤ) : Prop :=
  (u ≤ x ∧ j=0 ∧ v=2 ∧ w=u) ∨
  (u=x+1 ∧ ((w=u-2 ∧ (v=j ∨ (j=0 ∧ v=1))) ∨ (j=0 ∧ v=2 ∧ u-1 ≤ w)))

def FourTest (x w i s u j : ℤ) : Prop :=
  j=0 ∧ (s=1 → w=u ∨ (w+i=2*u ∧ (w=u-1 ∨ w=u+1)) ∨
    (u=x+1 ∧ i=u-1 ∧ u-1 ≤ w ∧ w ≤ u+1))

def Try (x y w v i s : ℤ) (test : ℤ → ℤ → Prop) : Prop :=
  ∀ u j : ℤ, x-1 ≤ u → u ≤ x+1 → y-1 ≤ j → j ≤ y+1 → 0 ≤ j →
    (u≠x ∨ j≠y) → (w < u-1 ∨ u+1 < w ∨ v < j-1 ∨ j+1 < v) →
    ((i ≠ u ∧ s ≠ j) ∨ (i=u ∧ s=j)) →
    (i≠u ∨ s≠j) ∧ test u j

set_option maxHeartbeats 5000000 in
lemma twoGeometry {w v i s x y : ℤ} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (sep : w < x-1 ∨ x+1 < w ∨ v < y-1 ∨ y+1 < v)
    (ne : i ≠ x ∨ s ≠ y)
    (test : Try x y w v i s (TwoTest x w v)) :
    y=0 ∧ v=2 ∧ ((w=x ∧ ((s=0 ∧ (i+2 ≤ x ∨ x+2 ≤ i)) ∨ (i=x-1 ∧ 1 ≤ s))) ∨
      ((w=x-1 ∨ w=x+1) ∧ w+i=2*x ∧ 2 ≤ s)) := by
  unfold Try TwoTest at test
  have t0 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 40) only

set_option maxHeartbeats 5000000 in
lemma fourGeometry {w v i s x y : ℤ} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (sep : w < x-1 ∨ x+1 < w ∨ v < y-1 ∨ y+1 < v)
    (ne : i ≠ x ∨ s ≠ y)
    (test : Try x y w v i s (FourTest x w i s)) :
    y=0 ∧ v=2 ∧ s ≠ 1 ∧ (w=x ∨
      ((w=x-1 ∨ w=x+1) ∧ w+i=2*x ∧ 2 ≤ s)) := by
  unfold Try FourTest at test
  have t0 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 40) only

end EndgameBand
end

-- Band/Two
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

lemma testReply {n : ℕ} {w r b : Sq} {i j : ℤ} (on : OnBoard n (i,j))
    (a : b.1-1 ≤ i) (c : i ≤ b.1+1) (d : b.2-1 ≤ j) (e : j ≤ b.2+1)
    (g : i ≠ b.1 ∨ j ≠ b.2)
    (l : w.1 < i-1 ∨ i+1 < w.1 ∨ w.2 < j-1 ∨ j+1 < w.2)
    (m : (r.1 ≠ i ∧ r.2 ≠ j) ∨ (r.1 = i ∧ r.2 = j)) : BMove n w r b (i,j) := by
  refine ⟨on,⟨by simp only [ne_eq,Prod.ext_iff];omega,by rw [abs_le];omega,by rw [abs_le];omega⟩,
    by simp only [ne_eq,Prod.ext_iff];omega,?_,?_⟩
  · rintro ⟨_,u,v⟩
    rw [abs_le] at u v
    omega
  · rcases m with h|h
    · right
      intro att
      have ha := (lines att).2
      omega
    · exact Or.inl (Prod.ext h.1.symm h.2.symm)

lemma rightMate {n : ℕ} {w c b : Sq}
    (h : MateIn n 0 ⟨w,c,b,false⟩) (sp : Apart w b) (on : OnBoard n b)
    (low : 1 ≤ b.1) (top : b.2+1 < n) :
    (w.1=b.1-2 ∧ (w.2=b.2 ∨ (b.2=0 ∧ w.2=1))) ∨
    (b.2=0 ∧ w.2=2 ∧ b.1-1 ≤ w.1) := by
  simp only [MateIn] at h
  obtain ⟨_,att,z⟩ := h
  have safe : ∀ i j : ℤ, b.1-1 ≤ i → i ≤ b.1 → b.2-1 ≤ j → j ≤ b.2+1 →
      0 ≤ j → (i ≠ b.1 ∨ j ≠ b.2) →
      ((c.1 ≠ i ∧ c.2 ≠ j) ∨ (c.1=i ∧ c.2=j)) →
      b.1-2 ≤ w.1 ∧ i-1 ≤ w.1 ∧ w.1 ≤ i+1 ∧ j-1 ≤ w.2 ∧ w.2 ≤ j+1 := by
    intro i j l r a d e f g
    have ob := on.2.1
    by_contra bad
    exact z ⟨(i,j),testReply (by simp only [OnBoard];omega) l (by omega) a d f (by omega) g⟩
  have hb := on.2.2.1
  have ⟨ne,q⟩ := lines att
  simp only [ne_eq,Prod.ext_iff] at ne
  unfold Apart at sp
  rcases q with col|row
  · left
    have l := safe (b.1-1) b.2 (by omega) (by omega) (by omega) (by omega)
      hb (by omega) (by omega)
    have u := safe (b.1-1) (b.2+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have v := safe b.1 (b.2+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have up : b.2 ≤ w.2 := by
      by_cases h : c.2=b.2+1
      · have := v (by omega);omega
      · have := u (by omega);omega
    by_cases e : b.2=0
    · omega
    have u' := safe (b.1-1) (b.2-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have v' := safe b.1 (b.2-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    by_cases h : c.2=b.2-1
    · have := v' (by omega);omega
    · have := u' (by omega);omega
  · right
    have u := safe b.1 (b.2+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    by_cases e : b.2=0
    · omega
    have l := safe b.1 (b.2-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    omega

lemma checkTry {n k : ℕ} {w r b : Sq} (ro : OnBoard n r) (_bo : OnBoard n b)
    (l : 2 ≤ b.1) (right : b.1+1 < n) (high : b.2+2 < n)
    (h : MateIn n k ⟨w,r,b,false⟩)
    (T : ℤ → ℤ → Prop)
    (sub : ∀ {a c u : Sq} {j : ℕ}, j+2 ≤ k →
      b.1-1 ≤ u.1 → u.1 ≤ b.1+1 → b.2-1 ≤ u.2 → u.2 ≤ b.2+1 →
      OnBoard n u → OnBoard n c → Apart a u → a≠c → c≠u →
      r.1≠u.1 → r.2≠u.2 →
      WMove n w r u a c → MateIn n j ⟨a,c,u,false⟩ → T u.1 u.2) :
    Try b.1 b.2 w.1 w.2 r.1 r.2 T := by
  intro x y a d e f g ne sp m
  have mv := testReply (n:=n) (b:=b) (w:=w) (r:=r) (i:=x) (j:=y)
    (by simp only [OnBoard];omega) a d e f ne sp m
  obtain ⟨nu,j,A,C,p,q,z⟩ := replies h mv
  have nn : r.1 ≠ x ∨ r.2 ≠ y := by simp only [ne_eq,Prod.ext_iff] at nu;omega
  refine ⟨nn,sub (a:=A) (c:=C) (u:=(x,y)) p a d e f mv.1 ?_ ?_ ?_ ?_ (by simp only;omega) (by simp only;omega) q z⟩
  · rcases q with ⟨rfl,_⟩|⟨_,t,_⟩
    · exact ro
    · exact t
  · rcases q with ⟨_,_,_,_,i,o⟩|⟨rfl,_⟩
    · exact clearance i o
    · exact sp
  · rcases q with ⟨rfl,_,_,i,_⟩|⟨rfl,_,i,_⟩
    · exact i
    · exact i.symm
  · rcases q with ⟨rfl,_⟩|⟨_,_,_,i,_⟩
    · exact nu.symm
    · exact i

def Extra (k : ℕ) (w r b : Sq) : Prop :=
  2 ≤ k ∧ b.2=0 ∧ w.2=2 ∧ w.1=b.1 ∧ r.1=b.1-1 ∧ 1 ≤ r.2

lemma twoEnd {n k : ℕ} {w r b : Sq}
    (ro : OnBoard n r) (bo : OnBoard n b) (sp : Apart w b) (rb : r ≠ b)
    (l : 2 ≤ b.1) (right : b.1+2=n) (high : b.2+2<n)
    (h : MateIn n k ⟨w,r,b,false⟩) (k2 : k ≤ 2) :
    Lane k w r b ∨ Extra k w r b := by
  have t : Try b.1 b.2 w.1 w.2 r.1 r.2 (TwoTest b.1 w.1 w.2) := by
    apply checkTry ro bo l (by omega) high h
    intro a c u j lt xl xr yl yr ou oc sep ne _ x y mv g
    obtain rfl : j=0 := by omega
    have eq : a=w := by
      rcases mv with ⟨rfl,_⟩|⟨eq,_⟩
      · rw [MateIn] at g
        exact ((lines g.2.1).2.elim x y).elim
      · exact eq
    subst a
    by_cases side : u.1 ≤ b.1
    · have q := laneNecessary oc ou ne sep g (by unfold Shelter;omega)
      simp only [Lane] at q
      exact Or.inl ⟨side,q.1,q.2.1,by omega⟩
    · exact Or.inr ⟨by omega,rightMate g sep ou (by omega) (by omega)⟩
  have out := twoGeometry bo.2.2.1 ro.2.2.1 sp
    (by simp only [ne_eq,Prod.ext_iff] at rb;omega) t
  by_cases e : 2 ≤ k
  · unfold Lane Extra
    omega
  · have d : Shelter n 0 b := by unfold Shelter;omega
    obtain ⟨j,le,p,g⟩ := EndgameBand.parity h
    simp only [Bool.false_eq_true,if_false] at p
    obtain rfl : j=0 := by omega
    have att := g
    simp only [MateIn] at att
    have rline := (lines att.2.1).2
    unfold Lane Extra
    omega

end EndgameBand
end

-- Band/Full
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

def Next (n k : ℕ) (b : Sq) : Prop :=
  ∀ {j : ℕ} {a c u : Sq}, j+2 ≤ k →
    b.1-1 ≤ u.1 → u.1 ≤ b.1+1 → b.2-1 ≤ u.2 → u.2 ≤ b.2+1 →
    OnBoard n u → OnBoard n c → Apart a u → a≠c → c≠u →
    MateIn n j ⟨a,c,u,false⟩ →
    Lane j a c u ∨ (u.1=b.1+1 ∧ Extra j a c u)

lemma alignedNext {n k : ℕ} {x i s : ℤ}
    (on : OnBoard n (i,s)) (hs : 2 ≤ s) (ne : ((x,2) : Sq) ≠ (i,s))
    (h : MateIn n k ⟨(x,2),(i,s),(x,0),false⟩) (room : 1 ≤ x ∧ x+1 < n)
    (ih : Next n k (x,0)) : 4 ≤ k ∧ 3 ≤ s := by
  let u := if i < x then x+1 else x-1
  have hu : u=x-1 ∨ u=x+1 := by unfold u; split <;> omega
  have hn : u≠i := by unfold u; split <;> omega
  have m := alignedMove (n:=n) hu (by omega) (by omega) hn hs
  obtain ⟨_,j,a,c,e,mv,q⟩ := replies h m
  have hc : OnBoard n c ∧ a≠c ∧ Apart a (u,0) := by
    rcases mv with ⟨rfl,_,_,g,d,b⟩|⟨rfl,hc,g,_⟩
    · exact ⟨on,g,clearance d b⟩
    · exact ⟨hc,Ne.symm g,by simp [Apart]⟩
  have cu : c ≠ (u,0) := by
    rcases mv with ⟨rfl,_⟩|⟨_,_,_,g,_⟩
    · simp only [ne_eq,Prod.ext_iff];omega
    · exact g
  have z := ih e (by simp only;omega) (by simp only;omega) (by simp) (by simp)
    m.1 hc.1 hc.2.2 hc.2.1 cu q
  rcases z with z|⟨up,ex⟩
  case inr =>
    simp only [Extra] at ex
    simp only at up
    have side : i < x := by unfold u at up;split at up <;> omega
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only at ex <;> omega
  by_cases g : x=i
  · subst i
    have no : s ≠ 2 := fun e => ne (Prod.ext rfl e.symm)
    have l : 3 ≤ s := by omega
    have jj : 2 ≤ j := by
      by_contra bad
      simp only [Lane] at z
      rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only at z <;> omega
    omega
  · have o : (u=x-1 ∧ x < i) ∨ (u=x+1 ∧ i < x) := by unfold u;split <;> omega
    have := blockedCrossing hu o hs mv z
    omega


lemma conclude {n k : ℕ} {w r b : Sq}
    (ro : OnBoard n r) (ne : w≠r)
    (win : MateIn n k ⟨w,r,b,false⟩) (room : 1 ≤ b.1 ∧ b.1+1 < n)
    (next : Next n k b)
    (z : b.2=0) (v : w.2=2) (d : r.2 ≠ 1)
    (e : w.1=b.1 ∨ ((w.1=b.1-1 ∨ w.1=b.1+1) ∧ w.1+r.1=2*b.1 ∧ 2 ≤ r.2)) :
    Lane k w r b := by
    refine ⟨z,v,?_⟩
    rcases e with eq|⟨a,c,g⟩
    · rcases w with ⟨a,V⟩
      rcases b with ⟨x,y⟩
      rcases r with ⟨i,s⟩
      simp only at z v d eq
      subst V y a
      by_cases hs : s=0
      · subst s
        left
        refine ⟨rfl,rfl,?_⟩
        simp only
        by_contra bad
        by_cases he : x=i
        · subst i
          obtain ⟨_,⟨⟨u,j⟩,on,adj,en,na,alt⟩⟩ := nonmate win (fun h => (lines h).1 rfl)
          simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj en na
          obtain rfl : j=0 := by omega
          rcases alt with g|g
          · simp only [Prod.ext_iff] at g; omega
          · exact g (zero_slides (by simp only [ne_eq,Prod.ext_iff];omega) rfl (by simp))
        · have m : BMove n (x,2) (i,0) (x,0) (i,0) := by
            refine ⟨ro,?_,?_,?_,Or.inl rfl⟩ <;> simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
          exact (replies win m).1 rfl
      · have l := ro.2.2.1
        simp only at l
        have g := alignedNext ro (by omega) ne win room next
        exact Or.inr (Or.inr ⟨g.1,rfl,g.2⟩)
    · have nt : ¬ Attacked w r b := by
        intro h
        have := (lines h).2
        omega
      exact Or.inr (Or.inl ⟨(nonmate win nt).1,a,by omega,g⟩)


lemma fourEnd {n k : ℕ} {w r b : Sq}
    (ro : OnBoard n r) (bo : OnBoard n b) (sp : Apart w b) (ne : w≠r) (rb : r≠b)
    (l : 3 ≤ b.1) (right : b.1+3=n) (high : b.2+3<n)
    (h : MateIn n k ⟨w,r,b,false⟩) (k4 : k ≤ 4) : Lane k w r b := by
  have next : Next n k b := by
    intro j a c u e xl xr yl yr ou oc sep ac cu win
    by_cases z : u.1=b.1+1
    · exact (twoEnd oc ou sep cu (by omega) (by omega) (by omega) win (by omega)).imp_right
        (fun g => ⟨z,g⟩)
    exact Or.inl (laneNecessary oc ou ac sep win (by unfold Shelter;omega))
  have t : Try b.1 b.2 w.1 w.2 r.1 r.2 (FourTest b.1 w.1 r.1 r.2) := by
    apply checkTry ro bo (by omega) (by omega) (by omega) h
    intro a c u j e xl xr yl yr ou oc sep ac cu x y mv win
    have g := next e xl xr yl yr ou oc sep ac cu win
    unfold FourTest
    rcases mv with ⟨rfl,_,⟨_,p,_⟩,_⟩|⟨rfl,_,_,_,slide⟩
    · rw [abs_le] at p
      simp only [Lane,Extra] at g
      grind only
    · have dir := ((slide_box _ _ _).mp slide).2.1
      simp only [Lane,Extra] at g
      grind only
  obtain ⟨z,v,d,g⟩ := fourGeometry bo.2.2.1 ro.2.2.1 sp
    (by simp only [ne_eq,Prod.ext_iff] at rb;omega) t
  exact conclude ro ne h (by omega) next z v d g

lemma sixEnd {n k : ℕ} {w r b : Sq}
    (ro : OnBoard n r) (bo : OnBoard n b) (sp : Apart w b) (ne : w≠r)
    (l : 4 ≤ b.1) (right : b.1+4=n) (high : b.2+4<n)
    (h : MateIn n k ⟨w,r,b,false⟩) (k6 : k ≤ 6) : Lane k w r b := by
  have nx : ∀ {j : ℕ} {a c u : Sq}, j+2 ≤ k →
      b.1-1 ≤ u.1 → u.1 ≤ b.1+1 → b.2-1 ≤ u.2 → u.2 ≤ b.2+1 →
      OnBoard n u → OnBoard n c → Apart a u → a≠c → c≠u →
      MateIn n j ⟨a,c,u,false⟩ → Lane j a c u := by
    intro j a c u e xl xr yl yr ou oc sep ac cu win
    by_cases z : u.1=b.1+1
    · exact fourEnd oc ou sep ac cu (by omega) (by omega) (by omega) win (by omega)
    exact laneNecessary oc ou ac sep win (by unfold Shelter;omega)
  have next : Next n k b := by
    intro j a c u e xl xr yl yr ou oc sep ac cu win
    exact Or.inl (nx e xl xr yl yr ou oc sep ac cu win)
  have t : Try b.1 b.2 w.1 w.2 r.1 r.2 (fun i j => j=0 ∧
      (r.2=1 → w.1=i ∨ (w.1+r.1=2*i ∧ (w.1=i-1 ∨ w.1=i+1)))) := by
    apply checkTry ro bo (by omega) (by omega) (by omega) h
    intro a c u j e xl xr yl yr ou oc sep ac cu x y mv win
    have g := nx e xl xr yl yr ou oc sep ac cu win
    refine ⟨g.1,?_⟩
    intro hs
    unfold Lane at g
    rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,slide⟩
    · omega
    · have dir := ((slide_box _ _ _).mp slide).2.1
      omega
  obtain ⟨z,v,d,g⟩ := trap bo.2.2.1 ro.2.2.1 sp t
  exact conclude ro ne h (by omega) next z v d (by omega)

theorem fullRim {n : ℕ} (hn : 8 ≤ n) : Rim n 0 := by
  intro k w r b hx z bo ro ne sp h
  unfold Zone at z
  by_cases hi : b.2+4<n
  · exact sixEnd ro bo sp ne (by omega) hx hi h (by omega)
  have g := sixEnd (reflectOn (0,1) ro) (reflectOn (0,1) bo)
    (w:=orient n (0,1) w) (by simp [Apart,orient] at sp ⊢;omega)
    (by simp [ne_eq,Prod.ext_iff,orient] at ne ⊢;omega)
    (by simp [orient];omega) (by simp [orient];omega) (by simp [orient];omega)
    ((orientMate (0,1)).mp h) (by omega)
  have d := g.1
  simp only [orient] at d
  norm_num at d
  omega

theorem allLarge {n k : ℕ} (hn : 9 ≤ n) (hk : k ≤ n) : A n k < A (n+1) k :=
  promote (by omega) hk (fullRim (by omega)) (by omega) (by omega)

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

-- Band/Masks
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

def bit (x : ℕ) (g : G) (n : ℕ) : Prop := x.testBit (idx n g) = true

def below (n : ℕ) (a : Axis) (t : ℕ) :=
  stripe (n^6) (stride n a * n) (stride n a * t)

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
  rw [stripeBit (by positivity) (Nat.mul_le_mul_left _ ht) hd h.lt,decide_eq_true_eq]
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

def lit (n : ℕ) (a : Axis) (i : ℕ) := below n a (i+1) &&& neg n (below n a i)
lemma blit (h : OK n g) (a : Axis) {i : ℕ} (hi : i < n) :
    bit (lit n a i) g n ↔ val g a = i := by
  unfold lit;rw [band,bneg h,bit_below h _ _ hi,bit_below h _ _ hi.le];omega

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

-- Band/Jump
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

def eq (n : ℕ) (a b : Axis) := select n a (lit n b)
def lt (n : ℕ) (a b : Axis) := select n b (below n a)
def dif (n : ℕ) (a b : Axis) := neg n (eq n a b)

lemma beq (h : OK n g) (a b : Axis) : bit (eq n a b) g n ↔ val g a=val g b := by
  have e := h.bound a
  unfold eq
  rw [bselect h,blit h _ (by omega),Int.toNat_of_nonneg e.1,eq_comm]

lemma blt (h : OK n g) (a b : Axis) : bit (lt n a b) g n ↔ val g a < val g b := by
  have e := h.bound b
  unfold lt
  rw [bselect h,bit_below h _ _ (by omega),Int.toNat_of_nonneg e.1]

def beside (n : ℕ) (a : Axis) (i : ℕ) :=
  below n a (min n (i+2)) &&& neg n (below n a (i-1)) &&& neg n (lit n a i)

lemma bbeside (h : OK n g) (a : Axis) {i : ℕ} (l : i<n) :
    bit (beside n a i) g n ↔ val g a ≠ i ∧ |val g a - i| ≤ 1 := by
  have e := h.bound a
  simp only [beside,band,bneg h,bit_below h a _ (min_le_left n (i+2)),
    bit_below h a (i-1) (by omega),blit h a l,abs_le]
  omega

def near (n : ℕ) (a b : Axis) := eq n a b ||| select n b (beside n a)

lemma bnear (h : OK n g) (a b : Axis) :
    bit (near n a b) g n ↔ |val g a-val g b| ≤ 1 := by
  have e := h.bound b
  unfold near
  rw [bor,beq h,bselect h,bbeside h _ (by omega),Int.toNat_of_nonneg e.1,abs_le]
  omega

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

-- H2/EvenPlus
section
/- The missed-orbit and injection arguments are adapted from the H1 proof
and @minimumnz's R2, following the construction attributed to @chaselario.
The integer part of the number of move pairs is the relevant parameter. -/
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
open EndgameBand
namespace LongGame
/- A discrete intermediate-value argument for remoteness. If layer k were
missing with the rook on the last file and the defending king on the left,
every step in the pursuit would keep the upper bound strictly below k.
But the file constraint of edge_test fails far enough along the edge. -/
lemma extraOrbit {n k : ℕ} (hn6 : 6 ≤ n) (hn : k/2 ≤ n/2) :
    ∃ p : Pos, HasDTM (n+1) k p ∧ p.wr.1 = (n : ℤ) ∧ 2*p.bk.1 ≤ (n : ℤ) := by
  have hn3 : 3 ≤ n := by omega
  rcases k with _|j
  · exact ⟨_, file_mate hn3 0 (by omega) (by omega),rfl,by simp⟩
  by_contra none
  have drop : ∀ {p : Pos}, Legal (n+1) p → p.wr.1 = (n : ℤ) → 2*p.bk.1 ≤ (n : ℤ) →
      MateIn (n+1) (j+1) p → MateIn (n+1) j p := by
    intro p leg hr hb win
    by_contra h
    refine none ⟨p, ⟨leg,win,?_⟩,hr,hb⟩
    intro i hi
    by_contra! e
    exact h (mono (by omega) hi)
  have hj : 1 ≤ j := by
    by_contra lt
    have h := drop (wall_legal hn3 (a:=0) (x:=0) (by omega) (by omega)
      (by omega) (by omega) true) rfl (by simp)
      (mono (by omega) (oppose hn3 0 (by omega) (by omega)))
    obtain rfl : j = 0 := by omega
    simp [MateIn] at h
  have bounded : ∀ i : ℕ, i ≤ (j+1)/2 →
      MateIn (n+1) j ⟨((i:ℤ)+2,2),(n,1),(i,0),true⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro h
      have e : (i:ℤ)+3 ≤ n := by omega
      have slow : 0 < (i:ℤ) → MateIn (n+1) j ⟨((i:ℤ)+1,2),(n,1),((i:ℤ)-1,0),true⟩ := by
        intro hi
        have prev := ih (i-1) (by omega) (by omega)
        rw [show ((i-1 : ℕ):ℤ) = (i:ℤ)-1 by omega,
          show (i:ℤ)-1+2 = (i:ℤ)+1 by omega] at prev
        exact prev
      have ha := run_left hn3 hj i (by omega) e slow
      have hb := drop (wall_legal hn3 (a:=(i:ℤ)+1) (x:=i) (by omega) (by omega)
        (by omega) (by omega) false) rfl (by simp only;omega) ha
      exact drop (wall_legal hn3 (a:=(i:ℤ)+2) (x:=i) (by omega) (by omega)
        (by omega) (by omega) true) rfl (by simp only;omega) (keep_up hn3 i (by omega) e hb)
  have bad := bounded ((j+1)/2) le_rfl
  obtain ⟨l,hl,t,h⟩ := parity bad
  simp only [if_true] at t
  have hh := (edge_test h (by simp only;omega) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp; omega)).2.1 rfl rfl
  simp only at hh
  omega


/- All positions of exact DTM k can be carried to the (n+1)-board.
The new far-file orbit cannot occur among the images. Consequently
the count increases even without assuming that the larger layer is
nonempty. -/
set_option maxHeartbeats 3000000 in
theorem growFurther {n k : ℕ} (hn6 : 6 ≤ n) (hn : k/2 ≤ n/2)
    (transfer : ∀ (w r b : ℤ × ℤ) (t : Bool), HasDTM n k ⟨w,r,b,t⟩ →
      let d := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
      let f := fun z : ℤ × ℤ => (z.1+d b.1,z.2+d b.2)
      HasDTM (n+1) k ⟨f w,f r,f b,t⟩) : A n k < A (n+1) k := by
  classical
  let d := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let u := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let place := fun (b z : ℤ × ℤ) => (z.1+d b.1,z.2+d b.2)
  let undo := fun (b z : ℤ × ℤ) => (z.1-u b.1,z.2-u b.2)
  let up := fun p : Pos =>
    Pos.mk (place p.bk p.wk) (place p.bk p.wr) (place p.bk p.bk) p.wtm
  let down := fun p : Pos =>
    Pos.mk (undo p.bk p.wk) (undo p.bk p.wr) (undo p.bk p.bk) p.wtm
  have stay (a x : ℤ) : x+d a-u (a+d a) = x := by
    simp only [u,d]
    split_ifs <;> omega
  have flip (a x : ℤ) : (n:ℤ)-(x+d a)-u ((n:ℤ)-(a+d a)) = (n:ℤ)-1-x := by
    simp only [u,d]
    split_ifs <;> omega
  have point (i : Fin 8) (b z : ℤ × ℤ) :
      undo (d4Apply (n+1) i (place b b)) (d4Apply (n+1) i (place b z)) = d4Apply n i z := by
    fin_cases i <;> simp [d4Apply,place,undo,stay,flip]
  have invert (p : Pos) (i : Fin 8) : down (mapPos (n+1) i (up p)) = mapPos n i p := by
    simp only [down,up,mapPos,point]
  have decode (p : Pos) : down '' orbit (n+1) (up p) = orbit n p := by
    ext q
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(invert _ _).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,invert _ _⟩
  have retain : ∀ p, HasDTM n k p → HasDTM (n+1) k (up p) := by
    rintro ⟨w,r,b,t⟩ h
    exact transfer w r b t h
  obtain ⟨p,hp,hw,hb⟩ := extraOrbit hn6 hn
  have miss : ∀ q, Legal n q → p ∉ orbit (n+1) (up q) := by
    rintro q h ⟨i,eq⟩
    have on := h.2.1
    unfold OnBoard at on
    have e := (congrArg (fun s : Pos => s.wr.1) eq).trans hw
    have j : 2*(mapPos (n+1) i (up q)).bk.1 ≤ (n:ℤ) := by rwa [eq]
    fin_cases i <;> simp [mapPos,d4Apply,up,place,d] at e j <;> split_ifs at * <;> omega
  let W := fun m => {o : Set Pos | ∃ q, HasDTM m k q ∧ o = orbit m q}
  let _ : Nonempty Pos := ⟨p⟩
  have reps : ∀ o ∈ W n, ∃ q, HasDTM n k q ∧ o = orbit n q := fun _ h => h
  choose! rep hrep heq using reps
  let f := fun o => orbit (n+1) (up (rep o))
  have inj : Set.InjOn f (W n) := by
    intro a ha b h e
    have g := congrArg (fun s => down '' s) e
    dsimp only [f] at g
    rw [decode,decode] at g
    exact (heq a ha).trans (g.trans (heq b h).symm)
  have strict : f '' W n ⊂ W (n+1) := by
    constructor
    · rintro _ ⟨o,h,rfl⟩
      exact ⟨_,retain _ (hrep o h),rfl⟩
    · intro cover
      obtain ⟨o,h,e⟩ := cover (show orbit (n+1) p ∈ W (n+1) from ⟨p,hp,rfl⟩)
      apply miss (rep o) (hrep o h).1
      change p ∈ f o
      rw [e]
      exact ⟨0,rfl⟩
  change (W n).ncard < (W (n+1)).ncard
  rw [← inj.ncard_image]
  exact Set.ncard_lt_ncard strict (finite_orbits _ _)


theorem pairs {n k : ℕ} (hn : 9 ≤ n) (hk : k/2 ≤ n/2) :
    A n k < A (n+1) k := by
  apply growFurther (by omega) hk
  intro w r b t h
  obtain ⟨i,e,m,g⟩ := parity h.2.1
  have eq := le_antisymm e (h.2.2 g)
  subst i
  exact centered (by omega) (fullRim (by omega)) (by omega) (by omega) h.1 m h

theorem largeEven {n : ℕ} (hn : 9 ≤ n) (even : n%2=0) :
    A n (n+1) < A (n+1) (n+1) :=
  pairs hn (by omega)

end LongGame
end

-- H2/Region
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
open EndgameBand
namespace LongGame

/- Extend the local game comparison in H1 beyond k = n.
The proof reuses the H1 edge classification when a king reaches
the boundary and the same move correspondence before that point. -/
def Region (n i : ℕ) (b : Sq) : Prop :=
  i+8 < 2*n ∧ b.1+4 ≤ (n:ℤ) ∧ b.2+4 ≤ (n:ℤ) ∧
  2*b.1+i ≤ 2*(n:ℤ)-1 ∧ 2*b.2+i ≤ 2*(n:ℤ)-1

/- Black can keep moving left or toward an interior rank. If White's king ever comes within
one file while Black takes a vertical step, the three distant edges
would force Black onto the bottom rank, a contradiction. -/
lemma longChase {n k : ℕ} {w r b : ℤ × ℤ}
    (hn : 6 ≤ n) (hk : k+8 ≤ 2*n) (bo : OnBoard n b) (ro : OnBoard n r)
    (right : 2*b.1+k ≤ 2*((n:ℤ)-1))
    (high : 2*b.2+k ≤ 2*((n:ℤ)-1))
    (win : MateIn n k ⟨w,r,b,false⟩) :
    w.1 ≤ b.1+1 ∨ 2*w.1 ≤ (k:ℤ)+4 := by
  induction k using Nat.strong_induction_on generalizing w r b with
  | h k ih =>
    by_contra! bad
    let x := if b.1=0 then (1:ℤ) else b.1-1
    have low := bo.1
    have alt : (b.1=0 ∧ x=1) ∨ (1 ≤ b.1 ∧ x=b.1-1) := by
      unfold x; split <;> omega
    have xx : 0 ≤ x ∧ x < n ∧ x ≠ b.1 ∧ |b.1-x| ≤ 1 := by
      have := bo.2.1
      rw [abs_le];omega
    let y := if b.2≤1 then b.2+1 else b.2-1
    have hy : 1 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1 ∧ 2*y+(k:ℤ) < 2*((n:ℤ)-1)+2 := by
      have := bo.2.2.1
      rw [abs_le]
      unfold y; split <;> omega
    have yy : 0 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1 := by omega
    have far : ∀ i j, (i=b.1 ∨ i=x) → (j=b.2 ∨ j=y) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      rintro i j a _ ⟨h,_⟩
      rw [abs_le] at h
      omega
    obtain ⟨u,m,ix,jy⟩ := replyClear (r:=r) bo far xx yy
    obtain ⟨_,j,a,c,lt,mv,sub⟩ := replies win m
    have au : OnBoard n c ∧ w.1 ≤ a.1+1 ∧ Apart a u := by
      rcases mv with ⟨rfl,_,⟨_,o,_⟩,_,e,f⟩|⟨rfl,on,_⟩
      · rw [abs_le] at o
        exact ⟨ro,by omega,clearance e f⟩
      · refine ⟨on,by omega,Or.inr (Or.inl ?_)⟩
        omega
    have hh : 2*u.2+j ≤ 2*((n:ℤ)-1) := by omega
    have l := ih j (by omega) (by omega) m.1 au.1 (by omega) hh sub
    have q := au.2.1
    have eq : u.1=b.1 := by omega
    have neigh : u.2=y := jy.resolve_left (fun e => m.2.1.1 (Prod.ext eq e).symm)
    have hs : 2*u.2+j+1 < 2*((n:ℤ)-1) := by unfold y at *; split at neigh <;> omega
    have z := (edge_test sub au.2.2 au.1.2.2.1 m.1.2.2.1
      (by simp;omega) (by simp;omega) (by simp;omega)).1
    have := bo.2.2.1
    omega

lemma longInside {n k : ℕ} {w r b : Sq} {m : ℕ}
    (hn : 6 ≤ n) (big : n ≤ m) (bo : OnBoard n b) (ro : OnBoard m r)
    (z : Region n (k+1) b) (h : MateIn m k ⟨w,r,b,false⟩) : Core n w := by
  have bn : OnBoard m b := by unfold OnBoard at *; omega
  unfold Region at z
  have a := longChase (by omega) (by omega) bn ro (by omega) (by omega) h
  have d := longChase (by omega) (by omega) (swapOn bn) (swapOn ro)
    (by simp only [Prod.fst_swap];omega) (by simp only [Prod.snd_swap];omega) (swapMate.mp h)
  simp only [Prod.fst_swap] at d
  unfold Core
  omega

set_option maxHeartbeats 1600000 in
lemma localGame {n : ℕ} (hn : 10 ≤ n)
    (k : ℕ) (w r b R : Sq) (t : Bool)
    (hb : OnBoard n b) (hr : OnBoard n r) (hr' : OnBoard (n+1) R)
    (rx : Strip n r.1 R.1) (ry : Strip n r.2 R.2)
    (sep : Apart w b) (ne : w ≠ r) (ne' : w ≠ R)
    (room : Region n (k+if t then 0 else 1) b) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn (n+1) k ⟨w,R,b,t⟩ := by
  induction k using Nat.strong_induction_on generalizing w r b R t with
  | h k ih =>
    by_cases e : MateIn n k ⟨w,r,b,t⟩ ∨ MateIn (n+1) k ⟨w,R,b,t⟩
    case neg => exact iff_of_false (fun h => e (.inl h)) (fun h => e (.inr h))
    by_cases stop : t=false ∧ (b.1+4=(n:ℤ) ∨ b.2+4=(n:ℤ))
    · obtain ⟨rfl,cut⟩ := stop
      have z : Zone n 0 (k+1) b := by
        simp only [Region,Bool.false_eq_true,if_false] at room
        unfold Zone
        omega
      exact nearEnd (by omega) (fullRim (by omega)) z hb hr hr' ne ne' sep rx ry cut
    have cb : Core n b := by unfold Core;unfold Region at room;omega
    have ab : ∀ u, KAdj b u → Core n u := by
      rintro u ⟨_,h,g⟩
      simp only [abs_le] at h g
      unfold Core;unfold Region at room;omega
    have cw : t=false → Core n w := by
      rintro rfl
      exact e.elim (longInside (by omega) le_rfl hb hr room) (longInside (by omega) (by omega) hb hr' room)
    have whiteStep : ∀ j < k, Region n (j+1) b := by
      unfold Region at room ⊢
      intro j hj
      omega
    have blackStep : t=false → ∀ j < k, ∀ u, KAdj b u → Region n j u := by
      rintro rfl j hj u ⟨_,a,c⟩
      have cont : ¬ (b.1+4=(n:ℤ) ∨ b.2+4=(n:ℤ)) := fun h => stop ⟨rfl,h⟩
      simp only [abs_le] at a c
      simp only [Region,Bool.false_eq_true,if_false] at room ⊢
      omega
    have equal : ∀ u, Core n u → (u=r ↔ u=R) := fun _ h => stripEq h rx ry
    have black : t=false → ∀ u, KAdj b u → (BMove n w r b u ↔ BMove (n+1) w R b u) := by
      intro ht u ha
      have cu := ab u ha
      have eq : OnBoard n u ↔ OnBoard (n+1) u := ⟨more,less cu⟩
      simp only [BMove,eq,equal u cu,hit (cw ht) cu rx ry]
    have xs := stripStep (by omega) hr.1 hr.2.1 hr'.1 hr'.2.1 rx
    have ys := stripStep (by omega) hr.2.2.1 hr.2.2.2 hr'.2.2.1 hr'.2.2.2 ry
    apply replay_iff_strategy (fun ht => hit (cw ht) cb rx ry)
    · intro ht u hu
      have au := hu.2.1
      exact ⟨u,(black ht u au).mp hu,equal u (ab u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (bSep hu) ne ne' (blackStep ht j hj u au)⟩
    · intro ht u h
      have hu := (black ht u h.2.1).mpr h
      exact ⟨u,hu,equal u (ab u h.2.1),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (bSep hu) ne ne' (blackStep ht j hj u h.2.1)⟩
    · rintro a c (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩) ⟨l,hl,win⟩
      · have ca := longInside (by omega) le_rfl hb hr (whiteStep l hl) win
        have en := mt (equal a ca).mpr e
        exact ⟨a,R,Or.inl ⟨rfl,more h,au,en,g,q⟩,fun j hj =>
          ih j hj a c b R false hb hr hr' rx ry (clearance g q) e en (whiteStep j hj)⟩
      · have ca := longInside (by omega) le_rfl hb h (whiteStep l hl) win
        obtain ⟨u,i,f,x,e⟩ := xs.1 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.1 _ h.2.2.1 h.2.2.2
        have on : OnBoard (n+1) (u,v) := ⟨i,f,g,q⟩
        have m := (rook (s:=c) (S:=(u,v)) ca cb rx ry x y e d).mp mv
        exact ⟨a,(u,v),Or.inr ⟨rfl,on,m⟩,
          fun j hj => ih j hj a c b (u,v) false hb h on x y sep mv.1.symm m.1.symm (whiteStep j hj)⟩
    · rintro a C (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩) ⟨l,hl,win⟩
      · have ca := longInside (by omega) (by omega) hb hr' (whiteStep l hl) win
        have en := mt (equal a ca).mp e
        exact ⟨a,r,Or.inl ⟨rfl,less ca h,au,en,g,q⟩,
          fun j hj => ih j hj a r b C false hb hr hr' rx ry (clearance g q) en e (whiteStep j hj)⟩
      · have ca := longInside (by omega) (by omega) hb h (whiteStep l hl) win
        obtain ⟨u,i,f,x,e⟩ := xs.2 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.2 _ h.2.2.1 h.2.2.2
        have on : OnBoard n (u,v) := ⟨i,f,g,q⟩
        have m := (rook (s:=(u,v)) (S:=C) ca cb rx ry x y e d).mpr mv
        exact ⟨a,(u,v),Or.inr ⟨rfl,on,m⟩,
          fun j hj => ih j hj a (u,v) b C false hb on h x y sep m.1.symm mv.1.symm (whiteStep j hj)⟩


end LongGame
end

-- H2/Cancel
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

lemma finitePool (n k : ℕ) : (pool n k).Finite := by
  apply ((Set.finite_Iio (n^6)).image (unpack n)).subset
  intro g a
  have h := okOfLegal a.1.1
  exact ⟨_,h.lt,restore h⟩

/- This set is the same for both boards being compared. -/
def common (n k : ℕ) : Set G :=
  {g | OK n g ∧ g.b.2 + (↑(k/2) : ℤ) < n ∧ k/2 + 5 ≤ n}

lemma inCommon {n k : ℕ} (hn : 10 ≤ n) (nk : n < k) :
    pool n k ∩ common n k = pool (n+1) k ∩ common n k := by
  ext g
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  refine and_congr_left fun hc => ?_
  obtain ⟨o,y,s⟩ := hc
  have c : canon n g ↔ canon (n+1) g := by
    simp only [canon,ordered,leV,rev,X,Y]
    omega
  change HasDTM n k (pos g (turn k)) ∧ canon n g ↔
    HasDTM (n+1) k (pos g (turn k)) ∧ canon (n+1) g
  rw [← c]
  refine and_congr_left fun q => ?_
  have xy : g.b.1 ≤ g.b.2 := by
    have v := q.2.2
    simp only [leV,X,Y] at v
    omega
  have l : Legal n (pos g (turn k)) ↔ Legal (n+1) (pos g (turn k)) := by
    simp only [Legal,pos,o.1,o.2.1,o.2.2,more o.1,more o.2.1,more o.2.2]
  rw [HasDTM,HasDTM,← l]
  refine and_congr_right fun leg => ?_
  obtain ⟨_,_,_,wr,_,wb,na,_⟩ := leg
  have eq : ∀ j ≤ k, MateIn n j (pos g (turn k)) ↔ MateIn (n+1) j (pos g (turn k)) := by
    intro j hj
    refine localGame hn j _ _ _ _ (turn k) o.2.2 o.2.1 (more o.2.1)
      (keep _) (keep _) (OMA.R_oeis_a358339_c2_R2.RookStrip.clearance wb na) wr wr ?_
    simp only [Region,turn,decide_eq_true_eq]
    split <;> omega
  constructor
  · intro m
    refine ⟨(eq k le_rfl).mp m.1,?_⟩
    intro j h
    by_cases a : j ≤ k
    · exact m.2 ((eq j a).mpr h)
    · omega
  · intro m
    refine ⟨(eq k le_rfl).mpr m.1,?_⟩
    intro j h
    by_cases a : j ≤ k
    · exact m.2 ((eq j a).mp h)
    · omega

def residual (m n k : ℕ) := pool m k \ common n k

lemma splitCard (m n k : ℕ) :
    A m k = (pool m k ∩ common n k).ncard + (residual m n k).ncard := by
  have a : (pool m k ∩ common n k).Finite := (finitePool m k).subset (fun _ h => h.1)
  have b : (pool m k \ common n k).Finite := (finitePool m k).subset (fun _ h => h.1)
  rw [poolCard, residual, ← Set.ncard_union_eq _ a b]
  · congr 1;ext g;simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff];tauto
  · exact Set.disjoint_left.mpr (fun _ a b => b.2 a.2)

theorem cancel {n k : ℕ} (hn : 10 ≤ n) (nk : n < k) :
    A n k < A (n+1) k ↔ (residual n n k).ncard < (residual (n+1) n k).ncard := by
  rw [splitCard n n k,splitCard (n+1) n k,inCommon hn nk,Nat.add_lt_add_iff_left]

end LongGame
end

-- H2/Descending
section
open OMA.S_oeis_a358339_c2 Small
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace LongGame
variable {n k : ℕ} {p : Pos} {g : G}

lemma afterWhite (h : Good n g) {w r : EndgameBand.Sq}
    (m : WMove n g.w g.r g.b w r) : Legal n ⟨w,r,g.b,false⟩ := by
  obtain ⟨⟨a,b,c⟩,d,e,f,i⟩ := goodW h m
  exact ⟨a,b,c,d,e,f,i,by simp⟩

lemma afterBlack (h : Good n g) {u : EndgameBand.Sq}
    (m : BMove n g.w g.r g.b u) (ne : u ≠ g.r) : Legal n ⟨g.w,g.r,u,true⟩ := by
  obtain ⟨⟨a,b,c⟩,d,e,f,i⟩ := goodB h m ne
  exact ⟨a,b,c,d,e,f,i,fun _ => m.2.2.2.2.resolve_left ne⟩

/- A nonzero exact distance has a legal successor at the previous exact distance.
On Black's turn the reply has to attain the worst continuation. -/
lemma previous (h : HasDTM n (k+1) p) : ∃ q, HasDTM n k q := by
  obtain ⟨w,r,b,t⟩ := p
  have good : Good n ⟨w,r,b⟩ :=
    ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.1.2.2.2.1,h.1.2.2.2.2.1,
       h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2.1⟩
  have no : ¬ MateIn n k ⟨w,r,b,t⟩ := fun x => Nat.not_succ_le_self _ (h.2.2 x)
  have win : MateIn n (k+1) ⟨w,r,b,t⟩ := h.2.1
  rw [MateIn] at win
  rcases win.resolve_left no with ⟨ht,a,c,m,u⟩|⟨ht,e,s⟩
  · refine ⟨_,afterWhite good m,u,?_⟩
    intro j v
    have l : k+1 ≤ j+1 := h.2.2 (show MateIn n (j+1) ⟨w,r,b,t⟩ by
      rw [MateIn]
      exact Or.inr (Or.inl ⟨ht,a,c,m,v⟩))
    omega
  · by_contra none
    have better : ∀ u, BMove n w r b u → ∃ j < k, MateIn n j ⟨w,r,u,true⟩ := by
      intro u m
      by_contra bad
      obtain ⟨ne,l⟩ := s u m
      exact none ⟨_,afterBlack good m ne,l,fun {j} v => le_of_not_gt (fun q => bad ⟨j,q,v⟩)⟩
    cases k with
    | zero =>
      obtain ⟨u,m,_⟩ := e
      obtain ⟨j,l,_⟩ := better u m
      omega
    | succ k =>
      apply no
      rw [MateIn]
      refine Or.inr (Or.inr ⟨ht,e,?_⟩)
      intro u m
      obtain ⟨j,l,v⟩ := better u m
      exact ⟨(s u m).1,mono (by omega) v⟩

lemma earlier (h : HasDTM n k p) {j : ℕ} (e : j ≤ k) : ∃ q, HasDTM n j q := by
  induction e generalizing p with
  | refl => exact ⟨p,h⟩
  | step _ ih =>
    obtain ⟨q,v⟩ := previous h
    exact ih v

lemma occupied : A n k ≠ 0 ↔ ∃ p, HasDTM n k p := by
  rw [← Nat.pos_iff_ne_zero,A,Set.ncard_pos (finite_orbits n k)]
  constructor
  · exact fun ⟨_,p,h,_⟩ => ⟨p,h⟩
  · exact fun ⟨p,h⟩ => ⟨_,p,h,rfl⟩

theorem noGaps (h : A n k ≠ 0) {j : ℕ} (e : j ≤ k) : A n j ≠ 0 := by
  obtain ⟨_,w⟩ := occupied.mp h
  exact occupied.mpr (earlier w e)

end LongGame
end

-- H2/Frontier
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
open EndgameBand Small
namespace LongGame
variable {m n k : ℕ} {g : G}

lemma sector (h : g ∈ pool m k) : g.b.1 ≤ g.b.2 ∧ 2*g.b.2 < m := by
  have a := h.2
  simp only [canon,ordered,X,Y,leV,rev] at a
  omega

/- Below the remaining central ranks, both kings already fit on the old board. -/
lemma kingsFit (hn : 10 ≤ n) (sz : k/2+5 ≤ n)
    (p : g ∈ pool (n+1) k) (low : g.b.2 + (↑(k/2) : ℤ) < n) :
    OnBoard n g.w ∧ OnBoard n g.b := by
  have z := okOfLegal p.1.1
  obtain ⟨wo,ro,bo⟩ := z
  obtain ⟨xy,_⟩ := sector p
  have bn : OnBoard n g.b := by unfold OnBoard at *;omega
  refine ⟨?_,bn⟩
  have win : MateIn (n+1) k ⟨g.w,g.r,g.b,turn k⟩ := p.1.2.1
  have reg : Region n (k + if turn k then 0 else 1) g.b := by
    simp only [Region,turn,decide_eq_true_eq]
    split <;> omega
  have a : g.w.1 < n ∧ g.w.2 < n := by
    by_cases t : turn k = false
    · rw [t] at win
      simp only [t,Bool.false_eq_true,if_false] at reg
      have c := longInside (by omega) (by omega) bn ro reg win
      unfold Core at c;omega
    rcases split_win win with ⟨eq,_⟩|⟨j,d,ht,w,r,mv,v⟩|⟨_,_,eq,_⟩
    · contradiction
    · have e : OnBoard (n+1) r := by
        rcases mv with ⟨rfl,_⟩|⟨_,hr,_⟩
        · exact ro
        · exact hr
      have q : Region n (j+1) g.b := by
        unfold Region at reg ⊢
        rw [ht] at reg
        simp only [if_true] at reg
        omega
      have c := longInside (by omega) (by omega) bn e q v
      unfold Core at c
      rcases mv with ⟨_,_,⟨_,i,u⟩,_⟩|⟨rfl,_⟩
      · rw [abs_le] at i u;omega
      · omega
    · contradiction
  exact ⟨wo.1,a.1,wo.2.2.1,a.2⟩

def central (m n k : ℕ) : Set G :=
  {g ∈ pool m k | (n:ℤ) ≤ g.b.2+(↑(k/2):ℤ)}

def edge (n k : ℕ) : Set G :=
  {g ∈ pool (n+1) k | g.b.2+(↑(k/2):ℤ) < n ∧ (g.r.1=n ∨ g.r.2=n)}

lemma oldPart (sz : k/2+5 ≤ n) : residual n n k = central n n k := by
  ext g
  change (g ∈ pool n k ∧ ¬(OK n g ∧ _ ∧ _)) ↔ (g ∈ pool n k ∧ _)
  refine and_congr_right fun h => ?_
  simp only [okOfLegal h.1.1,sz,and_true,true_and,not_lt]

lemma newPart (hn : 10 ≤ n) (sz : k/2+5 ≤ n) :
    residual (n+1) n k = central (n+1) n k ∪ edge n k := by
  ext g
  change (g ∈ pool (n+1) k ∧ ¬(OK n g ∧ _ ∧ _)) ↔
      (g ∈ pool (n+1) k ∧ _) ∨ (g ∈ pool (n+1) k ∧ _)
  by_cases p : g ∈ pool (n+1) k
  · simp only [p,true_and,sz,and_true]
    by_cases a : g.b.2+(↑(k/2):ℤ) < n
    · obtain ⟨w,b⟩ := kingsFit hn sz p a
      have r := (okOfLegal p.1.1).2.1
      simp only [OK,w,b,true_and,and_true,a]
      unfold OnBoard at r ⊢
      omega
    · exact ⟨fun _ => Or.inl (le_of_not_gt a),fun _ w => a w.2⟩
  · simp [p]

theorem frontier (hn : 10 ≤ n) (nk : n < k) (sz : k/2+5 ≤ n) :
    A n k < A (n+1) k ↔
      (central n n k).ncard < (central (n+1) n k).ncard + (edge n k).ncard := by
  have f : (central (n+1) n k).Finite := (finitePool _ _).subset (fun _ h => h.1)
  have t : (edge n k).Finite := (finitePool _ _).subset (fun _ h => h.1)
  have d : Disjoint (central (n+1) n k) (edge n k) :=
    Set.disjoint_left.mpr (fun _ a b => (not_lt_of_ge a.2) b.2.1)
  rw [cancel hn nk,oldPart sz,newPart hn sz,Set.ncard_union_eq d f t]

def middle (m n k : ℕ) : Set G := {g ∈ pool m k | 2*g.b.2+1=n}

lemma oneLine (odd : n%2=1) (step : k=n+1 ∨ k=n+2) (u : m=n ∨ m=n+1) :
    central m n k = middle m n k := by
  ext g
  simp only [central,middle,Set.mem_ofPred_eq]
  refine and_congr_right fun p => ?_
  have q := sector p
  omega

theorem oddNextTwo (hn : 10 ≤ n) (odd : n%2=1) (step : k=n+1 ∨ k=n+2) :
    A n k < A (n+1) k ↔
      (middle n n k).ncard < (middle (n+1) n k).ncard + (edge n k).ncard := by
  rw [frontier hn (by omega) (by omega),oneLine odd step (.inl rfl),oneLine odd step (.inr rfl)]

end LongGame
end

-- LongGame auxiliary lemmas
section
open OMA.S_oeis_a358339_c2 Small
namespace LongGame
variable {n : ℕ}
lemma unpack_eq {x y u v : ℕ} (a : x<n) (b : u<n) (e : pack n x y = pack n u v) :
    x=u ∧ y=v := by
  exact ⟨(digitPack (y:=y) a).2.symm.trans ((congrArg (·%n) e).trans (digitPack b).2),
    (digitPack (y:=y) a).1.symm.trans ((congrArg (·/n) e).trans (digitPack b).1)⟩

lemma oddBalance {n k : ℕ} (hn : 10 ≤ n) (odd : n%2=1) (step : k=n+1 ∨ k=n+2) :
    A n k + (middle (n+1) n k).ncard + (edge n k).ncard =
    A (n+1) k + (middle n n k).ncard := by
  have f : (central (n+1) n k).Finite := (finitePool _ _).subset (fun _ h => h.1)
  have t : (edge n k).Finite := (finitePool _ _).subset (fun _ h => h.1)
  have d : Disjoint (central (n+1) n k) (edge n k) :=
    Set.disjoint_left.mpr (fun _ a b => (not_lt_of_ge a.2) b.2.1)
  have sz : k/2+5≤n := by omega
  rw [splitCard n n k,splitCard (n+1) n k,inCommon hn (by omega),oldPart sz,newPart hn sz,
    Set.ncard_union_eq d f t,oneLine odd step (.inl rfl),oneLine odd step (.inr rfl)]
  omega
end LongGame
end

-- Odd/Corner
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma cornerTwo {c : Sq} (hn : 8≤n) (oc0 : OnBoard n c)
    (win : MateIn n 2 ⟨w,c,(0,0),false⟩) : w.1≤2 := by
  by_contra! far
  rcases split_win win with ⟨_,att,z⟩|⟨_,_,t,_⟩|⟨_,_,_,⟨u,m,_⟩,_⟩
  · have p := (mate_close (by omega) (by simp only [OnBoard];omega) att z).1
    simp only [abs_le] at p;omega
  · cases t
  · obtain ⟨_,j,A,C,ej,M,q⟩ := replies win m
    obtain rfl : j=0 := by omega
    have adj := m.2.1
    have ou := m.1
    simp only [KAdj,OnBoard,abs_le,ne_eq,Prod.ext_iff] at adj ou
    have sp : Apart A u := by
      rcases M with ⟨_,_,_,_,d,f⟩|⟨rfl,_⟩
      · exact clearance d f
      · unfold Apart;omega
    have ax : 2 ≤ A.1 := by
      rcases M with ⟨_,_,⟨_,d,_⟩,_⟩|⟨rfl,_⟩
      · rw [abs_le] at d;omega
      · omega
    have atq := q
    simp only [MateIn] at atq
    have ac : A≠C := by rcases M with ⟨rfl,_,_,d,_⟩|⟨rfl,_,d,_⟩;exact d;exact d.symm
    have oc : OnBoard n C := by
      rcases M with ⟨rfl,_⟩|⟨_,g,_⟩
      · exact oc0
      · exact g
    by_cases d : u.1=1
    · have g := laneNecessary oc m.1 ac sp q (by unfold Shelter;omega)
      unfold Lane at g;omega
    have g := laneNecessary (swapOn oc) (swapOn m.1) (w:=A.swap)
      (fun eq => ac (Prod.swap_injective eq)) (by simp [Apart] at sp ⊢;omega) (swapMate.mp q)
      (by simp only [Shelter,Prod.snd_swap,Prod.fst_swap];omega)
    simp only [Lane,Prod.fst_swap,Prod.snd_swap] at g
    rcases M with ⟨rfl,_⟩|⟨rfl,_⟩
    · apply m.2.2.2.2.resolve_left (by simp only [Prod.ext_iff];omega)
      rw [Attacked,slide_box]
      refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inl (by omega),?_⟩
      rintro z rfl _ _;omega
    · omega

set_option maxHeartbeats 3000000 in
lemma corner {a c : Sq} (mv : (c=r ∧ |a.1-w.1| ≤ 1) ∨ a=w) (rx : r.1≠0) (ry : r.2≠0) (hn : 8 ≤ n) (oc0 : OnBoard n c)
    (win : MateIn n 2 ⟨a,c,(0,0),false⟩) (far : 3 ≤ w.1) :
    3 ≤ r.2 := by
  have e : 2 ≤ a.1 ∧ c=r := by
    rcases mv with ⟨e,d⟩|e
    · rw [abs_le] at d;exact ⟨by omega,e⟩
    · subst a
      have := cornerTwo hn oc0 win
      omega
  obtain ⟨lo,rfl⟩ := e
  rcases split_win win with ⟨_,att,_⟩|⟨_,_,t,_⟩|⟨_,_,_,⟨u,m,_⟩,_⟩
  · have l := (lines att).2
    simp only at l;omega
  · cases t
  · obtain ⟨_,j,A,C,ej,M,q⟩ := replies win m
    obtain rfl : j=0 := by omega
    have adj := m.2.1
    have ou := m.1
    simp only [KAdj,OnBoard,abs_le,ne_eq,Prod.ext_iff] at adj ou
    have sp : Apart A u := by
      rcases M with ⟨_,_,_,_,d,f⟩|⟨rfl,_⟩
      · exact clearance d f
      · have p := clearance m.2.2.1 m.2.2.2.1
        unfold Apart;omega
    have ac : A≠C := by rcases M with ⟨rfl,_,_,d,_⟩|⟨rfl,_,d,_⟩;exact d;exact d.symm
    have oc : OnBoard n C := by
      rcases M with ⟨rfl,_⟩|⟨_,g,_⟩
      · exact oc0
      · exact g
    by_cases d : u.1=1
    · have g := laneNecessary oc m.1 ac sp q (by unfold Shelter;omega)
      unfold Lane at g
      rcases M with ⟨rfl,_⟩|⟨eq,_⟩
      · omega
      · rw [eq] at g;omega
    have g := laneNecessary (swapOn oc) (swapOn m.1) (w:=A.swap)
      (fun eq => ac (Prod.swap_injective eq)) (by simp [Apart] at sp ⊢;omega) (swapMate.mp q)
      (by simp only [Shelter,Prod.snd_swap,Prod.fst_swap];omega)
    simp only [Lane,Prod.fst_swap,Prod.snd_swap] at g
    rcases M with ⟨rfl,_⟩|⟨_,_,_,_,sl⟩
    · omega
    · have dir := ((slide_box _ _ _).mp sl).2.1
      have left := oc.2.2.1
      omega

set_option maxHeartbeats 3000000 in
lemma nearTwo (_hn : 8 ≤ n) (ro : OnBoard n r) (bo : OnBoard n b)
    (ne : w≠r) (rb : r≠b) (sp : Apart w b)
    (x : 1 ≤ b.1) (hi : b.1+2<n) (y : b.2+2<n)
    (win : MateIn n 2 ⟨w,r,b,false⟩) :
    b.2=0 ∧ w.2=2 ∧ b.1-1 ≤ w.1 ∧ w.1 ≤ b.1+1 ∧
    ((r.2=0 ∧ (r.1+2≤b.1 ∨ b.1+2≤r.1)) ∨
    (2≤r.2 ∧ (r.1=b.1-1 ∨ r.1=b.1+1)) ∨
    (b.1=1 ∧ r.1=2 ∧ 1≤r.2)) := by
  by_cases e : b.1=1
  · have g := twoEnd (reflectOn (1,0) ro) (reflectOn (1,0) bo)
      (w:=orient n (1,0) w) (by simp [Apart,orient] at sp ⊢;omega)
      (by simp [ne_eq,Prod.ext_iff,orient] at rb ⊢;omega)
      (by simp [orient];omega) (by simp [orient];omega) (by simp [orient];omega)
      ((orientMate (1,0)).mp win) le_rfl
    simp [Lane,Extra,orient] at g
    omega
  have g := laneNecessary ro bo ne sp win (by unfold Shelter;omega)
  unfold Lane at g
  omega

set_option maxHeartbeats 3000000 in
def Row (w v i s u j : ℤ) : Prop :=
  j=0 ∧ ((v=2 ∧ u-1 ≤ w ∧ w ≤ u+1) ∨
    (u-2 ≤ w ∧ w ≤ u+2 ∧ 1 ≤ v ∧ v ≤ 3 ∧
      ((s=0 ∧ (i+2≤ u ∨ u+2≤ i)) ∨ (2≤ s ∧ (i=u-1 ∨ i=u+1)) ∨
       (u=1 ∧ i=2 ∧ 1≤ s))))

set_option maxHeartbeats 3000000 in
lemma rowTest {a c : Sq} (hn : 8 ≤ n) (ro : OnBoard n c) (bo : OnBoard n b)
    (ne : a≠c) (rb : c≠b) (sp : Apart a b)
    (x : 1 ≤ b.1) (hi : b.1+2<n) (y : b.2+2<n)
    (win : MateIn n 2 ⟨a,c,b,false⟩)
    (mv : (c=r ∧ |w.1-a.1| ≤ 1 ∧ |w.2-a.2| ≤ 1) ∨ a=w) :
    Row w.1 w.2 r.1 r.2 b.1 b.2 := by
  have z := nearTwo hn ro bo ne rb sp x hi y win
  unfold Row
  rcases mv with ⟨rfl,i,j⟩|rfl
  · rw [abs_le] at i j;omega
  · omega
end OddBoard
end

-- Odd/One
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma checkOne {n k : ℕ} {w r b : Sq} (ro : OnBoard n r) (_bo : OnBoard n b)
    (l : 1 ≤ b.1) (right : b.1+1 < n) (high : b.2+2 < n)
    (h : MateIn n k ⟨w,r,b,false⟩)
    (T : ℤ → ℤ → Prop)
    (sub : ∀ {a c u : Sq} {j : ℕ}, j+2 ≤ k →
      b.1-1 ≤ u.1 → u.1 ≤ b.1+1 → b.2-1 ≤ u.2 → u.2 ≤ b.2+1 →
      OnBoard n u → OnBoard n c → Apart a u → a≠c → c≠u →
      r.1≠u.1 → r.2≠u.2 →
      WMove n w r u a c → MateIn n j ⟨a,c,u,false⟩ → T u.1 u.2) :
    Try b.1 b.2 w.1 w.2 r.1 r.2 T := by
  intro x y a d e f g ne sp m
  have mv := testReply (n:=n) (b:=b) (w:=w) (r:=r) (i:=x) (j:=y)
    (by simp only [OnBoard];omega) a d e f ne sp m
  obtain ⟨nu,j,A,C,p,q,z⟩ := replies h mv
  have nn : r.1 ≠ x ∨ r.2 ≠ y := by simp only [ne_eq,Prod.ext_iff] at nu;omega
  refine ⟨nn,sub (a:=A) (c:=C) (u:=(x,y)) p a d e f mv.1 ?_ ?_ ?_ ?_ (by simp only;omega) (by simp only;omega) q z⟩
  · rcases q with ⟨rfl,_⟩|⟨_,t,_⟩
    · exact ro
    · exact t
  · rcases q with ⟨_,_,_,_,i,o⟩|⟨rfl,_⟩
    · exact clearance i o
    · exact sp
  · rcases q with ⟨rfl,_,_,i,_⟩|⟨rfl,_,i,_⟩
    · exact i
    · exact i.symm
  · rcases q with ⟨rfl,_⟩|⟨_,_,_,i,_⟩
    · exact nu.symm
    · exact i


set_option maxHeartbeats 3000000 in
def First (w v i s u j : ℤ) : Prop :=
  (u=0 ∧ j=0 ∧ (3≤w → 3≤ s) ∧ (3≤v → 3≤ i)) ∨
  (1≤ u ∧ Row w v i s u j) ∨
  (1≤j ∧ Row v w s i j u)

set_option maxHeartbeats 3000000 in
lemma firstGeometry {w v i s x y : ℤ} (hx : x=1) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hi : 0 ≤ i)
    (sep : w < x-1 ∨ x+1 < w ∨ v < y-1 ∨ y+1 < v)
    (ne : i ≠ x ∨ s ≠ y)
    (test : Try x y w v i s (First w v i s)) :
    y=0 ∧ v=2 ∧ w≤2 ∧ (w=2 → s=1 → 1 ≤ i) := by
  unfold Try First Row at test
  have t0 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t4 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 55) only

set_option maxHeartbeats 3000000 in
lemma firstLine (hn : 9 ≤ n) (ro : OnBoard n r) (bo : OnBoard n b)
    (wo : OnBoard n w) (sp : Apart w b) (rb : r≠b)
    (hx : b.1=1) (hy : b.2+3<n)
    (win : MateIn n 4 ⟨w,r,b,false⟩) :
    b.2=0 ∧ w.2=2 ∧ w.1≤2 ∧ (w.1=2 → r.2=1 → 1 ≤ r.1) := by
  refine firstGeometry hx bo.2.2.1 ro.2.2.1 wo.1 ro.1 sp
    (by simp only [ne_eq,Prod.ext_iff] at rb;omega) ?_
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu x y mv q
  have mid : (c=r ∧ |w.1-a.1| ≤ 1 ∧ |w.2-a.2| ≤ 1) ∨ a=w := by
    rcases mv with ⟨rfl,_,⟨_,p,t⟩,_⟩|⟨d,_⟩
    · exact Or.inl ⟨rfl,p,t⟩
    · exact Or.inr d
  have g := mono (show j ≤ 2 by omega) q
  by_cases l : 1 ≤ u.1
  · exact Or.inr (Or.inl ⟨l,rowTest (by omega) oc ou ac cu sep l (by omega) (by omega) g mid⟩)
  by_cases h : 1 ≤ u.2
  · refine Or.inr (Or.inr ⟨h,rowTest (w:=w.swap) (r:=r.swap) (a:=a.swap) (by omega)
      (swapOn oc) (swapOn ou) (fun d => ac (Prod.swap_injective d))
      (fun d => cu (Prod.swap_injective d)) (by simp [Apart] at sep ⊢;omega)
      h (by simp;omega) (by simp;omega) (swapMate.mp g) ?_⟩)
    rcases mid with ⟨rfl,p,t⟩|rfl
    · exact Or.inl ⟨rfl,t,p⟩
    · exact Or.inr rfl
  have z : u=(0,0) := by
    have := ou.1
    have := ou.2.2.1
    simp only [Prod.ext_iff];omega
  subst u
  refine Or.inl ⟨rfl,rfl,corner (w:=w) ?_ x y (by omega) oc g,
    corner (w:=w.swap) (r:=r.swap) ?_ y x (by omega) (swapOn oc) (swapMate.mp g)⟩
  · rcases mid with ⟨rfl,p,_⟩|d
    · exact Or.inl ⟨rfl,by rw [abs_sub_comm];exact p⟩
    · exact Or.inr d
  · rcases mid with ⟨rfl,_,p⟩|d
    · exact Or.inl ⟨rfl,by simp only [Prod.fst_swap];rw [abs_sub_comm];exact p⟩
    · exact Or.inr (congrArg Prod.swap d)
end OddBoard
end

-- Odd/Shape
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
def Shape (n h : ℕ) (w r b : Sq) : Prop :=
  b.2=0 ∧ w.2=2 ∧
  ((w.1=b.1 ∧ r.2≠1) ∨
   ((w.1=b.1-1 ∨ w.1=b.1+1) ∧ w.1+r.1=2*b.1 ∧ 2 ≤ r.2) ∨
   (r.2=1 ∧
     ((b.1=h ∧ w.1=b.1+1 ∧ b.1 ≤ r.1) ∨
      (b.1+h+1=n ∧ w.1=b.1-1 ∧ r.1 ≤ b.1) ∨
      (w.1=b.1 ∧ ((b.1=h ∧ (r.1=b.1+1 ∨ r.1=b.1+2)) ∨
        (b.1+h+1=n ∧ (r.1=b.1-1 ∨ r.1=b.1-2)) ∨
        (b.1=h ∧ b.1+h+1=n))))))

set_option maxHeartbeats 3000000 in
def Tests (m h x w v i s u j : ℤ) : Prop :=
  j=0 ∧ (s=1 →
    (v=2 ∧ (w=u ∨ (w+i=2*u ∧ (w=u-1 ∨ w=u+1)))) ∨
    (1≤ v ∧ v≤3 ∧ u-2≤ w ∧ w≤ u+2 ∧
      ((x=h ∧ u=x-1 ∧ (u< i ∨ (w=u+1 ∧ v=2) ∨ (h=2 ∧ w< u+2))) ∨
       (x+h+1=m ∧ u=x+1 ∧ (i< u ∨ (w=u-1 ∧ v=2) ∨ (h=2 ∧ u-2< w))))))

set_option maxHeartbeats 3000000 in
lemma geometry {w v i s x y m h : ℤ} (sz : 11 ≤ m) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (sep : w < x-1 ∨ x+1 < w ∨ v < y-1 ∨ y+1 < v)
    (ne : i ≠ x ∨ s ≠ y)
    (test : Try x y w v i s (Tests m h x w v i s)) :
    y=0 ∧ v=2 ∧
    ((w=x ∧ s≠1) ∨
     ((w=x-1 ∨ w=x+1) ∧ w+i=2*x ∧ 2 ≤ s) ∨
     (s=1 ∧
       ((x=h ∧ w=x+1 ∧ x ≤ i) ∨
        (x+h+1=m ∧ w=x-1 ∧ i ≤ x) ∨
        (w=x ∧ ((x=h ∧ (i=x+1 ∨ i=x+2)) ∨
          (x+h+1=m ∧ (i=x-1 ∨ i=x-2)) ∨
          (x=h ∧ x+h+1=m)))))) := by
  unfold Try Tests at test
  have t0 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t4 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 55) only
end OddBoard
end

-- Odd/Induct
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
def Bound (n h : ℕ) (w r b : Sq) : Prop :=
  b.2=0 ∧ w.2=2 ∧ b.1-1≤ w.1 ∧ w.1≤ b.1+1 ∧
    (r.2=1 → (b.1=h ∧ (h=1 ∨ b.1≤ w.1) ∧ (b.1 ≤ r.1 ∨ (h=1 ∧ w.1 < b.1+1))) ∨
      (b.1+h+1=n ∧ (h=1 ∨ w.1≤ b.1) ∧ (r.1 ≤ b.1 ∨ (h=1 ∧ b.1-1 < w.1)))) ∧
    (w.1=b.1 ∨ w.1+r.1=2*b.1 ∨ (b.1=h ∧ (h=1 ∨ w.1=b.1+1)) ∨
      (b.1+h+1=n ∧ (h=1 ∨ w.1=b.1-1)))

set_option maxHeartbeats 3000000 in
lemma start (hn : 11 ≤ n) (ro : OnBoard n r) (bo : OnBoard n b)
    (wo : OnBoard n w) (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (l : 1 ≤ b.1) (d : b.1+1<n) (hy : b.2+3<n)
    (win : MateIn n 4 ⟨w,r,b,false⟩) : Bound n 1 w r b := by
  unfold Bound
  by_cases x : b.1=1
  · have g := firstLine (by omega) ro bo wo sp rb x hy win
    have hw := wo.1
    omega
  by_cases y : b.1+2=n
  · have g := firstLine (by omega) (reflectOn (1,0) ro) (reflectOn (1,0) bo)
      (reflectOn (1,0) wo) (by simp [Apart,orient] at sp ⊢;omega)
      (by simp [ne_eq,Prod.ext_iff,orient] at rb ⊢;omega)
      (by simp [orient];omega) (by simp [orient];omega) ((orientMate (1,0)).mp win)
    simp [orient] at g
    have hw := wo.2.1
    omega
  by_cases a : b.1=2
  · have g := fourEnd (reflectOn (1,0) ro) (reflectOn (1,0) bo)
      (w:=orient n (1,0) w) (by simp [Apart,orient] at sp ⊢;omega)
      (by simp [ne_eq,Prod.ext_iff,orient] at ne ⊢;omega)
      (by simp [ne_eq,Prod.ext_iff,orient] at rb ⊢;omega)
      (by simp [orient];omega) (by simp [orient];omega) (by simp [orient];omega)
      ((orientMate (1,0)).mp win) le_rfl
    simp [Lane,orient] at g
    omega
  by_cases c : b.1+3=n
  · have g := fourEnd ro bo sp ne rb (by omega) c hy win le_rfl
    unfold Lane at g;omega
  have g := laneNecessary ro bo ne sp win (by unfold Shelter;omega)
  unfold Lane at g;omega

set_option maxHeartbeats 3000000 in
def Uniform (n h : ℕ) : Prop := ∀ {w r b : Sq},
    OnBoard n r → OnBoard n b → OnBoard n w → Apart w b → r≠b → w≠r →
    (h:ℤ) ≤ b.1 → b.1+h<n → b.2+3<n →
    MateIn n (2*h+2) ⟨w,r,b,false⟩ → Bound n h w r b

set_option maxHeartbeats 3000000 in
lemma advance (hn : 11 ≤ n) (ih : Uniform n h) (hh : 1≤h)
    (ro : OnBoard n r) (bo : OnBoard n b)
    (wo : OnBoard n w) (sp : Apart w b) (rb : r≠b)
    (l : (h:ℤ)+1 ≤ b.1) (d : b.1+h+1<n) (hy : b.2+4<n)
    (win : MateIn n (2*(h+1)+2) ⟨w,r,b,false⟩) : Shape n (h+1) w r b := by
  apply geometry (m:=n) (h:=↑(h+1:ℕ)) (by omega) bo.2.2.1 ro.2.2.1 sp
    (by simp only [ne_eq,Prod.ext_iff] at rb;omega)
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu x y mv q
  have oa : OnBoard n a := by
    rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
    · exact g
    · exact wo
  have z := ih oc ou oa sep cu ac (by omega) (by omega) (by omega) (mono (by omega) q)
  unfold Bound at z
  unfold Tests
  refine ⟨z.1,?_⟩
  intro one
  rcases mv with ⟨rfl,_,⟨_,p,t⟩,_⟩|⟨rfl,_,_,_,slide⟩
  · rw [abs_le] at p t
    right
    omega
  · have dir := ((slide_box _ _ _).mp slide).2.1
    by_cases eq : a.1=u.1
    · exact Or.inl ⟨z.2.1,Or.inl eq⟩
    by_cases f : c.2=1
    · right
      omega
    omega

set_option maxHeartbeats 3000000 in
lemma bounds (hn : 11≤n) (hh : 1≤h) : Uniform n h := by
  induction h,hh using Nat.le_induction with
  | base => exact fun a b c d e f => start hn a b c d e f
  | succ h hh ih =>
    intro w r b ro bo wo sp rb ne l d y win
    by_cases hy : b.2+4<n
    · have z := advance hn ih hh ro bo wo sp rb (by omega) (by omega) hy win
      unfold Shape at z
      unfold Bound
      grind only
    have g := advance hn ih hh (reflectOn (0,1) ro) (reflectOn (0,1) bo)
      (reflectOn (0,1) wo) (by simp [Apart,orient] at sp ⊢;omega)
      (by simp [ne_eq,Prod.ext_iff,orient] at rb ⊢;omega)
      (by simp [orient];omega) (by simp [orient];omega) (by simp [orient];omega)
      ((orientMate (0,1)).mp win)
    have q := g.1
    simp [orient] at q
    omega

set_option maxHeartbeats 3000000 in
theorem shape (hn : 11 ≤ n) (hh : 2≤h)
    (ro : OnBoard n r) (bo : OnBoard n b)
    (wo : OnBoard n w) (sp : Apart w b) (rb : r≠b)
    (l : (h:ℤ) ≤ b.1) (d : b.1+h<n) (hy : b.2+4<n)
    (win : MateIn n (2*h+2) ⟨w,r,b,false⟩) : Shape n h w r b := by
  cases h with
  | zero => omega
  | succ h =>
    exact advance hn (bounds hn (by omega : 1≤h)) (by omega)
      ro bo wo sp rb (by omega) (by omega) hy win
end OddBoard
end

-- Odd/Exact
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma tight (hn : 11≤n) (hh : 2≤h) (ro : OnBoard n r) (wo : OnBoard n w)
    (sp : Apart w b) (ne : w≠r) (rb : r≠b)
    (l : (h:ℤ) ≤ b.1) (d : b.1+h<n) (z : b.2=0)
    (win : MateIn n (2*h) ⟨w,r,b,false⟩) : Lane 4 w r b := by
  induction h,hh using Nat.le_induction generalizing w r b with
  | base =>
    have bo : OnBoard n b := by unfold OnBoard;omega
    by_cases a : b.1=2
    · have g := fourEnd (reflectOn (1,0) ro) (reflectOn (1,0) bo)
        (w:=orient n (1,0) w) (by simp [Apart,orient] at sp ⊢;omega)
        (by simp [ne_eq,Prod.ext_iff,orient] at ne ⊢;omega)
        (by simp [ne_eq,Prod.ext_iff,orient] at rb ⊢;omega)
        (by simp [orient];omega) (by simp [orient];omega) (by simp [orient];omega)
        ((orientMate (1,0)).mp win) le_rfl
      simp [Lane,orient] at g
      unfold Lane;omega
    by_cases c : b.1+3=n
    · exact fourEnd ro bo sp ne rb (by omega) c (by omega) win le_rfl
    exact laneNecessary ro bo ne sp win (by unfold Shelter;omega)
  | succ h hh ih =>
    have bo : OnBoard n b := by unfold OnBoard;omega
    have s := shape hn hh ro bo wo sp rb (by omega) (by omega) (by omega) (mono (by omega) win)
    have v : w.2=2 := s.2.1
    have lft : 0≤r.2 := ro.2.2.1
    unfold Shape at s
    by_cases eq : w.1=b.1
    case neg => unfold Lane;omega
    rcases w with ⟨a,V⟩
    rcases r with ⟨i,t⟩
    rcases b with ⟨x,y⟩
    simp only [OnBoard,Prod.ext_iff,ne_eq] at v z eq l d ne rb wo s lft
    subst V y a
    by_cases ht : t=0
    · subst t
      refine ⟨rfl,rfl,Or.inl ⟨rfl,rfl,?_⟩⟩
      simp only
      by_contra no
      have m : BMove n (x,2) (i,0) (x,0) (i,0) := by
        refine ⟨ro,?_,?_,?_,Or.inl rfl⟩ <;> simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
      exact (replies win m).1 rfl
    by_cases ht2 : t=2
    case neg => exact ⟨rfl,rfl,Or.inr (Or.inr ⟨le_rfl,rfl,by simp only;omega⟩)⟩
    subst t
    let u := if i<x then x+1 else x-1
    have side : (u=x-1 ∧ x < i) ∨ (u=x+1 ∧ i < x) := by unfold u;split <;> omega
    have m := alignedMove (n:=n) (x:=x) (i:=i) (u:=u) (s:=2) (by omega)
      (by omega) (by omega) (by omega) le_rfl
    obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
    have p : OnBoard n c ∧ OnBoard n a ∧ Apart a (u,0) ∧ a≠c ∧ c≠(u,0) := by
      rcases mv with ⟨rfl,on,_,ac,j,k⟩|⟨rfl,on,ac,cu,_⟩
      · exact ⟨ro,on,clearance j k,ac,nr.symm⟩
      · exact ⟨on,wo,by simp [Apart],ac.symm,cu⟩
    have g := ih p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      (by simp only;omega) (by simp only;omega) rfl (mono (by omega) q)
    have := (blockedCrossing (by omega) side le_rfl mv g).2
    omega

set_option maxHeartbeats 3000000 in
lemma exactBlack (hn : 11≤n) (hh : 3≤h) (ro : OnBoard n r) (wo : OnBoard n w)
    (sp : Apart w b) (ne : w≠r) (rb : r≠b)
    (l : (h:ℤ) ≤ b.1) (d : b.1+h<n) (z : b.2=0)
    (win : MateIn n (2*h+2) ⟨w,r,b,false⟩) (late : ¬ Lane 4 w r b) :
    HasDTM n (2*h+2) ⟨w,r,b,false⟩ := by
  have bo : OnBoard n b := by unfold OnBoard;omega
  refine ⟨⟨wo,ro,bo,ne,rb,?_,?_,by simp⟩,win,?_⟩
  · simp only [ne_eq,Prod.ext_iff];unfold Apart at sp;omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];unfold Apart at sp;omega
  intro i q
  obtain ⟨j,e,p,g⟩ := EndgameBand.parity q
  simp only [Bool.false_eq_true,if_false] at p
  by_contra bad
  exact late (tight hn (by omega : 2≤h) ro wo sp ne rb l d z (mono (by omega) g))
end OddBoard
end

-- Odd/Wall
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma finish {u i : ℤ} (hh : 11≤n) (lh : (h:ℤ)+1=u) (nh : u+2<n)
    (lo : 4≤ i) (hi : i<n) (ne : i≠u) :
    MateIn n (2*h+1) ⟨(u,2),(i,1),(u,0),true⟩ := by
  by_cases far : i+2≤ u ∨ u+2≤ i
  · apply mono (show 1≤2*h+1 by omega)
    rw [MateIn]
    refine Or.inr (Or.inl ⟨rfl,(u,2),(i,0),Or.inr ⟨rfl,?_,?_,?_,?_⟩,rowMate far⟩)
    · simp only [OnBoard];omega
    · simp
    · simp only [ne_eq,Prod.ext_iff];omega
    · rw [slide_box]
      refine ⟨by simp, Or.inl rfl, ?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega
  apply mono (show 5≤2*h+1 by omega)
  rw [MateIn]
  have on : OnBoard n (i,3) := by simp only [OnBoard];omega
  refine Or.inr (Or.inl ⟨rfl,(u,2),(i,3),Or.inr ⟨rfl,on,by simp,by simp,?_⟩,
    laneWins on (by simp only;omega) nh ⟨rfl,rfl,Or.inr (Or.inr ⟨le_rfl,rfl,le_rfl⟩)⟩⟩)
  rw [slide_box]
  refine ⟨by simp, Or.inl rfl, ?_⟩
  rintro z (rfl|rfl) _ _ <;> simp only <;> omega

set_option maxHeartbeats 3000000 in
lemma wall {x i v : ℤ} (hn : 11≤n) (sz : (h:ℤ)+3<n)
    (lo : 4≤ i) (hi : i<n) (ir : (h:ℤ)≤ i)
    (xl : 0≤x) (xr : x≤h) (par : (h:ℤ)%2=x%2)
    (vl : 2≤ v) (vr : 2*v+x≤ (h:ℤ)+4) :
    MateIn n (2*h+2) ⟨((h:ℤ)+1,v),(i,1),(x,0),false⟩ := by
  induction h using Nat.strong_induction_on generalizing x v with
  | h h ih =>
    have gap : x=h ∨ x+2≤h := by omega
    have ok : ∀ u : ℤ, (u=x-1 ∨ u=x+1) → 0≤ u → u≠ i →
        MateIn n (2*h+1) ⟨((h:ℤ)+1,v),(i,1),(u,0),true⟩ := by
      intro u a b c
      by_cases e : (h:ℤ)+1=u
      · have eq : v=2 := by omega
        rw [eq,e]
        exact finish hn e (by omega) lo hi c.symm
      let t := if v=2 then 2 else v-1
      have p : 2≤t ∧ t≤ v ∧ v≤t+1 ∧ 2*t+u≤ (↑(h-1:ℕ):ℤ)+4 := by
        unfold t;split <;> omega
      have q := ih (h-1) (by omega) (x:=u) (v:=t)
        (by omega) (by omega) b (by omega) (by omega) p.1 p.2.2.2
      rw [MateIn]
      refine Or.inr (Or.inl ⟨rfl,((h:ℤ),t),(i,1),Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩)
      · simp only [OnBoard];omega
      · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
      · simp only [ne_eq,Prod.ext_iff];omega
      · simp only [ne_eq,Prod.ext_iff];omega
      · simp only [KAdj,abs_le];omega
      · rw [show (↑(h-1:ℕ):ℤ)+1=h by omega] at q
        exact mono (by omega) q
    rw [MateIn]
    refine Or.inr (Or.inr ⟨by simp,?_,?_⟩)
    · let u := if x+1=i then x-1 else x+1
      have p : (u=x-1 ∨ u=x+1) ∧ 0≤ u ∧ u≠ i := by unfold u;split <;> omega
      refine ⟨(u,0),testReply (by simp only [OnBoard];omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_,by simp⟩ <;>
        first | omega | (simp only;omega)
    · rintro ⟨u,j⟩ ⟨on,adj,ne,na,alt⟩
      simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
      have jt : j=0 := by
        rcases alt with a|a
        · simp only [Prod.ext_iff] at a;omega
        by_contra bad
        apply a
        exact zero_slides (by simp only [ne_eq,Prod.ext_iff];omega)
          (by simp only;omega) (by simp only;omega)
      subst j
      have ui : u≠ i := by
        intro eq
        subst u
        rcases alt with e|e
        · simp at e
        apply e
        rw [Attacked,slide_box]
        refine ⟨by simp,Or.inl rfl,?_⟩
        rintro z rfl _ _
        simp only;omega
      exact ⟨by simp,ok u (by omega) on.1 ui⟩
end OddBoard
end

-- Odd/Defend
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma child {a c u : Sq} (ro : OnBoard n r) (wo : OnBoard n w)
    (m : BMove n w r b u) (nr : u≠r) (mv : WMove n w r u a c) :
    OnBoard n c ∧ OnBoard n a ∧ Apart a u ∧ c≠u ∧ a≠c ∧ w.1≤ a.1+1 := by
  rcases mv with ⟨rfl,on,⟨_,p,_⟩,ne,d,f⟩|⟨rfl,on,ne,d,_⟩
  · rw [abs_le] at p
    exact ⟨ro,on,clearance d f,nr.symm,ne,by omega⟩
  · have q := clearance m.2.2.1 m.2.2.2.1
    exact ⟨on,wo,by unfold Apart;omega,d,ne.symm,by omega⟩

set_option maxHeartbeats 3000000 in
lemma catchUp (hn : 11≤n) (hh : 1≤h) (sz : h+4≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (room : b.1+h<n) (l : b.1≤h) (d : b.2≤2)
    (win : MateIn n (2*h) ⟨w,r,b,false⟩) : w.1 ≤ (h:ℤ)+1 := by
  induction h,hh using Nat.le_induction generalizing w r b with
  | base =>
    by_cases a : 1≤b.1
    · have q := nearTwo (by omega) ro bo ne rb sp a (by omega) (by omega) win
      omega
    by_cases e : 1≤b.2
    · have q := nearTwo (w:=w.swap) (by omega) (swapOn ro) (swapOn bo)
        (fun t => ne (Prod.swap_injective t)) (fun t => rb (Prod.swap_injective t))
        (by simp [Apart] at sp ⊢;omega) e (by simp;omega) (by simp;omega) (swapMate.mp win)
      simp only [Prod.snd_swap] at q;omega
    have z : b=(0,0) := by
      simp only [OnBoard,Prod.ext_iff] at bo ⊢;omega
    subst b
    exact cornerTwo (by omega) ro win
  | succ h hh ih =>
    by_contra! bad
    let x := if b.1=0 then (1:ℤ) else b.1-1
    let y := if b.2≤1 then b.2+1 else b.2-1
    have bx := bo.1
    have by' := bo.2.2.1
    have xx : 0 ≤ x ∧ x ≤ h ∧ x < n ∧ x ≠ b.1 ∧ |b.1-x| ≤ 1 := by
      unfold x;rw [abs_le];split <;> omega
    have yy : 1 ≤ y ∧ y≤2 ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1 := by
      unfold y;rw [abs_le];split <;> omega
    have far : ∀ i j, (i=b.1 ∨ i=x) → (j=b.2 ∨ j=y) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      rintro i j a _ ⟨q,_⟩
      rw [abs_le] at q;omega
    obtain ⟨u,m,ix,jy⟩ := replyClear (r:=r) bo far ⟨xx.1,xx.2.2⟩
      ⟨by omega,by omega,yy.2.2⟩
    obtain ⟨nr,j,a,c,lt,mv,sub⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have q := mono (show j ≤ 2*h by omega) sub
    by_cases ok : u.1≤h
    · have := ih (by omega) oc m.1 oa sep cu ac (by omega) ok (by omega) q
      omega
    have eq : u.1=b.1 := by omega
    have ey : u.2=y := jy.resolve_left (fun e => m.2.1.1 (Prod.ext eq e).symm)
    have z := laneNecessary oc m.1 ac sep q (by unfold Shelter;omega)
    have := z.1
    omega

set_option maxHeartbeats 3000000 in
lemma defendWide {x a v i : ℤ} (hn : 11≤n) (hh : 2≤h) (sz : h+4≤n)
    (room : x+h<n) (lo : 4≤ i) (hi : i<n) (ir : (h:ℤ)≤ i)
    (xl : 0≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (ao : OnBoard n (a,v)) (far : (h:ℤ)+1 ≤ a) :
    ¬ MateIn n (2*h) ⟨(a,v),(i,1),(x,0),false⟩ := by
  induction h using Nat.strong_induction_on generalizing x a v with
  | h h ih =>
    intro win
    let u := if x=0 then (1:ℤ) else x-1
    have e : (u=x-1 ∨ u=x+1) ∧ 0≤ u ∧ u≤ (h:ℤ)-1 ∧
        (h=2 ∨ u+3≤h) ∧ (↑(h-1:ℕ):ℤ)%2=u%2 := by unfold u;split <;> omega
    have m : BMove n (a,v) (i,1) (x,0) (u,0) := by
      apply testReply <;> simp only [OnBoard] <;> omega
    obtain ⟨nr,j,A,C,lt,mv,sub⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child (by simp only [OnBoard];omega) ao m nr mv
    have q := mono (show j ≤ 2*(h-1) by omega) sub
    have ra := catchUp hn (by omega : 1≤h-1) (by omega) oc m.1 oa sep cu ac
      (by simp only;omega) (by simp only;omega) (by simp only;omega) q
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
    · by_cases two : h=2
      · have z := nearTwo (by omega) oc m.1 ac cu sep (by simp only;omega)
          (by simp only;omega) (by simp only;omega) (mono (by omega) sub)
        simp only at z;omega
      simp only at aw
      exact ih (h-1) (by omega) (by omega) (by omega) (by omega) (by omega) e.2.1
        (by omega) e.2.2.2.2 oa (by omega) q
    · simp only at ra;omega
set_option maxHeartbeats 3000000 in
lemma defend {x a v i : ℤ} (hn : 11≤n) (hh : 2≤h) (sz : 2*h+2≤n)
    (lo : 4≤ i) (hi : i<n) (ir : (h:ℤ)≤ i)
    (xl : 0≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (ao : OnBoard n (a,v)) (far : (h:ℤ)+1 ≤ a) :
    ¬ MateIn n (2*h) ⟨(a,v),(i,1),(x,0),false⟩ :=
  defendWide hn hh (by omega) (by omega) lo hi ir xl xr par ao far
end OddBoard
end

-- Odd/Pincer
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

variable {x i a v t : ℤ}

set_option maxHeartbeats 3000000 in
lemma down (hn : 2≤n) (hi : i<n) (lo : 0≤ i) (ai : a≠ i) (pos : 2≤t) :
    WMove n (a,v) (i,t) (x,0) (a,v) (i,1) := by
  refine Or.inr ⟨rfl,by simp only [OnBoard];omega,by simp [ai.symm],by simp,?_⟩
  rw [slide_box]
  refine ⟨by simp only [ne_eq,Prod.ext_iff];omega, Or.inl rfl, ?_⟩
  rintro z (rfl|rfl) _ _ <;> simp only <;> omega

set_option maxHeartbeats 3000000 in
lemma across {j : ℤ} (hn : 2≤n) (lo : 0≤j) (hi : j<n) (ne : i≠j) (v2 : 2≤ v) :
    WMove n (a,v) (i,1) (x,0) (a,v) (j,1) := by
  refine Or.inr ⟨rfl,by simp only [OnBoard];omega,
    by simp only [ne_eq,Prod.ext_iff];omega,by simp,?_⟩
  rw [slide_box]
  refine ⟨by simp [ne], Or.inr rfl, ?_⟩
  rintro z (rfl|rfl) _ _ <;> simp only <;> omega

set_option maxHeartbeats 3000000 in
lemma shiftRook (_hn : 11≤n) (xl : 3≤x) (xr : x+3<n)
    (l : x< i) (hi : i<n) :
    MateIn n 3 ⟨(x,2),(i,2),(x+1,0),true⟩ := by
  let v := if i=x+2 then (3:ℤ) else 2
  have p : 2≤ v ∧ v≤3 := by unfold v;split <;> omega
  have o : OnBoard n (x+2,v) := by simp only [OnBoard];omega
  rw [MateIn]
  refine Or.inr (Or.inl ⟨rfl,(x,2),(x+2,v),Or.inr ⟨rfl,o,?_,?_,?_⟩,
    shiftedTwo (by omega) (by omega) p.1 o (by omega) (by omega)⟩)
  · simp only [ne_eq,Prod.ext_iff];omega
  · simp only [ne_eq,Prod.ext_iff];omega
  · rw [slide_box]
    unfold v
    split
    · refine ⟨by simp,Or.inl (by simp only;omega),?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega
    · refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inr rfl,?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega

set_option maxHeartbeats 3000000 in
lemma pincer (hn : 11≤n) (hh : 5≤h) (sz : (h:ℤ)+3<n)
    (l : (h:ℤ)< i) (hi : i<n) :
    MateIn n (2*h+2) ⟨(h,2),(i,2),(h,0),false⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inr ⟨by simp,⟨((h:ℤ)-1,0),alignedMove (Or.inl rfl)
    (by omega) (by omega) (by omega) le_rfl,by simp⟩,?_⟩)
  rintro ⟨u,j⟩ ⟨on,adj,ne,na,_⟩
  simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
  obtain rfl : j=0 := by omega
  refine ⟨by simp,?_⟩
  rcases (show u=(h:ℤ)-1 ∨ u=(h:ℤ)+1 by omega) with rfl|rfl
  · have g := wall (x:=(h:ℤ)-1) (v:=2) (h:=h-1) hn (by omega) (by omega) hi
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
    rw [show (↑(h-1:ℕ):ℤ)+1=h by omega] at g
    rw [MateIn]
    exact Or.inr (Or.inl ⟨rfl,_,_,down (by omega) hi (by omega) (by omega) le_rfl,mono (by omega) g⟩)
  · exact mono (by omega : 3≤2*h+1) (shiftRook hn (by omega) sz l hi)

set_option maxHeartbeats 3000000 in
lemma edgeBlack (hn : 11≤n) (_hh : 5≤h) (sz : 2*h+2=n)
    (xl : 0≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (vl : 2≤ v) (vr : 2*v+x≤ (h:ℤ)+4) :
    HasDTM n (2*h+2) ⟨((h:ℤ)+1,v),((n:ℤ)-1,1),(x,0),false⟩ := by
  have g := wall (i:=(n:ℤ)-1) hn (by omega) (by omega) (by omega) (by omega)
    xl (by omega) par vl vr
  refine ⟨?_,g,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;>
      simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
  intro j q
  obtain ⟨k,e,p,z⟩ := EndgameBand.parity q
  simp only [Bool.false_eq_true,if_false] at p
  by_contra bad
  exact defend (a:=(h:ℤ)+1) (v:=v) (i:=(n:ℤ)-1) hn (by omega) (by omega)
    (by omega) (by omega) (by omega) xl xr par (by simp only [OnBoard];omega) le_rfl
    (mono (by omega) z)
end OddBoard
end

-- Odd/Line
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma cover {S : Set G} {d : ℕ} (f : G → ℕ) (fin : S.Finite)
    (samples : ∀ j : ℕ, j<d → ∃ g ∈ S, f g=j) : d ≤ S.ncard := by
  have a : Set.Iio d ⊆ f '' S := fun j hj => samples j hj
  simpa using (Set.ncard_le_ncard a (fin.image f)).trans (Set.ncard_image_le (s:=S) (f:=f) fin)

set_option maxHeartbeats 3000000 in
lemma bound {S : Set G} {d : ℕ} (f : G → ℕ)
    (b : ∀ g ∈ S, f g<d) (inj : Set.InjOn f S) : S.ncard ≤ d := by
  simpa using Set.ncard_le_ncard_of_injOn f b inj (Set.finite_Iio d)

set_option maxHeartbeats 3000000 in
def board (x a v i t : ℤ) : G := ⟨(v,a),(t,i),(0,x)⟩

set_option maxHeartbeats 3000000 in
lemma position {x a v i t : ℤ} {u : Bool}
    (p : HasDTM n k ⟨(a,v),(i,t),(x,0),u⟩)
    (hn : 2≤n) (cx : 2*x+1<n) (tie : 0<x ∨ v<a) (e : turn k=u) : board x a v i t ∈ pool n k := by
  refine ⟨?_,?_⟩
  · rw [e]
    exact (swapDTM (g:=⟨(a,v),(i,t),(x,0)⟩) p).1
  · have l : 0≤x := p.1.2.2.1.1
    simp only [canon,ordered,X,Y,leV,rev,board];omega

set_option maxHeartbeats 3000000 in
lemma oldLine {g : G} {u : Bool} (p : g ∈ middle (2*h+1) (2*h+1) k) (e : turn k=u) :
    HasDTM (2*h+1) k ⟨g.w.swap,g.r.swap,((h:ℤ),g.b.1),u⟩ ∧
    g.b.2=h ∧ g.b.1≤h ∧ (g.w.2<h ∨ (g.w.2=h ∧ g.r.2≤h)) := by
  have y := p.2
  have a := p.1.2
  simp only [canon,ordered,X,Y,leV,rev] at a
  have z : g.b.2=h := by omega
  refine ⟨?_,z,by omega,by omega⟩
  rw [← z,← e]
  exact (swapDTM p.1.1).1

set_option maxHeartbeats 3000000 in
lemma longBlack {y : ℤ} (hh : 6≤h) (hy : y≤h)
    (p : HasDTM (2*h+1) (2*h+2) ⟨w,r,((h:ℤ),y),false⟩) :
    y=0 ∧ w.2=2 ∧ ((w.1=h ∧ r.2=2) ∨
      (r.2=1 ∧ (w.1=h ∨ (w.1=(h:ℤ)+1 ∧ h ≤ r.1) ∨ (w.1=(h:ℤ)-1 ∧ r.1≤h)))) := by
  obtain ⟨⟨wo,ro,bo,ne,rb,wb,na,_⟩,win,least⟩ := p
  have sp : Apart w ((h:ℤ),y) := clearance wb na
  have sh := shape (by omega) (by omega : 2≤h) ro bo wo sp rb le_rfl (by simp;omega)
    (by simp only;omega) win
  have short : ¬ Lane 4 w r ((h:ℤ),y) := by
    intro q
    have a : 2*h+2 ≤ 4 := least (laneWins ro (by simp;omega) (by simp;omega) q)
    omega
  have lo : 0≤r.2 := ro.2.2.1
  simp only [Shape,Lane] at sh short
  by_cases e : r.2=0
  case neg => omega
  have m : BMove (2*h+1) w r ((h:ℤ),y) r := by
    have q : r≠((h:ℤ),y) := rb
    simp only [ne_eq,Prod.ext_iff] at q
    refine ⟨ro,?_,ne.symm,?_,Or.inl rfl⟩ <;>
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
  exact ((replies win m).1 rfl).elim

set_option maxHeartbeats 3000000 in
def label (h : ℕ) (g : G) : ℕ :=
  g.r.2.toNat + if g.w.2<h then 0 else if g.r.1=1 then h+1 else 2*h+2

set_option maxHeartbeats 3000000 in
lemma oldB (hh : 6≤h) :
    (middle (2*h+1) (2*h+1) (2*h+2)).ncard ≤ 3*h+2 := by
  have desc : ∀ g ∈ middle (2*h+1) (2*h+1) (2*h+2),
      g.b.1=0 ∧ g.b.2=h ∧ g.w.1=2 ∧ 0≤g.r.2 ∧ g.r.2≤h ∧
      ((g.w.2=(h:ℤ)-1 ∧ g.r.1=1) ∨ (g.w.2=h ∧ g.r.1=1) ∨
        (g.w.2=h ∧ g.r.1=2 ∧ g.r.2<h)) := by
    intro g p
    obtain ⟨q,y,x,c⟩ := oldLine p (show turn (2*h+2)=false by simp [turn])
    have z := longBlack hh x q
    have r := (okOfLegal p.1.1.1).2.1.2.2.1
    have ne : g.w≠g.r := p.1.1.1.2.2.2.1
    simp only [ne_eq,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at z ne
    omega
  apply bound (label h)
  · intro g p
    have := desc g p
    unfold label;split_ifs <;> omega
  · intro g p f q e
    have a := desc g p
    have b := desc f q
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold label at e <;> split_ifs at e <;> omega
end OddBoard
end

-- Odd/FirstOddBoard
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma newB (hh : 6≤h) :
    2*h+3 ≤ (middle (2*h+1+1) (2*h+1) (2*h+2)).ncard := by
  apply cover (fun g => if g.r.1=1 then g.r.2.toNat-h else g.r.2.toNat+1)
    ((finitePool _ _).subset (fun _ p => p.1))
  intro j hj
  by_cases small : j≤h+1
  · let i : ℤ := (j:ℤ)+h
    have g := wall (n:=2*h+1+1) (h:=h) (x:=h) (v:=2) (i:=i) (by omega) (by omega)
      (by unfold i;omega) (by unfold i;omega) (by unfold i;omega)
      (by omega) le_rfl rfl le_rfl (by omega)
    have a := exactBlack (by omega) (by omega : 3≤h) (by simp only [OnBoard,i];omega)
      (by simp only [OnBoard];omega) (by simp [Apart]) (by simp) (by simp)
      le_rfl (by simp;omega) rfl g (by simp [Lane])
    exact ⟨_,⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp [board]⟩,by simp [board,i];omega⟩
  · let i : ℤ := (j:ℤ)-1
    have g := pincer (n:=2*h+1+1) (h:=h) (i:=i) (by omega) (by omega) (by omega)
      (by unfold i;omega) (by unfold i;omega)
    have a := exactBlack (by omega) (by omega : 3≤h) (by simp only [OnBoard,i];omega)
      (by simp only [OnBoard];omega) (by simp [Apart]) (by simp [i];omega) (by simp)
      le_rfl (by simp;omega) rfl g (by simp [Lane];omega)
    exact ⟨_,⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp [board]⟩,by simp [board,i];omega⟩

set_option maxHeartbeats 3000000 in
lemma addedB (hh : 6≤h) :
    h ≤ (edge (2*h+1) (2*h+2)).ncard := by
  apply cover (fun g => if g.w.1=4 then h-1 else h-g.b.2.toNat-2+(g.w.1.toNat-2))
    ((finitePool _ _).subset (fun _ p => p.1))
  intro j hj
  let x : ℤ := if j=h-1 then (h:ℤ)-4 else (h:ℤ)-2-2*(↑(j/2):ℤ)
  let v : ℤ := if j=h-1 then 4 else 2+(↑(j%2):ℤ)
  have p : 0≤x ∧ x+2≤h ∧ (h:ℤ)%2=x%2 ∧ 2≤ v ∧ 2*v+x≤ (h:ℤ)+4 ∧ v≤4 := by
    unfold x v;split <;> omega
  have a := edgeBlack (n:=2*h+1+1) (h:=h) (by omega) (by omega) (by omega)
    p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
  refine ⟨_,⟨position a (by omega) (by omega) (by omega) (by simp [turn]),?_,?_⟩,?_⟩
  · simp only [board];omega
  · simp only [board];omega
  · simp only [board,x,v];split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem oddPlusOne (hh : 6≤h) :
    A (2*h+1) (2*h+2) < A (2*h+1+1) (2*h+2) := by
  rw [oddNextTwo (by omega) (by omega) (by omega)]
  have a := oldB hh
  have b := newB hh
  have c := addedB hh
  omega
end OddBoard
end

-- Odd/WhiteOld
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

variable {x a v i t : ℤ}

set_option maxHeartbeats 3000000 in
lemma kingStep {z : ℤ} (h : 3≤n) (lo : 0≤z) (hi : z<n)
    (d : a-1≤z ∧ z≤a+1) (e : 1≤ v ∧ v≤3) (ne : a≠z ∨ v≠2) (nr : z≠i ∨ t≠2) :
    WMove n (a,v) (i,t) (x,0) (z,2) (i,t) := by
  refine Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
    simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega

set_option maxHeartbeats 3000000 in
lemma play {a c : Sq} (m : WMove n w r b a c)
    (p : MateIn n k ⟨a,c,b,false⟩) : MateIn n (k+1) ⟨w,r,b,true⟩ := by
  rw [MateIn]
  exact Or.inr (Or.inl ⟨rfl,a,c,m,p⟩)

set_option maxHeartbeats 3000000 in
lemma shortCenter (xl : 3≤x) (xr : x+3<n) (ro : OnBoard n (i,t))
    (ne : i≠x ∨ 3≤ t) (tl : 1≤ t) :
    MateIn n 5 ⟨(x,2),(i,t),(x,0),true⟩ := by
  simp only [OnBoard] at ro
  by_cases g : 3≤ t
  · let j := if i=0 then 1 else (0:ℤ)
    have p : 0≤j ∧ j<n ∧ i≠j := by unfold j;split <;> omega
    have oc : OnBoard n (j,t) := ⟨p.1,p.2.1,ro.2.2⟩
    refine play (Or.inr ⟨rfl,oc,?_,?_,?_⟩) (laneWins oc (by simp only;omega) (by simp only;omega)
      ⟨rfl,rfl,Or.inr (Or.inr ⟨le_rfl,rfl,g⟩)⟩)
    · simp only [ne_eq,Prod.ext_iff];omega
    · simp only [ne_eq,Prod.ext_iff];omega
    · rw [slide_box]
      refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inr rfl,?_⟩
      rintro z (rfl|rfl) _ _ <;> simp only <;> omega
  have oc : OnBoard n (i,3) := by simp only [OnBoard];omega
  refine play (Or.inr ⟨rfl,oc,by simp,by simp,?_⟩)
    (laneWins oc (by simp only;omega) (by simp only;omega) ⟨rfl,rfl,Or.inr (Or.inr ⟨le_rfl,rfl,le_rfl⟩)⟩)
  rw [slide_box]
  refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inl rfl,?_⟩
  rintro z (rfl|rfl) _ _ <;> simp only <;> omega

set_option maxHeartbeats 3000000 in
lemma chooseBlack (p : HasDTM n (k+1) ⟨w,r,b,true⟩) :
    ∃ a c, WMove n w r b a c ∧ HasDTM n k ⟨a,c,b,false⟩ := by
  have good : Good n ⟨w,r,b⟩ :=
    ⟨⟨p.1.1,p.1.2.1,p.1.2.2.1⟩,p.1.2.2.2.1,p.1.2.2.2.2.1,
       p.1.2.2.2.2.2.1,p.1.2.2.2.2.2.2.1⟩
  have q : MateIn n (k+1) ⟨w,r,b,true⟩ := p.2.1
  rw [MateIn] at q
  rcases q with q|⟨_,a,c,m,z⟩|⟨e,_⟩
  · exact (Nat.not_succ_le_self _ (p.2.2 q)).elim
  · refine ⟨a,c,m,afterWhite good m,z,?_⟩
    intro j s
    exact Nat.le_of_succ_le_succ (p.2.2 (play m s))
  · simp at e

set_option maxHeartbeats 3000000 in
lemma whiteRange {y : ℤ} (hh : 6≤h) (hy : y≤h)
    (canonW : a<h ∨ (a=h ∧ i≤h))
    (p : HasDTM (2*h+1) (2*h+3) ⟨(a,v),(i,t),((h:ℤ),y),true⟩) :
    y=0 ∧ 0≤ i ∧ i≤2*(h:ℤ) ∧ i≠h ∧
    ((a=(h:ℤ)-2 ∧ 1≤ v ∧ v≤3 ∧ t=1 ∧ i<h) ∨
     (a=(h:ℤ)-1 ∧ 2≤ v ∧ v≤3 ∧ 1≤ t ∧ t≤2) ∨
     (a=h ∧ v=3 ∧ i<h ∧ 1≤ t ∧ t≤2)) := by
  obtain ⟨A,C,m,q⟩ := chooseBlack p
  have sh := longBlack hh hy q
  have basic : y=0 ∧ 1≤ v ∧ v≤3 ∧
      ((a=(h:ℤ)-2 ∧ t=1 ∧ i≤h) ∨ a=(h:ℤ)-1 ∨ a=h) := by
    rcases m with ⟨rfl,_,⟨_,d,e⟩,_⟩|⟨rfl,_⟩
    · simp only [abs_le] at d e sh;omega
    · simp only at sh;omega
  obtain ⟨rfl,vl,vr,d⟩ := basic
  obtain ⟨⟨wo,ro,_,ne,rb,_,na,nt⟩,_,least⟩ := p
  simp only [OnBoard,ne_eq,Prod.ext_iff,KAdj,abs_le] at wo ro ne na
  have pos : 1≤ t := by
    by_contra bad
    apply nt rfl
    apply zero_slides
    · simp only [ne_eq,Prod.ext_iff]
      simpa only [ne_eq,Prod.ext_iff] using rb
    · simp only;omega
    · simp only;omega
  have notFile : i=h → a=h ∧ v<t := by
    intro ix
    by_contra bad
    apply nt rfl
    rw [Attacked,slide_box]
    refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,Or.inl ix,?_⟩
    rintro z rfl _ _;simp only;omega
  have off : a≠h ∨ v≠2 := by
    by_contra! bad
    obtain ⟨rfl,rfl⟩ := bad
    have e : 2*h+3 ≤ 5 := least (shortCenter (by omega) (by omega) ro (by omega) pos)
    omega
  have low : t≤2 := by
    by_contra bad
    have on : OnBoard (2*h+1) (i,t) := ro
    have s := kingStep (x:=h) (i:=i) (v:=v) (t:=t) (a:=a) (z:=h) (n:=2*h+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) off (by omega)
    have l : Lane 4 ((h:ℤ),2) (i,t) ((h:ℤ),0) := ⟨rfl,rfl,Or.inr (Or.inr ⟨le_rfl,rfl,by simp only;omega⟩)⟩
    have e : 2*h+3 ≤ 5 := least (play s (laneWins on (by simp;omega) (by simp;omega) l))
    omega
  refine ⟨rfl,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 3000000 in
def indexW (h : ℕ) (g : G) : ℕ :=
  if g.r.2<h then g.r.2.toNat else g.r.2.toNat-h-1

set_option maxHeartbeats 3000000 in
def tagW (h : ℕ) (g : G) : ℕ :=
  if g.w.2=(h:ℤ)-2 then g.w.1.toNat-1
  else if g.w.2=h then 10+g.r.1.toNat
  else 2*g.w.1.toNat+g.r.1.toNat+(if g.r.2<h then 0 else 4)-2

set_option maxHeartbeats 3000000 in
lemma oldW (hh : 6≤h) :
    (middle (2*h+1) (2*h+1) (2*h+3)).ncard ≤ 13*h := by
  have desc : ∀ g ∈ middle (2*h+1) (2*h+1) (2*h+3),
      g.b.1=0 ∧ g.b.2=h ∧ 0≤g.r.2 ∧ g.r.2≤2*(h:ℤ) ∧ g.r.2≠h ∧
      ((g.w.2=(h:ℤ)-2 ∧ 1≤g.w.1 ∧ g.w.1≤3 ∧ g.r.1=1 ∧ g.r.2<h) ∨
       (g.w.2=(h:ℤ)-1 ∧ 2≤g.w.1 ∧ g.w.1≤3 ∧ 1≤g.r.1 ∧ g.r.1≤2) ∨
       (g.w.2=h ∧ g.w.1=3 ∧ g.r.2<h ∧ 1≤g.r.1 ∧ g.r.1≤2)) := by
    intro g p
    obtain ⟨q,y,x,c⟩ := oldLine p (show turn (2*h+3)=true by simp [turn])
    have z := whiteRange hh x c q
    exact ⟨z.1,y,z.2⟩
  rw [Nat.mul_comm 13 h]
  apply bound (fun g => pack h (indexW h g) (tagW h g))
  · intro g p
    have z := desc g p
    apply ps
    · unfold indexW;split <;> omega
    · unfold tagW;split_ifs <;> omega
  · intro g p f q e
    have a := desc g p
    have b := desc f q
    obtain ⟨i,t⟩ := unpack_eq (show indexW h g<h by unfold indexW;split <;> omega)
      (show indexW h f<h by unfold indexW;split <;> omega) e
    unfold tagW at t
    unfold indexW at i
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;> grind only
end OddBoard
end

-- Odd/WhiteNew
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

variable {x a v i t : ℤ}

set_option maxHeartbeats 3000000 in
lemma exactWhite (leg : Legal n ⟨w,r,b,true⟩)
    (win : MateIn n (2*h+3) ⟨w,r,b,true⟩)
    (deny : ∀ A C, WMove n w r b A C → ¬ MateIn n (2*h) ⟨A,C,b,false⟩) :
    HasDTM n (2*h+3) ⟨w,r,b,true⟩ := by
  refine ⟨leg,win,?_⟩
  intro j p
  by_contra bad
  rcases split_win p with ⟨t,_⟩|⟨l,e,_,A,C,m,q⟩|⟨_,_,t,_⟩
  · cases t
  · obtain ⟨u,f,d,g⟩ := EndgameBand.parity q
    simp only [Bool.false_eq_true,if_false] at d
    exact deny A C m (mono (by omega) g)
  · cases t

set_option maxHeartbeats 3000000 in
def Family (x a v i t : ℤ) : Prop :=
  (i=x+1 ∧ a=x+1 ∧ t=1 ∧ v=2) ∨ (x+2≤ i ∧
    ((t=1 ∧ ((v=2 ∧ (a=x+1 ∨ a=x+2)) ∨ (v=3 ∧ x≤ a ∧ a≤x+2))) ∨
     (t=2 ∧ ((v=2 ∧ a=x+1) ∨ (v=3 ∧ x-1≤ a ∧ a≤x+1)))))

set_option maxHeartbeats 3000000 in
lemma slow {A C : Sq} (p : Family x a v i t)
    (m : WMove n (a,v) (i,t) (x,0) A C) : ¬ Lane 4 A C (x,0) := by
  intro q
  unfold Family at p
  simp only [Lane] at q
  rcases m with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
  · simp only at q;omega
  · have g := (slide_box _ _ _).mp sl
    have dir := g.2.1
    have avoid := g.2.2 (a,v) (Or.inl rfl)
    simp only at q dir avoid
    have e : a=x+1 ∧ v=2 ∧ t=2 ∧ C.1=x-1 ∧ C.2=2 := by omega
    simp only [ne_eq,Prod.ext_iff] at avoid
    have := avoid (by omega) (by omega)
    omega

set_option maxHeartbeats 3000000 in
lemma startNew (hn : n=2*h+2) (hh : 6≤h)
    (p : Family h a v i t) (hi : i<n) :
    HasDTM n (2*h+3) ⟨(a,v),(i,t),(h,0),true⟩ := by
  have f := p
  unfold Family at f
  have leg : Legal n ⟨(a,v),(i,t),(h,0),true⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
    intro _ atk
    have z := (lines atk).2
    simp only at z;omega
  apply exactWhite leg
  · by_cases eq : v=2 ∧ a=(h:ℤ)+1
    · obtain ⟨rfl,rfl⟩ := eq
      by_cases et : t=1
      · subst t
        exact play (across (j:=h) (by omega) (by omega) (by omega) (by omega) le_rfl)
          (wall (by omega) (by omega) (by omega) (by omega) le_rfl
            (by omega) le_rfl rfl le_rfl (by omega))
      · exact play (down (by omega) hi (by omega) (by omega) (by omega))
          (wall (by omega) (by omega) (by omega) hi (by omega) (by omega) le_rfl rfl le_rfl (by omega))
    by_cases t1 : t=1
    · subst t
      exact play (kingStep (z:=(h:ℤ)+1) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
        (wall (by omega) (by omega) (by omega) hi (by omega) (by omega) le_rfl rfl le_rfl (by omega))
    · obtain rfl : t=2 := by omega
      exact play (kingStep (z:=h) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
        (pincer (by omega) (by omega) (by omega) (by omega) hi)
  · intro A C m q
    have good : Good n ⟨(a,v),(i,t),(h,0)⟩ :=
      ⟨⟨leg.1,leg.2.1,leg.2.2.1⟩,leg.2.2.2.1,leg.2.2.2.2.1,
        leg.2.2.2.2.2.1,leg.2.2.2.2.2.2.1⟩
    obtain ⟨wo,ro,_,ne,rb,wb,na,_⟩ := afterWhite good m
    exact slow p m (tight (by omega) (by omega : 2≤h) ro wo (clearance wb na) ne rb
      le_rfl (by simp;omega) rfl q)

set_option maxHeartbeats 3000000 in
def offset (j : ℕ) : ℤ :=
  if j<2 then (j:ℤ)+1 else if j<5 then (j:ℤ)-2 else if j=5 then 1 else (j:ℤ)-7

set_option maxHeartbeats 3000000 in
def rankW (h : ℕ) (g : G) : ℕ :=
  if g.r.2=(h:ℤ)+1 then 9*h else
  9*(g.r.2.toNat-h-2) +
    (if g.r.1=1 then (if g.w.1=2 then g.w.2.toNat-h-1 else 2+g.w.2.toNat-h)
     else if g.w.1=2 then 5 else 7+g.w.2.toNat-h)

set_option maxHeartbeats 3000000 in
lemma newW (hh : 6≤h) :
    9*h+1 ≤ (middle (2*h+1+1) (2*h+1) (2*h+3)).ncard := by
  apply cover (rankW h) ((finitePool _ _).subset (fun _ p => p.1))
  intro j hj
  by_cases endpt : j=9*h
  · have q := startNew (n:=2*h+1+1) (a:=(h:ℤ)+1) (v:=2) (t:=1) (i:=(h:ℤ)+1) rfl hh
      (Or.inl ⟨rfl,rfl,rfl,rfl⟩) (by omega)
    exact ⟨_,⟨position q (by omega) (by omega) (by omega) (by simp [turn]),
      by simp [board]⟩,by simp [rankW,board,endpt]⟩
  let d := j%9
  let v : ℤ := if d<2 ∨ d=5 then 2 else 3
  let t : ℤ := if d<5 then 1 else 2
  let i : ℤ := (h:ℤ)+2+(↑(j/9):ℤ)
  have dl : d<9 := by unfold d;omega
  have g : Family h ((h:ℤ)+offset d) v i t := by
    unfold Family v t i offset
    split_ifs <;> omega
  have q := startNew (n:=2*h+1+1) rfl hh g (by unfold i;omega)
  refine ⟨_,⟨position q (by omega) (by omega) (by omega) (by simp [turn]),
      by simp [board]⟩,?_⟩
  have dj : d=j%9 := rfl
  have ni : i≠(h:ℤ)+1 := by unfold i;omega
  have ni' : i=(h:ℤ)+2+(↑(j/9):ℤ) := rfl
  have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e <;>
    norm_num [rankW,board,t,v,offset,e,ni] <;> omega
end OddBoard
end

-- Odd/SecondOddBoard
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

variable {v t : ℤ}

set_option maxHeartbeats 3000000 in
lemma edgeWhite (hh : 6≤h) (sz : 2*h+2=n)
    (vl : 2≤ v) (vr : v≤3) (tl : 2≤ t) (tr : t<n) :
    HasDTM n (2*h+3) ⟨((h:ℤ)+1,v),((n:ℤ)-1,t),((h:ℤ)-2,0),true⟩ := by
  have leg : Legal n ⟨((h:ℤ)+1,v),((n:ℤ)-1,t),((h:ℤ)-2,0),true⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
    intro _ atk
    have z := (lines atk).2
    simp only at z;omega
  apply exactWhite leg
  · exact play (down (by omega) (by omega) (by omega) (by omega) tl)
      (wall (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) vl (by omega))
  intro A C m q
  have good : Good n ⟨((h:ℤ)+1,v),((n:ℤ)-1,t),((h:ℤ)-2,0)⟩ :=
    ⟨⟨leg.1,leg.2.1,leg.2.2.1⟩,leg.2.2.2.1,leg.2.2.2.2.1,
      leg.2.2.2.2.2.1,leg.2.2.2.2.2.2.1⟩
  obtain ⟨wo,ro,_,_,_,_,_,_⟩ := afterWhite good m
  by_cases eq : C.2=1
  · have e : A=((h:ℤ)+1,v) ∧ C=((n:ℤ)-1,1) := by
      rcases m with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
      · simp only at eq;omega
      · have d := ((slide_box _ _ _).mp sl).2.1
        simp only at d
        exact ⟨rfl,Prod.ext (by omega) eq⟩
    rw [e.1,e.2] at q
    exact defend (h:=h) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) leg.1 le_rfl q
  let u := if C.1=(h:ℤ)-2 then (h:ℤ)-1 else (h:ℤ)-2
  have xs : (u=(h:ℤ)-2 ∨ u=(h:ℤ)-1) ∧ C.1≠u ∧ u+2≤A.1 := by
    rcases m with ⟨rfl,_,⟨_,s,_⟩,_⟩|⟨rfl,_⟩
    · simp only [abs_le,u] at s ⊢;split <;> omega
    · unfold u;simp only;split <;> omega
  have bm : BMove n A C ((h:ℤ)-2,0) (u,1) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,sub⟩ := replies q bm
  obtain ⟨oc,oa,sep,cu,_,_⟩ := child ro wo bm nr mv
  have z := (shape (by omega) (by omega : 2≤h-2) oc bm.1 oa sep cu
    (by simp only;omega) (by simp only;omega) (by simp only;omega) (mono (by omega) sub)).1
  simp at z

set_option maxHeartbeats 3000000 in
def aboveFirst (n k : ℕ) := {g ∈ edge n k | 2≤g.r.1}

set_option maxHeartbeats 3000000 in
lemma higherW (hh : 6≤h) :
    4*h ≤ (aboveFirst (2*h+1) (2*h+3)).ncard := by
  apply cover (fun g => 2*(g.r.1.toNat-2)+(g.w.1.toNat-2))
    ((finitePool _ _).subset (fun _ p => p.1.1))
  intro j hj
  have a := edgeWhite (n:=2*h+1+1) (v:=2+(↑(j%2):ℤ)) (t:=2+(↑(j/2):ℤ))
    hh rfl (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,⟨⟨position a (by omega) (by omega) (by omega) (by simp [turn]),?_,?_⟩,?_⟩,?_⟩
  · simp only [board];omega
  · simp only [board];omega
  · simp only [board];omega
  · simp only [board];omega

set_option maxHeartbeats 3000000 in
lemma addedW (hh : 6≤h) : 4*h ≤ (edge (2*h+1) (2*h+3)).ncard :=
  (higherW hh).trans (Set.ncard_le_ncard (fun _ p => p.1)
    ((finitePool _ _).subset (fun _ p => p.1)))

set_option maxHeartbeats 3000000 in
theorem oddPlusTwo (hh : 6≤h) :
    A (2*h+1) (2*h+3) < A (2*h+1+1) (2*h+3) := by
  rw [oddNextTwo (by omega) (by omega) (by omega)]
  have a := oldW hh
  have b := newW hh
  have c := addedW hh
  omega
end OddBoard
end

-- Odd/Reserve
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame
namespace OddBoard
variable {n k h : ℕ} {w r b : Sq}

variable {x v : ℤ}

set_option maxHeartbeats 3000000 in
lemma reserveB (hn : 13≤n) (hh : 6≤h) (sz : h+3≤n)
    (xl : 0≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2) (room : x+h+1<n)
    (vl : 2≤ v) (vr : 2*v+x≤ (h:ℤ)+4) :
    HasDTM (n+1) (2*h+2) ⟨((h:ℤ)+1,v),(n,1),(x,0),false⟩ := by
  have g := wall (n:=n+1) (i:=n) (by omega) (by omega) (by omega) (by omega) (by omega)
    xl (by omega) par vl vr
  refine ⟨?_,g,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;>
      simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
  intro j q
  obtain ⟨k,e,p,z⟩ := EndgameBand.parity q
  simp only [Bool.false_eq_true,if_false] at p
  by_contra bad
  exact defendWide (a:=(h:ℤ)+1) (v:=v) (i:=n) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) xl xr par
    (by simp only [OnBoard];omega) le_rfl (mono (by omega) z)

set_option maxHeartbeats 3000000 in
lemma reserveW (hn : 13≤n) (hh : 6≤h) (sz : h+3≤n)
    (xl : 0≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2) (room : x+h+1<n)
    (vl : 1≤ v) (vr : 2*v+x≤ (h:ℤ)+6) :
    HasDTM (n+1) (2*h+3) ⟨((h:ℤ)+2,v),(n,1),(x,0),true⟩ := by
  have leg : Legal (n+1) ⟨((h:ℤ)+2,v),(n,1),(x,0),true⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
    intro _ atk
    have z := (lines atk).2
    simp only at z;omega
  apply exactWhite leg
  · let y := max 2 (v-1)
    have hy : 2≤y ∧ 2*y+x≤ (h:ℤ)+4 ∧ v-1≤y ∧ y≤ v+1 := by unfold y;omega
    refine play (Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩)
      (wall (n:=n+1) (i:=n) (by omega) (by omega) (by omega) (by omega) (by omega)
        xl (by omega) par hy.1 hy.2.1)
    all_goals simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  intro A C m q
  rcases m with ⟨rfl,on,⟨_,d,_⟩,_⟩|⟨rfl,on,ne,cu,_⟩
  · simp only [abs_le] at d
    exact defendWide (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) xl xr par on (by omega) q
  · have z := catchUp (by omega) (by omega : 1≤h) (by omega) on leg.2.2.1 leg.1
      (by simp only [Apart];omega) cu ne.symm (by simp only;omega)
      (by simp only;omega) (by simp only;omega) q
    simp only at z;omega

set_option maxHeartbeats 3000000 in
def runs (n h : ℕ) : Finset ℕ :=
  Finset.Icc (max 1 ((2*h+3-n)/2)) (h/2)

set_option maxHeartbeats 3000000 in
def reserve (n k : ℕ) : ℕ :=
  ∑ d ∈ runs n (k/2-1), (d+1+2*(k%2))

set_option maxHeartbeats 3000000 in
def firstRank (n k : ℕ) := {g ∈ edge n k | g.r.1=1}

set_option maxHeartbeats 3000000 in
theorem firstRankBound (hn : 13≤n) (nk : n<k) (size : k/2+2≤n) :
    reserve n k ≤ (firstRank n k).ncard := by
  let h := k/2-1
  let f : (Σ _ : ℕ, ℕ) → G := fun p =>
    board ((h:ℤ)-2*p.1) ((h:ℤ)+1+(↑(k%2):ℤ)) (2+(p.2:ℤ)-(↑(k%2):ℤ)) n 1
  let L : Finset (Σ _ : ℕ, ℕ) :=
    (runs n h).sigma (fun d => Finset.range (d+1+2*(k%2)))
  have card : L.card=reserve n k := by simp [L,reserve,h,Finset.card_sigma]
  rw [← card,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ ((finitePool _ _).subset (fun _ p => p.1.1))
  · rintro ⟨d,j⟩ p
    simp only [Finset.mem_coe,L,Finset.mem_sigma,runs,Finset.mem_Icc,Finset.mem_range] at p
    have ht : h=k/2-1 := rfl
    have hh : 6≤h := by omega
    have t : (h:ℤ)%2=((h:ℤ)-2*d)%2 := by omega
    rcases Nat.mod_two_eq_zero_or_one k with q|q
    · have a := reserveB (n:=n) (v:=2+(j:ℤ)) hn hh (by omega) (by omega) (by omega) t
        (by omega) (by omega) (by omega)
      have r := position a (by omega) (by omega) (by omega) (by simp [turn])
      rw [show 2*h+2=k by omega] at r
      refine ⟨⟨?_,?_,?_⟩,rfl⟩
      · simpa [f,q] using r
      · simp only [f,board];omega
      · exact Or.inr rfl
    · have a := reserveW (n:=n) (v:=2+(j:ℤ)-1) hn hh (by omega) (by omega) (by omega) t
        (by omega) (by omega) (by omega)
      have r := position a (by omega) (by omega) (by omega) (by simp [turn])
      rw [show 2*h+3=k by omega] at r
      refine ⟨⟨?_,?_,?_⟩,rfl⟩
      · simpa [f,q,show (h:ℤ)+1+1=(h:ℤ)+2 by omega] using r
      · simp only [f,board];omega
      · exact Or.inr rfl
  · rintro ⟨d,j⟩ _ ⟨e,l⟩ _ eq
    have a := congrArg (fun g : G => g.b.2) eq
    have b := congrArg (fun g : G => g.w.1) eq
    simp only [f,board] at a b
    obtain rfl : d=e := by omega
    obtain rfl : j=l := by omega
    rfl

set_option maxHeartbeats 3000000 in
theorem edgeBound (hn : 13≤n) (nk : n<k) (size : k/2+2≤n) :
    reserve n k ≤ (edge n k).ncard :=
  (firstRankBound hn nk size).trans (Set.ncard_le_ncard (fun _ p => p.1)
    ((finitePool _ _).subset (fun _ p => p.1)))
set_option maxHeartbeats 3000000 in
lemma runsSum (p c : ℕ) :
    2*(∑ j ∈ Finset.Icc 1 p, (j+1+2*c)) = p*(p+3+4*c) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : Finset.Icc 1 (p+1) = insert (p+1) (Finset.Icc 1 p) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_Icc];omega
    rw [e,Finset.sum_insert (by simp),mul_add,ih]
    ring

set_option maxHeartbeats 3000000 in
lemma halfSum (t : k=2*h+2 ∨ k=2*h+3) :
    2*reserve (2*h+1) k = h/2*(h/2+3+4*(k%2)) := by
  unfold reserve runs
  rw [show k/2-1=h by omega,show max 1 ((2*h+3-(2*h+1))/2)=1 by omega]
  exact runsSum _ _

set_option maxHeartbeats 3000000 in
lemma extraWhite (hh : 6≤h) :
    4*h+reserve (2*h+1) (2*h+3) ≤ (edge (2*h+1) (2*h+3)).ncard := by
  let n := 2*h+1
  let k := 2*h+3
  have f : (edge n k).Finite := (finitePool _ _).subset (fun _ p => p.1)
  have u : aboveFirst n k ⊆ edge n k := fun _ p => p.1
  have l : firstRank n k ⊆ edge n k := fun _ p => p.1
  have d : Disjoint (aboveFirst n k) (firstRank n k) :=
    Set.disjoint_left.mpr (fun _ p q => by have := p.2;have := q.2;omega)
  have a := Set.ncard_le_ncard (Set.union_subset u l) f
  rw [Set.ncard_union_eq d (f.subset u) (f.subset l)] at a
  exact le_trans (Nat.add_le_add (higherW hh)
    (firstRankBound (by omega) (by omega) (by omega))) a

/- For the even distance on an odd board the gain is at least
p(p+3)/2 - h + 1, with p = floor(h/2). -/
set_option maxHeartbeats 3000000 in
theorem blackGain (hh : 6≤h) :
    A (2*h+1) (2*h+2) + h/2*(h/2+3)/2 + 1 ≤
      A (2*h+1+1) (2*h+2) + h := by
  have a := oddBalance (n:=2*h+1) (k:=2*h+2) (by omega) (by omega) (by omega)
  have b := oldB hh
  have c := newB hh
  have d := edgeBound (n:=2*h+1) (k:=2*h+2) (by omega) (by omega) (by omega)
  have e := halfSum (h:=h) (k:=2*h+2) (.inl rfl)
  rw [show (2*h+2)%2=0 by omega,mul_zero,add_zero] at e
  omega

/- For the odd distance on an odd board the gain is at least
1 + p(p+7)/2, with p = floor(h/2). -/
set_option maxHeartbeats 3000000 in
theorem whiteGain (hh : 6≤h) :
    A (2*h+1) (2*h+3) + h/2*(h/2+7)/2 + 1 ≤ A (2*h+1+1) (2*h+3) := by
  have a := oddBalance (n:=2*h+1) (k:=2*h+3) (by omega) (by omega) (by omega)
  have b := oldW hh
  have c := newW hh
  have d := extraWhite hh
  have e := halfSum (h:=h) (k:=2*h+3) (.inr rfl)
  rw [show (2*h+3)%2=1 by omega,mul_one,show h/2+3+4=h/2+7 by omega] at e
  omega
end OddBoard
end

-- Central comparison
section
open OMA.S_oeis_a358339_c2 LongGame
namespace OddBoard
variable {n k : ℕ}
theorem covered (hn : 13≤n) (nk : n<k) (sz : k/2+5≤n)
    (b : (central n n k).ncard < (central (n+1) n k).ncard + reserve n k) :
    A n k < A (n+1) k := by
  have e := edgeBound hn nk (by omega : k/2+2≤n)
  exact (frontier (by omega) nk sz).mpr (by omega)
end OddBoard
end

-- Checkpoint/East
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

/- Examine Black replies that stay on this file or move to the right.
After White's reply both horizontal edges are sufficiently far away. -/
set_option maxHeartbeats 8000000 in
def East (x w v i s u j : ℤ) : Prop :=
  x ≤ u → j = 0 ∧ 1 ≤ v ∧ v ≤ 3 ∧ u-2 ≤ w ∧ w ≤ u+2 ∧
    (s=1 ∨ (u-1 ≤ w ∧ w ≤ u+1) ∨ (u-1 ≤ i ∧ i ≤ u+1))

set_option maxHeartbeats 8000000 in
def Screen (x y w v i s : ℤ) : Prop :=
  0≤y ∧ 0≤v ∧ 0≤ s ∧ (w<x-1 ∨ x+1<w ∨ v<y-1 ∨ y+1<v) ∧
  (i≠x ∨ s≠y) ∧ Try x y w v i s (East x w v i s)

variable {x y a v i s : ℤ}

set_option maxHeartbeats 8000000 in
lemma high (test : Screen x y a v i s) (e : 2≤y) :
    i=x ∧ a=x+2 ∧ v=y := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma box (test : Screen x y a v i s) (e : y≤1) :
    x-1≤a ∧ a≤x+3 ∧ v≤3 := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma second (test : Screen x y a v i s) (e : y=1) (d : a=x+2) (f : v=2) :
    (i=x ∧ 3≤ s) ∨ (i=x+1 ∧ s=2) := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma distant (test : Screen x y a v i s) (e : y≤1) (d : i+3≤x ∨ x+3≤ i) (f : 3≤ s) :
    y=0 ∧ (a=x ∨ a=x+1) ∧ v=2 := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

end Checkpoint
end

-- Checkpoint/Screen
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma eastTest (hn : 11≤n) (hh : 2≤h) (right : 2*h+2≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (x : b.1=h) (y : b.2+5<n)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) :
    Screen b.1 b.2 w.1 w.2 r.1 r.2 := by
  refine ⟨bo.2.2.1,wo.2.2.1,ro.2.2.1,sp,by simp only [ne_eq,Prod.ext_iff] at rb;omega,?_⟩
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q ge
  have oa : OnBoard n a := by
    rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
    · exact g
    · exact wo
  have z := bounds hn (by omega : 1≤h) oc ou oa sep cu ac (by omega) (by omega) (by omega) (mono (by omega) q)
  unfold Bound at z
  rcases mv with ⟨rfl,_,⟨_,p,t⟩,_⟩|⟨rfl,_⟩
  · rw [abs_le] at p t
    by_cases f : c.2=1
    · omega
    -- For a non-aligned king, use the sharper shape conclusion when one
    -- of the two horizontal distances is exactly the deadline.
    have g := shape hn hh oc ou oa sep cu (by omega) (by omega)
        (by omega) (mono (by omega) q)
    unfold Shape at g
    omega
  · omega

end Checkpoint
end

-- Checkpoint/West
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

/- A reply to a step to the left gives a new position with the same
offset from the nearer edge and two fewer plies in the budget. -/
set_option maxHeartbeats 3000000 in
lemma west (hn : 11≤n) (hh : 3≤h) (right : 2*h+2≤n)
    (ro : OnBoard n r) (_bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+6<n) (win : MateIn n (2*h+4) ⟨w,r,b,false⟩)
    {j : ℤ} (lo : 0≤j) (l : b.2-1≤j) (d : j≤b.2+1)
    (sep : b.1+1≤w.1) (rx : r.1≠b.1-1) (ry : r.2≠j) :
    ∃ a c : Sq, Screen (b.1-1) j a.1 a.2 c.1 c.2 ∧
      OnBoard n c ∧ OnBoard n a ∧ MateIn n (2*(h-1)+4) ⟨a,c,(b.1-1,j),false⟩ ∧
      ((c=r ∧ w.1≤a.1+1) ∨ (a=w ∧ (c.1=r.1 ∨ c.2=r.2))) := by
  let u : Sq := (b.1-1,j)
  have ou : OnBoard n u := by simp only [OnBoard,u];omega
  have mv : BMove n w r b u := testReply (i:=b.1-1) (j:=j) ou (by omega)
    (by omega) l d (by omega) (by omega) (.inl ⟨rx,ry⟩)
  obtain ⟨nr,k,a,c,e,m,q⟩ := replies win mv
  have data : OnBoard n c ∧ OnBoard n a ∧ Apart a u ∧ c≠u ∧
      ((c=r ∧ w.1≤a.1+1) ∨ (a=w ∧ (c.1=r.1 ∨ c.2=r.2))) := by
    rcases m with ⟨rfl,oa,⟨_,f,_⟩,_,wb,na⟩|⟨rfl,oc,_,cu,sl⟩
    · rw [abs_le] at f
      exact ⟨ro,oa,clearance wb na,nr.symm,.inl ⟨rfl,by omega⟩⟩
    · have dir := ((slide_box _ _ _).mp sl).2.1
      exact ⟨oc,wo,by simp only [Apart,u];omega,cu,.inr ⟨rfl,by omega⟩⟩
  obtain ⟨oc,oa,sp,cu,motion⟩ := data
  exact ⟨a,c,eastTest hn (by omega : 2≤h-1) (by omega) oc ou oa sp cu
    (by simp only [u];omega) (by simp only [u];omega) (mono (by omega) q),oc,oa,mono (by omega) q,motion⟩

set_option maxHeartbeats 3000000 in
lemma noStack (hn : 11≤n) (hh : 3≤h) (right : 2*h+2≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+6<n) (win : MateIn n (2*h+4) ⟨w,r,b,false⟩)
    (file : r.1=b.1) (wall : w.1=b.1+2)
    {j : ℤ} (hj : 2≤j) (l : b.2-1≤j) (d : j≤b.2+1) (ry : r.2≠j) : False := by
  obtain ⟨a,c,p,_,_,_,m⟩ := west hn hh right ro bo wo x y win (by omega) l d (by omega) (by omega) ry
  have z := high p hj
  rcases m with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

set_option maxHeartbeats 3000000 in
lemma low (hn : 11≤n) (hh : 3≤h) (right : 2*h+2≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+6<n) (win : MateIn n (2*h+4) ⟨w,r,b,false⟩)
    (p : Screen b.1 b.2 w.1 w.2 r.1 r.2) : b.2≤1 := by
  by_contra! hy
  have z := high p (by omega)
  exact noStack hn hh right ro bo wo x y win z.1 z.2.1 (j:=b.2) (by omega)
    (by omega) (by omega) (by have := p.2.2.2.2.1;omega)


/- If the rook is far away in both coordinates, the two kings
would have to be aligned for a quicker win. -/
set_option maxHeartbeats 3000000 in
theorem narrow (hn : 11≤n) (hh : 4≤h) (right : 2*h+2≤n)
    (x : b.1=h) (y : b.2+7<n) (p : HasDTM n (2*h+4) ⟨w,r,b,false⟩) :
    b.2≤1 ∧ b.1-1≤w.1 ∧ w.1≤b.1+3 ∧ w.2≤3 ∧
    (r.2≤2 ∨ (b.1-3≤r.1 ∧ r.1≤b.1+3)) := by
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo rb wb na
  have test := eastTest (b:=b) (w:=w) (r:=r) hn (by omega : 2≤h) right ro bo wo (clearance wb na) rb x (by omega) win
  have le := low hn (by omega) right ro bo wo x (by omega) win test
  obtain ⟨l,u,d⟩ := box test le
  refine ⟨le,l,u,d,?_⟩
  by_contra! far
  obtain ⟨z,side,v⟩ := distant test le (by omega) (by omega)
  rcases side with same|off
  · have q : Lane 4 w r b := ⟨z,v,.inr (.inr ⟨le_rfl,same,by omega⟩)⟩
    have := least (laneWins ro (by omega) (by omega) q)
    omega
  obtain ⟨a,c,g,oc,oa,q,m⟩ := west hn (by omega) right ro bo wo x (by omega) win
    (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases m with ⟨rfl,_⟩|⟨rfl,direction⟩
  · have := distant g (by omega) (by omega) (by omega)
    omega
  obtain ⟨f,t⟩|bad := second g rfl (by omega) v
  · exact noStack (b:=(b.1-1,1)) hn (by omega : 3≤h-1) (by omega) oc (by simp only [OnBoard];omega)
      oa (by simp only;omega) (by simp only;omega) q f (by simp only;omega)
      (j:=2) le_rfl (by simp) (by simp) (by omega)
  · omega

end Checkpoint
end

-- Checkpoint/Classes
section
open EndgameBand
namespace Checkpoint
variable {x y a v i s : ℤ}

set_option maxHeartbeats 8000000 in
lemma bottom (test : Screen x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=0) :
    y=0 ∧ a=x+1 ∧ v=2 := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma oneUp (test : Screen x y a v i s) (e : y≤1) (_late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=1) :
    (y=0 ∧ ((a≤x+1 ∧ 2≤v) ∨ a=x+2 ∨ (a=x+3 ∧ 1≤v))) ∨
    (y=1 ∧ v=3 ∧ (a=x ∨ a=x+1)) := by
  simp only [Lane] at _late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma twoUp (test : Screen x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=2) :
    (y=0 ∧ (((a=x ∨ a=x+1) ∧ v=2) ∨ (a=x+2 ∧ v≤2))) ∨
    (y=1 ∧ ((v=3 ∧ (a=x ∨ a=x+1)) ∨ (a=x+2 ∧ 1≤v))) := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma restUp (test : Screen x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : 3≤ s) (no : y=1 → a=x+2 → i≠x) :
    (y=0 ∧ ((a=x+1 ∧ v=2 ∧ i≠x-1) ∨ (a=x+2 ∧ i=x ∧ v≤2))) ∨
    (y=1 ∧ v=3 ∧ i=x+1 ∧ (a=x-1 ∨ a=x ∨ a=x+1)) := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

end Checkpoint
end

-- Checkpoint/Labels
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {g : G} {w r b : Sq}

abbrev Tag := ℕ × ℕ × ℕ × ℕ

/- The first three entries store the two kings. The last entry records
the rook's rank if at most two, and its file relative to Black otherwise. -/
def tag (h : ℕ) (g : G) : Tag :=
  (g.b.1.toNat,(g.w.2+1-h).toNat,g.w.1.toNat,
   if g.r.1≤2 then g.r.1.toNat else (g.r.2+6-h).toNat)

def allowed (y a v t : ℕ) : Bool := decide (
  (t=0 ∧ y=0 ∧ a=2 ∧ v=2) ∨
  (t=1 ∧ ((y=0 ∧ ((a≤2 ∧ 2≤v) ∨ a=3 ∨ (a=4 ∧ 1≤v))) ∨
            (y=1 ∧ v=3 ∧ (a=1 ∨ a=2)))) ∨
  (t=2 ∧ ((y=0 ∧ (((a=1 ∨ a=2) ∧ v=2) ∨ (a=3 ∧ v≤2))) ∨
            (y=1 ∧ ((v=3 ∧ (a=1 ∨ a=2)) ∨ (a=3 ∧ 1≤v))))) ∨
  (3≤t ∧ ((y=0 ∧ ((a=2 ∧ v=2 ∧ t≠5) ∨ (a=3 ∧ t=6 ∧ v≤2))) ∨
            (y=1 ∧ v=3 ∧ t=7 ∧ a≤2))))

def menu : Finset Tag :=
  (Finset.range 2 ×ˢ Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 10).filter
    (fun z => allowed z.1 z.2.1 z.2.2.1 z.2.2.2 = true)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma num : menu.card = 38 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem classify (hh : 6≤h) (x : b.1=h) (y : b.2+7<2*(h:ℤ)+2)
    (p : HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩) :
    allowed b.2.toNat (w.1+1-h).toNat w.2.toNat
      (if r.2≤2 then r.2.toNat else (r.1+6-h).toNat) = true := by
  obtain ⟨⟨wo,ro,bo,ne,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo ne rb wb na
  have test := eastTest (b:=b) (w:=w) (r:=r) (by omega) (by omega : 2≤h) (by omega)
    ro bo wo (clearance wb na) rb x (by omega) win
  have le := low (by omega) (by omega) (by omega) ro bo wo x (by omega) win test
  have late : ¬ Lane 4 (w.1,w.2) (r.1,r.2) (b.1,b.2) := by
    intro f
    have := least (laneWins (w:=w) (b:=b) ro (by omega) (by omega) f)
    omega
  have wr : w.1≠r.1 ∨ w.2≠r.2 := by simp only [ne_eq,Prod.ext_iff] at ne;omega
  have rs := ro.2.2.1
  rw [allowed,decide_eq_true_eq]
  by_cases s : r.2=0
  · have a := bottom test le late wr s
    left
    rw [if_pos (by omega)]
    omega
  right
  by_cases o : r.2=1
  · have a := oneUp test le late wr o
    left
    rw [if_pos (by omega)]
    omega
  right
  by_cases t : r.2=2
  · have a := twoUp test le late wr t
    left
    rw [if_pos (by omega)]
    omega
  right
  have no : b.2=1 → w.1=b.1+2 → r.1≠b.1 := by
    intro f wall file
    exact noStack (by omega) (by omega) (by omega) ro bo wo x (by omega) win file wall
      (j:=2) le_rfl (by omega) (by omega) (by omega)
  have a := restUp test le late wr (by omega) no
  have d := narrow (h:=h) (b:=b) (by omega) (by omega) (by omega) x (by omega)
    (show HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩ from ⟨⟨wo,ro,bo,ne,rb,wb,na,by simp⟩,win,least⟩)
  rw [if_neg (by omega)]
  omega

end Checkpoint
end

-- Checkpoint/EvenEdge
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {g : G}

lemma limits (hh : 6≤h) (p : g ∈ central (2*h+2) (2*h+2) (2*h+4)) :
    g.b.2=h ∧ 0≤g.b.1 ∧ g.b.1≤1 ∧ (h:ℤ)-1≤g.w.2 ∧ g.w.2≤(h:ℤ)+3 ∧
    0≤g.w.1 ∧ g.w.1≤3 ∧ OnBoard (2*h+2) g.r ∧
    (g.r.1≤2 ∨ ((h:ℤ)-3≤g.r.2 ∧ g.r.2≤(h:ℤ)+3)) ∧ tag h g ∈ menu := by
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  have eq : g.b.2=h := by omega
  obtain ⟨wo,ro,bo⟩ := okOfLegal p.1.1.1
  have q := (swapDTM p.1.1).1
  rw [show turn (2*h+4)=false by simp [turn]] at q
  have z := narrow (h:=h) (by omega) (by omega) (by omega) eq (by simp only [Small.swap,cols,X];omega) q
  have wl := wo.1
  have bl := bo.1
  simp only [Small.swap,cols,X,Y] at z
  refine ⟨eq,bl,z.1,by omega,by omega,wl,z.2.2.2.1,ro,by omega,?_⟩
  have l' := classify hh eq (by simp only [Small.swap,cols,X];omega) q
  rw [menu,Finset.mem_filter]
  refine ⟨?_,l'⟩
  simp only [tag,Finset.mem_product,Finset.mem_range]
  split_ifs <;> omega

def key (h : ℕ) (g : G) :=
  (tag h g, if g.r.1≤2 then g.r.2.toNat else g.r.1.toNat)

set_option maxHeartbeats 3000000 in
theorem upper (hh : 6≤h) :
    (central (2*h+2) (2*h+2) (2*h+4)).ncard ≤ 38*(2*h+2) := by
  let s := menu ×ˢ Finset.range (2*h+2)
  have m : (s : Set (Tag × ℕ)).ncard = 38*(2*h+2) := by
    simp only [Set.ncard_coe_finset,s,Finset.card_product,Finset.card_range,num]
  rw [← m]
  apply Set.ncard_le_ncard_of_injOn (key h) _ _ s.finite_toSet
  · intro g p
    have a := limits hh p
    simp only [OnBoard] at a
    simp only [s,key,Finset.mem_coe,Finset.mem_product,Finset.mem_range]
    exact ⟨a.2.2.2.2.2.2.2.2.2,by split_ifs <;> omega⟩
  · intro f p g q e
    have a := limits hh p
    have b := limits hh q
    simp only [OnBoard] at a b
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold key tag at e <;> split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

lemma budget (h : ℕ) :
    2*reserve (2*h+2) (2*h+4) = ((h+1)/2)*((h+1)/2+3) := by
  unfold reserve runs
  rw [show (2*h+4)/2-1=h+1 by omega,show max 1 ((2*(h+1)+3-(2*h+2))/2)=1 by omega,
    show (2*h+4)%2=0 by omega]
  exact runsSum _ _

theorem evenLarge (hh : 603≤h) :
    A (2*h+2) (2*h+4) < A (2*h+2+1) (2*h+4) := by
  apply covered (by omega) (by omega) (by omega)
  have a := upper (by omega : 6≤h)
  have b := budget h
  have c : 38*(2*h+2) < reserve (2*h+2) (2*h+4) := by
    nlinarith [show h+1≤2*((h+1)/2)+1 by omega, show 302≤(h+1)/2 by omega,
      Nat.mul_le_mul_right ((h+1)/2) (show 302≤(h+1)/2 by omega)]
  exact lt_of_lt_of_le (a.trans_lt c) (Nat.le_add_left _ _)

end Checkpoint
end

-- Checkpoint/Escape
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {w r b : Sq}

/- One rank above the edge, Black can stay off the edge while White
approaches. The two possible files remain close enough to the center. -/
set_option maxHeartbeats 4000000 in
lemma inside (hn : 11≤n) (hh : 1≤h) (sz : b.1+h<n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (xl : 1≤b.1) (xr : b.1≤h) (y : 1≤b.2 ∧ b.2≤2)
    (far : (h:ℤ)+1≤w.1) (win : MateIn n (2*h) ⟨w,r,b,false⟩) : False := by
  induction h,hh using Nat.le_induction generalizing w r b with
  | base =>
    have a := nearTwo (by omega) ro bo ne rb sp xl (by omega) (by omega) win
    omega
  | succ h hh ih =>
    by_cases l : (h:ℤ)≤b.1
    · have z := bounds hn hh ro bo wo sp rb ne l (by omega) (by omega) (mono (by omega) win)
      have := z.1
      omega
    have a : ∀ i j, (i=b.1 ∨ i=b.1+1) → (j=b.2 ∨ j=3-b.2) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      simp only [abs_le];intros;omega
    obtain ⟨u,m,xu,yu⟩ := replyClear (r:=r) bo a (by rw [abs_le];omega) (by rw [abs_le];omega)
    obtain ⟨nr,j,A,C,e,mv,q⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    exact ih (by omega) oc m.1 oa sep cu ac (by omega) (by omega) (by omega) (by omega)
      (mono (by omega) q)

variable {x y a v i s : ℤ}

set_option maxHeartbeats 4000000 in
lemma farSecond (test : Screen x y a v i s) (e : y=1) (f : 2≤ s) (d : x+3≤ i) :
    False := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 4000000 in
lemma highRook (hn : 11≤n) (hh : 3≤h) (sz : b.1+h<n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (xl : 2≤b.1) (xr : b.1≤h) (y : b.2=1)
    (far : (h:ℤ)≤w.1) (rx : r.1=(n:ℤ)-1) (ry : 2≤r.2)
    (win : MateIn n (2*h) ⟨w,r,b,false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing w b with
  | h h ih =>
    by_cases e : (h:ℤ)-1≤b.1
    · have z := bounds hn (by omega : 1≤h-1) ro bo wo sp rb ne (by omega)
        (by omega) (by omega) (mono (by omega) win)
      have := z.1
      omega
    by_cases d : (h:ℤ)-2=b.1
    · have z := eastTest hn (by omega : 2≤h-2) (by omega) ro bo wo sp rb (by omega)
        (by omega) (mono (by omega) win)
      exact farSecond z y ry (by omega)
    have m : BMove n w r b (b.1+1,1) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    obtain ⟨nr,j,A,C,u,mv,q⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have p := mono (show j≤2*(h-1) by omega) q
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ih (h-1) (by omega) (by omega) (by simp only;omega) m.1 oa sep cu ac
        (by simp only;omega) (by simp only;omega) rfl (by omega) p
    · exact inside hn (by omega : 1≤h-1) (by simp only;omega) oc m.1 oa sep cu ac
        (by simp only;omega) (by simp only;omega) (by simp) (by omega) p

end Checkpoint
end

-- Checkpoint/Tall
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {x v t : ℤ}

set_option maxHeartbeats 3000000 in
lemma tall (hh : 6≤h) (sz : h+3≤n) (hn : 10≤n) (room : x+h<n) (xl : 2≤x) (xr : x+2≤h)
    (par : (h:ℤ)%2=x%2) (vl : 2≤v) (vr : 2*v+x≤ (h:ℤ)+4) (tl : 2≤t) (tr : t≤n) :
    HasDTM (n+1) (2*h+3) ⟨((h:ℤ)+1,v),(n,t),(x,0),true⟩ := by
  have leg : Legal (n+1) ⟨((h:ℤ)+1,v),(n,t),(x,0),true⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
    intro _ atk
    have z := (lines atk).2
    simp only at z;omega
  apply exactWhite leg
  · exact play (down (by omega) (by omega) (by omega) (by omega) tl)
      (wall (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) par vl vr)
  intro A C m q
  have good : Good (n+1) ⟨((h:ℤ)+1,v),(n,t),(x,0)⟩ :=
    ⟨⟨leg.1,leg.2.1,leg.2.2.1⟩,leg.2.2.2.1,leg.2.2.2.2.1,
      leg.2.2.2.2.2.1,leg.2.2.2.2.2.2.1⟩
  obtain ⟨wo,ro,_,_,_,_,_,_⟩ := afterWhite good m
  by_cases eq : C.2=1
  · have e : A=((h:ℤ)+1,v) ∧ C=((n:ℤ),1) := by
      rcases m with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
      · simp only at eq;omega
      · have d := ((slide_box _ _ _).mp sl).2.1
        simp only at d
        exact ⟨rfl,Prod.ext (by omega) eq⟩
    rw [e.1,e.2] at q
    exact defendWide (h:=h) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) xr par leg.1 le_rfl q
  let u := if C.1=x then x+1 else x
  have xs : (u=x ∨ u=x+1) ∧ C.1≠u ∧ u+2≤A.1 ∧ h≤A.1 := by
    rcases m with ⟨rfl,_,⟨_,s,_⟩,_⟩|⟨rfl,_⟩
    · simp only [abs_le,u] at s ⊢;split <;> omega
    · unfold u;simp only;split <;> omega
  have bm : BMove (n+1) A C (x,0) (u,1) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,sub⟩ := replies q bm
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo bm nr mv
  simp only at aw
  have z := mono (show j≤2*(h-1) by omega) sub
  by_cases f : (h:ℤ)≤a.1
  · exact inside (by omega) (by omega : 1≤h-1) (by simp only;omega) oc bm.1 oa sep cu ac
      (by simp only;omega) (by simp only;omega) (by simp) (by omega) z
  have hold : c=((n:ℤ),t) := by
    rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
    · rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
      · rfl
      · omega
    · omega
  exact highRook (by omega) (by omega : 3≤h-1) (by simp only;omega) oc bm.1 oa sep cu ac
    (by simp only;omega) (by simp only;omega) rfl (by omega) (by rw [hold];simp) (by rw [hold];exact tl) z


set_option maxHeartbeats 3000000 in
lemma runsExtra (p a : ℕ) :
    2*(∑ j ∈ Finset.Icc 1 p, (j+1+a)) = p*(p+3+2*a) := by
  have s := runsSum p 0
  simp only [mul_zero,add_zero] at s
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,smul_eq_mul,
    show p+1-1=p by omega,Nat.mul_add,s]
  ring

/- The offset a discards exactly the starting files that would be too
near the middle. Each discarded file pair also permits an extra height. -/
set_option maxHeartbeats 3000000 in
theorem wideCount (hh : 6≤h) (sz : h+3≤n) (hn : 10≤n) (a : ℕ) (room : 2*h≤n+2*a) :
    let p := (h-2)/2-a
    p*(p+3+2*a)*(n-1) ≤ 2*(aboveFirst n (2*h+3)).ncard := by
  let p := (h-2)/2-a
  change p*(p+3+2*a)*(n-1) ≤ _
  let L : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 p).sigma (fun d => Finset.range (d+1+a) ×ˢ Finset.range (n-1))
  let f : (Σ _ : ℕ, ℕ × ℕ) → G := fun u =>
    board ((h:ℤ)-2*(a:ℤ)-2*u.1) ((h:ℤ)+1) (2+u.2.1) n (2+u.2.2)
  have card : 2*L.card = p*(p+3+2*a)*(n-1) := by
    have sum := runsExtra p a
    simp only [L,Finset.card_sigma,Finset.card_product,Finset.card_range,← Finset.sum_mul,
      ← mul_assoc,sum]
  rw [← card]
  apply Nat.mul_le_mul_left
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ ((finitePool _ _).subset (fun _ p => p.1.1))
  · rintro ⟨d,j,t⟩ mem
    simp only [Finset.mem_coe,L,Finset.mem_sigma,p,Finset.mem_Icc,Finset.mem_product,
      Finset.mem_range] at mem
    have pos := tall (n:=n) (x:=(h:ℤ)-2*(a:ℤ)-2*d) (v:=2+j) (t:=2+t) hh sz hn (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have rep := position pos (by omega) (by omega) (by omega) (by simp [turn])
    exact ⟨⟨rep,
      by simp only [f,board];omega,.inr rfl⟩,by simp only [f,board];omega⟩
  · rintro ⟨d,j,t⟩ _ ⟨e,l,s⟩ _ eq
    have b := congrArg (fun g : G => g.b.2) eq
    have w := congrArg (fun g : G => g.w.1) eq
    have r := congrArg (fun g : G => g.r.1) eq
    simp only [f,board] at b w r
    obtain rfl : d=e := by omega
    obtain rfl : j=l := by omega
    obtain rfl : t=s := by omega
    rfl

set_option maxHeartbeats 3000000 in
lemma aboveEdge (n k : ℕ) : (aboveFirst n k).ncard ≤ (edge n k).ncard :=
  Set.ncard_le_ncard (fun _ p => p.1) ((finitePool _ _).subset (fun _ p => p.1))

set_option maxHeartbeats 3000000 in
theorem tallCount (hh : 6≤h) (sz : 2*h≤n) :
    ((h-2)/2)*((h-2)/2+3)*(n-1) ≤ 2*(edge n (2*h+3)).ncard := by
  have w := wideCount hh (by omega : h+3≤n) (by omega) 0 (by omega)
  exact w.trans (Nat.mul_le_mul_left 2 (aboveEdge _ _))

set_option maxHeartbeats 3000000 in
theorem offsetCount (hh : 6≤h) (sz : 2*h≤n+1) :
    ((h-4)/2)*((h-4)/2+5)*(n-1) ≤ 2*(edge n (2*h+3)).ncard := by
  have w := wideCount hh (by omega : h+3≤n) (by omega) 1 (by omega)
  have u := w.trans (Nat.mul_le_mul_left 2 (aboveEdge _ _))
  rw [show (h-4)/2=(h-2)/2-1 by omega]
  exact u

end Checkpoint
end

-- Checkpoint/Guarantee
section
open OMA.S_oeis_a358339_c2 EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ}

/- Combining two disjoint rook heights avoids counting any class twice. -/
theorem combined (hn : 13≤n) (nk : n<2*h+3) (sz : h+3≤n)
    (a : ℕ) (room : 2*h≤n+2*a) :
    let p := (h-2)/2-a
    2*reserve n (2*h+3) + p*(p+3+2*a)*(n-1) ≤ 2*(edge n (2*h+3)).ncard := by
  let k := 2*h+3
  have f : (edge n k).Finite := (finitePool _ _).subset (fun _ p => p.1)
  have u : aboveFirst n k ⊆ edge n k := fun _ p => p.1
  have l : firstRank n k ⊆ edge n k := fun _ p => p.1
  have d : Disjoint (firstRank n k) (aboveFirst n k) :=
    Set.disjoint_left.mpr (fun _ p q => by have := p.2;have := q.2;omega)
  have b := Set.ncard_le_ncard (Set.union_subset l u) f
  rw [Set.ncard_union_eq d (f.subset l) (f.subset u)] at b
  have r := firstRankBound hn nk (by omega)
  have w := wideCount (by omega : 6≤h) sz (by omega) a room
  have v := Nat.mul_le_mul_left 2 b
  rw [Nat.mul_add] at v
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 r) w).trans v

def bonus (n k : ℕ) :=
  let h := k/2-1
  let a := (2*h+1-n)/2
  let p := (h-2)/2-a
  if k%2=1 then p*(p+3+2*a)*(n-1)/2 else 0

def guarantee (n k : ℕ) := reserve n k + bonus n k

theorem guaranteed (hn : 13≤n) (nk : n<k) (sz : k/2+2≤n) :
    guarantee n k ≤ (edge n k).ncard := by
  unfold guarantee bonus
  dsimp only
  split
  · rename_i odd
    let h := k/2-1
    have e : k=2*h+3 := by unfold h; omega
    let a := (2*h+1-n)/2
    have v := combined hn (by omega : n<2*h+3) (by omega) a (by unfold a;omega)
    rw [← e] at v
    dsimp only at v
    unfold a h at v
    omega
  · rw [add_zero]
    exact edgeBound hn nk sz

theorem guaranteedGrowth (hn : 13≤n) (nk : n<k) (sz : k/2+5≤n)
    (b : (central n n k).ncard < (central (n+1) n k).ncard + guarantee n k) :
    A n k < A (n+1) k := by
  have e := guaranteed hn nk (by omega : k/2+2≤n)
  exact (frontier (by omega) nk sz).mpr (by omega)

end Checkpoint
end

-- Checkpoint/Previous
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {g : G}

set_option maxHeartbeats 3000000 in
lemma successor (hh : 6≤h) (p : g ∈ central (2*h+2) (2*h+2) (2*h+5)) :
    ∃ a c, WMove (2*h+2) g.w g.r g.b a c ∧
      (⟨a,c,g.b⟩ : G) ∈ central (2*h+2) (2*h+2) (2*h+4) := by
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  have eq : g.b.2=h := by omega
  have q : HasDTM (2*h+2) (2*h+4+1) ⟨g.w,g.r,g.b,true⟩ := by
    have e := p.1.1
    rw [show turn (2*h+5)=true by simp [turn]] at e
    exact e
  obtain ⟨a,c,m,z⟩ := chooseBlack q
  have t : HasDTM (2*h+2) (2*h+4) (pos (⟨a,c,g.b⟩ : G) (turn (2*h+4))) := by
    rw [show turn (2*h+4)=false by simp [turn]]
    exact z
  have u := (swapDTM t).1
  rw [show turn (2*h+4)=false by simp [turn]] at u
  have d := narrow (h:=h) (by omega) (by omega) (by omega) eq
    (by simp only [Small.swap,cols,X];omega) u
  have v : g.b.1≤1 := d.1
  refine ⟨a,c,m,⟨t,?_⟩,by simp only;omega⟩
  simp only [canon,ordered,X,Y,leV,rev]
  omega

set_option maxHeartbeats 3000000 in
def undo (n : ℕ) (p : G × ℕ) : G :=
  let (g,i) := p
  if i<9 then ⟨(g.w.1+(i/3:ℕ)-1,g.w.2+(i%3:ℕ)-1),g.r,g.b⟩
  else if i<9+n then ⟨g.w,((i-9:ℕ),g.r.2),g.b⟩
  else ⟨g.w,(g.r.1,(i-9-n:ℕ)),g.b⟩

set_option maxHeartbeats 3000000 in
lemma restoreMove {a c : Sq} (ro : OnBoard n g.r)
    (m : WMove n g.w g.r g.b a c) :
    ∃ i < 9+2*n, undo n (⟨a,c,g.b⟩,i) = g := by
  rcases m with ⟨rfl,_,⟨_,u,v⟩,_⟩|⟨rfl,_,_,_,sl⟩
  · rw [abs_le] at u v
    let i := (g.w.1-a.1+1).toNat*3+(g.w.2-a.2+1).toNat
    have l : i<9 := by unfold i;omega
    refine ⟨i,by omega,?_⟩
    simp only [undo,if_pos l]
    have x : a.1+(i/3:ℕ)-1=g.w.1 := by unfold i;omega
    have y : a.2+(i%3:ℕ)-1=g.w.2 := by unfold i;omega
    rw [x,y]
  · have dir := ((slide_box _ _ _).mp sl).2.1
    unfold OnBoard at ro
    rcases dir with f|f
    · refine ⟨9+n+g.r.2.toNat,by omega,?_⟩
      simp only [undo,if_neg (show ¬9+n+g.r.2.toNat<9 by omega),
        if_neg (show ¬9+n+g.r.2.toNat<9+n by omega)]
      have l : (c.1,((9+n+g.r.2.toNat-9-n:ℕ):ℤ))=g.r := by apply Prod.ext <;> simp only <;> omega
      rw [l]
    · refine ⟨9+g.r.1.toNat,by omega,?_⟩
      simp only [undo,if_neg (show ¬9+g.r.1.toNat<9 by omega),
        if_pos (show 9+g.r.1.toNat<9+n by omega)]
      have l : (((9+g.r.1.toNat-9:ℕ):ℤ),c.2)=g.r := by apply Prod.ext <;> simp only <;> omega
      rw [l]

set_option maxHeartbeats 3000000 in
theorem whiteUpper (hh : 6≤h) :
    (central (2*h+2) (2*h+2) (2*h+5)).ncard ≤ 38*(2*h+2)*(9+2*(2*h+2)) := by
  let S := central (2*h+2) (2*h+2) (2*h+4)
  let T : Set ℕ := Set.Iio (9+2*(2*h+2))
  have fin : (S ×ˢ T).Finite :=
    ((finitePool _ _).subset (fun _ p => p.1)).prod (Set.finite_Iio _)
  have sub : central (2*h+2) (2*h+2) (2*h+5) ⊆ undo (2*h+2) '' (S ×ˢ T) := by
    intro g p
    obtain ⟨a,c,m,r⟩ := successor hh p
    obtain ⟨i,l,e⟩ := restoreMove (g:=g) (okOfLegal p.1.1.1).2.1 m
    exact ⟨(⟨a,c,g.b⟩,i),⟨r,l⟩,e⟩
  refine (Set.ncard_le_ncard sub (fin.image _)).trans ((Set.ncard_image_le fin).trans ?_)
  rw [Set.ncard_prod,show T.ncard = 9+2*(2*h+2) by simp [T]]
  exact Nat.mul_le_mul_right _ (upper hh)

end Checkpoint
end

-- Checkpoint/Profiles
section
open OMA.S_oeis_a358339_c2 EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {h : ℕ} {g : G}

def kings : Finset (ℕ × ℕ × ℕ) := menu.image (fun z => (z.1,z.2.1,z.2.2.1))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
lemma total : kings.card = 19 := by decide +kernel

def retrieve (h : ℕ) (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : G :=
  ⟨(p.1.2.2,(p.1.2.1:ℤ)+h-1),(p.2.1,p.2.2),(p.1.1,h)⟩

set_option maxHeartbeats 3000000 in
theorem predecessors (hh : 6≤h) :
    (central (2*h+2) (2*h+2) (2*h+5)).ncard ≤
      38*(2*h+2)*9 + 19*((2*h+2)*(2*h+2)) := by
  let n := 2*h+2
  let S := central n n (2*h+4)
  let T : Set ℕ := Set.Iio 9
  let R := kings ×ˢ Finset.range n ×ˢ Finset.range n
  have fin : (S ×ˢ T).Finite :=
    ((finitePool _ _).subset (fun _ p => p.1)).prod (Set.finite_Iio _)
  have sub : central n n (2*h+5) ⊆ undo n '' (S ×ˢ T) ∪ retrieve h '' (R : Set _) := by
    intro g p
    obtain ⟨a,c,m,z⟩ := successor hh p
    rcases m with ⟨rfl,_,⟨_,u,v⟩,_⟩|⟨rfl,_⟩
    · left
      rw [abs_le] at u v
      let i := (g.w.1-a.1+1).toNat*3+(g.w.2-a.2+1).toNat
      have l : i<9 := by unfold i;omega
      refine ⟨(⟨a,g.r,g.b⟩,i),⟨z,l⟩,?_⟩
      simp only [undo,if_pos l]
      have x : a.1+(i/3:ℕ)-1=g.w.1 := by unfold i;omega
      have y : a.2+(i%3:ℕ)-1=g.w.2 := by unfold i;omega
      rw [x,y]
    · right
      have l := limits hh z
      have ro := (okOfLegal p.1.1.1).2.1
      let t := tag h ⟨g.w,c,g.b⟩
      refine ⟨((t.1,t.2.1,t.2.2.1),g.r.1.toNat,g.r.2.toNat),?_,?_⟩
      · simp only [R,Finset.mem_coe,Finset.mem_product,Finset.mem_range]
        exact ⟨Finset.mem_image.mpr ⟨t,l.2.2.2.2.2.2.2.2.2,rfl⟩, by unfold OnBoard at ro;omega⟩
      · simp only [OnBoard] at ro
        simp only at l
        apply grid_eq <;> simp only [X,Y,Prod.ext_iff,retrieve,t,tag] <;> omega
  refine (Set.ncard_le_ncard sub ((fin.image _).union (R.finite_toSet.image _))).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_image_le fin).trans ?_) ((Set.ncard_image_le R.finite_toSet).trans ?_))
  · rw [Set.ncard_prod,show T.ncard = 9 by simp [T]]
    exact Nat.mul_le_mul_right _ (upper hh)
  · simp only [Set.ncard_coe_finset,R,Finset.card_product,Finset.card_range,total,n,le_refl]

end Checkpoint
end

-- Checkpoint/Large
section
open OMA.S_oeis_a358339_c2 EndgameBand Small LongGame OddBoard
namespace Checkpoint

lemma cubic (p : ℕ) (hp : 156≤p) :
    2*(38*(4*p+6)*9 + 19*((4*p+6)*(4*p+6))) < p*(p+3)*(4*p+3) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  ring_nf
  omega

theorem evenWhite {h : ℕ} (hh : 311≤h) :
    A (2*h+2) (2*h+5) < A (2*h+2+1) (2*h+5) := by
  rw [frontier (by omega) (by omega) (by omega)]
  have a := predecessors (by omega : 6≤h)
  by_cases small : h≤312
  · have b := combined (n:=2*h+2) (h:=h+1) (by omega) (by omega) (by omega) 0 (by omega)
    rw [show 2*(h+1)+3=2*h+5 by omega] at b
    have r : 2*reserve (2*h+2) (2*h+5) = (h+1)/2*((h+1)/2+7) := by
      unfold reserve runs
      rw [show (2*h+5)/2-1=h+1 by omega,show max 1 ((2*(h+1)+3-(2*h+2))/2)=1 by omega,
        show (2*h+5)%2=1 by omega]
      exact runsSum _ _
    dsimp only at b
    interval_cases h <;> norm_num at a b r ⊢ <;> omega
  have b := tallCount (n:=2*h+2) (by omega : 6≤h+1) (by omega)
  rw [show 2*(h+1)+3=2*h+5 by omega] at b
  let p := (h+1-2)/2
  have c := cubic p (by unfold p;omega)
  have left : 38*(2*h+2)*9 + 19*((2*h+2)*(2*h+2)) ≤ 38*(4*p+6)*9 + 19*((4*p+6)*(4*p+6)) :=
    by
      have e : 2*h+2≤4*p+6 := by unfold p;omega
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul e e))
  have right : p*(p+3)*(4*p+3) ≤ 2*(edge (2*h+2) (2*h+5)).ncard :=
    (Nat.mul_le_mul_left _ (by unfold p;omega)).trans b
  omega

theorem large {n k : ℕ} (e : n%2=0)
    (cases : (1208≤n ∧ k=n+2) ∨ (624≤n ∧ k=n+3)) :
    A n k < A (n+1) k := by
  obtain ⟨h,rfl⟩ : ∃ h, n=2*h+2 := ⟨n/2-1,by omega⟩
  rcases cases with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact evenLarge (by omega)
  · exact evenWhite (by omega)

end Checkpoint
end

-- Checkpoint/EvenCenter
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {h n k : ℕ}

lemma reflected {a i t : ℤ} (hh : 6≤h)
    (p : HasDTM (2*h+1) (2*h+2) ⟨(a,2),(i,t),(h,0),false⟩)
    (u : h ≤ a) (v : h ≤ i) :
    board h (2*(h:ℤ)-a) 2 (2*(h:ℤ)-i) t ∈ central (2*h+1) (2*h) (2*h+2) := by
  have q := (flipDTM (g:=⟨(a,2),(i,t),(h,0)⟩) (t:=false) p).1
  have s := (swapDTM q).1
  simp only [Small.swap,Small.flip,cols,rev,X,Y,
    show ((2*h+1:ℕ):ℤ)-1=2*(h:ℤ) by omega,show 2*(h:ℤ)-h=h by omega] at s
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show turn (2*h+2)=false by simp [turn]]
    exact s
  · simp only [canon,ordered,X,Y,leV,rev,board];omega
  · simp only [board];omega

theorem centerGain (hh : 6≤h) :
    2*h+1 ≤ (central (2*h+1) (2*h) (2*h+2)).ncard := by
  apply cover (fun g => if g.r.1=1 then h-g.r.2.toNat else 2*h-g.r.2.toNat)
    ((finitePool _ _).subset (fun _ p => p.1))
  intro j hj
  by_cases small : j≤h
  · let i : ℤ := (j:ℤ)+h
    have g := wall (n:=2*h+1) (h:=h) (x:=h) (v:=2) (i:=i) (by omega) (by omega)
      (by unfold i;omega) (by unfold i;omega) (by unfold i;omega)
      (by omega) le_rfl rfl le_rfl (by omega)
    have a := exactBlack (by omega) (by omega : 3≤h) (by simp only [OnBoard,i];omega)
      (by simp only [OnBoard];omega) (by simp [Apart]) (by simp) (by simp)
      le_rfl (by simp;omega) rfl g (by simp [Lane])
    exact ⟨_,reflected hh a (by omega) (by unfold i;omega),by simp [board,i];omega⟩
  · let i : ℤ := (j:ℤ)
    have g := pincer (n:=2*h+1) (h:=h) (i:=i) (by omega) (by omega) (by omega)
      (by unfold i;omega) (by unfold i;omega)
    have a := exactBlack (by omega) (by omega : 3≤h) (by simp only [OnBoard,i];omega)
      (by simp only [OnBoard];omega) (by simp [Apart]) (by simp [i];omega) (by simp)
      le_rfl (by simp;omega) rfl g (by simp [Lane];omega)
    exact ⟨_,reflected hh a (by omega) (by unfold i;omega),by simp [board,i];omega⟩

theorem evenCenter (e : n%2=0) (l : 1176≤n ∨ n=1172) :
    A n (n+2) < A (n+1) (n+2) := by
  obtain ⟨h,rfl⟩ : ∃ h, n=2*h+2 := ⟨n/2-1,by omega⟩
  rw [show 2*h+2+2=2*h+4 by omega]
  apply covered (by omega) (by omega) (by omega)
  have u := upper (by omega : 6≤h)
  have b := budget h
  have a := centerGain (by omega : 6≤h+1)
  rw [show 2*(h+1)=2*h+2 by omega,show 2*h+2+2=2*h+4 by omega] at a
  by_cases small : h=585
  · subst h
    norm_num at u b a ⊢
    omega
  have c : 38*(2*h+2) < 2*h+2+1 + reserve (2*h+2) (2*h+4) := by
    nlinarith [show h+1≤2*((h+1)/2)+1 by omega, show 294≤(h+1)/2 by omega,
      Nat.mul_le_mul_right ((h+1)/2) (show 294≤(h+1)/2 by omega)]
  omega

end Checkpoint
end

-- Checkpoint/Room
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

variable {x y a v i s : ℤ}
set_option maxHeartbeats 8000000 in
def OpenEast (x w v i s u _j : ℤ) : Prop :=
  u=x+1 → s=1 → v=2 ∧ (w=u ∨ (w+i=2*u ∧ (w=u-1 ∨ w=u+1)))

set_option maxHeartbeats 8000000 in
lemma openTest (hn : 11≤n) (hh : 2≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+5<n) (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) :
    Try b.1 b.2 w.1 w.2 r.1 r.2 (OpenEast b.1 w.1 w.2 r.1 r.2) := by
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q ge one
  have oa : OnBoard n a := by
    rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
    · exact g
    · exact wo
  have z := shape hn hh oc ou oa sep cu (by omega) (by omega) (by omega) (mono (by omega) q)
  unfold Shape at z
  rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
  · omega
  · have dir := ((slide_box _ _ _).mp sl).2.1
    omega

set_option maxHeartbeats 8000000 in
lemma oneLineRestriction (test : Screen x y a v i s) (e : y=1) (no : a=x+2 → i=x → s=2)
    (op : Try x y a v i s (OpenEast x a v i s)) :
    i=x+1 ∧ 2≤ s ∧ (a=x+2 ∨ v=3) := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  unfold Try OpenEast at op
  have d := op (x+1) 0 (by omega) (by omega) (by omega) (by omega)
  clear t op
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma lastFile (test : Screen x y a v i s) (e : y=0) (d : x+3≤ i ∨ i+3≤x) (f : 2≤ s) :
    (a=x ∨ a=x+1) ∧ v=2 := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
lemma cross (test : Screen x y a v i s) (e : y=0) (d : x+3≤ i ∨ i+3≤x) (a2 : a=x+2) (v2 : v=2)
    (op : Try x y a v i s (OpenEast x a v i s)) :
    False := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try East at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  unfold Try OpenEast at op
  have z := op (x+1) 0 (by omega) (by omega) (by omega) (by omega)
  clear t op
  grind (splits := 100) only

end Checkpoint
end

-- Checkpoint/OpenSide
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {w r b : Sq}

set_option maxHeartbeats 4000000 in
lemma chase (d : ℕ) (hn : 11≤n) (hh : d+3≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (x : b.1=h) (y : b.2=1)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) :
    r.1=b.1+1 ∧ w.1+d≤b.1+3 := by
  induction d generalizing h w r b
  all_goals
    have p := eastTest hn (by omega : 2≤h) (by omega) ro bo wo sp rb x (by omega) win
    have no : w.1=b.1+2 → r.1=b.1 → r.2=2 := by
      intro a f
      by_contra q
      exact noStack hn (by omega) (by omega) ro bo wo x (by omega) win f a (j:=2)
        le_rfl (by omega) (by omega) q
    obtain ⟨file,high,sep⟩ := oneLineRestriction p y no
      (openTest hn (by omega : 2≤h) right ro bo wo x (by omega) win)
    refine ⟨file,?_⟩
  case zero => have := box p (by omega);omega
  case succ d ih =>
    let u : Sq := (b.1-1,1)
    have ou : OnBoard n u := by simp only [u,OnBoard];omega
    have m : BMove n w r b u := by
      apply testReply <;> omega
    obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
    obtain ⟨oc,oa,se,cu,_,_⟩ := child ro wo m nr mv
    have g := ih (h:=h-1) (by omega) (by omega) oc ou oa se cu
      (by simp only [u];omega) rfl (mono (by omega) q)
    simp only [u] at g
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma ground (hn : 11≤n) (hh : 8≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (x : b.1=h) (y : b.2+6<n)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) :
    b.2=0 ∧ b.1-1≤w.1 ∧ w.1≤b.1+3 ∧ w.2≤3 := by
  have p := eastTest hn (by omega : 2≤h) (by omega) ro bo wo sp rb x (by omega) win
  have q := low hn (by omega) (by omega) ro bo wo x y win p
  have z := box p q
  refine ⟨?_,z⟩
  by_contra t
  have := chase 5 hn hh right ro bo wo sp rb x (by have := bo.2.2.1;omega) win
  omega


set_option maxHeartbeats 4000000 in
lemma straight (hn : 11≤n) (hh : 9≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (x : b.1=h) (y : b.2+7<n)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) (s : r.2≠1) :
    b.2=0 ∧ w.2=2 ∧ (w.1=b.1 ∨
      ((w.1=b.1-1 ∨ w.1=b.1+1) ∧ w.1+r.1=2*b.1 ∧ 2≤r.2)) := by
  have g := fourGeometry bo.2.2.1 ro.2.2.1 sp
    (show r.1≠b.1 ∨ r.2≠b.2 by simp only [ne_eq,Prod.ext_iff] at rb;omega)
  suffices t : Try b.1 b.2 w.1 w.2 r.1 r.2 (FourTest b.1 w.1 r.1 r.2) by
    have a := g t
    exact ⟨a.1,a.2.1,a.2.2.2⟩
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q
  have oa : OnBoard n a := by
    rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
    · exact g
    · exact wo
  refine ⟨?_,fun bad => (s bad).elim⟩
  by_cases left : b.1≤u.1
  · exact (bounds hn (by omega : 1≤h) oc ou oa sep cu ac (by omega) (by omega)
      (by omega) (mono (by omega) q)).1
  exact (ground hn (by omega : 8≤h-1) (by omega) oc ou oa sep cu (by omega)
    (by omega) (mono (by omega) q)).1

end Checkpoint
end

-- Checkpoint/TwoFiles
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

/- Examine Black replies that stay on this file or move to the right.
After White's reply both horizontal edges are sufficiently far away. -/
set_option maxHeartbeats 8000000 in
def EastTwo (x w v i s u j : ℤ) : Prop :=
  x ≤ u → j=0 ∧ u-2≤w ∧ w≤u+4 ∧ v≤4 ∧
    (w=u+2 → v=2 → 2≤ s → u-2≤ i ∧ i≤u+2)

set_option maxHeartbeats 8000000 in
def ScreenTwo (x y w v i s : ℤ) : Prop :=
  0≤y ∧ 0≤v ∧ 0≤ s ∧ (w<x-1 ∨ x+1<w ∨ v<y-1 ∨ y+1<v) ∧
  (i≠x ∨ s≠y) ∧ Try x y w v i s (EastTwo x w v i s)

variable {x y a v i s : ℤ}

set_option maxHeartbeats 8000000 in
lemma highTwo (test : ScreenTwo x y a v i s) (e : 2≤y) :
    i=x ∧ a=x+2 ∧ v=y := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 130) only

set_option maxHeartbeats 8000000 in
lemma boxTwo (test : ScreenTwo x y a v i s) (e : y≤1) :
    x-2≤a ∧ a≤x+5 ∧ v≤4 := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 130) only

set_option maxHeartbeats 8000000 in
lemma secondTwo (test : ScreenTwo x y a v i s) (e : y=1) (d : a=x+2) (f : v=2) :
    (i=x ∧ 3≤ s) ∨ (x-2≤ i ∧ i≤x+2 ∧ s=2) := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 130) only

set_option maxHeartbeats 8000000 in
lemma distantTwo (test : ScreenTwo x y a v i s) (e : y≤1) (d : i+3≤x ∨ x+3≤ i) (f : 3≤ s) :
    y=0 ∧ (a=x ∨ a=x+1) ∧ v=2 := by
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 130) only

end Checkpoint
end

-- Checkpoint/Outer
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

set_option maxHeartbeats 3000000 in
lemma eastTestTwo (hn : 11≤n) (hh : 9≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (x : b.1=h) (y : b.2+8<n)
    (win : MateIn n (2*h+6) ⟨w,r,b,false⟩) :
    ScreenTwo b.1 b.2 w.1 w.2 r.1 r.2 := by
  refine ⟨bo.2.2.1,wo.2.2.1,ro.2.2.1,sp,by simp only [ne_eq,Prod.ext_iff] at rb;omega,?_⟩
  apply checkOne ro bo (by omega) (by omega) (by omega) win
  intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q ge
  have oa : OnBoard n a := by
    rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
    · exact g
    · exact wo
  have rg : u.2=0 ∧ u.1-1≤a.1 ∧ a.1≤u.1+3 ∧ a.2≤3 := by
    by_cases f : u.1=b.1
    · exact ground hn (by omega : 8≤h) right oc ou oa sep cu (by omega)
        (by omega) (mono (by omega) q)
    have z := bounds hn (by omega : 1≤h+1) oc ou oa sep cu ac (by omega)
      (by omega) (by omega) (mono (by omega) q)
    unfold Bound at z
    omega
  have step : w.1≤a.1+1 ∧ a.1≤w.1+1 ∧ w.2≤a.2+1 := by
    rcases mv with ⟨_,_,⟨_,p,t⟩,_⟩|⟨rfl,_⟩
    · rw [abs_le] at p t
      omega
    · omega
  refine ⟨rg.1,by omega,by omega,by omega,?_⟩
  intro aw vw wall
  by_cases f : u.1=b.1
  · have sub := mono (show j≤2*h+4 by omega) q
    by_cases one : c.2=1
    · have t := eastTest hn (by omega : 2≤h) (by omega) oc ou oa sep cu (by omega)
        (by omega) sub
      have o := openTest hn (by omega : 2≤h) right oc ou oa (by omega) (by omega) sub
      rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
      · omega
      have dir := ((slide_box _ _ _).mp sl).2.1
      by_contra bad
      exact cross t rg.1 (by omega) aw vw o
    have z := straight hn hh right oc ou oa sep cu (by omega) (by omega) sub one
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have z := shape hn (by omega : 2≤h+1) oc ou oa sep cu (by omega)
    (by omega) (by omega) (mono (by omega) q)
  unfold Shape at z
  rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

end Checkpoint
end

-- Checkpoint/OutsideLine
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq}

/- A reply to a step to the left gives a new position with the same
offset from the nearer edge and two fewer plies in the budget. -/
set_option maxHeartbeats 3000000 in
lemma westTwo (hn : 11≤n) (hh : 10≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (_bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+9<n) (win : MateIn n (2*h+6) ⟨w,r,b,false⟩)
    {j : ℤ} (lo : 0≤j) (l : b.2-1≤j) (d : j≤b.2+1)
    (sep : b.1+1≤w.1) (rx : r.1≠b.1-1) (ry : r.2≠j) :
    ∃ a c : Sq, ScreenTwo (b.1-1) j a.1 a.2 c.1 c.2 ∧
      OnBoard n c ∧ OnBoard n a ∧ MateIn n (2*(h-1)+6) ⟨a,c,(b.1-1,j),false⟩ ∧
      ((c=r ∧ w.1≤a.1+1) ∨ (a=w ∧ (c.1=r.1 ∨ c.2=r.2))) := by
  let u : Sq := (b.1-1,j)
  have ou : OnBoard n u := by simp only [OnBoard,u];omega
  have mv : BMove n w r b u := testReply (i:=b.1-1) (j:=j) ou (by omega)
    (by omega) l d (by omega) (by omega) (.inl ⟨rx,ry⟩)
  obtain ⟨nr,k,a,c,e,m,q⟩ := replies win mv
  have data : OnBoard n c ∧ OnBoard n a ∧ Apart a u ∧ c≠u ∧
      ((c=r ∧ w.1≤a.1+1) ∨ (a=w ∧ (c.1=r.1 ∨ c.2=r.2))) := by
    rcases m with ⟨rfl,oa,⟨_,f,_⟩,_,wb,na⟩|⟨rfl,oc,_,cu,sl⟩
    · rw [abs_le] at f
      exact ⟨ro,oa,clearance wb na,nr.symm,.inl ⟨rfl,by omega⟩⟩
    · have dir := ((slide_box _ _ _).mp sl).2.1
      exact ⟨oc,wo,by simp only [Apart,u];omega,cu,.inr ⟨rfl,by omega⟩⟩
  obtain ⟨oc,oa,sp,cu,motion⟩ := data
  exact ⟨a,c,eastTestTwo hn (by omega : 9≤h-1) (by omega) oc ou oa sp cu
    (by simp only [u];omega) (by simp only [u];omega) (mono (by omega) q),oc,oa,mono (by omega) q,motion⟩

set_option maxHeartbeats 3000000 in
lemma noStackTwo (hn : 11≤n) (hh : 10≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+9<n) (win : MateIn n (2*h+6) ⟨w,r,b,false⟩)
    (file : r.1=b.1) (wall : w.1=b.1+2)
    {j : ℤ} (hj : 2≤j) (l : b.2-1≤j) (d : j≤b.2+1) (ry : r.2≠j) : False := by
  obtain ⟨a,c,p,_,_,_,m⟩ := westTwo hn hh right ro bo wo x y win (by omega) l d (by omega) (by omega) ry
  have z := highTwo p hj
  rcases m with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

set_option maxHeartbeats 3000000 in
lemma lowTwo (hn : 11≤n) (hh : 10≤h) (right : 2*h+3≤n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (x : b.1=h) (y : b.2+9<n) (win : MateIn n (2*h+6) ⟨w,r,b,false⟩)
    (p : ScreenTwo b.1 b.2 w.1 w.2 r.1 r.2) : b.2≤1 := by
  by_contra! hy
  have z := highTwo p (by omega)
  exact noStackTwo hn hh right ro bo wo x y win z.1 z.2.1 (j:=b.2) (by omega)
    (by omega) (by omega) (by have := p.2.2.2.2.1;omega)


/- If the rook is far away in both coordinates, the two kings
would have to be aligned for a quicker win. -/
set_option maxHeartbeats 3000000 in
theorem narrowTwo (hn : 11≤n) (hh : 11≤h) (right : 2*h+3≤n)
    (x : b.1=h) (y : b.2+10<n) (p : HasDTM n (2*h+6) ⟨w,r,b,false⟩) :
    b.2≤1 ∧ b.1-2≤w.1 ∧ w.1≤b.1+5 ∧ w.2≤4 ∧
    (r.2≤2 ∨ (b.1-3≤r.1 ∧ r.1≤b.1+3)) := by
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo rb wb na
  have test := eastTestTwo (b:=b) (w:=w) (r:=r) hn (by omega : 9≤h) right ro bo wo (clearance wb na) rb x (by omega) win
  have le := lowTwo hn (by omega) right ro bo wo x (by omega) win test
  obtain ⟨l,u,d⟩ := boxTwo test le
  refine ⟨le,l,u,d,?_⟩
  by_contra! far
  obtain ⟨z,side,v⟩ := distantTwo test le (by omega) (by omega)
  rcases side with same|off
  · have q : Lane 4 w r b := ⟨z,v,.inr (.inr ⟨le_rfl,same,by omega⟩)⟩
    have := least (laneWins ro (by omega) (by omega) q)
    omega
  obtain ⟨a,c,g,oc,oa,q,m⟩ := westTwo hn (by omega) right ro bo wo x (by omega) win
    (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases m with ⟨rfl,_⟩|⟨rfl,direction⟩
  · have := distantTwo g (by omega) (by omega) (by omega)
    omega
  obtain ⟨f,t⟩|bad := secondTwo g rfl (by omega) v
  · exact noStackTwo (b:=(b.1-1,1)) hn (by omega : 10≤h-1) (by omega) oc (by simp only [OnBoard];omega)
      oa (by simp only;omega) (by simp only;omega) q f (by simp only;omega)
      (j:=2) le_rfl (by simp) (by simp) (by omega)
  · omega

end Checkpoint
end

-- Checkpoint/MidTest
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {w r b : Sq}


set_option maxHeartbeats 4000000 in
def MidTest (w v u j : ℤ) : Prop := j=0 ∧ u-4≤w ∧ w≤u+4 ∧ v≤4

set_option maxHeartbeats 4000000 in
lemma midBox {x y w v i : ℤ} (hy : 0≤y)
    (sp : w<x-1 ∨ x+1<w ∨ v<y-1 ∨ y+1<v) (ne : i≠x ∨ y≠1)
    (test : Try x y w v i 1 (MidTest w v)) :
    y≤1 ∧ x-5≤w ∧ w≤x+5 ∧ v≤4 := by
  unfold Try MidTest at test
  have t0 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 100) only

set_option maxHeartbeats 4000000 in
lemma centerReply (hh : 11≤h) {a c u : Sq} (oc : OnBoard (2*h+3) c)
    (ou : OnBoard (2*h+3) u) (oa : OnBoard (2*h+3) a)
    (sep : Apart a u) (cu : c≠u) (ac : a≠c)
    (xl : h≤u.1) (xr : u.1≤(h:ℤ)+2) (y : u.2≤(h:ℤ)+2)
    (mv : WMove (2*h+3) w r u a c)
    (q : MateIn (2*h+3) (2*h+4) ⟨a,c,u,false⟩) :
    MidTest w.1 w.2 u.1 u.2 := by
  have step : w.1≤a.1+1 ∧ a.1≤w.1+1 ∧ w.2≤a.2+1 := by
    rcases mv with ⟨_,_,⟨_,p,t⟩,_⟩|⟨rfl,_⟩
    · rw [abs_le] at p t
      omega
    · omega
  unfold MidTest
  by_cases e : u.1=h
  · have := ground (by omega) (by omega : 8≤h) le_rfl oc ou oa sep cu e (by omega) q
    omega
  by_cases f : u.1=(h:ℤ)+1
  · have z := bounds (by omega) (by omega : 1≤h+1) oc ou oa sep cu ac (by omega) (by omega)
      (by omega) (mono (by omega) q)
    unfold Bound at z
    omega
  have z := ground (by omega) (by omega : 8≤h) le_rfl (reflectOn (1,0) oc)
    (reflectOn (1,0) ou) (reflectOn (1,0) oa) (by simp [Apart,orient] at sep ⊢;omega)
    (by simp [ne_eq,Prod.ext_iff,orient] at cu ⊢;omega) (by simp [orient];omega)
    (by simp [orient];omega) ((orientMate (1,0)).mp q)
  simp [orient] at z
  omega

end Checkpoint
end

-- Checkpoint/MiddleLimits
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {w r b : Sq}



/- At the exactly central file the two possible changes of file
are interchanged by reflection. -/
set_option maxHeartbeats 4000000 in
theorem middleLimits (hh : 11≤h) (x : b.1=(h:ℤ)+1) (y : b.2≤(h:ℤ)+1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) :
    b.2≤1 ∧ b.1-5≤w.1 ∧ w.1≤b.1+5 ∧ w.2≤4 ∧ r.2≤2 := by
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo rb wb na
  have sp : Apart w b := clearance wb na
  have ne : r.1≠b.1 ∨ r.2≠b.2 := by simp only [ne_eq,Prod.ext_iff] at rb;omega
  have t : Try b.1 b.2 w.1 w.2 r.1 r.2 (MidTest w.1 w.2) := by
    apply checkOne ro bo (by omega) (by omega) (by omega) win
    intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q
    have oa : OnBoard (2*h+3) a := by
      rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
      · exact g
      · exact wo
    exact centerReply hh oc ou oa sep cu ac (by omega) (by omega) (by omega) mv (mono (by omega) q)
  by_cases s : r.2=1
  · rw [s] at t
    obtain ⟨a,d,f,g⟩ := midBox bo.2.2.1 sp (by omega) t
    exact ⟨a,d,f,g,by omega⟩
  have z : Try b.1 b.2 w.1 w.2 r.1 r.2 (FourTest b.1 w.1 r.1 r.2) := by
    intro i j a d e f l u v r
    have m := t i j a d e f l u v r
    exact ⟨m.1,m.2.1,fun bad => (s bad).elim⟩
  have q := fourGeometry bo.2.2.1 ro.2.2.1 sp ne z
  have late : ¬ Lane 4 w r b := by
    intro h
    have := least (laneWins ro (by omega) (by omega) h)
    omega
  unfold Lane at late
  omega

set_option maxHeartbeats 4000000 in
theorem bandLimits (hh : 11≤h) {g : G} (p : g ∈ central (2*h+3) (2*h+3) (2*h+6)) :
    h≤g.b.2 ∧ g.b.2≤(h:ℤ)+1 ∧ 0≤g.b.1 ∧ g.b.1≤1 ∧
    (h:ℤ)-4≤g.w.2 ∧ g.w.2≤(h:ℤ)+6 ∧ 0≤g.w.1 ∧ g.w.1≤4 ∧ OnBoard (2*h+3) g.r ∧
    (g.r.1≤2 ∨ ((h:ℤ)-3≤g.r.2 ∧ g.r.2≤(h:ℤ)+3)) := by
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  obtain ⟨wo,ro,bo⟩ := okOfLegal p.1.1.1
  have q := (swapDTM p.1.1).1
  rw [show turn (2*h+6)=false by simp [turn]] at q
  have wl := wo.1
  have bl := bo.1
  refine ⟨by omega,by omega,bl,?_,?_,?_,wl,?_,ro,?_⟩
  all_goals
    by_cases eq : g.b.2=h
    · have z := narrowTwo (h:=h) (by omega) hh le_rfl eq (by simp only [Small.swap,cols,X];omega) q
      simp only [Small.swap,cols,X,Y] at z
      omega
    · have z := middleLimits hh (by simp only [Small.swap,cols,Y];omega)
        (by simp only [Small.swap,cols,X];omega) q
      simp only [Small.swap,cols,X,Y] at z
      omega

end Checkpoint
end

-- Checkpoint/BandClasses
section
open EndgameBand
namespace Checkpoint
variable {x y a v i s : ℤ}

set_option maxHeartbeats 8000000 in
lemma bottomBand (test : ScreenTwo x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=0) :
    y=0 ∧ a=x+1 ∧ v=2 := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 180) only

set_option maxHeartbeats 8000000 in
lemma oneUpBand (test : ScreenTwo x y a v i s) (e : y≤1) (_late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=1) :
    (y=0 ∧ ((x-1≤a ∧ a≤x+1 ∧ 2≤v) ∨ x+2≤a)) ∨
    (y=1 ∧ v=3 ∧ (a=x ∨ a=x+1)) := by
  simp only [Lane] at _late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 180) only

set_option maxHeartbeats 8000000 in
lemma twoUpBand (test : ScreenTwo x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : s=2) :
    (y=0 ∧ (((a=x ∨ a=x+1) ∧ v=2) ∨ (a=x+2 ∧ v≤2))) ∨
    (y=1 ∧ ((v=3 ∧ (a=x ∨ a=x+1)) ∨ (a=x+2 ∧ v≤3))) := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 180) only

set_option maxHeartbeats 8000000 in
lemma restUpBand (test : ScreenTwo x y a v i s) (e : y≤1) (late : ¬ Lane 4 (a,v) (i,s) (x,y)) (_wr : a≠i ∨ v≠s) (r : 3≤ s) (no : y=1 → a=x+2 → i≠x) :
    (y=0 ∧ ((a=x+1 ∧ v=2 ∧ i≠x-1) ∨ (a=x+2 ∧ i=x ∧ v≤2))) ∨
    (y=1 ∧ v=3 ∧ i=x+1 ∧ (a=x-1 ∨ a=x ∨ a=x+1)) := by
  simp only [Lane] at late
  obtain ⟨hy,hv,hs,sep,ne,t⟩ := test
  unfold Try EastTwo at t
  have t0 := t x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := t x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := t (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := t (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := t (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := t (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := t (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := t (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear t
  grind (splits := 180) only

set_option maxHeartbeats 8000000 in
lemma midStrong {x y w v i : ℤ} (hy : 0≤y) (hv : 0≤v) (hi : y≤1)
    (sp : w<x-1 ∨ x+1<w ∨ v<y-1 ∨ y+1<v) (ne : i≠x ∨ y≠1)
    (test : Try x y w v i 1 (MidTest w v)) :
    (y=0 ∧ x-3≤w ∧ w≤x+3 ∧ (w≤x-2 ∨ x+2≤w ∨ 2≤v)) ∨ (y=1 ∧ w=x ∧ v=3) := by
  unfold Try MidTest at test
  have t0 := test x (y-1) (by omega) (by omega) (by omega) (by omega)
  have t1 := test x (y+1) (by omega) (by omega) (by omega) (by omega)
  have t2 := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t3 := test (x+1) y (by omega) (by omega) (by omega) (by omega)
  have t4 := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have t5 := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega)
  have t6 := test (x-1) y (by omega) (by omega) (by omega) (by omega)
  have t7 := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega)
  clear test
  grind (splits := 200) only

end Checkpoint
end

-- Checkpoint/BandLabels
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n h : ℕ} {g : G} {w r b : Sq}

/- Coordinates after exchanging the axes. The file of the white king
is encoded relative to h, shifted by four to keep it nonnegative. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
def sideTag (y a v t : ℕ) : Bool := decide (
  (t=0 ∧ y=0 ∧ a=5 ∧ v=2) ∨
  (t=1 ∧ ((y=0 ∧ ((3≤a ∧ a≤5 ∧ 2≤v) ∨ (6≤a ∧ a≤9))) ∨
            (y=1 ∧ v=3 ∧ (a=4 ∨ a=5)))) ∨
  (t=2 ∧ ((y=0 ∧ (((a=4 ∨ a=5) ∧ v=2) ∨ (a=6 ∧ v≤2))) ∨
            (y=1 ∧ ((v=3 ∧ (a=4 ∨ a=5)) ∨ (a=6 ∧ v≤3))))) ∨
  (3≤t ∧ ((y=0 ∧ ((a=5 ∧ v=2 ∧ t≠5) ∨ (a=6 ∧ t=6 ∧ v≤2))) ∨
            (y=1 ∧ v=3 ∧ t=7 ∧ 3≤a ∧ a≤5))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
def middleTag (y a v t : ℕ) : Bool := decide (
  (t=1 ∧ ((y=0 ∧ 2≤a ∧ a≤8 ∧ (a≤3 ∨ 7≤a ∨ 2≤v)) ∨
            (y=1 ∧ a=5 ∧ v=3))) ∨
  (t=2 ∧ y=0 ∧ a=5 ∧ v=2))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
abbrev BandTag := ℕ × Tag

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
def bandMenu : Finset BandTag :=
  (Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 11 ×ˢ Finset.range 5 ×ˢ
    Finset.range 10).filter (fun z =>
      (if z.1=0 then sideTag else middleTag) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = true)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
def bandKings := bandMenu.image (fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
lemma countTags : bandMenu.card = 86 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
lemma countKings : bandKings.card = 66 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem sideAllowed (hh : 11≤h) (x : b.1=h) (y : b.2+10<2*(h:ℤ)+3)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) :
    sideTag b.2.toNat (w.1+4-h).toNat w.2.toNat
      (if r.2≤2 then r.2.toNat else (r.1+6-h).toNat) = true := by
  obtain ⟨⟨wo,ro,bo,ne,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo ne rb wb na
  have test := eastTestTwo (b:=b) (w:=w) (r:=r) (by omega) (by omega : 9≤h) (by omega)
    ro bo wo (clearance wb na) rb x (by omega) win
  have le := lowTwo (by omega) (by omega) (by omega) ro bo wo x (by omega) win test
  have bx := boxTwo test le
  have late : ¬ Lane 4 (w.1,w.2) (r.1,r.2) (b.1,b.2) := by
    intro f
    have := least (laneWins (w:=w) (b:=b) ro (by omega) (by omega) f)
    omega
  have wr : w.1≠r.1 ∨ w.2≠r.2 := by simp only [ne_eq,Prod.ext_iff] at ne;omega
  have rs := ro.2.2.1
  rw [sideTag,decide_eq_true_eq]
  by_cases s : r.2=0
  · have a := bottomBand test le late wr s
    left
    rw [if_pos (by omega)]
    omega
  right
  by_cases o : r.2=1
  · have a := oneUpBand test le late wr o
    left
    rw [if_pos (by omega)]
    omega
  right
  by_cases t : r.2=2
  · have a := twoUpBand test le late wr t
    left
    rw [if_pos (by omega)]
    omega
  right
  have no : b.2=1 → w.1=b.1+2 → r.1≠b.1 := by
    intro f wall file
    exact noStackTwo (by omega) (by omega) (by omega) ro bo wo x (by omega) win file wall
      (j:=2) le_rfl (by omega) (by omega) (by omega)
  have a := restUpBand test le late wr (by omega) no
  have d := narrowTwo (h:=h) (b:=b) (by omega) (by omega) (by omega) x (by omega)
    (show HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩ from ⟨⟨wo,ro,bo,ne,rb,wb,na,by simp⟩,win,least⟩)
  rw [if_neg (by omega)]
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem middleAllowed (hh : 11≤h) (x : b.1=(h:ℤ)+1) (y : b.2≤(h:ℤ)+1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) :
    middleTag b.2.toNat (w.1+4-h).toNat w.2.toNat
      (if r.2≤2 then r.2.toNat else (r.1+6-h).toNat) = true := by
  have hi := (middleLimits hh x y p).1
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo rb wb na
  have sp : Apart w b := clearance wb na
  have ne : r.1≠b.1 ∨ r.2≠b.2 := by simp only [ne_eq,Prod.ext_iff] at rb;omega
  have t : Try b.1 b.2 w.1 w.2 r.1 r.2 (MidTest w.1 w.2) := by
    apply checkOne ro bo (by omega) (by omega) (by omega) win
    intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q
    have oa : OnBoard (2*h+3) a := by
      rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
      · exact g
      · exact wo
    exact centerReply hh oc ou oa sep cu ac (by omega) (by omega) (by omega) mv (mono (by omega) q)
  rw [middleTag,decide_eq_true_eq]
  by_cases s : r.2=1
  · rw [s] at t
    have ms := midStrong bo.2.2.1 wo.2.2.1 hi sp (by omega) t
    rw [if_pos (by omega)]
    omega
  have z : Try b.1 b.2 w.1 w.2 r.1 r.2 (FourTest b.1 w.1 r.1 r.2) := by
    intro i j a d e f l u v r
    have m := t i j a d e f l u v r
    exact ⟨m.1,m.2.1,fun bad => (s bad).elim⟩
  have q := fourGeometry bo.2.2.1 ro.2.2.1 sp ne z
  have late : ¬ Lane 4 w r b := by
    intro h
    have := least (laneWins ro (by omega) (by omega) h)
    omega
  simp only [Lane] at late
  have rs := ro.2.2.1
  have rank : r.2=2 := by
    by_contra bad
    have zero : r.2=0 := by omega
    rcases (show r.1=b.1-1 ∨ r.1=b.1+1 by omega) with f|f
    · have d := (t (b.1-1) b.2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).1
      omega
    · have d := (t (b.1+1) b.2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).1
      omega
  rw [if_pos (by omega)]
  omega

end Checkpoint
end

-- Checkpoint/BandSizes
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {h : ℕ} {g : G}

/- Retain both orientations on the middle file, so that the position
following a White move need not be recanonicalized. -/
set_option maxHeartbeats 5000000 in
def raw (h : ℕ) : Set G :=
  {g | HasDTM (2*h+3) (2*h+6) (pos g false) ∧
       h≤g.b.2 ∧ g.b.2≤(h:ℤ)+1 ∧ g.b.1≤(h:ℤ)+1}

set_option maxHeartbeats 5000000 in
def rawTag (h : ℕ) (g : G) : BandTag :=
  ((g.b.2-h).toNat,g.b.1.toNat,(g.w.2+4-h).toNat,g.w.1.toNat,
    if g.r.1≤2 then g.r.1.toNat else (g.r.2+6-h).toNat)

set_option maxHeartbeats 5000000 in
def rawKey (h : ℕ) (g : G) :=
  (rawTag h g, if g.r.1≤2 then g.r.2.toNat else g.r.1.toNat)

set_option maxHeartbeats 5000000 in
lemma rawLimits (hh : 11≤h) {g : G} (p : g ∈ raw h) :
    h≤g.b.2 ∧ g.b.2≤(h:ℤ)+1 ∧ 0≤g.b.1 ∧ g.b.1≤1 ∧
    (h:ℤ)-4≤g.w.2 ∧ g.w.2≤(h:ℤ)+6 ∧ 0≤g.w.1 ∧ g.w.1≤4 ∧ OnBoard (2*h+3) g.r ∧
    (g.r.1≤2 ∨ ((h:ℤ)-3≤g.r.2 ∧ g.r.2≤(h:ℤ)+3)) := by
  obtain ⟨e,xy,s,l⟩ := p
  obtain ⟨wo,ro,bo⟩ := okOfLegal e.1
  have q := (swapDTM e).1
  have wl := wo.1
  have bl := bo.1
  refine ⟨by omega,by omega,bl,?_,?_,?_,wl,?_,ro,?_⟩
  all_goals
    by_cases eq : g.b.2=h
    · have z := narrowTwo (h:=h) (by omega) hh le_rfl eq (by simp only [Small.swap,cols,X];omega) q
      simp only [Small.swap,cols,X,Y] at z
      omega
    · have z := middleLimits hh (by simp only [Small.swap,cols,Y];omega)
        (by simp only [Small.swap,cols,X];omega) q
      simp only [Small.swap,cols,X,Y] at z
      omega

set_option maxHeartbeats 5000000 in
theorem rawAllowed (hh : 11≤h) (p : g ∈ raw h) : rawTag h g ∈ bandMenu := by
  have a := rawLimits hh p
  have q := (swapDTM p.1).1
  rw [bandMenu,Finset.mem_filter]
  refine ⟨?_,?_⟩
  · simp only [OnBoard] at a
    simp only [rawTag,Finset.mem_product,Finset.mem_range]
    split_ifs <;> omega
  by_cases e : g.b.2=h
  · rw [if_pos (show (rawTag h g).1=0 by simp only [rawTag];omega)]
    exact sideAllowed hh e (by simp only [Small.swap,cols,X];omega) q
  · rw [if_neg (show (rawTag h g).1≠0 by simp only [rawTag];omega)]
    exact middleAllowed hh (by simp only [Small.swap,cols,Y];omega)
      (by simp only [Small.swap,cols,X];omega) q

set_option maxHeartbeats 5000000 in
theorem rawUpper (hh : 11≤h) : (raw h).ncard ≤ 86*(2*h+3) := by
  let s := bandMenu ×ˢ Finset.range (2*h+3)
  have m : (s : Set (BandTag × ℕ)).ncard = 86*(2*h+3) := by
    simp only [Set.ncard_coe_finset,s,Finset.card_product,Finset.card_range,countTags]
  rw [← m]
  apply Set.ncard_le_ncard_of_injOn (rawKey h) _ _ s.finite_toSet
  · intro g p
    have a := rawLimits hh p
    simp only [OnBoard] at a
    simp only [s,rawKey,Finset.mem_coe,Finset.mem_product,Finset.mem_range]
    exact ⟨rawAllowed hh p,by split_ifs <;> omega⟩
  · intro f p g q e
    have a := rawLimits hh p
    have b := rawLimits hh q
    simp only [OnBoard] at a b
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold rawKey rawTag at e <;> split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

set_option maxHeartbeats 5000000 in
lemma rawFinite (h : ℕ) : (raw h).Finite := by
  apply ((Set.finite_Iio ((2*h+3)^6)).image (unpack (2*h+3))).subset
  intro g a
  have u := okOfLegal a.1.1
  exact ⟨_,u.lt,restore u⟩

set_option maxHeartbeats 5000000 in
theorem sharpBlack (hh : 11≤h) :
    (central (2*h+3) (2*h+3) (2*h+6)).ncard ≤ 86*(2*h+3) := by
  refine (Set.ncard_le_ncard ?_ (rawFinite h)).trans (rawUpper hh)
  intro g p
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  have e := p.1.1
  rw [show turn (2*h+6)=false by simp [turn]] at e
  exact ⟨e,by omega,by omega,by omega⟩

end Checkpoint
end

-- Checkpoint/BandProfiles
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {h : ℕ} {g : G}

/- On the central file, symmetry fixes a preferred orientation of the
white king. A rook move preserves that orientation. -/
set_option maxHeartbeats 5000000 in
def canonMenu := bandMenu.filter (fun z => z.1=0 ∨ z.2.2.1≤5)
set_option maxHeartbeats 5000000 in
def canonKings := canonMenu.image (fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma canonCount : canonMenu.card = 73 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma kingCount : canonKings.card = 53 := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma canonTag (p : canon (2*h+3) g) :
    (rawTag h g).1=0 ∨ (rawTag h g).2.2.1≤5 := by
  simp only [canon,ordered,Y,leV,rev] at p
  simp only [rawTag]
  omega

set_option maxHeartbeats 5000000 in
lemma oldPartRaw (p : g ∈ central (2*h+3) (2*h+3) (2*h+6)) : g ∈ raw h := by
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  have e := p.1.1
  rw [show turn (2*h+6)=false by simp [turn]] at e
  exact ⟨e,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem narrowBlack (hh : 11≤h) : (central (2*h+3) (2*h+3) (2*h+6)).ncard ≤ 73*(2*h+3) := by
  let s := canonMenu ×ˢ Finset.range (2*h+3)
  have m : (s : Set (BandTag × ℕ)).ncard = 73*(2*h+3) := by
    simp only [Set.ncard_coe_finset,s,Finset.card_product,Finset.card_range,canonCount]
  rw [← m]
  apply Set.ncard_le_ncard_of_injOn (rawKey h) _ _ s.finite_toSet
  · intro g p
    have z := oldPartRaw p
    have a := rawLimits hh z
    simp only [OnBoard] at a
    simp only [s,rawKey,Finset.mem_coe,Finset.mem_product,Finset.mem_range]
    refine ⟨Finset.mem_filter.mpr ⟨rawAllowed hh z,?_⟩,by split_ifs <;> omega⟩
    exact canonTag (h:=h) (g:=g) p.1.2
  · intro f p g q e
    have a := rawLimits hh (oldPartRaw p)
    have b := rawLimits hh (oldPartRaw q)
    simp only [OnBoard] at a b
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold rawKey rawTag at e <;> split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

set_option maxHeartbeats 5000000 in
lemma toRaw (p : g ∈ central (2*h+3) (2*h+3) (2*h+7)) :
    ∃ a c, WMove (2*h+3) g.w g.r g.b a c ∧ (⟨a,c,g.b⟩ : G) ∈ raw h := by
  obtain ⟨xy,s⟩ := sector p.1
  have l := p.2
  have q : HasDTM (2*h+3) (2*h+6+1) ⟨g.w,g.r,g.b,true⟩ := by
    have e := p.1.1
    rw [show turn (2*h+7)=true by simp [turn]] at e
    exact e
  obtain ⟨a,c,m,z⟩ := chooseBlack q
  exact ⟨a,c,m,z,by simp only;omega,by simp only;omega,by simp only;omega⟩

set_option maxHeartbeats 5000000 in
def getKings (h : ℕ) (p : Tag × (ℕ × ℕ)) : G :=
  ⟨(p.1.2.2.2,(p.1.2.2.1:ℤ)+h-4),(p.2.1,p.2.2),(p.1.2.1,(p.1.1:ℤ)+h)⟩

set_option maxHeartbeats 5000000 in
theorem sharpWhite (hh : 11≤h) :
    (central (2*h+3) (2*h+3) (2*h+7)).ncard ≤
      86*(2*h+3)*9 + 53*((2*h+3)*(2*h+3)) := by
  let n := 2*h+3
  let S := raw h
  let T : Set ℕ := Set.Iio 9
  let R := canonKings ×ˢ Finset.range n ×ˢ Finset.range n
  have fin : (S ×ˢ T).Finite :=
    (rawFinite h).prod (Set.finite_Iio _)
  have sub : central n n (2*h+7) ⊆ undo n '' (S ×ˢ T) ∪ getKings h '' (R : Set _) := by
    intro g p
    obtain ⟨a,c,m,z⟩ := toRaw p
    rcases m with ⟨rfl,_,⟨_,u,v⟩,_⟩|⟨rfl,_⟩
    · left
      rw [abs_le] at u v
      let i := (g.w.1-a.1+1).toNat*3+(g.w.2-a.2+1).toNat
      have l : i<9 := by unfold i;omega
      refine ⟨(⟨a,g.r,g.b⟩,i),⟨z,l⟩,?_⟩
      simp only [undo,if_pos l]
      have x : a.1+(i/3:ℕ)-1=g.w.1 := by unfold i;omega
      have y : a.2+(i%3:ℕ)-1=g.w.2 := by unfold i;omega
      rw [x,y]
    · right
      have l := rawAllowed hh z
      have ro := (okOfLegal p.1.1.1).2.1
      let t := rawTag h ⟨g.w,c,g.b⟩
      refine ⟨((t.1,t.2.1,t.2.2.1,t.2.2.2.1),g.r.1.toNat,g.r.2.toNat),?_,?_⟩
      · simp only [R,Finset.mem_coe,Finset.mem_product,Finset.mem_range]
        exact ⟨Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨l,canonTag (h:=h) (g:=g) p.1.2⟩,rfl⟩, by unfold OnBoard at ro;omega⟩
      · simp only [OnBoard] at ro
        have lim := rawLimits hh z
        simp only at lim
        apply grid_eq <;> simp only [X,Y,Prod.ext_iff,getKings,t,rawTag] <;> omega
  refine (Set.ncard_le_ncard sub ((fin.image _).union (R.finite_toSet.image _))).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_image_le fin).trans ?_) ((Set.ncard_image_le R.finite_toSet).trans ?_))
  · rw [Set.ncard_prod,show T.ncard = 9 by simp [T]]
    exact Nat.mul_le_mul_right _ (rawUpper hh)
  · simp only [Set.ncard_coe_finset,R,Finset.card_product,Finset.card_range,kingCount,n,le_refl]

end Checkpoint
end

-- Two files / Sprint
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- When the rook covers rank one the defender can run toward the centre.
If it blocks the next file it can be taken. -/
set_option maxHeartbeats 5000000 in
lemma sprint (hn : 11≤n) (hh : 3≤h) (sz : h+4≤n)
    (room : x+h<n) (xl : 1≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (ro : OnBoard n (i,1)) (wo : OnBoard n w) (far : (h:ℤ)+1 ≤ w.1)
    (win : MateIn n (2*h) ⟨w,(i,1),(x,0),false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing x w with
  | h h ih =>
    by_cases eq : i=x+1
    · have m : BMove n w (i,1) (x,0) (i,1) := by
        apply testReply ro <;> omega
      exact (replies win m).1 rfl
    have m : BMove n w (i,1) (x,0) (x+1,0) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    obtain ⟨nr,j,A,C,lt,mv,sub⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have q := mono (show j ≤ 2*(h-1) by omega) sub
    have ra := catchUp hn (by omega : 1≤h-1) (by omega) oc m.1 oa sep cu ac
      (by simp only;omega) (by simp only;omega) (by simp only;omega) q
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
    · by_cases e : x+2=h
      · have z := tight hn (by omega : 2≤h-1) oc oa sep ac cu
          (by simp only;omega) (by simp only;omega) rfl q
        simp only [Lane] at z;omega
      exact ih (h-1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) oa (by omega) q
    · omega


set_option maxHeartbeats 5000000 in
lemma blockedStep {u : ℤ} (hn : 11≤n) (xl : 0≤x) (_g : x+2≤a) (ai : a < i)
    (hi : i<n) (e : u=x ∨ u=x+1) (f : u+2≤a) :
    BMove n (a,1) (i,1) (x,0) (u,1) := by
  refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
  · simp only [OnBoard];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · simp only [ne_eq,Prod.ext_iff];omega
  · simp only [KAdj,abs_le];omega
  intro atk
  have z := ((slide_box _ _ _).mp atk).2.2 (a,1) rfl
    (by simp only [ne_eq,Prod.ext_iff];omega) (by simp only [ne_eq,Prod.ext_iff];omega)
  simp only at z;omega

/- On the new file, delaying the descent of the white king by one
file preserves the exact black-to-move distance. -/
set_option maxHeartbeats 5000000 in
lemma secondDefense (hn : 11≤n) (hh : 3≤h) (sz : h+4≤n)
    (room : x+h<n) (xl : 1≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (hi : i=(n:ℤ)-1) (wo : OnBoard n (a,v)) (far : (h:ℤ) ≤ a)
    (hy : 0≤y ∧ y≤2) (guard : y=0 → 1≤v)
    (win : MateIn n (2*h) ⟨(a,v),(i,1),(x,y),false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing x y a v with
  | h h ih =>
    have ro : OnBoard n (i,1) := by simp only [OnBoard];omega
    by_cases e : x+2=h
    · by_cases d : y=0 ∧ 2≤v
      · have m : BMove n (a,v) (i,1) (x,y) (x+1,0) := by
          apply testReply <;> first | omega | (simp only [OnBoard];omega)
        obtain ⟨nr,j,A,C,lt,mv,sub⟩ := replies win m
        obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
        have z := tight hn (by omega : 2≤h-1) oc oa sep ac cu
          (by simp only;omega) (by simp only;omega) rfl (mono (by omega) sub)
        simp only [Lane] at z
        rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
        · simp only at z;omega
        · have b := ((slide_box _ _ _).mp sl).2.1
          simp only at b z;omega
      have m : BMove n (a,v) (i,1) (x,y) (x,y+1) := by
        by_cases b : y=0
        · by_cases c : a=h
          · subst y
            rw [show v=1 by omega]
            exact blockedStep hn (by omega) (by omega) (by omega) (by omega) (.inl rfl) (by omega)
          -- A king farther out may itself occupy the rook's file.
          subst y
          exact False.elim (sprint hn hh sz room xl xr par ro wo (by simp only;omega) win)
        apply testReply <;> first | omega | (simp only [OnBoard];omega)
      obtain ⟨nr,j,A,C,lt,mv,sub⟩ := replies win m
      obtain ⟨oc,oa,sep,cu,ac,_⟩ := child ro wo m nr mv
      have z := bounds hn (by omega : 1≤h-2) oc m.1 oa sep cu ac
        (by simp only;omega) (by simp only;omega) (by simp only;omega) (mono (by omega) sub)
      have := z.1
      simp only at this;omega
    let s : ℤ := if y=0 then (if v=1 then 1 else 0) else 2
    have hs : 0 ≤ s ∧ s≤2 ∧ (s=0 → 2≤v) := by unfold s;split_ifs <;> omega
    have m : BMove n (a,v) (i,1) (x,y) (x+1,s) := by
      unfold s
      split_ifs with b c
      · subst y v
        by_cases g : a=h
        · exact blockedStep hn (by omega) (by omega) (by omega) (by omega) (.inr rfl) (by omega)
        exact False.elim (sprint hn hh sz room xl xr par ro wo (by simp only;omega) win)
      all_goals apply testReply <;> first | omega | (simp only [OnBoard];omega)
    obtain ⟨nr,j,A,C,lt,mv,sub⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have q := mono (show j ≤ 2*(h-1) by omega) sub
    simp only at aw
    rcases mv with ⟨rfl,_,⟨_,_,dy⟩,_⟩|⟨rfl,_,_,_,sl⟩
    · simp only [abs_le] at dy
      exact ih (h-1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) oa (by omega) ⟨hs.1,hs.2.1⟩ (by intro t;have := hs.2.2 t;omega) q
    by_cases b : s=0
    · have l := ((slide_box _ _ _).mp sl).2.1
      simp only at l
      rw [b] at q
      by_cases t : C.2=1
      · rw [show C=(C.1,1) from Prod.ext rfl t] at q oc
        exact sprint hn (by omega : 3≤h-1) (by omega) (by omega) (by omega)
          (by omega) (by omega) oc wo (by simp only;omega) q
      have bm : BMove n (a,v) C (x+1,0) (x+2,1) := by
        apply testReply <;> first | omega | (simp only [OnBoard];omega)
      obtain ⟨nr',j',A',C',lt',mv',sub'⟩ := replies q bm
      obtain ⟨oc',oa',sep',cu',ac',aw'⟩ := child oc wo bm nr' mv'
      simp only at aw'
      exact inside hn (by omega : 1≤h-2) (by simp only;omega) oc' bm.1 oa' sep' cu' ac'
        (by simp only;omega) (by simp only;omega) (by simp) (by omega) (mono (by omega) sub')
    exact inside hn (by omega : 1≤h-1) (by simp only;omega) oc m.1 oa sep cu ac
      (by simp only;omega) (by simp only;omega) (by simp only;omega) (by simp only;omega) q
end Checkpoint
end

-- Two files / Shelter
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- Away from both sides, a king on rank one or two can avoid the edge.
At distance two from the limiting file we need the open-side chase. -/
set_option maxHeartbeats 5000000 in
lemma holdInside (hn : 11≤n) (hh : 1≤h) (sz : b.1+h<n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (xl : 5≤b.1) (xr : b.1≤h) (y : 1≤b.2 ∧ b.2≤2)
    (far : (h:ℤ)≤w.1) (win : MateIn n (2*h) ⟨w,r,b,false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing w r b with
  | h h ih =>
    by_cases l : (h:ℤ)-1≤b.1
    · have z := bounds hn (by omega : 1≤h-1) ro bo wo sp rb ne (by omega)
        (by omega) (by omega) (mono (by omega) win)
      have := z.1
      omega
    by_cases d : (h:ℤ)-2=b.1
    · have q := mono (show 2*h≤2*(h-2)+4 by omega) win
      have z := eastTest hn (by omega : 2≤h-2) (by omega) ro bo wo sp rb (by omega)
        (by omega) q
      have hy := low hn (by omega : 3≤h-2) (by omega) ro bo wo (by omega) (by omega) q z
      have := Checkpoint.chase 2 hn (by omega : 2+3≤h-2) (by omega) ro bo wo sp rb
        (by omega) (by omega) q
      omega
    have a : ∀ i j, (i=b.1 ∨ i=b.1+1) → (j=b.2 ∨ j=3-b.2) →
        ¬ (|w.1-i| ≤ 1 ∧ |w.2-j| ≤ 1) := by
      simp only [abs_le];intros;omega
    obtain ⟨u,m,xu,yu⟩ := replyClear (r:=r) bo a (by rw [abs_le];omega) (by rw [abs_le];omega)
    obtain ⟨nr,j,A,C,e,mv,q⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    exact ih (h-1) (by omega) (by omega) (by omega) oc m.1 oa sep cu ac
      (by omega) (by omega) (by omega) (by omega) (mono (by omega) q)

/- A rook on the outermost file and rank at least two allows one
further file of slack when the file offset is even. -/
set_option maxHeartbeats 5000000 in
lemma highInside (hn : 11≤n) (sz : b.1+h<n)
    (ro : OnBoard n r) (bo : OnBoard n b) (wo : OnBoard n w)
    (sp : Apart w b) (rb : r≠b) (ne : w≠r)
    (xl : 5≤b.1) (xr : b.1+2≤h) (y : b.2=1) (par : (h:ℤ)%2=b.1%2)
    (far : (h:ℤ)≤w.1+1) (rx : r.1=(n:ℤ)-1) (ry : 2≤r.2)
    (win : MateIn n (2*h) ⟨w,r,b,false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing w b with
  | h h ih =>
    by_cases d : (h:ℤ)-2=b.1
    · have z := eastTest hn (by omega : 2≤h-2) (by omega) ro bo wo sp rb (by omega)
        (by omega) (mono (by omega) win)
      exact farSecond z y ry (by omega)
    have m : BMove n w r b (b.1+1,1) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    obtain ⟨nr,j,A,C,u,mv,q⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have p := mono (show j≤2*(h-1) by omega) q
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ih (h-1) (by omega) (by simp only;omega) m.1 oa sep cu ac
        (by simp only;omega) (by simp only;omega) rfl (by simp only;omega) (by omega) p
    · exact holdInside hn (by omega : 1≤h-1) (by simp only;omega) oc m.1 oa sep cu ac
        (by simp only;omega) (by simp only;omega) (by simp) (by omega) p
end Checkpoint
end

-- Two files / SecondWall
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- The king on file h can drop one rank and transpose to the old
wall. When it already stands on rank two, use a waiting rook move. -/
set_option maxHeartbeats 5000000 in
lemma secondWall (hn : 11≤n) (hh : 6≤h) (sz : h+4≤n)
    (hi : i=(n:ℤ)-1) (xl : 1≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2)
    (vl : 2≤v) (vr : 2*v+x≤ (h:ℤ)+4) :
    MateIn n (2*h+2) ⟨(h,v),(i,1),(x,0),false⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inr ⟨by simp,?_,?_⟩)
  · have m : BMove n (h,v) (i,1) (x,0) (x+1,0) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    exact ⟨_,m,by simp⟩
  rintro ⟨u,j⟩ ⟨on,adj,ne,na,alt⟩
  simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] at on adj ne na
  have jt : j=0 := by
    rcases alt with a|a
    · simp only [Prod.ext_iff] at a;omega
    by_contra bad
    apply a
    exact zero_slides (by simp only [ne_eq,Prod.ext_iff];omega)
      (by simp only;omega) (by simp only;omega)
  subst j
  refine ⟨by simp,?_⟩
  have aux : ∀ z t : ℤ, (z=i-1 ∨ z=i) → 2≤t → 2*t+u≤(h:ℤ)+3 →
      MateIn n (2*h) ⟨(h,t),(z,1),(u,0),false⟩ := by
    intro z t c d e
    have q := wall (n:=n) (h:=h-1) (x:=u) (v:=t) (i:=z) hn (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d (by omega)
    rw [show (↑(h-1:ℕ):ℤ)+1=h by omega] at q
    exact mono (by omega) q
  by_cases e : v=2
  · exact play (across (by omega) (by omega) (by omega) (by omega) vl)
      (aux (i-1) v (.inl rfl) vl (by omega))
  refine play (Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩) (aux i (v-1) (.inr rfl) (by omega) (by omega))
  all_goals simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] ; omega

set_option maxHeartbeats 5000000 in
lemma secondBlack (hn : 10≤n) (hh : 6≤h) (sz : h+3≤n)
    (xl : 1≤x) (xr : x+2≤h) (par : (h:ℤ)%2=x%2) (room : x+h<n)
    (vl : 2≤v) (vr : 2*v+x≤ (h:ℤ)+4) :
    HasDTM (n+1) (2*h+2) ⟨(h,v),(n,1),(x,0),false⟩ := by
  refine ⟨?_,secondWall (by omega) hh (by omega) (by omega) xl xr par vl vr,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;>
      simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le] <;> omega
  intro j q
  obtain ⟨k,e,p,z⟩ := EndgameBand.parity q
  simp only [Bool.false_eq_true,if_false] at p
  by_contra bad
  exact secondDefense (h:=h) (a:=h) (v:=v) (i:=n) (y:=0) (by omega) (by omega)
    (by omega) (by omega) xl xr par (by omega) (by simp only [OnBoard];omega)
    le_rfl (by omega) (by omega) (mono (by omega) z)


set_option maxHeartbeats 5000000 in
lemma secondWhite (hh : 6≤h) (sz : h+3≤n) (hn : 10≤n) (room : x+h<n)
    (xl : 5≤x) (xr : x+4≤h) (par : (h:ℤ)%2=x%2)
    (vl : 2≤v) (vr : 2*v+x≤ (h:ℤ)+4) (tl : 2≤t) (tr : t≤n) :
    HasDTM (n+1) (2*h+3) ⟨(h,v),(n,t),(x,0),true⟩ := by
  have leg : Legal (n+1) ⟨(h,v),(n,t),(x,0),true⟩ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le];omega
    intro _ atk
    have z := (lines atk).2
    simp only at z;omega
  apply exactWhite leg
  · exact play (down (by omega) (by omega) (by omega) (by omega) tl)
      (secondWall (by omega) hh (by omega) (by omega) (by omega) (by omega) par vl vr)
  intro A C m q
  have good : Good (n+1) ⟨(h,v),(n,t),(x,0)⟩ :=
    ⟨⟨leg.1,leg.2.1,leg.2.2.1⟩,leg.2.2.2.1,leg.2.2.2.2.1,
      leg.2.2.2.2.2.1,leg.2.2.2.2.2.2.1⟩
  obtain ⟨wo,ro,_,_,_,_,_,_⟩ := afterWhite good m
  by_cases eq : C.2=1
  · have e : A=((h:ℤ),v) ∧ C=((n:ℤ),1) := by
      rcases m with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
      · simp only at eq;omega
      · have d := ((slide_box _ _ _).mp sl).2.1
        simp only at d
        exact ⟨rfl,Prod.ext (by omega) eq⟩
    rw [e.1,e.2] at q
    exact secondDefense (h:=h) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) par (by omega) leg.1 le_rfl (by omega) (by omega) q
  let u := if C.1=x+1 then x else x+1
  have xs : (u=x ∨ u=x+1) ∧ C.1≠u ∧ u+2≤A.1 ∧ h≤A.1+1 := by
    rcases m with ⟨rfl,_,⟨_,s,_⟩,_⟩|⟨rfl,_⟩
    · simp only [abs_le,u] at s ⊢;split <;> omega
    · unfold u;simp only;split <;> omega
  have bm : BMove (n+1) A C (x,0) (u,1) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,sub⟩ := replies q bm
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo bm nr mv
  simp only at aw
  have z := mono (show j≤2*(h-1) by omega) sub
  by_cases f : (h:ℤ)≤a.1+1
  · exact holdInside (by omega) (by omega : 1≤h-1) (by simp only;omega) oc bm.1 oa sep cu ac
      (by simp only;omega) (by simp only;omega) (by simp) (by omega) z
  have hold : c=((n:ℤ),t) ∧ u=x+1 := by
    rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
    · rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact ⟨rfl,by unfold u;simp only;split <;> omega⟩
      · omega
    · omega
  exact highInside (h:=h-1) (by omega) (by simp only;omega) oc bm.1 oa sep cu ac
    (by simp only;omega) (by simp only;omega) rfl (by simp only;omega) (by omega)
    (by rw [hold.1];simp) (by rw [hold.1];exact tl) z
end Checkpoint
end

-- Two files / TwinCount
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- Sort the new positions by the white king's file before swapping axes. -/
set_option maxHeartbeats 5000000 in
def strip (n k : ℕ) (a : ℤ) := {g ∈ edge n k | g.w.2=a}

set_option maxHeartbeats 5000000 in
def mass (p u : ℕ) := p*(p+3+2*u)

set_option maxHeartbeats 5000000 in
lemma stripCount (n k h u p z width : ℕ) (a : ℤ)
    (make : ∀ x v t : ℤ, x+2*(p:ℤ)+2*u≥h → x+2*(u:ℤ)+2≤h →
      (h:ℤ)%2=x%2 → 2≤v → 2*v+x≤(h:ℤ)+4 → z≤t → t<(z:ℤ)+width →
      board x a v n t ∈ edge n k) :
    mass p u * width ≤ 2*(strip n k a).ncard := by
  let L : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 p).sigma (fun d => Finset.range (d+1+u) ×ˢ Finset.range width)
  let f : (Σ _ : ℕ, ℕ × ℕ) → G := fun g =>
    board ((h:ℤ)-2*(u:ℤ)-2*g.1) a (2+g.2.1) n (z+g.2.2)
  have card : 2*L.card = mass p u * width := by
    have sum := runsExtra p u
    simp only [L,Finset.card_sigma,Finset.card_product,Finset.card_range,← Finset.sum_mul,
      ← mul_assoc,sum,mass]
  rw [← card]
  apply Nat.mul_le_mul_left
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ ((finitePool _ _).subset (fun _ p => p.1.1))
  · rintro ⟨d,j,t⟩ mem
    simp only [Finset.mem_coe,L,Finset.mem_sigma,Finset.mem_Icc,Finset.mem_product,
      Finset.mem_range] at mem
    exact ⟨make _ _ _ (by simp only;omega) (by simp only;omega) (by simp only;omega)
      (by simp only;omega) (by simp only;omega) (by simp only;omega) (by simp only;omega),rfl⟩
  · rintro ⟨d,j,t⟩ _ ⟨e,l,s⟩ _ eq
    have b := congrArg (fun g : G => g.b.2) eq
    have w := congrArg (fun g : G => g.w.1) eq
    have r := congrArg (fun g : G => g.r.1) eq
    simp only [f,board] at b w r
    obtain rfl : d=e := by omega
    obtain rfl : j=l := by omega
    obtain rfl : t=s := by omega
    rfl

set_option maxHeartbeats 5000000 in
lemma strips {p q : ℕ} (a : ℤ)
    (left : p ≤ 2*(strip n k (a+1)).ncard) (right : q ≤ 2*(strip n k a).ncard) :
    p+q ≤ 2*(edge n k).ncard := by
  have f : (edge n k).Finite := (finitePool _ _).subset (fun _ p => p.1)
  have u : strip n k (a+1) ⊆ edge n k := fun _ p => p.1
  have l : strip n k a ⊆ edge n k := fun _ p => p.1
  have d : Disjoint (strip n k (a+1)) (strip n k a) :=
    Set.disjoint_left.mpr (fun _ p q => by have := p.2;have := q.2;omega)
  have c := Set.ncard_le_ncard (Set.union_subset u l) f
  rw [Set.ncard_union_eq d (f.subset u) (f.subset l)] at c
  omega

set_option maxHeartbeats 5000000 in
def blackMass (h u : ℕ) := mass (h/2-u) u + mass ((h-1)/2-u) u
set_option maxHeartbeats 5000000 in
def whiteMass (h u : ℕ) := mass ((h-2)/2-u) u + mass ((h-5)/2-1) 1

set_option maxHeartbeats 5000000 in
theorem twinBlack (u : ℕ) (hu : u≤1) (hh : 12≤h) (e : n+u=2*h) :
    blackMass h u ≤ 2*(edge n (2*h+2)).ncard := by
  unfold blackMass
  apply strips (h:ℤ)
  · rw [← Nat.mul_one (mass _ _)]
    apply stripCount n _ h u _ 1 1
    intro x v t l r par vl vr tl tr
    have a := reserveB (n:=n) (by omega) (by omega) (by omega) (by omega)
      (by omega) par (by omega) vl vr
    rw [show t=1 by omega]
    exact ⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp only [board];omega,.inr rfl⟩
  · rw [← Nat.mul_one (mass _ _)]
    apply stripCount n _ h u _ 1 1
    intro x v t l r par vl vr tl tr
    have a := secondBlack (n:=n) (by omega) (by omega) (by omega) (by omega)
      (by omega) par (by omega) vl vr
    rw [show t=1 by omega]
    exact ⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp only [board];omega,.inr rfl⟩

set_option maxHeartbeats 5000000 in
theorem twinWhite (u : ℕ) (hu : u≤1) (hh : 12≤h) (e : n+u=2*h) :
    whiteMass h u * (n-1) ≤ 2*(edge n (2*h+3)).ncard := by
  rw [whiteMass,Nat.add_mul]
  apply strips (h:ℤ)
  · apply stripCount n _ h u _ 2 (n-1)
    intro x v t l r par vl vr tl tr
    have a := tall (n:=n) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) par vl vr tl (by omega)
    exact ⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp only [board];omega,.inr rfl⟩
  · apply stripCount n _ h 1 _ 2 (n-1)
    intro x v t l r par vl vr tl tr
    have a := secondWhite (n:=n) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) par vl vr tl (by omega)
    exact ⟨position a (by omega) (by omega) (by omega) (by simp [turn]),
      by simp only [board];omega,.inr rfl⟩
end Checkpoint
end

-- Black to move / Crossing
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- With the king just left of centre on an even board, moving west
gives White the same time budget on a file with more space to the right.
All legal replies therefore finish on the ground rank. -/
set_option maxHeartbeats 5000000 in
lemma evenFlat (hh : 9≤h) (x : b.1=h) (y : b.2+7<2*(h:ℤ)+2)
    (p : HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩) (s : r.2≠1) :
    b.2=0 ∧ w.2=2 ∧ w.1=b.1 ∧ r.2=2 := by
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo rb wb na
  have sp := clearance wb na
  have z : Try b.1 b.2 w.1 w.2 r.1 r.2 (FourTest b.1 w.1 r.1 r.2) := by
    apply checkOne ro bo (by omega) (by omega) (by omega) win
    intro a c u j e xl xr yl yr ou oc sep ac cu _ _ mv q
    have oa : OnBoard (2*h+2) a := by
      rcases mv with ⟨_,g,_⟩|⟨rfl,_⟩
      · exact g
      · exact wo
    refine ⟨?_,fun bad => (s bad).elim⟩
    by_cases left : b.1≤u.1
    · exact (bounds (by omega) (by omega : 1≤h) oc ou oa sep cu ac (by omega) (by omega)
        (by omega) (mono (by omega) q)).1
    exact (ground (by omega) (by omega : 8≤h-1) (by omega) oc ou oa sep cu (by omega)
      (by omega) (mono (by omega) q)).1
  have g := fourGeometry bo.2.2.1 ro.2.2.1 sp
    (show r.1≠b.1 ∨ r.2≠b.2 by simp only [ne_eq,Prod.ext_iff] at rb;omega) z
  have late : ¬ Lane 4 w r b := by
    intro a
    have := least (laneWins ro (by omega) (by omega) a)
    omega
  unfold Lane at late
  have nn := ro.2.2.1
  by_contra bad
  have m : BMove (2*h+2) w r b r := by
    obtain ⟨i,t⟩ := r
    simp only at nn late g s bad
    have d : i≠b.1 ∨ t≠b.2 := by simp only [ne_eq,Prod.ext_iff] at rb;omega
    apply testReply ro <;> omega
  exact (replies win m).1 rfl

/- With the rook on the second rank, a run to the right forces
the white king to be close enough immediately. -/
set_option maxHeartbeats 5000000 in
lemma rightStep (hn : 11≤n) (hh : 2≤h)
    (ro : OnBoard n r) (_bo : OnBoard n b) (wo : OnBoard n w)
    (y : 0≤b.2 ∧ b.2≤1) (s : r.2=1)
    (left : (h:ℤ)≤b.1+1) (right : b.1+1+h<n)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩)
    (clear : w.1<b.1 ∨ b.1+2<w.1 ∨ 2≤w.2) (file : r.1≠b.1+1) :
    1≤w.2 ∧ w.2≤3 ∧ b.1-1≤w.1 ∧ w.1≤b.1+3 ∧
    (b.1+1>h → w.1≤b.1+2) ∧
    (b.1+1>h → b.1+1<r.1 → w.2=2 ∧ (w.1=b.1 ∨ w.1=b.1+1)) ∧
    (w.1=b.1+3 → b.1+1≤r.1) ∧ (w.1=b.1-1 → r.1≤b.1+1) := by
  have m : BMove n w r b (b.1+1,0) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have z := shape hn hh oc m.1 oa sep cu left right (by simp;omega) (mono (by omega) q)
  simp only [Shape] at z
  rcases mv with ⟨rfl,_,⟨_,dx,dy⟩,_⟩|⟨rfl,_,_,_,sl⟩
  · rw [abs_le] at dx dy
    omega
  · have dir := ((slide_box _ _ _).mp sl).2.1
    omega
end Checkpoint
end

-- Black to move / Counting
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- Count a finite list of encodings, allowing duplicate descriptions
at the boundaries. -/
set_option maxHeartbeats 5000000 in
lemma threeBoxes {G α : Type} [DecidableEq α] (S : Set G) (f : G → α × ℕ)
    (l r t : Finset α) (I J K : Finset ℕ)
    (inside : ∀ g ∈ S, (f g).1 ∈ l ∧ (f g).2 ∈ I ∨ (f g).1 ∈ r ∧ (f g).2 ∈ J ∨
       (f g).1 ∈ t ∧ (f g).2 ∈ K)
    (unique : Set.InjOn f S) :
    S.ncard ≤ l.card * I.card + (r.card * J.card + t.card * K.card) := by
  let L := l ×ˢ I
  let R := r ×ˢ J
  let T := t ×ˢ K
  have sub : Set.MapsTo f S ↑(L ∪ (R ∪ T)) := by
    intro g q
    simp only [Finset.mem_coe,L,R,T,Finset.mem_union,Finset.mem_product]
    exact inside g q
  have a := Set.ncard_le_ncard_of_injOn f sub unique (L ∪ (R ∪ T)).finite_toSet
  rw [Set.ncard_coe_finset] at a
  apply a.trans
  have b := Finset.card_union_le L (R ∪ T)
  have c := Finset.card_union_le R T
  have d := b.trans (Nat.add_le_add_left c _)
  simpa only [L,R,T,Finset.card_product] using d
end Checkpoint
end

-- Black to move / CountingPlus
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- Count a finite list of encodings, allowing duplicate descriptions
at the boundaries. -/
set_option maxHeartbeats 5000000 in
lemma fourBoxes {G α : Type} [DecidableEq α] (S : Set G) (f : G → α × ℕ)
    (l l2 r t : Finset α) (I I2 J K : Finset ℕ)
    (inside : ∀ g ∈ S, ((f g).1 ∈ l ∧ (f g).2 ∈ I ∨
       (f g).1 ∈ l2 ∧ (f g).2 ∈ I2) ∨ (f g).1 ∈ r ∧ (f g).2 ∈ J ∨
       (f g).1 ∈ t ∧ (f g).2 ∈ K)
    (unique : Set.InjOn f S) :
    S.ncard ≤ l.card * I.card + l2.card * I2.card + (r.card * J.card + t.card * K.card) := by
  let L := (l ×ˢ I) ∪ (l2 ×ˢ I2)
  let R := r ×ˢ J
  let T := t ×ˢ K
  have sub : Set.MapsTo f S ↑(L ∪ (R ∪ T)) := by
    intro g q
    simp only [Finset.mem_coe,L,R,T,Finset.mem_union,Finset.mem_product]
    exact inside g q
  have a := Set.ncard_le_ncard_of_injOn f sub unique (L ∪ (R ∪ T)).finite_toSet
  rw [Set.ncard_coe_finset] at a
  apply a.trans
  have b := Finset.card_union_le L (R ∪ T)
  have c := Finset.card_union_le R T
  have d := b.trans (Nat.add_le_add (Finset.card_union_le _ _) c)
  simpa only [L,R,T,Finset.card_product] using d
end Checkpoint
end

-- Black to move / MiddleCut
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- With space on the right a rook on rank one leaves only two
options: cover the step east with the king or meet the open-side test. -/
set_option maxHeartbeats 5000000 in
lemma roomCut (hh : 9≤h) (size : 2*h+3≤n) (hn : 11≤n)
    (ro : OnBoard n r) (wo : OnBoard n w) (bo : OnBoard n b) (sp : Apart w b)
    (rb : r≠b) (x : b.1=h) (y : b.2+7<n)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) :
    w.1≤b.1+2 ∧ w.2≤2 ∧
    (w.1=b.1+2 → 2≤w.2 → r.1=b.1 ∨ r.1=b.1+1) ∧
    (r.2≠1 → w.1≤b.1+1) := by
  by_cases s : r.2=1
  case neg =>
    have := straight hn hh size ro bo wo sp rb x y win s
    omega
  have z := ground hn (by omega : 8≤h) size ro bo wo sp rb x (by omega) win
  have t := openTest hn (by omega : 2≤h) size ro bo wo x (by omega) win
  have a := t (b.1+1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c := t (b.1+1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold OpenEast at a c
  clear t
  grind only

set_option maxHeartbeats 5000000 in
lemma midCut (hh : 11≤h) (x : b.1=(h:ℤ)+1) (y : 0≤b.2 ∧ b.2≤1)
    (orientW : w.1≤b.1) (s : r.2=1) (other : r.1≠b.1) (file : r.1≠b.1+1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) :
    b.1-2≤w.1 ∧ w.2≤3 ∧ (w.1=b.1-2 → w.2≤2) := by
  obtain ⟨⟨wo,ro,bo,_,rb,wb,na,_⟩,win,_⟩ := p
  simp only at wo ro bo wb na
  have sp := clearance wb na
  have nn := wo.2.2.1
  have m : BMove (2*h+3) w r b (b.1+1,0) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have z := roomCut (by omega : 9≤h) le_rfl (by omega) (reflectOn (1,0) oc)
    (reflectOn (1,0) oa) (reflectOn (1,0) m.1)
    (by simp [Apart,orient] at sep ⊢;omega) (by simp [ne_eq,Prod.ext_iff,orient] at cu ⊢;omega)
    (by simp [orient];omega) (by simp [orient];omega)
    ((orientMate (1,0)).mp (mono (by omega) q))
  simp [orient] at z
  rcases mv with ⟨rfl,_,⟨_,dx,dy⟩,_⟩|⟨rfl,_⟩
  · rw [abs_le] at dx dy
    omega
  · omega
end Checkpoint
end

-- Black to move / ChaseRook
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- Two files ahead, a white king on rank two leaves its rook
unprotected or lets Black step away to the left. -/
set_option maxHeartbeats 5000000 in
lemma noWait (hh : 10≤h) (hn : 11≤n) (sz : 2*h+3≤n)
    (wo : OnBoard n w) (ro : OnBoard n r) (bo : OnBoard n b) (sp : Apart w b)
    (ne : r≠b) (x : b.1=h) (y : b.2=0)
    (gap : b.1+2≤w.1) (rank : 2≤w.2)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) : False := by
  obtain ⟨l,t,k,u⟩ := roomCut (by omega : 9≤h) sz hn ro wo bo sp ne x (by omega) win
  have s : r.2=1 := by by_contra d;have := u d;omega
  have i := k (by omega) rank
  by_cases a : r.1=b.1
  · have m : BMove n w r b (b.1,1) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    exact (replies win m).1 (Prod.ext a.symm s.symm)
  have m : BMove n w r b (b.1-1,0) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,A,C,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have z := roomCut (by omega : 9≤h-1) (by omega) hn oc oa m.1 sep cu
    (by simp only;omega) (by simp only;omega) (mono (by omega) q)
  simp only at z
  rcases mv with ⟨rfl,_,⟨_,_,dy⟩,_⟩|⟨rfl,_⟩
  · rw [abs_le] at dy
    simp only [ne_eq,Prod.ext_iff] at ac
    omega
  · omega

/- From rank one the rook cannot flee a king chasing it west.
Every white reply has to be a king move until the rook falls. -/
set_option maxHeartbeats 5000000 in
lemma pursueRook (hn : 11≤n) (sz : 2*h+2≤n)
    (wo : OnBoard n w) (ro : OnBoard n r) (bo : OnBoard n b) (sp : Apart w b)
    (x : b.1=h) (y : b.2=0)
    (s : r.2=1) (lo : 10≤r.1) (hi : r.1<b.1) (gap : b.1+1≤w.1)
    (win : MateIn n (2*h+4) ⟨w,r,b,false⟩) : False := by
  induction h using Nat.strong_induction_on generalizing w b with
  | h h ih =>
    by_cases near : b.1-1≤r.1
    · have m : BMove n w r b (r.1,1) := by
        apply testReply <;> first | omega | (simp only [OnBoard];omega)
      exact (replies win m).1 (Prod.ext rfl s.symm)
    have m : BMove n w r b (b.1-1,0) := by
      apply testReply <;> first | omega | (simp only [OnBoard];omega)
    obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
    obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
    have z := mono (show j≤2*(h-1)+4 by omega) q
    have l := (roomCut (by omega : 9≤h-1) (by omega) hn oc oa m.1 sep cu
      (by simp only;omega) (by simp only;omega) z).1
    simp only at l
    rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ih (h-1) (by omega) (by omega) oa m.1 sep (by simp only;omega) rfl
        (by simp only;omega) (by simp only;omega) z
    have nn := oa.2.2.1
    unfold Apart at sp
    exact noWait (by omega : 10≤h-1) hn (by omega) oa oc m.1 sep cu
      (by simp only;omega) rfl (by simp only;omega) (by omega) z

set_option maxHeartbeats 5000000 in
lemma leftWing (hh : 12≤h) (x : b.1=h) (y : b.2=0)
    (p : HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩)
    (s : r.2=1) (lo : 10≤r.1) (hi : r.1+2≤b.1) :
    w.1≤b.1 ∧ w.2≤2 := by
  obtain ⟨⟨wo,ro,bo,_,_,wb,na,_⟩,win,_⟩ := p
  simp only at wo ro bo wb na
  have sp := clearance wb na
  constructor
  · by_contra! d
    exact pursueRook (by omega) le_rfl wo ro bo sp x y s lo (by omega) (by omega) win
  by_contra! high
  have m : BMove (2*h+2) w r b (b.1-1,0) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have z := mono (show j≤2*(h-1)+4 by omega) q
  have v := (roomCut (by omega : 9≤h-1) (by omega) (by omega) oc oa m.1 sep cu
    (by simp only;omega) (by simp only;omega) z).2.1
  rcases mv with ⟨rfl,_,⟨_,_,dy⟩,_⟩|⟨rfl,_⟩
  case inr => omega
  rw [abs_le] at dy
  have t := openTest (by omega) (by omega : 2≤h-1) (by omega) oc m.1 oa
    (by simp only;omega) (by simp only;omega) z
  have k := t b.1 0 (by simp only;omega) (by simp only;omega) (by simp)
    (by simp) (by omega) (by simp only;omega) (by omega) (by omega)
  have f := k.2 (by simp only;omega) s
  exact pursueRook (by omega) (by omega : 2*(h-1)+2≤2*h+2) oa oc m.1 sep
    (by simp only;omega) rfl s lo (by simp only;omega) (by simp only;omega) z
end Checkpoint
end

-- Black to move / EvenCut
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

variable {g : G}

/- The rook must be on Black's right when the white king cannot
meet the deadline by sliding the rook. -/
set_option maxHeartbeats 520000 in
lemma fromOne (hh : 9≤h) (x : b.1=h) (y : b.2=1) (v : w.2=3) (s : r.2=1)
    (p : HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩) : b.1<r.1 := by
  obtain ⟨⟨wo,ro,bo,_,rb,_,_,_⟩,win,_⟩ := p
  simp only [ne_eq,Prod.ext_iff] at rb
  simp only at wo ro bo
  have m : BMove (2*h+2) w r b (b.1,0) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have z := shape (by omega) (by omega : 2≤h) oc m.1 oa sep cu (by simp;omega)
    (by simp;omega) (by simp;omega) (mono (by omega) q)
  simp only [Shape] at z
  rcases mv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

set_option maxHeartbeats 520000 in
def cutEven (left : Bool) (z : Tag) : Bool :=
  let (y,a,v,t) := z
  if left then
    decide (y=0 ∧ ((t=1 ∧ ((a≤2 ∧ 2≤v) ∨ a=3)) ∨ (t=2 ∧ a=1 ∧ v=2)))
  else
    decide (y=0 ∧ t=1 ∧ ((a=1 ∧ v=2) ∨ (a=3 ∧ v≤1)))

set_option maxHeartbeats 520000 in
lemma evenFilter (hh : 9≤h) (x : b.1=h) (y : b.2≤1)
    (p : HasDTM (2*h+2) (2*h+4) ⟨w,r,b,false⟩)
    (far : r.1≠b.1+1) :
    cutEven (decide (r.1≤b.1)) (b.2.toNat,(w.1+1-h).toNat,w.2.toNat,r.2.toNat) = true := by
  have wo : OnBoard (2*h+2) w := p.1.1
  have ro : OnBoard (2*h+2) r := p.1.2.1
  have bo : OnBoard (2*h+2) b := p.1.2.2.1
  have by' := bo.2.2.1
  have wi := ro.2.1
  have least := p.2.2
  unfold cutEven
  by_cases s : r.2=1
  case neg =>
    obtain ⟨d,e,f,q⟩ := evenFlat hh x (by omega) p s
    have iq : r.1≤b.1 := by
      by_contra! bad
      have z := pincer (n:=2*h+2) (h:=h) (i:=r.1) (by omega) (by omega)
        (by omega) (by omega) wi
      rw [show (h:ℤ)=b.1 from x.symm, show (b.1,2)=w from Prod.ext f.symm e.symm,
        show (r.1,2)=r from Prod.ext rfl q.symm,show (b.1,0)=b from Prod.ext rfl d.symm] at z
      have : 2*h+4 ≤ 2*h+2 := @least (2*h+2) z
      omega
    simp only [iq,if_true,decide_eq_true_eq]
    omega
  have ex : ¬ (w.1=b.1+1 ∧ w.2=2 ∧ b.1≤r.1) := by
    rintro ⟨a,v,i⟩
    have z := wall (n:=2*h+2) (h:=h) (i:=r.1) (x:=h) (v:=2) (by omega) (by omega)
      (by omega) wi (by omega) (by omega) le_rfl rfl le_rfl (by omega)
    have d : b.2=0 := by
      have sp := clearance p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
      simp only at sp;omega
    rw [show (h:ℤ)=b.1 from x.symm,show (b.1+1,2)=w from Prod.ext a.symm v.symm,
      show (r.1,1)=r from Prod.ext rfl s.symm,show (b.1,0)=b from Prod.ext rfl d.symm] at z
    have : 2*h+4 ≤ 2*h+2 := @least (2*h+2) z
    omega
  have sp : Apart w b := clearance p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
  have sc := eastTest (by omega) (by omega : 2≤h) (by omega) ro bo wo sp
    p.1.2.2.2.2.1 x (by omega) p.2.1
  have c := oneUp sc y (by simp only [Lane];omega)
    (by have q : w≠r := p.1.2.2.2.1; simp only [ne_eq,Prod.ext_iff] at q;omega) s
  clear sc sp
  have slope := rightStep (by omega) (by omega : 2≤h) ro bo wo ⟨by',y⟩ s (by omega)
    (by omega) p.2.1
  have step := fun (z : w.1<b.1 ∨ b.1+2<w.1 ∨ 2≤w.2) => slope z far
  have file := fun (a : b.2=1) (v : w.2=3) => fromOne hh x a v s p

  have wl' := wo.2.2.1
  clear least p wo ro bo wi slope
  by_cases g : w.1<b.1 ∨ b.1+2<w.1 ∨ 2≤w.2
  · obtain ⟨a,d,e,f,j,l,_,_⟩ := step g
    specialize j (by omega)
    specialize l (by omega)
    by_cases y0 : b.2=1
    · have v3 : w.2=3 := by omega
      have := file y0 v3
      omega
    by_cases left : r.1≤b.1
    · simp only [left,if_true,decide_eq_true_eq]
      exact ⟨by omega, .inl ⟨by omega,by omega⟩⟩
    · specialize l (by omega)
      simp only [left,decide_false,Bool.false_eq_true,if_false,decide_eq_true_eq]
      exact ⟨by omega,by omega,.inl ⟨by omega,by omega⟩⟩
  have f : w.1=b.1+2 ∧ w.2≤1 ∧ b.2=0 := by omega
  by_cases left : r.1≤b.1
  · simp only [left,if_true,decide_eq_true_eq]
    exact ⟨by omega, .inl ⟨by omega,.inr (by omega)⟩⟩
  simp only [left,decide_false,Bool.false_eq_true,if_false,decide_eq_true_eq]
  exact ⟨by omega,by omega,.inr ⟨by omega,by omega⟩⟩
end Checkpoint
end

-- Black to move / EvenBound
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

variable {g : G}

set_option maxHeartbeats 5000000 in
def eMenu (left : Bool) := menu.filter (fun z => cutEven left z)
set_option maxHeartbeats 5000000 in
def eSpot := menu.filter (fun z => z.2.2.2 = 1)
set_option maxHeartbeats 5000000 in
def thin (z : Tag) := decide (z.2.1≤1 ∧ z.2.2.1≤2)
set_option maxHeartbeats 5000000 in
def eThin := (eMenu true).filter (fun z => thin z = true)
set_option maxHeartbeats 5000000 in
def eSpare := (eMenu true).filter (fun z => thin z ≠ true)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma eSizes : eThin.card=3 ∧ eSpare.card=8 ∧ (eMenu false).card=3 ∧ eSpot.card=15 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem evenBound (hh : 12≤h) :
    (central (2*h+2) (2*h+2) (2*h+4)).ncard ≤ 6*h+114 := by
  let fringe := Finset.range 10 ∪ Finset.Icc (h-1) h
  have small : fringe.card ≤ 12 := by
    have p := Finset.card_union_le (Finset.range 10) (Finset.Icc (h-1) h)
    rw [Finset.card_range,Nat.card_Icc] at p
    unfold fringe
    omega
  have fit := fourBoxes (central (2*h+2) (2*h+2) (2*h+4)) (key h)
    eThin eSpare (eMenu false) eSpot (Finset.range (h+1)) fringe
    (Finset.Ico (h+2) (2*h+2)) {h+1}
  have total : eThin.card * (Finset.range (h+1)).card + eSpare.card * fringe.card +
      ((eMenu false).card * (Finset.Ico (h+2) (2*h+2)).card + eSpot.card * ({h+1} : Finset ℕ).card)
       ≤ 6*h+114 := by
    rw [eSizes.1,eSizes.2.1,eSizes.2.2.1,eSizes.2.2.2,Finset.card_range,Nat.card_Ico,Finset.card_singleton]
    omega
  refine le_trans (fit ?_ ?_) total
  · intro g p
    obtain ⟨x,yl,y,_,_,_,_,ro,_,tagged⟩ := limits (by omega) p
    have q := (swapDTM p.1.1).1
    rw [show turn (2*h+4)=false by simp [turn]] at q
    change HasDTM (2*h+2) (2*h+4) ⟨(g.w.2,g.w.1),(g.r.2,g.r.1),(g.b.2,g.b.1),false⟩ at q
    have lim : g.r.1≤2 := by
      by_cases d : g.r.1=1
      · omega
      have c := evenFlat (by omega : 9≤h) x (by simp only;omega) q d
      simp only at c;omega
    have low := ro.2.2.1
    have high := ro.2.2.2
    simp only [key,eThin,eSpare,eMenu,eSpot,Finset.mem_filter,tagged,true_and,Finset.mem_range,Finset.mem_Ico,
      Finset.mem_singleton,if_pos lim]
    by_cases exc : g.r.2=(h:ℤ)+1
    · right;right
      have a : g.r.1=1 := by
        by_contra d
        have c := evenFlat (by omega : 9≤h) x (by simp only;omega) q d
        simp only at c
        have z := pincer (n:=2*h+2) (h:=h) (i:=g.r.2) (by omega) (by omega)
          (by omega) (by omega) high
        rw [show g.w.2=(h:ℤ) by omega,show g.w.1=2 by omega,show g.r.1=2 by omega,
          x,show g.b.1=0 by omega] at q
        have least := q.2.2
        have : 2*h+4≤2*h+2 := @least (2*h+2) z
        omega
      simp only [tag,if_pos lim];omega
    have f := evenFilter (by omega : 9≤h) x y q (by simp only;omega)
    change cutEven (decide (g.r.2≤g.b.2)) (g.b.1.toNat,(g.w.2+1-h).toNat,g.w.1.toNat,g.r.1.toNat)=true at f
    unfold tag
    rw [if_pos lim]
    by_cases side : g.r.2≤g.b.2
    · rw [decide_eq_true side] at f
      left
      by_cases slim : thin (g.b.1.toNat,(g.w.2+1-h).toNat,g.w.1.toNat,g.r.1.toNat) = true
      · exact .inl ⟨⟨f,slim⟩,by omega⟩
      refine .inr ⟨⟨f,slim⟩,?_⟩
      unfold fringe
      rw [Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
      by_contra bad
      simp only [thin,decide_eq_true_eq] at slim
      by_cases s : g.r.1=1
      · have cf := f
        simp [cutEven] at cf
        have y0 : g.b.1=0 := by omega
        have c := leftWing hh x y0 q s (by simp only;omega) (by simp only;omega)
        simp only at c
        omega
      have c := evenFlat (by omega : 9≤h) x (by simp only;omega) q s
      simp only at c
      omega
    rw [decide_eq_false side] at f
    exact .inr (.inl ⟨f,by omega,by omega⟩)
  · intro f p g q e
    have a := limits (by omega) p
    have b := limits (by omega) q
    simp only [OnBoard] at a b
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold key tag at e <;> split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
end Checkpoint
end

-- Black to move / EvenGrowth
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

set_option maxHeartbeats 5000000 in
lemma evenSharpBudget (hh : 28≤h) (e : n+0=2*h) :
    2*(3*n+108) < 2*(n+1) + blackMass h 0 := by
  obtain ⟨d,rfl|rfl⟩ : ∃ d, h=28+2*d ∨ h=29+2*d := ⟨(h-28)/2,by omega⟩
  · unfold blackMass mass
    rw [show n=56+4*d by omega,
        show (28+2*d)/2-0=14+d by omega,
        show ((28+2*d)-1)/2-0=13+d by omega]
    ring_nf
    omega
  · unfold blackMass mass
    rw [show n=58+4*d by omega,
        show (29+2*d)/2-0=14+d by omega,
        show ((29+2*d)-1)/2-0=14+d by omega]
    ring_nf
    omega

set_option maxHeartbeats 5000000 in
theorem evenSharpGain (par : n%2=0) (lo : 56≤n) : A n (n+2) < A (n+1) (n+2) := by
  let m := n/2-1
  let h := m+1
  have e : n=2*m+2 := by unfold m;omega
  have d : n+0=2*h := by unfold h;omega
  rw [frontier (by omega) (by omega) (by omega)]
  have c := evenBound (by omega : 12 ≤ m)
  rw [show 2*m+4=n+2 by omega,← e] at c
  have z := twinBlack 0 (by omega) (by omega : 12≤h) d
  rw [show 2*h+2=n+2 by omega] at z
  have q := evenSharpBudget (by omega : 28≤h) d
  have g := centerGain (by omega : 6≤h)
  rw [show 2*h+2=n+2 by omega,show 2*h+1=n+1 by omega,show 2*h=n by omega] at g
  omega

end Checkpoint
end

-- Black to move / OuterCut
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- One rank up, the outer file restrictions force a rook on rank
two whenever the white king is two files ahead. -/
set_option maxHeartbeats 5000000 in
lemma shifted (hh : 10≤h) (hn : 11≤n) (size : 2*h+3≤n)
    (ro : OnBoard n r) (wo : OnBoard n w) (x : b.1=h) (y : b.2=1)
    (sc : ScreenTwo b.1 b.2 w.1 w.2 r.1 r.2)
    (ne : w≠r) (win : MateIn n (2*h+6) ⟨w,r,b,false⟩) :
    w.1≤b.1+2 ∧ (w.1=b.1+2 → r.2=2) ∧
    (w.1=b.1+1 → r.2=0 ∨ r.2=1 ∨ r.2=2 ∨ r.1=b.1+1) := by
  have no : b.2=1 → w.1=b.1+2 → r.1≠b.1 := by
    intro _ a f
    have bo : OnBoard n b := by unfold OnBoard;omega
    by_cases t : r.2=2
    · have m : BMove n w r b (b.1,2) := by
        apply testReply <;> first | omega | (simp only [OnBoard];omega)
      exact (replies win m).1 (Prod.ext f.symm t.symm)
    exact noStackTwo hn hh size ro bo wo x (by omega) win f a (j:=2)
      le_rfl (by omega) (by omega) t
  have wr : w.1≠r.1 ∨ w.2≠r.2 := by
    simp only [ne_eq,Prod.ext_iff] at ne;omega
  have late : ¬ Lane 4 (w.1,w.2) (r.1,r.2) (b.1,b.2) := by simp [Lane,y]
  have nn := ro.2.2.1
  by_cases a : r.2=0
  · have := bottomBand sc (by omega) late wr a;omega
  by_cases c : r.2=1
  · have := oneUpBand sc (by omega) late wr c;omega
  by_cases d : r.2=2
  · have := twoUpBand sc (by omega) late wr d;omega
  have := restUpBand sc (by omega) late wr (by omega) no
  omega

set_option maxHeartbeats 5000000 in
lemma westCut (hh : 11≤h) (x : b.1=h) (y : 0≤b.2 ∧ b.2≤1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩)
    (hi : 3≤r.2) (gap : b.1+1≤w.1) (file : r.1≠b.1-1) :
    w.1=b.1+1 ∧ (r.1=b.1 ∨ (r.1≤b.1+1 ∧ b.1-3≤r.1)) := by
  obtain ⟨⟨wo,ro,bo,neq,rb,wb,na,_⟩,win,least⟩ := p
  simp only at wo ro bo
  have m : BMove (2*h+3) w r b (b.1-1,1) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have u := mono (show j≤2*(h-1)+6 by omega) q
  have sc := eastTestTwo (by omega) (by omega : 9≤h-1) (by omega) oc m.1 oa sep cu
    (by simp only;omega) (by simp only;omega) u
  have g := shifted (by omega : 10≤h-1) (by omega) (by omega) oc oa
    (b:=(b.1-1,1)) (by simp only;omega) rfl sc ac u
  simp only at g
  rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
  · omega
  have dir := ((slide_box _ _ _).mp sl).2.1
  by_cases v : a.2=2
  · have z := secondTwo sc rfl (by simp only;omega) v
    omega
  have sc' := eastTestTwo (by omega) (by omega : 9≤h) (by omega) ro bo wo
    (clearance wb na) rb x (by omega) win
  have bad : ¬ Lane 4 (a.1,a.2) (r.1,r.2) (b.1,b.2) := by simp [Lane,v]
  have z := restUpBand sc' y.2 bad (by simp only [ne_eq,Prod.ext_iff] at neq;omega) hi (by intro _ _;omega)
  omega
end Checkpoint
end

-- Black to move / SideCut
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

/- A rook on rank zero with the adjacent king cannot reach the
deadline. Black steps diagonally away and White would need both
a file change and a rank change from a far rook. -/
set_option maxHeartbeats 5000000 in
lemma lowFile (hh : 11≤h) (x : b.1=h) (y : b.2=0)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩)
    (s : r.2=0) (a0 : w.1=b.1+1) (v : w.2=2)
    (side : r.1<b.1 ∨ b.1+3≤r.1) : r.1<b.1 := by
  by_contra! bad
  obtain ⟨⟨wo,ro,bo,_,_,_,_,_⟩,win,_⟩ := p
  simp only at wo ro bo
  have m : BMove (2*h+3) w r b (b.1-1,1) := by
    apply testReply <;> first | omega | (simp only [OnBoard];omega)
  obtain ⟨nr,j,a,c,e,mv,q⟩ := replies win m
  obtain ⟨oc,oa,sep,cu,ac,aw⟩ := child ro wo m nr mv
  have u := mono (show j≤2*(h-1)+6 by omega) q
  have sc := eastTestTwo (by omega) (by omega : 9≤h-1) (by omega) oc m.1 oa sep cu
    (by simp only;omega) (by simp only;omega) u
  have g := shifted (by omega : 10≤h-1) (by omega) (by omega) oc oa
    (b:=(b.1-1,1)) (by simp only;omega) rfl sc ac u
  simp only at g
  rcases mv with ⟨rfl,_⟩|⟨rfl,_,_,_,sl⟩
  · have := bottomBand sc (by simp) (by simp [Lane])
      (by simp only [ne_eq,Prod.ext_iff] at ac;omega) s
    omega
  have dir := ((slide_box _ _ _).mp sl).2.1
  have z := secondTwo sc rfl (by simp only;omega) v
  omega

/- Earlier wins by the wall and pincer constructions cannot contribute
to an exact layer two plies later. -/
set_option maxHeartbeats 5000000 in
lemma sideLate (hh : 11≤h) (x : b.1=h) (y : b.2=0)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩)
    (far : b.1+3≤r.1) (v : w.2=2) :
    (r.2=1 → w.1≠b.1+1) ∧ (r.2=2 → w.1≠b.1) := by
  have hi : r.1<2*h+3 := by
    have z : OnBoard (2*h+3) r := p.1.2.1
    have := z.2.1;omega
  have least := p.2.2
  constructor
  · intro s f
    have z := wall (n:=2*h+3) (h:=h) (i:=r.1) (x:=h) (v:=2) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl rfl le_rfl (by omega)
    rw [show (h:ℤ)=b.1 from x.symm,show (b.1+1,2)=w from Prod.ext f.symm v.symm,
      show (r.1,1)=r from Prod.ext rfl s.symm,show (b.1,0)=b from Prod.ext rfl y.symm] at z
    have := @least (2*h+2) z;omega
  · intro s f
    have z := pincer (n:=2*h+3) (h:=h) (i:=r.1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [show (h:ℤ)=b.1 from x.symm,show (b.1,2)=w from Prod.ext f.symm v.symm,
      show (r.1,2)=r from Prod.ext rfl s.symm,show (b.1,0)=b from Prod.ext rfl y.symm] at z
    have := @least (2*h+2) z;omega

set_option maxHeartbeats 5000000 in
lemma tallCut (hh : 11≤h) (x : b.1=h) (y : 0≤b.2 ∧ b.2≤1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) (s : 3≤r.2) :
    b.2=1 ∨ (w.1=b.1+1 ∧ r.1≤b.1+1) := by
  have wo : OnBoard (2*h+3) w := p.1.1
  have ro : OnBoard (2*h+3) r := p.1.2.1
  have bo : OnBoard (2*h+3) b := p.1.2.2.1
  have ne : w≠r := p.1.2.2.2.1
  have sp : Apart w b := clearance p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
  have sc := eastTestTwo (by omega) (by omega : 9≤h) (by omega) ro bo wo sp
    p.1.2.2.2.2.1 x (by omega) p.2.1
  by_cases y0 : b.2=1
  · exact .inl y0
  have late : ¬ Lane 4 (w.1,w.2) (r.1,r.2) (b.1,b.2) := by
    intro f
    have least := p.2.2
    have z := @least 4 (laneWins (w:=w) (b:=b) ro (by omega) (by omega) f)
    omega
  have g := restUpBand sc y.2 late (by simp only [ne_eq,Prod.ext_iff] at ne;omega)
    s (by intro t;omega)
  have q := westCut hh x y p s (by omega) (by omega)
  omega
end Checkpoint
end

-- Black to move / OddProfiles
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

variable {g : G}

/- Keep the rook's original coordinate as the free argument. Low
rooks use the file. High rooks use the rank. -/
set_option maxHeartbeats 5000000 in
def oddKept (left : Bool) (z : BandTag) : Bool :=
  let (b,y,a,v,t) := z
  if b=0 then
    if t=1 then
      decide (3≤a ∧ a≤7 ∧ v≤3 ∧ (a=7 → 1≤v) ∧
        (left=true → a≠7) ∧ (left=false → a≠3 ∧ (y=0 → v=2 → a≠5)))
    else if t=2 then
      decide ((a=6 → y=1 ∧ v≤2) ∧ (left=false → y=0 → v=2 → a≠4))
    else if t=0 then left
    else decide (y=1 ∨ (a=5 ∧ t≤7))
  else decide (3≤a ∧ v≤3 ∧ (a=3 → v≤2))

set_option maxHeartbeats 5000000 in
def oMenu (left : Bool) := canonMenu.filter (fun z => oddKept left z)

set_option maxHeartbeats 5000000 in
lemma oneSideCut (hh : 11≤h) (x : b.1=h) (y : 0≤b.2 ∧ b.2≤1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩)
    (side : r.1<b.1 ∨ b.1+3≤r.1) (s : r.2=1) :
    b.1-1≤w.1 ∧ w.1≤b.1+3 ∧ w.2≤3 ∧ (w.1=b.1+3 → 1≤w.2) ∧
    (r.1<b.1 → w.1≠b.1+3) ∧ (b.1+3≤r.1 → w.1≠b.1-1) := by
  have wo : OnBoard (2*h+3) w := p.1.1
  have ro : OnBoard (2*h+3) r := p.1.2.1
  have bo : OnBoard (2*h+3) b := p.1.2.2.1
  have sp : Apart w b := clearance p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
  have v := wo.2.2.1
  by_cases clear : w.1<b.1 ∨ b.1+2<w.1 ∨ 2≤w.2
  · have step := rightStep (by omega) (by omega : 2≤h+1) ro bo wo y s (by omega)
      (by omega) (mono (by omega) p.2.1) clear (by omega)
    omega
  unfold Apart at sp
  omega

set_option maxHeartbeats 5000000 in
lemma twoSideCut (hh : 11≤h) (x : b.1=h) (y : 0≤b.2 ∧ b.2≤1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩)
    (side : r.1<b.1 ∨ b.1+3≤r.1) (s : r.2=2) (a : w.1=b.1+2) :
    b.2=1 ∧ w.2≤2 := by
  have wo : OnBoard (2*h+3) w := p.1.1
  have ro : OnBoard (2*h+3) r := p.1.2.1
  have bo : OnBoard (2*h+3) b := p.1.2.2.1
  have sp : Apart w b := clearance p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
  have sc := eastTestTwo (by omega) (by omega : 9≤h) (by omega) ro bo wo sp
    p.1.2.2.2.2.1 x (by omega) p.2.1
  have t := sc.2.2.2.2.2
  have a0 : b.2=1 := by
    by_contra z
    have q := t b.1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have := (q.2 le_rfl).1
    omega
  refine ⟨a0,?_⟩
  by_contra! bad
  have q := t (b.1+1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have := (q.2 (by omega)).1
  omega
end Checkpoint
end

-- Black to move / OddSlot
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}


set_option maxHeartbeats 5000000 in
lemma oddSlot (hh : 11≤h) (x : b.1=h ∨ b.1=(h:ℤ)+1) (y : 0≤b.2 ∧ b.2≤1)
    (p : HasDTM (2*h+3) (2*h+6) ⟨w,r,b,false⟩) (canon : b.1=h ∨ w.1≤b.1)
    (up : b.1=h ∨ r.2≤2)
    (code : b.1=h → sideTag b.2.toNat (w.1+4-h).toNat w.2.toNat
      (if r.2≤2 then r.2.toNat else (r.1+6-h).toNat) = true)
    (mid : b.1=(h:ℤ)+1 → middleTag b.2.toNat (w.1+4-h).toNat w.2.toNat r.2.toNat = true)
    (left : Bool) (freedom : r.2≤2 → ((left=true ∧ r.1<h) ∨ (left=false ∧ (h:ℤ)+3≤r.1))) :
    oddKept left ((b.1-h).toNat,b.2.toNat,(w.1+4-h).toNat,w.2.toNat,
      if r.2≤2 then r.2.toNat else (r.1+6-h).toNat) = true := by
  have ro : OnBoard (2*h+3) r := p.1.2.1
  have nn := ro.2.2.1
  have wo : OnBoard (2*h+3) w := p.1.1
  have nv := wo.2.2.1
  unfold oddKept
  rcases x with x|x
  · simp only [if_pos (show (b.1-h).toNat=0 by omega)]
    specialize code x
    by_cases rank : r.2≤2
    case neg =>
      rw [if_neg rank]
      have g := tallCut hh x y p (by omega)
      have l := narrowTwo (by omega) hh le_rfl x (by omega) p
      have t : (3:ℕ)≤(r.1+6-h).toNat := by omega
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
      omega
    specialize freedom rank
    have side : r.1<b.1 ∨ b.1+3≤r.1 := by omega
    rw [if_pos rank] at code ⊢
    by_cases s : r.2=1
    · rw [if_pos (by omega),decide_eq_true_eq]
      have g := oneSideCut hh x y p side s
      refine ⟨by omega,by omega,by omega,by omega,by intro l;subst left;simp at freedom;omega,?_⟩
      intro l;subst left;simp at freedom
      refine ⟨by omega,?_⟩
      intro d v
      have a := (sideLate hh x (by omega) p (by omega) (by omega)).1 s
      omega
    rw [if_neg (by omega)]
    by_cases t : r.2=2
    · rw [if_pos (by omega),decide_eq_true_eq]
      constructor
      · intro a
        have q := twoSideCut hh x y p side t (by omega)
        omega
      intro l d v;subst left;simp at freedom
      have a := (sideLate hh x (by omega) p (by omega) (by omega)).2 t
      omega
    rw [if_neg (by omega),if_pos (by omega)]
    have s0 : r.2=0 := by omega
    have c : b.2=0 ∧ w.1=b.1+1 ∧ w.2=2 := by
      rw [show r.2.toNat=0 by omega] at code
      simp only [sideTag,decide_eq_true_eq] at code
      omega
    have f := lowFile hh x c.1 p s0 c.2.1 c.2.2 side
    exact (freedom.resolve_right (by rintro ⟨_,t⟩;omega)).1
  · simp only [if_neg (show (b.1-h).toNat≠0 by omega),decide_eq_true_eq]
    have rank : r.2≤2 := by omega
    specialize freedom rank
    by_cases s : r.2=1
    · have z := midCut hh x y (by omega) s (by omega) (by omega) p
      omega
    specialize mid x
    simp only [middleTag,decide_eq_true_eq] at mid
    omega
end Checkpoint
end

-- Black to move / OddBound
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

variable {g : G}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma oLeft : (oMenu true).card = 36 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
lemma oRight : (oMenu false).card = 34 := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma slotAt (hh : 11≤h) (p : g ∈ central (2*h+3) (2*h+3) (2*h+6))
    (left : Bool) (side : (left=true ∧ (rawKey h g).2<h) ∨ (left=false ∧ h+3≤(rawKey h g).2)) :
    rawTag h g ∈ oMenu left := by
  have z := oldPartRaw p
  have c := canonTag (h:=h) (g:=g) p.1.2
  have r := rawAllowed hh z
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨r,c⟩,?_⟩
  obtain ⟨xl,xr,yl,yr,_,_,_,_,ro,_⟩ := rawLimits hh z
  have q := (swapDTM z.1).1
  change HasDTM (2*h+3) (2*h+6) ⟨(g.w.2,g.w.1),(g.r.2,g.r.1),(g.b.2,g.b.1),false⟩ at q
  have u : g.b.2=h ∨ g.r.1≤2 := by
    by_cases a : g.b.2=h
    · exact .inl a
    have m := middleLimits hh (by simp only;omega) (by simp only;omega) q
    simp only at m;omega
  simp only [rawTag] at c
  apply oddSlot hh (by simp only;omega) ⟨yl,yr⟩ q (by simp only;omega) u
  · intro x
    exact sideAllowed hh x (by simp only;omega) q
  · intro x
    have m := middleAllowed hh x (by simp only;omega) q
    simp only at x m
    rw [if_pos (by omega)] at m
    exact m
  · intro d
    simp only at d
    simp only [rawKey,if_pos d] at side
    have l := ro.2.2.1
    rcases side with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a,by simp only;omega⟩
    · exact .inr ⟨a,by simp only;omega⟩

set_option maxHeartbeats 5000000 in
theorem oddBound (hh : 11≤h) :
    (central (2*h+3) (2*h+3) (2*h+6)).ncard ≤ 70*h+219 := by
  have fit := threeBoxes (central (2*h+3) (2*h+3) (2*h+6)) (rawKey h)
    (oMenu true) (oMenu false) canonMenu (Finset.range h)
    (Finset.Ico (h+3) (2*h+3)) (Finset.Icc h (h+2))
  refine le_trans (fit ?_ ?_) ?_
  · intro g p
    have z := oldPartRaw p
    have a := rawLimits hh z
    simp only [OnBoard] at a
    have hi : (rawKey h g).2<2*h+3 := by unfold rawKey;simp only;split <;> omega
    by_cases le : (rawKey h g).2<h
    · exact .inl ⟨slotAt hh p true (.inl ⟨rfl,le⟩),Finset.mem_range.mpr le⟩
    by_cases ri : h+3≤(rawKey h g).2
    · exact .inr (.inl ⟨slotAt hh p false (.inr ⟨rfl,ri⟩),Finset.mem_Ico.mpr ⟨ri,hi⟩⟩)
    exact .inr (.inr ⟨Finset.mem_filter.mpr ⟨rawAllowed hh z,canonTag (h:=h) (g:=g) p.1.2⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  · intro f p g q e
    have a := rawLimits hh (oldPartRaw p)
    have b := rawLimits hh (oldPartRaw q)
    simp only [OnBoard] at a b
    apply grid_eq <;> simp only [X,Y,Prod.ext_iff] <;>
      unfold rawKey rawTag at e <;> split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  · rw [oLeft,oRight,canonCount,Finset.card_range,Nat.card_Ico,Nat.card_Icc]
    omega
end Checkpoint
end

-- Black to move / OddGrowth
section
open OMA.S_oeis_a358339_c2 OMA.R_oeis_a358339_c2_R2.RookStrip EndgameBand Small LongGame OddBoard
namespace Checkpoint
variable {n k h : ℕ} {w r b : Sq} {x y i v a t : ℤ}

set_option maxHeartbeats 5000000 in
lemma oddSharpBudget (hh : 278≤h) (e : n+1=2*h) :
    2*(35*n+114) < blackMass h 1 := by
  obtain ⟨d,rfl|rfl⟩ : ∃ d, h=278+2*d ∨ h=279+2*d := ⟨(h-278)/2,by omega⟩
  · unfold blackMass mass
    rw [show n=555+4*d by omega,
        show (278+2*d)/2-1=138+d by omega,
        show ((278+2*d)-1)/2-1=137+d by omega]
    ring_nf
    omega
  · unfold blackMass mass
    rw [show n=557+4*d by omega,
        show (279+2*d)/2-1=138+d by omega,
        show ((279+2*d)-1)/2-1=138+d by omega]
    ring_nf
    omega

set_option maxHeartbeats 5000000 in
theorem oddSharpGain (par : n%2=1) (lo : 555≤n) : A n (n+3) < A (n+1) (n+3) := by
  let m := n/2-1
  let h := m+2
  have e : n=2*m+3 := by unfold m;omega
  have d : n+1=2*h := by unfold h;omega
  rw [frontier (by omega) (by omega) (by omega)]
  have c := oddBound (by omega : 11 ≤ m)
  rw [show 2*m+6=n+3 by omega,← e] at c
  have z := twinBlack 1 (by omega) (by omega : 12≤h) d
  rw [show 2*h+2=n+3 by omega] at z
  have q := oddSharpBudget (by omega : 278≤h) d
  omega

end Checkpoint
end

theorem OMA.solution : OMA.R_oeis_a358339_c2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro n k cases
  rcases cases with ⟨e,rfl,l⟩|⟨e,rfl,l⟩
  · exact Checkpoint.evenSharpGain e l
  · exact Checkpoint.oddSharpGain e l
