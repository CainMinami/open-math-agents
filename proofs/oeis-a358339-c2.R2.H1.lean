import OMAReductions.R_oeis_a358339_c2_R2

-- Credit: @knewberg. Based on the reduction by @minimumnz and the distant-edge
-- and missed-orbit ideas credited there to @chaselario. Statement by @journeyseeker29-dotcom.
/-!
A358339-c2.R2.H1. Strict growth for all k ≤ n.
The geometric argument covers n ≥ 9. For the small boards a proved bitboard
interpreter counts canonical placements, with all comparisons checked by the kernel.
-/

-- Pursuit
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

-- Game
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
/-- One direction of a bounded comparison of the two game trees.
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

/-- Back and forth for both colours at every strictly shorter horizon. -/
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

-- Lane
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

/-- After a sidestep Black can be pinned between the white king and rook. -/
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

-- Force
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

/-- A defender on the long bottom edge can run away from a rook sitting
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

-- Chase
section
open OMA.S_oeis_a358339_c2
open OMA.R_oeis_a358339_c2_R2.RookStrip
namespace EndgameBand

/-- Black can keep moving left or toward an interior rank. If White's king ever comes within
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

-- Mirror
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

-- Rim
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

-- Compare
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

-- Growth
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

-- Center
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

-- Geometry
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

-- Two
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

-- Full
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

-- Index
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

-- Masks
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

-- Jump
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

-- Moves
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

-- Layers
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

-- Distance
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

-- Pop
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

-- Canonical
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

-- Orbit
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

-- Count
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

-- Result
section
open OMA.S_oeis_a358339_c2

namespace Small

/-- On each small board compare every distance from zero through n, inclusive. -/
def tests (n : ℕ) : Bool :=
  (List.range (n+1)).all (fun k => decide (count n k < count (n+1) k))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checked {n : ℕ} (lo : 3 ≤ n) (hi : n < 9) : tests n = true := by
  interval_cases n <;> decide +kernel

theorem strictSmall {n k : ℕ} (lo : 3 ≤ n) (hi : n < 9) (hk : k ≤ n) :
    A n k < A (n+1) k := by
  have a := checked lo hi
  rw [tests,List.all_eq_true] at a
  rw [← count_correct (by omega : n≤9),← count_correct (by omega : n+1≤9)]
  exact of_decide_eq_true (a k (List.mem_range.mpr (by omega)))

end Small

namespace EndgameBand

/-- Strict growth throughout the short-game region, including its boundary k=n. -/
theorem short {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) : A n k < A (n+1) k := by
  rcases le_or_gt 9 n with h|h
  · exact allLarge h hk
  · exact Small.strictSmall hn h hk

/-- The entire n = k+9 diagonal, including its odd boards. -/
theorem gapNine (k : ℕ) : A (k+9) k < A (k+10) k :=
  allLarge (by omega : 9 ≤ k+9) (by omega)

/-- The exact corrected R2.H1 obligation. -/
theorem h1 : OMA.R_oeis_a358339_c2_R2.H1 := by
  intro n k hn hk _ _
  exact short hn hk

end EndgameBand
end

theorem OMA.solution : OMA.R_oeis_a358339_c2_R2.H1 := EndgameBand.h1
