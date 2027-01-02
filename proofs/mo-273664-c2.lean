import OMAStatements.S_mo_273664_c2
open OMA.S_mo_273664_c2 Polynomial
namespace Butterfly

lemma cut_eval (q : Conic) (A U : Pt) (t : ℝ) :
    (cut q A U).eval t = F q (A + t • U) := by
  simp [cut, form, F]; ring

set_option maxHeartbeats 800000 in
lemma quart_eval (q : Conic) (G : Pt) (d t : ℝ) :
    (quartic q G d).eval t = F q (arcPt G d t) * (1+t^2)^2 := by
  have hz : 0 < 1+t^2 := by positivity
  simp [quartic, form, F, arcPt]
  field_simp

lemma spanLine (A U J : Pt) (hu : U ≠ 0) (h : cross U (J-A) = 0) :
    ∃ t : ℝ, A + t • U = J := by
  simp [cross] at h
  by_cases hx : U.1 = 0
  · have hy : U.2 ≠ 0 := fun e => hu (Prod.ext hx e)
    refine ⟨(J.2-A.2)/U.2, ?_⟩
    rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
    ext <;> simp [hx, sub_eq_zero.mp (h.resolve_left hy), hy]
  · refine ⟨(J.1-A.1)/U.1, ?_⟩
    ext <;> simp [hx]
    field_simp
    linarith

lemma line_zero (q : Conic) (A U : Pt) (hq : cut q A U ≠ 0) (hu : U ≠ 0) (w : Pt → ℝ) :
    along q A U w = 0 ↔ ∃ J, F q J = 0 ∧ cross U (J-A) = 0 ∧ w J = 0 := by
  simp only [along, Finset.prod_eq_zero_iff, Multiset.mem_toFinset,
    mem_roots hq, IsRoot, cut_eval]
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨_,h,by simp [cross]; ring,e⟩
  · rintro ⟨J,h,c,e⟩
    obtain ⟨t,rfl⟩ := spanLine A U J hu c
    exact ⟨t,h,e⟩

lemma arc_sq (G : Pt) (d t : ℝ) : normSq2 (arcPt G d t - G) = d^2 := by
  have hz : 0 < 1+t^2 := by positivity
  simp [normSq2, arcPt]
  field_simp
  ring

lemma cover (G J : Pt) (d : ℝ) (hd : 0 < d) (hs : normSq2 (J-G) = d^2) :
    J = (G.1-d,G.2) ∨ ∃ t, J = arcPt G d t := by
  let x := J.1-G.1
  let y := J.2-G.2
  have h : x^2 + y^2 = d^2 := hs
  by_cases he : d+x = 0
  · have hx : x = -d := by linarith
    rw [hx] at h
    have hy : y = 0 := by nlinarith
    left
    exact Prod.ext (by dsimp [x] at hx; dsimp; linarith) (sub_eq_zero.mp hy)
  right
  refine ⟨y/(d+x), ?_⟩
  have hden : 1+(y/(d+x))^2 = 2*d/(d+x) := by
    field_simp
    linarith
  unfold arcPt
  rw [hden]
  have hj : J.1 = G.1+x := by dsimp [x]; ring
  have hk : J.2 = G.2+y := by dsimp [y]; ring
  apply Prod.ext
  · dsimp only
    rw [hj, add_right_inj]
    field_simp
    linarith
  · dsimp only
    rw [hk, add_right_inj]
    field_simp

lemma trans_zero (V U : Pt) (r : ℝ) :
    transverse V U r = 0 ↔ cross V U ≠ 0 ∧ r = 0 := by
  unfold transverse
  split <;> simp_all

lemma arc_zero (q : Conic) (G : Pt) (d t : ℝ) :
    (quartic q G d).eval t = 0 ↔ F q (arcPt G d t) = 0 := by
  have hz : 0 < (1+t^2)^2 := by positivity
  rw [quart_eval, mul_eq_zero, or_iff_left hz.ne']

lemma circle_zero (q : Conic) (G U : Pt) (d : ℝ) (hd : 0 < d) :
    circleFactor q G U d = 0 ↔
    ∃ J, F q J = 0 ∧ normSq2 (J-G) = d^2 ∧ cross (J-G) U ≠ 0 := by
  by_cases hu : U = 0
  · simp [circleFactor, hu, cross]
  by_cases hp : quartic q G d = 0
  · simp only [circleFactor, if_neg hu, if_pos hp, true_iff]
    have hall (t : ℝ) : F q (arcPt G d t) = 0 := (arc_zero ..).mp (by rw [hp]; simp)
    by_cases hy : U.2 = 0
    · have hx : U.1 ≠ 0 := fun e => hu (Prod.ext e hy)
      refine ⟨_, hall 1, arc_sq .., ?_⟩
      norm_num [cross, arcPt, hy]
      simp [hx, hd.ne']
    · exact ⟨_, hall 0, arc_sq .., by simp [cross, arcPt, hy, hd.ne']⟩
  simp only [circleFactor, if_neg hu, if_neg hp, mul_eq_zero, trans_zero,
    Finset.prod_eq_zero_iff, Multiset.mem_toFinset, mem_roots hp, IsRoot,
    arc_zero, and_true]
  constructor
  · rintro (⟨c,h⟩ | ⟨t,h,c⟩)
    · exact ⟨_,h,by simp [normSq2],c⟩
    · exact ⟨_,h,arc_sq ..,c⟩
  · rintro ⟨J,h,s,c⟩
    rcases cover G J d hd s with rfl | ⟨t,rfl⟩
    · exact .inl ⟨c,h⟩
    · exact .inr ⟨t,h,c⟩

def locus (q : Conic) (A B Y : Pt) (d : ℝ) : Prop :=
  ∃ J G : Pt, F q J = 0 ∧ F q G = 0 ∧ normSq2 (J-G) = d^2 ∧
    cross (J-A) (G-B) ≠ 0 ∧ cross (Y-A) (J-A) = 0 ∧ cross (Y-B) (G-B) = 0

lemma flip (V U : Pt) : cross V U = -cross U V := by unfold cross; ring
lemma symmL (q : Conic) (A B Y : Pt) (d : ℝ) :
    locus q A B Y d → locus q B A Y d := by
  rintro ⟨J,G,j,g,s,c,a,b⟩
  refine ⟨G,J,g,j,?_,by rw [flip]; simpa using c,b,a⟩
  simp [normSq2] at s ⊢
  linarith

lemma move (A B J G : Pt) (h : cross (A-B) (G-B) = 0) :
    cross (J-A) (G-B) = cross (J-G) (G-B) := by
  simp [cross] at h ⊢
  linarith

lemma full (q : Conic) (A U : Pt) (h : cut q A U = 0) (t : ℝ) :
    F q (A+t • U) = 0 := by rw [← cut_eval, h]; simp

lemma onFull (q : Conic) (A U : Pt) (h : cut q A U = 0) (hu : U ≠ 0)
    (J : Pt) (hc : cross U (J-A) = 0) : F q J = 0 := by
  obtain ⟨t,rfl⟩ := spanLine A U J hu hc
  exact full q A U h t

lemma sphereF (G J : Pt) (d : ℝ) :
    F (sphere G d) J = normSq2 (J-G) - d^2 := by
  simp [F, sphere, normSq2]
  ring

lemma positiveSq (U : Pt) (hu : U ≠ 0) : 0 < normSq2 U := by
  by_contra! h
  unfold normSq2 at h
  exact hu (Prod.ext (show U.1 = 0 by nlinarith) (show U.2 = 0 by nlinarith))

lemma sphereCut (G A U : Pt) (d : ℝ) (hu : U ≠ 0) : cut (sphere G d) A U ≠ 0 := by
  intro e
  have h (t : ℝ) := full _ _ _ e t
  have hp := positiveSq U hu
  simp [sphereF, normSq2] at h hp
  linarith [h 0, h 1, h (-1)]

lemma sweep_zero (q : Conic) (A B Y : Pt) (d : ℝ) (ha : Y ≠ A) (hb : Y ≠ B)
    (h : cut q B (Y-B) ≠ 0) : locus q A B Y d ↔ sweep q A B Y d = 0 := by
  have ua := sub_ne_zero.mpr ha
  rw [sweep, line_zero q B _ h (sub_ne_zero.mpr hb)]
  by_cases he : cut q A (Y-A) = 0
  · simp only [if_pos he, line_zero _ A _ (sphereCut _ A _ d ua) ua, sphereF,
      trans_zero, and_true, sub_eq_zero]
    constructor
    · rintro ⟨J,G,j,g,s,c,a,b⟩
      exact ⟨G,g,b,J,s,a,c⟩
    · rintro ⟨G,g,b,J,s,a,c⟩
      exact ⟨J,G,onFull _ _ _ he ua J a,g,s,c,a,b⟩
  · simp only [if_neg he, line_zero q A _ he ua, trans_zero, sub_eq_zero]
    constructor
    · rintro ⟨J,G,j,g,s,c,a,b⟩
      exact ⟨G,g,b,J,j,a,c,s⟩
    · rintro ⟨G,g,b,J,j,a,c,s⟩
      exact ⟨J,G,j,g,s,c,a,b⟩

set_option maxHeartbeats 800000 in
lemma both (q : Conic) (A B Y : Pt) (d : ℝ) (hd : 0 < d) (hab : A ≠ B)
    (ha : Y ≠ A) (hb : Y ≠ B) (ea : cut q A (Y-A) = 0) (eb : cut q B (Y-B) = 0) :
    locus q A B Y d ↔ transverse (Y-A) (Y-B) 0 = 0 := by
  rw [trans_zero, and_iff_left rfl]
  constructor
  · rintro ⟨J,G,_,_,_,c,a,b⟩ e
    obtain ⟨s,rfl⟩ := spanLine A _ J (sub_ne_zero.mpr ha) a
    obtain ⟨t,rfl⟩ := spanLine B _ G (sub_ne_zero.mpr hb) b
    apply c
    simp [cross] at e ⊢
    linear_combination s*t*e
  · intro h
    have hp := positiveSq _ (sub_ne_zero.mpr hab)
    let r := d / Real.sqrt (normSq2 (A-B))
    have hr : 0 < r := by unfold r; positivity
    have ht : 1+r ≠ 0 := by positivity
    refine ⟨_,_,full _ _ _ ea (1+r),full _ _ _ eb (1+r),?_,?_,?_,?_⟩
    · have e : r^2 * normSq2 (A-B) = d^2 := by
        unfold r
        rw [div_pow, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
      simp [normSq2] at e ⊢
      linarith
    · intro e
      apply mul_ne_zero (pow_ne_zero 2 ht) h
      simp [cross] at e
      unfold cross
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination e
    · simp [cross]; ring
    · simp [cross]; ring

set_option maxHeartbeats 800000 in
lemma affine (q : Conic) (A B v : Pt) (e : cut q B (A-B) = 0) (s : ℝ) :
    F q (B + s • (A-B) + v) =
    F q (B+v) + s * (F q (A+v) - F q (B+v)) := by
  have h := full _ _ _ e s
  have a := full _ _ _ e 1
  have b := full _ _ _ e 0
  simp [F] at h a b ⊢
  linear_combination h - s*a - (1-s)*b

lemma comp_locus (q : Conic) (A B : Pt) (d : ℝ) (hab : A ≠ B)
    (e : cut q B (A-B) = 0) :
    locus q A B A d ↔ ∃ v : Pt, normSq2 v = d^2 ∧ cross v (A-B) ≠ 0 ∧
    ∃ s : ℝ, s ≠ 0 ∧ F q (B+v) + s * (F q (A+v) - F q (B+v)) = 0 := by
  constructor
  · rintro ⟨J,G,j,_,hs,c,_,b⟩
    rw [move A B J G b] at c
    obtain ⟨s,rfl⟩ := spanLine B _ G (sub_ne_zero.mpr hab) b
    rw [add_sub_cancel_left] at c
    have sc (v U : Pt) : cross v (s • U) = s * cross v U := by simp [cross]; ring
    rw [sc, mul_ne_zero_iff] at c
    refine ⟨_,hs,c.2,s,c.1,?_⟩
    rw [← affine q A B _ e, add_sub_cancel]
    exact j
  · rintro ⟨v,hv,c,s,hs,h⟩
    rw [← affine q A B v e] at h
    have b : cross (A-B) (B+s • (A-B)-B) = 0 := by simp [cross]; ring
    refine ⟨_,_,h,full _ _ _ e s,by simpa using hv,?_,by simp [cross],b⟩
    rw [move _ _ _ _ b, add_sub_cancel_left, add_sub_cancel_left]
    have sc (u : Pt) : cross v (s • u) = s * cross v u := by simp [cross]; ring
    rw [sc]
    exact mul_ne_zero hs c

lemma solve_linear (r l : ℝ) :
    (if l = 0 then r else if r = 0 then (1:ℝ) else 0) = 0 ↔
    ∃ s : ℝ, s ≠ 0 ∧ r+s*l = 0 := by
  by_cases hl : l = 0
  · rw [if_pos hl]
    exact ⟨fun h => ⟨1,one_ne_zero,by simp [hl,h]⟩,by rintro ⟨s,_,h⟩; simpa [hl] using h⟩
  rw [if_neg hl]
  by_cases hr : r = 0
  · simp [hr, hl]
  rw [if_neg hr]
  exact ⟨fun _ => ⟨-r/l,div_ne_zero (neg_ne_zero.mpr hr) hl,by field_simp; ring⟩,fun _ => rfl⟩

lemma shiftArc (G : Pt) (d t : ℝ) :
    G + arcPt 0 d t = arcPt G d t := by ext <;> simp [arcPt]

set_option maxHeartbeats 800000 in
lemma good_direction (q : Conic) (A B : Pt) (d : ℝ) (hd : 0 < d) (hab : A ≠ B)
    (h : quartic q B d ≠ 0 ∧ quartic q A d ≠ quartic q B d) :
    ∃ t : ℝ, cross (arcPt 0 d t) (A-B) ≠ 0 ∧ F q (arcPt B d t) ≠ 0 ∧
      F q (arcPt A d t) - F q (arcPt B d t) ≠ 0 := by
  let U := A-B
  let p : ℝ[X] := C d*(1-X^2)*C U.2 - 2*C d*X*C U.1
  have pe (t : ℝ) : p.eval t = cross (arcPt 0 d t) U * (1+t^2) := by
    have hz : 0 < 1+t^2 := by positivity
    simp [p,cross,arcPt]
    field_simp
  have hp : p ≠ 0 := by
    intro e
    have a := pe 0
    have b := pe 1
    rw [e] at a b
    norm_num [arcPt,cross,hd.ne'] at a b
    apply sub_ne_zero.mpr hab
    change U = 0
    exact Prod.ext (by simpa [hd.ne'] using b) (by simpa [hd.ne'] using a)
  have hn := mul_ne_zero (mul_ne_zero hp h.1) (sub_ne_zero.mpr h.2)
  by_contra! he
  apply hn
  apply Polynomial.zero_of_eval_zero
  intro t
  rw [eval_mul, eval_mul, pe, eval_sub, quart_eval, quart_eval]
  by_cases hc : cross (arcPt 0 d t) U = 0
  · rw [hc]; ring
  by_cases hb : F q (arcPt B d t) = 0
  · rw [hb]; ring
  have eq := he t hc hb
  rw [sub_eq_zero.mp eq]; ring

set_option maxHeartbeats 800000 in
lemma component_zero (q : Conic) (A B : Pt) (d : ℝ) (hd : 0 < d) (hab : A ≠ B)
    (e : cut q B (A-B) = 0) : locus q A B A d ↔ component q A B d = 0 := by
  rw [comp_locus q A B d hab e]
  unfold component
  dsimp only
  split
  next h =>
    obtain ⟨t,c,r,l⟩ := good_direction q A B d hd hab h
    refine iff_of_true ⟨arcPt 0 d t,by simpa using arc_sq 0 d t,c,?_⟩ rfl
    rw [shiftArc, shiftArc, ← solve_linear, if_neg l, if_neg r]
  next h =>
    rw [mul_eq_zero, circle_zero q A _ d hd, trans_zero, solve_linear]
    constructor
    · rintro ⟨v,hv,c,s,hs,z⟩
      rcases cover 0 v d hd (by simpa using hv) with hv' | ⟨t,rfl⟩
      · right
        simp at hv'
        rw [← hv']
        exact ⟨c,s,hs,z⟩
      left
      rw [shiftArc, shiftArc] at z
      refine ⟨arcPt A d t,?_,arc_sq ..,by rw [← shiftArc A,add_sub_cancel_left]; exact c⟩
      by_cases hb : quartic q B d = 0
      · have hb' := (arc_zero q B d t).mp (by rw [hb]; simp)
        simpa [hb',hs] using z
      · have he : quartic q A d = quartic q B d := Classical.byContradiction fun ne => h ⟨hb,ne⟩
        have w := congrArg (Polynomial.eval t) he
        rw [quart_eval, quart_eval] at w
        have hz : 0 < (1+t^2)^2 := by positivity
        rw [mul_right_cancel₀ hz.ne' w] at z ⊢
        simpa using z
    · rintro (⟨J,j,a,c⟩ | ⟨c,s,hs,z⟩)
      · exact ⟨J-A,a,c,1,one_ne_zero,by rw [add_sub_cancel, j]; ring⟩
      · exact ⟨_,by simp [normSq2],c,s,hs,z⟩

lemma at_anchor (q : Conic) (A B : Pt) (d : ℝ) (hab : A ≠ B) (hd : 0 < d) :
    locus q A B A d ↔ anchor q A B d = 0 := by
  unfold anchor
  split
  next e => exact component_zero q A B d hd hab e
  next e =>
    rw [line_zero q B _ e (sub_ne_zero.mpr hab)]
    simp only [circle_zero q _ _ d hd]
    constructor
    · rintro ⟨J,G,j,g,s,c,_,b⟩
      rw [move A B J G b] at c
      exact ⟨G,g,b,J,j,s,c⟩
    · rintro ⟨G,g,b,J,j,s,c⟩
      rw [← move A B J G b] at c
      exact ⟨J,G,j,g,s,c,by simp [cross],b⟩

end Butterfly
open Butterfly

theorem OMA.solution : type_of% @OMA.S_mo_273664_c2.main := by
  intro q A B Y d hab hd
  change locus q A B Y d ↔ equation q A B Y d = 0
  have swap : locus q A B Y d ↔ locus q B A Y d :=
    ⟨symmL q A B Y d, symmL q B A Y d⟩
  unfold equation
  split
  · subst Y
    exact at_anchor q A B d hab hd
  next ha =>
    split
    · subst Y
      exact swap.trans (at_anchor q B A d hab.symm hd)
    next hb =>
      split
      next e => exact sweep_zero q A B Y d ha hb e
      next eb =>
        split
        next e => exact swap.trans (sweep_zero q B A Y d hb ha e)
        next ea => exact both q A B Y d hd hab ha hb (not_ne_iff.mp ea) (not_ne_iff.mp eb)
