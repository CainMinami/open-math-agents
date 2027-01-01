import OMAStatements.S_mo_145841_c2

open OMA.S_mo_145841_c2 Set Filter Topology

namespace RectangleExample

noncomputable def step (x : ℝ) := max (min x 0) (2*x-1)

noncomputable def T (p : ℝ × ℝ) := (step p.1, step p.2)

lemma bounds {x : ℝ} (hx : x ≤ 1) : min x 0 ≤ step x ∧ step x ≤ x :=
  ⟨le_max_left _ _, max_le (min_le_left _ _) (by linarith)⟩

lemma stable {x : ℝ} (hx : x ≤ 0) : step x = x :=
  le_antisymm (bounds (by linarith : x ≤ 1)).2
    ((min_eq_left hx).symm.le.trans (bounds (by linarith : x ≤ 1)).1)

lemma nonnegIter {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    0 ≤ step^[n] x ∧ step^[n] x ≤ x ∧
    step^[n] x ≤ max 0 (x - n*(1-x)) := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hb := bounds (ih.2.1.trans hu)
    rw [min_eq_right ih.1] at hb
    refine ⟨hb.1, hb.2.trans ih.2.1, ?_⟩
    rw [step, min_eq_right ih.1, Nat.cast_succ]
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp ih.2.2 with h | h
    · exact le_trans (by linarith : 2 * step^[n] x - 1 ≤ 0) (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith [ih.2.1]

noncomputable def limitCoord (x : ℝ) := if x = 1 then 1 else min x 0

lemma eventualCoord {x : ℝ} (hx : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, step^[n] x = limitCoord x := by
  unfold limitCoord
  split
  next h =>
    subst x
    exact Eventually.of_forall fun n => Function.IsFixedPt.iterate
      (show Function.IsFixedPt step 1 by norm_num [Function.IsFixedPt, step]) n
  next h =>
    rcases le_total x 0 with hn | hn
    · rw [min_eq_left hn]
      exact Eventually.of_forall fun n => Function.IsFixedPt.iterate
        (show Function.IsFixedPt step x from stable hn) n
    rw [min_eq_right hn]
    have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne hx h)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (x / (1-x)))] with n hn'
    have hi := nonnegIter hn hx n
    have he := (div_le_iff₀ hp).mp hn'
    exact le_antisymm (hi.2.2.trans (max_le le_rfl (sub_nonpos.mpr he))) hi.1

noncomputable def g (p : ℝ × ℝ) := p.1 * p.2
noncomputable def f (p : ℝ × ℝ) := -g p

noncomputable def value (p : ℝ × ℝ) := if p.2 = 1 then limitCoord p.1 else 0

lemma orbit (p : ℝ × ℝ) (hp : p ∈ box) :
    ∀ᶠ n : ℕ in atTop, g (T^[n] p) = value p := by
  have it (n : ℕ) : T^[n] p = (step^[n] p.1, step^[n] p.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, T]
  filter_upwards [eventualCoord hp.1.2, eventualCoord hp.2.2] with n h k
  rw [it, g]
  simp only [h, k, value]
  by_cases hy : p.2 = 1 <;> simp [limitCoord, hy, min_eq_right hp.2.1]

lemma levelG (p : ℝ × ℝ) (a : ℝ) : p ∈ level T g a ↔ p ∈ box ∧ value p = a := by
  refine and_congr_right fun hp => ?_
  have h := (show (fun n => g (T^[n] p)) =ᶠ[atTop] fun _ => value p from
    orbit p hp).tendsto.cesaro_smul
  exact ⟨fun k => tendsto_nhds_unique h k, fun e => e ▸ h⟩

lemma levelF (p : ℝ × ℝ) (a : ℝ) : p ∈ level T f a ↔ p ∈ box ∧ -value p = a := by
  refine and_congr_right fun hp => ?_
  have he : (fun n => f (T^[n] p)) =ᶠ[atTop] fun _ => -value p := by
    filter_upwards [orbit p hp] with n hn using congrArg Neg.neg hn
  have h := he.tendsto.cesaro_smul
  exact ⟨fun k => tendsto_nhds_unique h k, fun e => e ▸ h⟩

lemma recover (p : ℝ × ℝ) (h : value p ≠ 0) : p = (value p, 1) := by
  have hy : p.2 = 1 := by
    by_contra hn
    simp [value, hn] at h
  refine Prod.ext ?_ hy
  change p.1 = value p
  simp only [value, hy, if_true, limitCoord] at *
  split
  · assumption
  · rcases le_total p.1 0 with hx | hx
    · exact (min_eq_left hx).symm
    · simp [min_eq_right hx] at h
      grind

lemma spectrum (a : ℝ) : dimH (level T f a) = dimH (level T g a) := by
  by_cases ha : a = 0
  · subst a
    have e : level T f 0 = level T g 0 := by
      ext p
      simp [levelF, levelG]
    rw [e]
  have hf : (level T f a).Subsingleton := by
    intro p hp q hq
    have ep := (levelF p a).mp hp |>.2
    have eq := (levelF q a).mp hq |>.2
    have hn : value p ≠ 0 := by intro h; apply ha; linarith
    have he : value p = value q := by linarith
    exact (recover p hn).trans ((congrArg (fun x => (x, (1 : ℝ))) he).trans
      (recover q (he ▸ hn)).symm)
  have hg : (level T g a).Subsingleton := by
    intro p hp q hq
    have ep := (levelG p a).mp hp |>.2
    have eq := (levelG q a).mp hq |>.2
    have kp := recover p (ep.trans_ne ha)
    have kq := recover q (eq.trans_ne ha)
    rw [ep] at kp
    rw [eq] at kq
    exact kp.trans kq.symm
  rw [dimH_subsingleton hf, dimH_subsingleton hg]

lemma positiveF : (⋃ (a : ℝ) (_ : 0 < a), level T f a) =
    (fun x : ℝ => (x, (1 : ℝ))) '' Ico (-1) 0 := by
  ext p
  simp only [mem_iUnion, levelF]
  constructor
  · rintro ⟨a, ha, hp, he⟩
    have hn : value p < 0 := by linarith
    have hr := recover p hn.ne
    have hx : p.1 = value p := congrArg Prod.fst hr
    exact ⟨value p, ⟨hx ▸ hp.1.1, hn⟩, hr.symm⟩
  · rintro ⟨x, ⟨hl, hu⟩, rfl⟩
    refine ⟨-x, neg_pos.mpr hu, ⟨⟨hl, by linarith⟩, by simp⟩, ?_⟩
    simp [value, limitCoord, min_eq_left hu.le, show x ≠ 1 by linarith]

lemma positiveG : (⋃ (a : ℝ) (_ : 0 < a), level T g a) = {(1, 1)} := by
  ext p
  simp only [mem_iUnion, levelG, mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, _, he⟩
    have hn : 0 < value p := he.symm ▸ ha
    have hr := recover p hn.ne'
    have hy : p.2 = 1 := congrArg Prod.snd hr
    have hx : p.1 = 1 := by
      by_contra h
      simp [value, limitCoord, hy, h] at hn
    exact Prod.ext hx hy
  · rintro rfl
    exact ⟨1, by norm_num, by norm_num [box], by norm_num [value, limitCoord]⟩

end RectangleExample

open RectangleExample

theorem OMA.solution : type_of% @OMA.S_mo_145841_c2.main := by
  refine ⟨T, f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, spectrum, ?_, ?_⟩
  · unfold T step
    fun_prop
  · intro p hp
    have hx := bounds hp.1.2
    have hy := bounds hp.2.2
    exact ⟨⟨(le_min hp.1.1 (by norm_num)).trans hx.1, hx.2.trans hp.1.2⟩,
      ⟨(le_min hp.2.1 le_rfl).trans hy.1, hy.2.trans hp.2.2⟩⟩
  · exact ⟨(0, 1/2), by norm_num [box], by norm_num [T, step]⟩
  · unfold f g
    fun_prop
  · unfold g
    fun_prop
  · exact ⟨(-1, 1), by norm_num [levelF, box, value, limitCoord]⟩
  · exact ⟨(1, 1), by norm_num [levelG, box, value, limitCoord]⟩
  · have hi : Isometry (fun x : ℝ => (x, (1 : ℝ))) :=
      Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]
    rw [positiveF, hi.dimH_image, Real.dimH_of_mem_nhds
      (Ico_mem_nhds (show (-1 : ℝ) < -1/2 by norm_num) (by norm_num : (-1 : ℝ)/2 < 0))]
    simp
  · rw [positiveG, dimH_singleton]
