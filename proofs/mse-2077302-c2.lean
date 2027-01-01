import OMAStatements.S_mse_2077302_c2
open MeasureTheory Set OMA.S_mse_2077302_c2
noncomputable section

private def X (V p h w : ℝ) : Option ℝ :=
  if w ≤ min (V-h) (p-h) then some (p - min p ((V+h+w)/2)) else none

private def Y (V p h v : ℝ) : Option ℝ :=
  if min p ((V+h)/2) ≤ v then some 0 else none

private lemma seller (V p h x w : ℝ) (hV : 0 < V) (hh : 0 < h) (hp : h < p) :
    Gs V p h (Y V p h) x w =
      (1/V) * (max (V - max (min p ((V+h)/2)) (p-x)) 0 * max (p-x-h-w) 0) := by
  let L := min p ((V+h)/2)
  have hL : 0 ≤ max L (p-x) := le_max_of_le_left (le_min (by linarith) (by linarith))
  unfold Gs
  congr 1
  trans ∫ v in Icc (0 : ℝ) V, (Ici (max L (p-x))).indicator (fun _ => max (p-x-h-w) 0) v
  · apply integral_congr_ae
    filter_upwards with v
    simp only [Y, indicator, mem_Ici, max_le_iff, L]
    by_cases hv : min p ((V+h)/2) ≤ v
    · have e : 0 ≤ v + x - p ↔ p - x ≤ v := by constructor <;> intro <;> linarith
      simp [hv, e, show p-h-x = p-x-h by ring]
    · simp [hv]
  · have eq : Icc 0 V ∩ Ici (max L (p-x)) = Icc (max L (p-x)) V := by
      ext v
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨hL.trans a.1, a.2⟩, a.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ici, eq,
      setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

private def gain (V p h v y w : ℝ) :=
  max (p - min p ((V+h+w)/2) + v - p - y) 0

private lemma buyer (V W p h v y : ℝ) (hy : 0 ≤ y) :
    Gc W p h (X V p h) y v =
      (1/W) * ∫ w in Icc 0 (min W (min (V-h) (p-h))), gain V p h v y w := by
  unfold Gc
  congr 1
  trans ∫ w in Icc (0 : ℝ) W, (Iic (min (V-h) (p-h))).indicator (gain V p h v y) w
  · apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ≤ min (V-h) (p-h)
    · have ht : 0 ≤ y + p - h - (p - min p ((V+h+w)/2)) - w := by
        rcases le_min_iff.mp hw with ⟨ha,hb⟩
        rcases min_choice p ((V+h+w)/2) with e|e <;> rw [e] <;> linarith
      simp [X, hw, ht, indicator, gain]
    · simp [X, hw, indicator]
  · have eq : Icc 0 W ∩ Iic (min (V-h) (p-h)) = Icc 0 (min W (min (V-h) (p-h))) := by
      ext w
      simp [and_assoc]
    rw [setIntegral_indicator measurableSet_Iic, eq]

private lemma strictIntegral {f g : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ w, f w ≤ g w)
    (hlt : f 0 < g 0) :
    (∫ w in Icc 0 m, f w) < ∫ w in Icc 0 m, g w := by
  have fi : IntegrableOn f (Icc 0 m) := hf.continuousOn.integrableOn_Icc
  have gi : IntegrableOn g (Icc 0 m) := hg.continuousOn.integrableOn_Icc
  rw [← sub_pos, ← integral_sub gi fi]
  apply (integral_pos_iff_support_of_nonneg (fun w => sub_nonneg.mpr (hle w))
    (gi.sub fi)).mpr
  rw [Measure.restrict_apply' measurableSet_Icc]
  obtain ⟨ε, he, he'⟩ := Metric.isOpen_iff.mp (isOpen_lt hf hg) 0 hlt
  have hsub : Ioo 0 (min m ε) ⊆ Function.support (fun w => g w - f w) ∩ Icc 0 m := by
    rintro w ⟨hw, hw'⟩
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hw'
    have lt : f w < g w := he' (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hw] using hb)
    exact ⟨(sub_pos.mpr lt).ne', hw.le, ha.le⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hm, he]) (measure_mono hsub)

private lemma buyOpt (V W p h v : ℝ) (hW : 0 < W) (hp : h < p) (hv : v ≤ V) :
    Optimal (fun t => Gc W p h (X V p h) t v) 0 (min p ((V+h)/2) < v) := by
  let m := min W (min (V-h) (p-h))
  have cont (y : ℝ) : Continuous (gain V p h v y) := by unfold gain; fun_prop
  have mono (y : ℝ) (hy : 0 ≤ y) (w : ℝ) :
      gain V p h v y w ≤ gain V p h v 0 w := by
    unfold gain
    exact max_le_max (by linarith) le_rfl
  refine ⟨le_rfl, ?_, ?_⟩
  · intro y hy
    dsimp only
    rw [buyer _ _ _ _ _ _ hy, buyer _ _ _ _ _ _ le_rfl]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (cont y).continuousOn.integrableOn_Icc (cont 0).continuousOn.integrableOn_Icc
      measurableSet_Icc (fun w _ => mono y hy w)) (by positivity)
  · intro hint
    have hm : 0 < m := lt_min hW (lt_min (by rcases min_lt_iff.mp hint with e|e <;> linarith)
      (by linarith))
    have strict (y : ℝ) (hy : 0 ≤ y) (hne : y ≠ 0) :
        Gc W p h (X V p h) y v < Gc W p h (X V p h) 0 v := by
      rw [buyer _ _ _ _ _ _ hy, buyer _ _ _ _ _ _ le_rfl]
      apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 1/W)
      apply strictIntegral hm (cont y) (cont 0) (mono y hy)
      unfold gain
      rw [add_zero]
      apply lt_of_lt_of_le _ (le_max_left _ _)
      exact max_lt (by linarith [lt_of_le_of_ne hy (Ne.symm hne)]) (by linarith)
    refine ⟨lt_of_le_of_lt ?_ (strict 1 zero_le_one one_ne_zero), strict⟩
    rw [buyer _ _ _ _ _ _ zero_le_one]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => le_max_right _ _))

private lemma sellOpt (V p h w : ℝ) (hV : 0 < V) (hh : 0 < h) (hp : h < p)
    (hw : 0 ≤ w) (hf : w ≤ min (V-h) (p-h)) :
    Optimal (fun t => Gs V p h (Y V p h) t w) (p - min p ((V+h+w)/2))
      (w < min (V-h) (p-h)) := by
  let m := min p ((V+h+w)/2)
  let L := min p ((V+h)/2)
  have hmp : m ≤ p := min_le_left _ _
  have hmc : m ≤ (V+h+w)/2 := min_le_right _ _
  have hl : L ≤ m := min_le_min le_rfl (by linarith)
  obtain ⟨ha,hb⟩ := le_min_iff.mp hf
  have hm : h+w ≤ m := le_min (by linarith) (by linarith)
  have hmV : m ≤ V := by linarith
  have eval : Gs V p h (Y V p h) (p-m) w = (1/V) * ((V-m)*(m-h-w)) := by
    rw [seller _ _ _ _ _ hV hh hp, sub_sub_cancel, max_eq_right hl,
      max_eq_left (by linarith : 0 ≤ V-m), max_eq_left (by linarith : 0 ≤ m-h-w)]
  have cmp (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ p-m) :
      Gs V p h (Y V p h) t w = 0 ∨
      Gs V p h (Y V p h) t w < Gs V p h (Y V p h) (p-m) w := by
    rw [eval, seller _ _ _ _ _ hV hh hp]
    by_cases a : V ≤ max L (p-t)
    · left
      rw [max_eq_right (sub_nonpos.mpr a), zero_mul, mul_zero]
    by_cases b : p-t-h-w ≤ 0
    · left
      rw [max_eq_right b, mul_zero, mul_zero]
    right
    rw [max_eq_left (sub_nonneg.mpr (not_le.mp a).le), max_eq_left (not_le.mp b).le]
    apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 1/V)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (le_max_right L (p-t)) V) (not_le.mp b).le)
    rcases lt_or_gt_of_ne hne with e|e
    · have ec : m = (V+h+w)/2 := by
        rcases min_choice p ((V+h+w)/2) with u|u
        · change m = p at u
          linarith
        · exact u
      nlinarith [sq_pos_of_ne_zero (by linarith : p-t-m ≠ 0)]
    · have pos := mul_pos (by linarith : 0 < m-(p-t))
        (by linarith : 0 < V+h+w-m-(p-t))
      nlinarith
  refine ⟨sub_nonneg.mpr hmp, ?_, ?_⟩
  · intro t ht
    by_cases e : t = p-m
    · subst t; exact le_rfl
    rcases cmp t ht e with z|s
    · change Gs V p h (Y V p h) t w ≤ Gs V p h (Y V p h) (p-m) w
      rw [z, eval]
      exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    · exact s.le
  · intro hi
    obtain ⟨u,r⟩ := lt_min_iff.mp hi
    have hi' : h+w < m := lt_min (by linarith) (by linarith)
    have pos : 0 < Gs V p h (Y V p h) (p-m) w := by
      rw [eval]
      exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
    exact ⟨pos, fun t ht e => (cmp t ht e).elim (fun z => z.trans_lt pos) id⟩

theorem OMA.solution : type_of% @OMA.S_mse_2077302_c2.main := by
  intro V W p h hW hWV hh hp
  have hV := hW.trans hWV
  refine ⟨X V p h, Y V p h, 0, 0, max (p-(V+h)/2) 0, 1/2,
    le_rfl, le_rfl, le_max_right _ _, by norm_num, ?_, ?_⟩
  · rintro w ⟨hw, _⟩
    have iffX : FeasibleX V p h (Y V p h) w ↔ w ≤ min (V-h) (p-h) := by
      constructor
      · rintro ⟨x,hx,v,⟨_,hv⟩,y,eq,lo,hi⟩
        unfold Y at eq
        split at eq
        · cases eq
          exact le_min (by linarith) (by linarith)
        · contradiction
      · intro e
        obtain ⟨u,r⟩ := le_min_iff.mp e
        refine ⟨p-h-w, by linarith, V, ⟨hV.le,le_rfl⟩, 0, ?_, by linarith, by linarith⟩
        exact if_pos (min_le_of_right_le (by linarith))
    refine ⟨iffX, fun e => if_neg (mt iffX.mpr e), fun f =>
      ⟨_, if_pos (iffX.mp f), ?_, sellOpt V p h w hV hh hp hw (iffX.mp f)⟩⟩
    rcases le_total 0 (p-(V+h)/2) with e|e
    · rw [max_eq_left e]
      rcases le_total p ((V+h+w)/2) with u|u
      · rw [min_eq_left u, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right u, max_eq_left (by linarith)]
        ring
    · rw [max_eq_right e, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  · rintro v ⟨_,hv⟩
    have iffY : FeasibleY W p h (X V p h) v ↔ min p ((V+h)/2) ≤ v := by
      constructor
      · rintro ⟨y,hy,w,⟨hw,_⟩,x,eq,_,hi⟩
        unfold X at eq
        split at eq
        · cases eq
          have mono : min p ((V+h)/2) ≤ min p ((V+h+w)/2) :=
            min_le_min le_rfl (by linarith)
          linarith
        · contradiction
      · intro e
        have hhv : h ≤ V := by
          rcases min_le_iff.mp e with u|u <;> linarith
        have bound : h ≤ min p ((V+h)/2) := le_min hp.le (by linarith)
        refine ⟨0, le_rfl, 0, ⟨le_rfl,hW.le⟩, p - min p ((V+h)/2), ?_,
          by linarith, by linarith⟩
        unfold X
        rw [if_pos (le_min (by linarith) (by linarith)), add_zero]
    exact ⟨iffY, fun e => if_neg (mt iffY.mpr e), fun f =>
      ⟨0, if_pos (iffY.mp f), by simp, buyOpt V W p h v hW hp hv⟩⟩

end
