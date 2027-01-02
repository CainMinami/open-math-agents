import OMAStatements.S_mo_121477_c2

open OMA.S_mo_121477_c2 Set Filter Topology

private lemma square_id (h : Shape) (x y : ℝ) :
    h.1 * q h x y = (h.1 * x + h.2.1 * y)^2 + det h * y^2 := by
  unfold q det
  ring

private lemma nonneg_q {h : Shape} (hp : psd h) (x y : ℝ) : 0 ≤ q h x y := by
  obtain ⟨ha,hc,hd⟩ := hp
  rcases ha.eq_or_lt with e|e
  · unfold det at hd
    rw [← e, zero_mul] at hd
    have hb : h.2.1 = 0 := by nlinarith
    simp only [q, ← e, hb, zero_mul, mul_zero, zero_add]
    positivity
  · apply nonneg_of_mul_nonneg_right _ e
    rw [square_id]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))

private lemma psd_of_q {h : Shape} (hp : ∀ x y, 0 ≤ q h x y) : psd h := by
  have ha : 0 ≤ h.1 := by simpa [q] using hp 1 0
  have hc : 0 ≤ h.2.2 := by simpa [q] using hp 0 1
  refine ⟨ha,hc,?_⟩
  rcases ha.eq_or_lt with ea|ea
  · rcases hc.eq_or_lt with ec|ec
    · have h₁ := hp 1 1
      have h₂ := hp 1 (-1)
      simp [q, ← ea, ← ec] at h₁ h₂
      have hb : h.2.1 = 0 := by linarith
      simp [det, ← ea, hb]
    · apply nonneg_of_mul_nonneg_right _ ec
      convert hp h.2.2 (-h.2.1) using 1 <;> try rfl
      unfold q det
      ring
  · apply nonneg_of_mul_nonneg_right _ ea
    convert hp (-h.2.1) h.1 using 1 <;> try rfl
    unfold q det
    ring

private lemma q_sub (a b : Shape) (x y : ℝ) :
    q (a - b) x y = q a x y - q b x y := by
  simp only [q, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma weak {a : Shape} (ha : definite a) : psd a :=
  ⟨ha.1.le, ha.2.1.le, ha.2.2.le⟩

private lemma constraint {a k : Shape} {u v : ℝ} (ha : definite a) (hk : definite k)
    (sub : ellipse a 0 0 ⊆ ellipse k u v) : psd (a - k) := by
  have centered (x y : ℝ) (h : q a x y ≤ 1) : q k x y ≤ 1 := by
    have h₁ : q k (x-u) (y-v) ≤ 1 := sub (show (x,y) ∈ ellipse a 0 0 by
      simpa [ellipse] using h)
    have h₂ : q k (-x-u) (-y-v) ≤ 1 := sub (show (-x,-y) ∈ ellipse a 0 0 by
      simp only [ellipse, mem_ofPred_eq, sub_zero]
      unfold q at *
      linarith)
    have h₃ := nonneg_q (weak hk) u v
    unfold q at *
    linarith
  apply psd_of_q
  intro x y
  rw [q_sub, sub_nonneg]
  by_cases hz : x = 0 ∧ y = 0
  · simp [hz.1,hz.2,q]
  have hd := ha.2.2
  have hp : 0 < q a x y := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun e => hz ⟨e, hy⟩
      simpa [q, hy] using mul_pos ha.1 (sq_pos_of_ne_zero hx)
    apply pos_of_mul_pos_right _ ha.1.le
    rw [square_id]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  have scale (b : Shape) : q b (x / √(q a x y)) (y / √(q a x y)) =
      q b x y / q a x y := by
    calc
      _ = q b x y / (√(q a x y))^2 := by unfold q; ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  have h := centered (x / √(q a x y)) (y / √(q a x y)) (by
    rw [scale, div_self hp.ne'])
  rw [scale, div_le_iff₀ hp, one_mul] at h
  exact h

private lemma compact_region {n : ℕ} (A : Fin n → Shape) (j : Fin n) :
    IsCompact (feasible A) := by
  have closed : IsClosed {h : Shape | psd h} := by
    unfold psd det
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (show Continuous (fun h : Shape => h.2.2) by fun_prop)).inter
        (isClosed_le continuous_const (show Continuous det by unfold det; fun_prop)))
  have hc : IsClosed (feasible A) := by
    unfold feasible
    rw [ofPred_and, ofPred_forall]
    exact closed.inter (isClosed_iInter fun i =>
      closed.preimage (show Continuous (fun h : Shape => A i - h) by fun_prop))
  let r := (A j).1 + (A j).2.2
  apply (isCompact_Icc (a := ((0,-r,0) : Shape)) (b := ((A j).1,r,(A j).2.2))).of_isClosed_subset hc
  rintro h ⟨hh,hs⟩
  have ha : 0 ≤ (A j).1 - h.1 := (hs j).1
  have hb : 0 ≤ (A j).2.2 - h.2.2 := (hs j).2.1
  have hp := nonneg_q hh 1 1
  have hm := nonneg_q hh 1 (-1)
  have hn := hh.1
  have ht := hh.2.1
  unfold q at hp hm
  refine ⟨⟨hn, ?_, ht⟩, sub_nonneg.mp ha, ?_, sub_nonneg.mp hb⟩
  · change -r ≤ h.2.1
    unfold r
    linarith
  · change h.2.1 ≤ r
    unfold r
    linarith

private lemma positive_point {n : ℕ} {A : Fin n → Shape} (ha : ∀ i, definite (A i)) :
    ∃ h ∈ feasible A, 0 < det h := by
  have ho : IsOpen {h : Shape | definite h} := by
    unfold definite det
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (show Continuous (fun h : Shape => h.2.2) by fun_prop)).inter
        (isOpen_lt continuous_const (show Continuous det by unfold det; fun_prop)))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, definite (A i - (t,0,t)) := by
    rw [Filter.eventually_all]
    intro i
    have cont : Continuous (fun t : ℝ => A i - (t,0,t)) := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    apply (ho.preimage cont).eventually_mem
    change definite (A i - (0 : Shape))
    rw [sub_zero]
    exact ha i
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ev).exists
  have hd : 0 < det (t,0,t) := by simpa [det] using mul_pos ht ht
  exact ⟨(t,0,t), ⟨⟨ht.le,ht.le,hd.le⟩, fun i => weak (hs i)⟩, hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_121477_c2.main := by
  intro n hn A ha
  obtain ⟨w,hw,hwpos⟩ := positive_point ha
  constructor
  · obtain ⟨h,hh,hm⟩ := (compact_region A ⟨0,by omega⟩).exists_isMaxOn
      ⟨w,hw⟩ (show Continuous det by unfold det; fun_prop).continuousOn
    exact ⟨h,hm,hh⟩
  intro h hh hm
  have hd : 0 < det h := hwpos.trans_le (hm hw)
  have pos : definite h := by
    have hl := hh.1.1
    have hr := hh.1.2.1
    refine ⟨hl.lt_of_ne ?_, hr.lt_of_ne ?_, hd⟩ <;> intro e <;>
      unfold det at hd <;> rw [← e] at hd <;> nlinarith
  refine ⟨pos, ?_, ?_⟩
  · intro i p hp
    have he := nonneg_q (hh.2 i) (p.1 - 0) (p.2 - 0)
    rw [q_sub, sub_nonneg] at he
    exact he.trans hp
  · intro k hk u v hs
    have hf : k ∈ feasible A := ⟨weak hk, fun i => constraint (ha i) hk (hs i)⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.2 hk.2.2)
      (Real.sqrt_le_sqrt (hm hf))
