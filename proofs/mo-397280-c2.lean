import OMAStatements.S_mo_397280_c2

open OMA.S_mo_397280_c2 Set

noncomputable section
namespace CylinderCoding

private theorem continuous_quot : Continuous (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
  AddCircle.continuous_mk' (1 : ℝ)

private theorem continuous_T : Continuous T := by
  have hc : Continuous kick := by
    unfold kick
    apply AddCircle.liftIco_zero_continuous
    · simp
    · fun_prop
  have hu : Continuous (fun z : Cylinder => kick (z.2 + ↑(z.1 / 2))) :=
    hc.comp (continuous_snd.add (continuous_quot.comp (continuous_fst.div_const 2)))
  unfold T
  dsimp only
  exact ((continuous_fst.div_const 4).add hu).prodMk
    (continuous_snd.add (continuous_quot.comp (by fun_prop)))

/- 令 u = θ + x/2。若前一相位为 p，绕圈数为 w，则 3x/2 = w + u - p。
   以此恢复两个坐标，下一步的相位增量正好等于 3x'/2。 -/
private def radial (w p u : ℝ) := (w + u - p) * 2 / 3

private def point (w p u : ℝ) : Cylinder :=
  (radial w p u, ↑(u - radial w p u / 2))

private def phase (z : Cylinder) : AddCircle (1 : ℝ) := z.2 + ↑(z.1 / 2)

private theorem phase_point (w p u : ℝ) : phase (point w p u) = ↑u := by
  change ((u - radial w p u / 2 : ℝ) : AddCircle (1 : ℝ)) + ↑(radial w p u / 2) = ↑u
  rw [← AddCircle.coe_add, sub_add_cancel]

private def step (w k p u : ℝ) : ℝ :=
  u + (w + u - p) / 4 + 3 / 2 * (Real.sin (Real.pi * u) ^ 2 + 1 / 100) - k

private theorem step_eq {w k p u : ℝ} (hk : (k : AddCircle (1 : ℝ)) = 0)
    (hu : u ∈ Ico (0 : ℝ) 1) :
    T (point w p u) = point k u (step w k p u) := by
  have hh : kick (phase (point w p u)) = Real.sin (Real.pi * u) ^ 2 + 1 / 100 := by
    rw [phase_point]
    exact AddCircle.liftIco_zero_coe_apply hu
  unfold T
  dsimp only
  rw [show kick ((point w p u).2 + ↑((point w p u).1 / 2)) = _ from hh]
  apply Prod.ext
  · simp only [point, radial, step]
    ring
  · simp only [point, ← AddCircle.coe_add]
    have he : step w k p u - radial k u (step w k p u) / 2 =
        (u - radial w p u / 2) +
        (3 * radial w p u / 4 + (Real.sin (Real.pi * u) ^ 2 + 1 / 100)) - k := by
      unfold radial step
      ring
    rw [he, AddCircle.coe_sub, hk, sub_zero]


/- 对任意连续曲线，取首次达到 b 的时刻 y，及此前最后一次达到 a 的时刻 x。
   这一步保证整段曲线落在条带内，不要求相位沿曲线单调。 -/
private theorem cut {u : ℝ → ℝ} (hu : Continuous u) {i j a b : ℝ}
    (hij : i ≤ j) (hi : u i ≤ a) (hab : a ≤ b) (hj : b ≤ u j) :
    ∃ x y : ℝ, x ≤ y ∧ Icc x y ⊆ Icc i j ∧ u x = a ∧ u y = b ∧
      MapsTo u (Icc x y) (Icc a b) := by
  obtain ⟨v, hv, hvb⟩ := intermediate_value_Icc hij hu.continuousOn
    (show b ∈ Icc (u i) (u j) from ⟨hi.trans hab, hj⟩)
  have cb : IsCompact (Icc i j ∩ {t | u t = b}) :=
    isCompact_Icc.inter_right (isClosed_eq hu continuous_const)
  obtain ⟨y, ⟨hy, hyb⟩, first⟩ := cb.exists_isLeast ⟨v, hv, hvb⟩
  change u y = b at hyb
  obtain ⟨w, hw, hwa⟩ := intermediate_value_Icc hy.1 hu.continuousOn
    (show a ∈ Icc (u i) (u y) from ⟨hi, hab.trans_eq hyb.symm⟩)
  have ca : IsCompact (Icc i y ∩ {t | u t = a}) :=
    isCompact_Icc.inter_right (isClosed_eq hu continuous_const)
  obtain ⟨x, ⟨hx, hxa⟩, last⟩ := ca.exists_isGreatest ⟨w, hw, hwa⟩
  change u x = a at hxa
  refine ⟨x, y, hx.2, Icc_subset_Icc hx.1 hy.2, hxa, hyb, ?_⟩
  intro t ht
  constructor
  · by_contra! h
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc ht.2 hu.continuousOn
      (show a ∈ Icc (u t) (u y) from ⟨h.le, hab.trans_eq hyb.symm⟩)
    have hsx : s ≤ x := last ⟨⟨hx.1.trans (ht.1.trans hs.1), hs.2⟩, hsa⟩
    exact h.ne ((le_antisymm hs.1 (hsx.trans ht.1)) ▸ hsa)
  · by_contra! h
    obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc (hx.1.trans ht.1) hu.continuousOn
      (show b ∈ Icc (u i) (u t) from ⟨hi.trans hab, h.le⟩)
    have hys : y ≤ s := first ⟨⟨hs.1, hs.2.trans (ht.2.trans hy.2)⟩, hsb⟩
    exact h.ne (hsb.symm.trans (congrArg u (le_antisymm hs.2 (ht.2.trans hys))))

private def strip (w l r a b : ℝ) : Set Cylinder :=
  (fun q : ℝ × ℝ => point w q.1 q.2) '' (Icc l r ×ˢ Icc a b)

private theorem compact_strip (w l r a b : ℝ) : IsCompact (strip w l r a b) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  unfold point radial
  exact Continuous.prodMk (by fun_prop) (continuous_quot.comp (by fun_prop))

/-- 曲线 f 在参数区间 [i,j] 上横跨相位区间 [a,b]，前一相位始终在 [l,r]。 -/
private def Cross (f : ℝ → Cylinder) (i j w l r a b : ℝ) : Prop :=
  ∃ p u : ℝ → ℝ, Continuous p ∧ Continuous u ∧ i ≤ j ∧ u i ≤ a ∧ b ≤ u j ∧
    ∀ t ∈ Icc i j, p t ∈ Icc l r ∧ f t = point w (p t) (u t)

private theorem Cross.restrict {f : ℝ → Cylinder} {i j w l r a b c d : ℝ}
    (h : Cross f i j w l r a b) (hac : a ≤ c) (hdb : d ≤ b) :
    Cross f i j w l r c d := by
  obtain ⟨p, u, hp, hu, hij, hi, hj, hf⟩ := h
  exact ⟨p, u, hp, hu, hij, hi.trans hac, hdb.trans hj, hf⟩

/-- 两个端点的统一估计把一次横跨延续到下一步。 -/
private theorem Cross.advance {f : ℝ → Cylinder} {i j w l r a b k c d L R : ℝ}
    (h : Cross f i j w l r a b)
    (hk : (k : AddCircle (1 : ℝ)) = 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hL : L ≤ a) (hR : b ≤ R)
    (lo : ∀ p ∈ Icc l r, step w k p a ≤ c)
    (hi : ∀ p ∈ Icc l r, d ≤ step w k p b) :
    ∃ x y : ℝ, Icc x y ⊆ Icc i j ∧ MapsTo f (Icc x y) (strip w l r a b) ∧
      Cross (T ∘ f) x y k L R c d := by
  obtain ⟨p, u, hp, hu, hij, hui, huj, hf⟩ := h
  obtain ⟨x, y, hxy, sub, hx, hy, bounds⟩ := cut hu hij hui hab huj
  refine ⟨x, y, sub, ?_, u, (fun t => step w k (p t) (u t)), hu, ?_, hxy, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨(p t, u t), ⟨(hf t (sub ht)).1, bounds ht⟩, (hf t (sub ht)).2.symm⟩
  · unfold step
    fun_prop
  · dsimp only
    rw [hx]
    exact lo _ (hf x (sub (left_mem_Icc.mpr hxy))).1
  · dsimp only
    rw [hy]
    exact hi _ (hf y (sub (right_mem_Icc.mpr hxy))).1
  · intro t ht
    have ht' := bounds ht
    refine ⟨Icc_subset_Icc hL hR ht', ?_⟩
    rw [Function.comp_apply, (hf t (sub ht)).2]
    exact step_eq hk ⟨ha.trans ht'.1, ht'.2.trans_lt hb⟩


/- 起始相位区间 I = [1/6,1/2]，前一相位在 A = [1/6,1/3]，绕圈数为 1。
   第一条路径用 A 连续两次。第二条路径先用 B = [7/20,1/2]，
   再用 C = [1/6,3/10]。A 与 B 有正间隔，且 C 包含于 A。 -/
private def windows : Bool → Set Cylinder
  | false => strip 1 (1/6) (1/3) (1/6) (1/3)
  | true  => strip 1 (1/6) (1/3) (7/20) (1/2)

private theorem compact_windows (b : Bool) : IsCompact (windows b) := by
  cases b <;> exact compact_strip _ _ _ _ _

private theorem disjoint_windows : Disjoint (windows false) (windows true) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨⟨p, u⟩, ⟨_, hu⟩, rfl⟩ ⟨⟨q, v⟩, ⟨_, hv⟩, he⟩
  change u ∈ Icc (1/6 : ℝ) (1/3) at hu
  change v ∈ Icc (7/20 : ℝ) (1/2) at hv
  have eq : (v : AddCircle (1 : ℝ)) = ↑u := by
    change point 1 q v = point 1 p u at he
    simpa only [phase_point] using congrArg phase he
  have h₁ : v ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h₂ : u ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have evu := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₂).mp eq
  linarith [hu.2, hv.1]

private abbrev Span (f : ℝ → Cylinder) (i j : ℝ) :=
  Cross f i j 1 (1/6) (1/3) (1/6) (1/2)

private theorem viaA {f : ℝ → Cylinder} {i j : ℝ} (h : Span f i j) :
    ∃ x y : ℝ, Icc x y ⊆ Icc i j ∧ MapsTo f (Icc x y) (windows false) ∧
      Span (T ∘ f) x y := by
  have hA := Cross.restrict (c := 1/6) (d := 1/3) h le_rfl (by norm_num)
  refine hA.advance (AddCircle.coe_period 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl le_rfl ?_ ?_
  · intro p hp
    unfold step
    rw [show Real.pi * (1/6) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    linarith [hp.1]
  · intro p hp
    unfold step
    rw [show Real.pi * (1/3) = Real.pi / 3 by ring, Real.sq_sin_pi_div_three]
    linarith [hp.2]

private theorem viaB {f : ℝ → Cylinder} {i j : ℝ} (h : Span f i j) :
    ∃ x y : ℝ, Icc x y ⊆ Icc i j ∧ MapsTo f (Icc x y) (windows true) ∧
      Cross (T ∘ f) x y 2 (7/20) (1/2) (1/6) (3/10) := by
  have hB := Cross.restrict (c := 7/20) (d := 1/2) h (by norm_num) le_rfl
  have hk : ((2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, AddCircle.coe_add, AddCircle.coe_period, zero_add]
  refine hB.advance hk (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl ?_ ?_
  · intro p hp
    unfold step
    linarith [hp.1, Real.sin_sq_le_one (Real.pi * (7/20))]
  · intro p hp
    unfold step
    rw [show Real.pi * (1/2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    linarith [hp.2]

private theorem lower_sine : (1/2 : ℝ) ≤ Real.sin (Real.pi * (3/10)) ^ 2 := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := Real.pi / 4) (y := Real.pi * (3/10)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_four] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  linarith

private theorem viaC {f : ℝ → Cylinder} {i j : ℝ}
    (h : Cross f i j 2 (7/20) (1/2) (1/6) (3/10)) :
    ∃ x y : ℝ, Icc x y ⊆ Icc i j ∧
      MapsTo f (Icc x y) (strip 2 (7/20) (1/2) (1/6) (3/10)) ∧ Span (T ∘ f) x y := by
  refine h.advance (AddCircle.coe_period 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) ?_ ?_
  · intro p hp
    unfold step
    rw [show Real.pi * (1/6) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    linarith [hp.1]
  · intro p hp
    unfold step
    linarith [hp.2, lower_sine]

private def G (z : Cylinder) := T (T z)

private theorem two_steps {f : ℝ → Cylinder} {i j : ℝ} (h : Span f i j) (b : Bool) :
    ∃ x y : ℝ, Icc x y ⊆ Icc i j ∧ MapsTo f (Icc x y) (windows b) ∧
      Span (G ∘ f) x y := by
  cases b with
  | false =>
    obtain ⟨k, l, sub, mem, h₁⟩ := viaA h
    obtain ⟨x, y, sub', _, h₂⟩ := viaA h₁
    exact ⟨x, y, sub'.trans sub, fun _ ht => mem (sub' ht), h₂⟩
  | true =>
    obtain ⟨k, l, sub, mem, h₁⟩ := viaB h
    obtain ⟨x, y, sub', _, h₂⟩ := viaC h₁
    exact ⟨x, y, sub'.trans sub, fun _ ht => mem (sub' ht), h₂⟩


private theorem continuous_G : Continuous G := continuous_T.comp continuous_T

/- 从一条固定的初始曲线出发。每指定一个符号就保留一个子区间，
   使得所有旧符号仍然成立，并且两步后的曲线再次横跨整个 I。 -/
private def start (t : ℝ) := point 1 (1/6) t

private theorem finite_word (s : ℕ → Bool) (n : ℕ) :
    ∃ i j : ℝ, Span (G^[n] ∘ start) i j ∧
      ∀ t ∈ Icc i j, ∀ m < n, G^[m] (start t) ∈ windows (s m) := by
  induction n with
  | zero =>
    refine ⟨1/6, 1/2, ?_, fun _ _ m hm => (Nat.not_lt_zero m hm).elim⟩
    refine ⟨fun _ => 1/6, id, continuous_const, continuous_id, by norm_num, le_rfl, le_rfl, ?_⟩
    intro t _
    exact ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  | succ n ih =>
    obtain ⟨i, j, h, old⟩ := ih
    obtain ⟨x, y, sub, mem, h'⟩ := two_steps h (s n)
    refine ⟨x, y, ?_, ?_⟩
    · rw [Function.iterate_succ']
      exact h'
    · intro t ht m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hmn | rfl
      · exact old t (sub ht) m hmn
      · exact mem ht

private theorem realize (s : ℕ → Bool) :
    ∃ z : Cylinder, ∀ n : ℕ, G^[n] z ∈ windows (s n) := by
  let D (n : ℕ) := ⋂ m : ℕ, ⋂ (_ : m ≤ n), G^[m] ⁻¹' windows (s m)
  have closedD (n : ℕ) : IsClosed (D n) :=
    isClosed_iInter fun m => isClosed_iInter fun _ =>
      (compact_windows (s m)).isClosed.preimage (continuous_G.iterate m)
  have decreasing (n : ℕ) : D (n+1) ⊆ D n := by
    intro z hz
    exact mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hz m (Nat.le_succ_of_le hm)
  have nonemptyD (n : ℕ) : (D n).Nonempty := by
    obtain ⟨i, j, h, mem⟩ := finite_word s (n+1)
    obtain ⟨_, _, _, _, hij, _⟩ := h
    exact ⟨start i, mem_iInter₂.mpr fun m hm =>
      mem i (left_mem_Icc.mpr hij) m (Nat.lt_succ_of_le hm)⟩
  have compactD : IsCompact (D 0) :=
    (compact_windows (s 0)).of_isClosed_subset (closedD 0)
      (fun _ hz => mem_iInter₂.mp hz 0 le_rfl)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    D decreasing nonemptyD compactD closedD
  exact ⟨z, fun n => mem_iInter₂.mp (mem_iInter.mp hz n) n le_rfl⟩

/-- 每个偶数时刻都落在两个编码区域之一的初始点。 -/
private def survivors : Set Cylinder :=
  ⋂ n : ℕ, G^[n] ⁻¹' (windows false ∪ windows true)

private theorem compact_survivors : IsCompact survivors := by
  have hc := (compact_windows false).union (compact_windows true)
  exact hc.of_isClosed_subset
    (isClosed_iInter fun n => hc.isClosed.preimage (continuous_G.iterate n))
    (fun _ hz => mem_iInter.mp hz 0)

private def returnMap (z : survivors) : survivors :=
  ⟨G z.val, mem_iInter.mpr fun n => mem_iInter.mp z.property (n+1)⟩

private theorem unique_bit {z : Cylinder} {a b : Bool}
    (ha : z ∈ windows a) (hb : z ∈ windows b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (Set.disjoint_left.mp disjoint_windows ha hb).elim
  · exact (Set.disjoint_left.mp disjoint_windows hb ha).elim
  · rfl

private theorem coding :
    ∃ code : survivors → ℕ → Bool, Continuous code ∧ Function.Surjective code ∧
      ∀ (z : survivors) (n : ℕ), code (returnMap z) n = code z (n+1) := by
  have exists_bit (z : survivors) (n : ℕ) : ∃ b : Bool, G^[n] z.val ∈ windows b := by
    have h : G^[n] z.val ∈ windows false ∪ windows true := mem_iInter.mp z.property n
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose code hcode using exists_bit
  refine ⟨code, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro n
    have fiber (b : Bool) :
        (fun z : survivors => code z n) ⁻¹' {b} =
          (fun z : survivors => G^[n] z.val) ⁻¹' windows b := by
      ext z
      change code z n = b ↔ G^[n] z.val ∈ windows b
      constructor
      · intro h
        rw [← h]
        exact hcode z n
      · exact unique_bit (hcode z n)
    have closedFiber (b : Bool) : IsClosed ((fun z : survivors => code z n) ⁻¹' {b}) := by
      rw [fiber]
      exact (compact_windows b).isClosed.preimage
        ((continuous_G.iterate n).comp continuous_subtype_val)
    rw [continuous_bool_rng true]
    refine ⟨closedFiber true, ?_⟩
    rw [← isClosed_compl_iff, ← preimage_compl, Bool.compl_singleton]
    exact closedFiber false
  · intro s
    obtain ⟨z, hz⟩ := realize s
    have h : z ∈ survivors := by
      apply mem_iInter.mpr
      intro n
      have hn := hz n
      change G^[n] z ∈ windows false ∪ windows true
      cases e : s n
      · exact Or.inl (e ▸ hn)
      · exact Or.inr (e ▸ hn)
    refine ⟨⟨z, h⟩, ?_⟩
    funext n
    exact unique_bit (hcode ⟨z, h⟩ n) (hz n)
  · intro z n
    exact unique_bit (hcode (returnMap z) n) (hcode z (n+1))

end CylinderCoding

open CylinderCoding

theorem OMA.solution : type_of% @OMA.S_mo_397280_c2.main := by
  obtain ⟨code, hc, hs, hshift⟩ := coding
  exact ⟨continuous_T, survivors, returnMap, code, compact_survivors, fun _ => rfl,
    (continuous_G.comp continuous_subtype_val).subtype_mk _, hc, hs, hshift⟩
