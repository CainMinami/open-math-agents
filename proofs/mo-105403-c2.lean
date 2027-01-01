import OMAStatements.S_mo_105403_c2

open Finset Filter Topology OMA.S_mo_105403_c2

noncomputable section

variable {n k : ℕ}

private theorem grouped {m : ℕ} (p : Fin m → Fin n → ℝ)
    (hp : ∀ i, isLaw (p i)) (g : (Fin m → Fin n) → Fin n → ℕ)
    (hg : ∀ f, ∑ j, g f j = k) :
    isLaw (fun q : Buffers n k =>
      ∑ f : Fin m → Fin n, if g f = q.val then ∏ i, p i (f i) else 0) := by
  classical
  constructor
  · intro q
    apply sum_nonneg
    intro f _
    split
    · exact prod_nonneg fun i _ => (hp i).1 _
    · exact le_rfl
  · rw [sum_comm]
    calc
      _ = ∑ f : Fin m → Fin n, ∏ i, p i (f i) := by
        refine sum_congr rfl fun f _ => ?_
        let r : Buffers n k := ⟨g f, hg f⟩
        have he : ∀ q : Buffers n k, g f = q.val ↔ r = q :=
          fun q => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp_rw [he]
        simp
      _ = 1 := by
        rw [← Fintype.prod_sum]
        simp [fun i => (hp i).2]

private theorem stochastic (P : Fin n → Fin n → ℝ) (hp : ∀ i, isLaw (P i))
    (q : Buffers n k) : isLaw (kernel P q) := by
  apply grouped P hp (update q)
  intro f
  unfold update
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ)]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun i _ => show q.val i - 1 + min (q.val i) 1 = q.val i by omega).trans q.property

variable {α : Type} [Fintype α]

private def step (K : α → α → ℝ) : Module.End ℝ (α → ℝ) where
  toFun x j := ∑ i, x i * K i j
  map_add' x y := by ext j; simp [add_mul, sum_add_distrib]
  map_smul' c x := by ext j; simp [mul_sum, mul_assoc]

private theorem evolve (K : α → α → ℝ) (hK : ∀ i, isLaw (K i))
    (x : α → ℝ) (hx : isLaw x) : isLaw (step K x) := by
  constructor
  · intro j
    exact sum_nonneg fun i _ => mul_nonneg (hx.1 i) ((hK i).1 j)
  · change (∑ j, ∑ i, x i * K i j) = 1
    rw [sum_comm]
    simp_rw [← mul_sum, fun i => (hK i).2, mul_one]
    exact hx.2

private theorem bound (K : α → α → ℝ) (hK : ∀ i, isLaw (K i))
    (w : α → ℝ) (t : ℕ) : ∑ j, |(step K)^[t] w j| ≤ ∑ j, |w j| := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    let x := (step K)^[t] w
    change ∑ j, |∑ i, x i * K i j| ≤ ∑ j, |x j|
    refine le_trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _) ?_
    rw [sum_comm]
    simp_rw [abs_mul, fun i j => abs_of_nonneg ((hK i).1 j), ← mul_sum,
      fun i => (hK i).2, mul_one]
    exact le_rfl

private theorem vanishes (K : α → α → ℝ) (hK : ∀ i, isLaw (K i))
    (w : α → ℝ) (j : α) :
    Tendsto (fun t : ℕ => (step K)^[t] w j / (t : ℝ)) atTop (𝓝 0) := by
  let C := ∑ i, |w i|
  have hb (t : ℕ) : |(step K)^[t] w j| ≤ C :=
    (single_le_sum (f := fun i => |(step K)^[t] w i|) (fun i _ => abs_nonneg _) (mem_univ j)).trans
      (bound K hK w t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := -C) |>.div_atTop tendsto_natCast_atTop_atTop)
    (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop)
    (fun t => div_le_div_of_nonneg_right (abs_le.mp (hb t)).1 (by positivity))
    (fun t => div_le_div_of_nonneg_right (abs_le.mp (hb t)).2 (by positivity))

private theorem average (K : α → α → ℝ) (hK : ∀ i, isLaw (K i))
    (x y w : α → ℝ) (hy : step K y = y) (hw : x - y = w - step K w) (j : α) :
    Tendsto (fun N : ℕ => (∑ t ∈ range N, (step K)^[t] x j) / (N : ℝ))
      atTop (𝓝 (y j)) := by
  have orbit (t : ℕ) :
      (step K)^[t] x = y + ((step K)^[t] w - (step K)^[t+1] w) := by
    induction t with
    | zero => simpa [add_comm] using (sub_eq_iff_eq_add.mp hw)
    | succ t ih =>
      rw [Function.iterate_succ_apply' _ _ x, ih, map_add, map_sub, hy,
          Function.iterate_succ_apply' _ (t+1) w, Function.iterate_succ_apply' _ t w]
  have h := (tendsto_const_nhds (x := y j)).add
    ((tendsto_const_nhds (x := w j) |>.div_atTop tendsto_natCast_atTop_atTop).sub
      (vanishes K hK w j))
  rw [sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp only [orbit, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, sum_range_sub' (fun t => (step K)^[t] w j), Function.iterate_zero_apply]
  field_simp

private theorem decompose (K : α → α → ℝ) (hK : ∀ i, isLaw (K i))
    (x : α → ℝ) : ∃ y w, step K y = y ∧ x - y = w - step K w := by
  let D : Module.End ℝ (α → ℝ) := 1 - step K
  have fixed (v : α → ℝ) (hv : v ∈ D.ker) : step K v = v :=
    (sub_eq_zero.mp (show v - step K v = 0 from hv)).symm
  have hd : D.range ⊓ D.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨w, hw⟩ := hv.1
    have h := fixed v hv.2
    change v = 0
    funext j
    exact tendsto_nhds_unique
      (average K hK v v 0 h (by simp) j)
      (average K hK v 0 w (map_zero _) (by rw [sub_zero]; exact hw.symm) j)
  have ht : D.range ⊔ D.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq D.range D.ker
    rw [hd, D.finrank_range_add_finrank_ker] at h
    simpa using h
  obtain ⟨z, ⟨w, rfl⟩, y, hy, hz⟩ := Submodule.mem_sup.mp
    (show x ∈ D.range ⊔ D.ker by rw [ht]; trivial)
  exact ⟨y, w, fixed y hy, sub_eq_iff_eq_add.mpr hz.symm⟩

private theorem limitLaw (K : α → α → ℝ) (x y : α → ℝ)
    (ht : ∀ t : ℕ, isLaw ((step K)^[t] x))
    (hl : ∀ j, Tendsto (fun N : ℕ => (∑ t ∈ range N, (step K)^[t] x j) / (N : ℝ))
      atTop (𝓝 (y j))) : isLaw y := by
  constructor
  · intro j
    exact ge_of_tendsto (hl j) (Eventually.of_forall fun N =>
      div_nonneg (sum_nonneg fun t _ => (ht t).1 j) (by positivity))
  · apply tendsto_nhds_unique (tendsto_finsetSum univ (fun j _ => hl j))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by positivity
    rw [← sum_div, sum_comm]
    simp [fun t => (ht t).2, hn]

theorem OMA.solution : type_of% @OMA.S_mo_105403_c2.main := by
  intro n k P π hP hπ _hstationary
  let K : Buffers n k → Buffers n k → ℝ := kernel P
  let x := initial k π
  have hk : ∀ i, isLaw (K i) := stochastic P hP
  have hx : isLaw x := by
    apply grouped (fun _ : Fin k => π) (fun _ => hπ)
      (fun f j => ∑ i, if f i = j then 1 else 0)
    intro f
    rw [sum_comm]
    simp
  have ht : ∀ t : ℕ, isLaw ((step K)^[t] x) := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact evolve K hk _ ih
  obtain ⟨y, w, hy, hw⟩ := decompose K hk x
  have hl := average K hk x y w hy hw
  refine ⟨hk, ht, y, limitLaw K x y ht hl, hy, ?_, hl⟩
  intro ν hν
  constructor
  · rintro rfl
    exact ⟨w, hw⟩
  · rintro ⟨u, hu⟩
    funext j
    exact tendsto_nhds_unique (average K hk x ν u hν hu j) (hl j)

end
