import OMAStatements.S_mo_341331_c2

section

open Finset MvPolynomial Filter
open OMA.S_mo_341331_c2

variable {d n : ℕ}

abbrev GridPoly (d : ℕ) := MvPolynomial (Fin d) ℝ

/- 若每个坐标的 M 次幂都可用总次数小于 M 的多项式代替，
   逐次降次可知所有函数都由各坐标指数小于 M 的单项式张成。 -/
lemma grid_count (T : Finset (Fin d → ℝ)) (M : ℕ) (q : Fin d → GridPoly d)
    (hdeg : ∀ i, (q i).totalDegree < M)
    (heq : ∀ x ∈ T, ∀ i, x i ^ M = eval x (q i)) :
    T.card ≤ M ^ d := by
  classical
  let V := Submodule.span ℝ (Set.range fun (e : Fin d → Fin M) (x : T) => ∏ i, x.val i ^ (e i).val)
  have red (m : Fin d →₀ ℕ) : (fun x : T => ∏ i, x.val i ^ m i) ∈ V := by
    induction m using (measure Finsupp.degree).wf.induction with
    | h m ih =>
      by_cases small : ∀ i, m i < M
      · exact Submodule.subset_span ⟨fun i => ⟨m i, small i⟩, rfl⟩
      push Not at small
      obtain ⟨i, hi⟩ := small
      obtain ⟨u, rfl⟩ : ∃ u, m = u + .single i M :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm⟩
      convert sum_mem fun v (hv : v ∈ (q i).support) => V.smul_mem ((q i).coeff v) (ih (u + v)
        (show (u + v).degree < (u + .single i M).degree by
          rw [map_add, map_add, Finsupp.degree_single]
          exact Nat.add_lt_add_left (((q i).le_totalDegree hv).trans_lt (hdeg i)) _)) using 1
      ext x
      have e : ∏ j, x.val j ^ Finsupp.single i M j = x.val i ^ M := by
        simp [Finsupp.single_apply, pow_ite]
      simp [pow_add, prod_mul_distrib, e, heq _ x.2 i, eval_eq', mul_sum, mul_left_comm]
  have htop : V = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun g => ?_
    have := fun x : T => RingHom.ker_isMaximal_of_surjective (eval x.val) fun a => ⟨C a, eval_C a⟩
    -- 中国剩余定理给出插值多项式
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun x : T => RingHom.ker (eval x.val))
      (fun x y h => Ideal.isCoprime_of_isMaximal fun e => h <| Subtype.ext <| funext fun i => .symm <| by
        have := (SetLike.ext_iff.mp e (X i - C (x.val i))).mp (by simp)
        simpa [sub_eq_zero] using this)
      fun x => C (g x)
    convert sum_mem fun m (_ : m ∈ r.support) => V.smul_mem (r.coeff m) (red m)
    ext x
    have e : eval x.val r = g x := by simpa [sub_eq_zero] using hr x
    simp [← e, eval_eq']
  simpa [Module.finrank_pi, Fintype.card_fun] using finrank_le_of_span_eq_top htop

/- 在方程中逐个加入可选的端点 a，即将左边与右边之差乘以 Xᵢ - a。 -/
lemma grid_add (i : Fin d) (q : GridPoly d) {m : ℕ} (hq : q.totalDegree < m)
    (S : Finset ℝ) : ∃ r : GridPoly d, r.totalDegree < S.card + m ∧
      ∀ x : Fin d → ℝ, x i ^ (S.card + m) - eval x r =
        (∏ a ∈ S, (x i - a)) * (x i ^ m - eval x q) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨q, by simpa, by simp⟩
  | insert a S ha ih =>
    obtain ⟨r, hr, he⟩ := ih
    rw [card_insert_of_notMem ha, Nat.add_right_comm]
    refine ⟨(X i - C a) * r + C a * X i ^ (S.card + m), ?_, fun x => ?_⟩
    · refine (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_mul _ _).trans_lt ?_)
        ((totalDegree_mul _ _).trans_lt ?_))
      · have := (totalDegree_sub_C_le (X i) a).trans_eq (totalDegree_X i)
        omega
      · rw [totalDegree_C, totalDegree_X_pow]; omega
    · rw [prod_insert ha, mul_assoc, ← he]
      simp only [map_add, map_mul, map_sub, map_pow, eval_C, eval_X, pow_succ]
      ring

/- 偏导数的形式计算与沿坐标直线的实导数一致。 -/
lemma grid_coord_deriv (p : GridPoly d) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => eval (Function.update x i t) p)
      (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x i) a
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    have e : eval x (pderiv i (X j)) = (Pi.single i 1 : Fin d → ℝ) j := by
      simp [pderiv_X, Pi.single_apply, apply_ite, eq_comm]
    simpa only [pderiv_mul, map_mul, map_add, eval_X, Function.update_eq_self, Pi.mul_apply, e]
      using! hp.mul (hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j)

noncomputable def gridPerturb (d m : ℕ) : GridPoly d :=
  C (m + 1 : ℝ)⁻¹ * ∑ j, X j ^ (m + 1)

noncomputable def gridLevels (n : ℕ) : Finset ℝ :=
  (range (n + 1)).image (fun k : ℕ => (k : ℝ) + 1)

/- 微扰后的极小点：每个坐标要么在网格上，要么满足偏导数方程。 -/
lemma grid_critical {m : ℕ} {f : Fin d → Fin n} {x : Fin d → ℝ} (hx : x ∈ cube f)
    (r : GridPoly d) (hmin : IsMinOn (fun y => eval y (r + gridPerturb d m)) (cube f) x)
    (i : Fin d) : x i ∈ gridLevels n ∨ x i ^ m = eval x (-(pderiv i r)) := by
  by_cases hl : x i = corner f i
  · exact .inl <| mem_image.mpr ⟨f i, mem_range_succ_iff.mpr (f i).2.le, hl.symm⟩
  by_cases hu : x i = corner f i + 1
  · exact .inl <| mem_image.mpr ⟨f i + 1, mem_range_succ_iff.mpr (f i).2, by simp [hu, corner]⟩
  have h : IsLocalMin (fun t => eval (Function.update x i t) (r + gridPerturb d m)) (x i) := by
    filter_upwards [Icc_mem_nhds ((hx.1 i).lt_of_ne' hl) ((hx.2 i).lt_of_ne hu)] with t ht
    simpa using hmin ⟨le_update_iff.mpr ⟨ht.1, fun j _ => hx.1 j⟩,
      update_le_iff.mpr ⟨ht.2, fun j _ => hx.2 j⟩⟩
  have := h.hasDerivAt_eq_zero (grid_coord_deriv _ x i)
  simp [gridPerturb, pderiv_X, Pi.single_apply, Nat.cast_add_one_ne_zero] at this
  exact .inr <| by rw [map_neg]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_341331_c2.main := by
  intro d n Δ hd
  classical
  refine ⟨?_, fun p hp hdeg => ?_, ?_⟩
  · rw [hits, filter_true_of_mem]
    · simp
    exact fun f _ => ⟨corner f, ⟨le_rfl, fun i => by simp⟩, map_zero _⟩
  /- 上界：对每个命中的立方体取同一微扰多项式的极小点，连同非零顶点一起计数。 -/
  · refine le_min (by simpa using card_le_univ (hits p n)) ?_
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
    · obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)⟩
      rw [Ne, C_eq_zero] at hp
      simp [hits, hp]
    have hm : 0 < 2 * Δ := by omega
    let V := Fintype.piFinset fun _ : Fin d => gridLevels n
    let W := V.filter (fun v => ¬eval v p = 0)
    let b := gridPerturb d (2 * Δ)
    obtain ⟨A, ha⟩ : ∃ A : ℝ, ∀ f ∈ hits p n, ∀ v ∈ W, ∃ y ∈ cube f,
        eval y (C A * p ^ 2 + b) < eval v (C A * p ^ 2 + b) :=
      Eventually.exists (f := atTop) <| (eventually_all_finset _).2 fun f hf =>
        (eventually_all_finset _).2 fun v hv => by
          obtain ⟨y, hy, hz⟩ := (mem_filter.mp hf).2
          filter_upwards [((tendsto_id.atTop_mul_const (sq_pos_of_ne_zero (mem_filter.mp hv).2)).atTop_add
            (tendsto_const_nhds (x := eval v b))).eventually_gt_atTop (eval y b)] with A hA
          exact ⟨y, hy, by simpa [hz] using hA⟩
    let r := C A * p ^ 2
    have hr : r.totalDegree ≤ 2 * Δ := by
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_pow p 2
      rw [totalDegree_C]; omega
    choose y hy hmin using fun f : hits p n =>
      let ⟨z, hz, _⟩ := (mem_filter.mp f.2).2
      (isCompact_Icc : IsCompact (cube f.1)).exists_isMinOn ⟨z, hz⟩
        (continuous_eval (r + b)).continuousOn
    have hdis : Disjoint (univ.image y) W := by
      refine Finset.disjoint_left.mpr fun x hx hw => ?_
      obtain ⟨f, _, rfl⟩ := mem_image.mp hx
      obtain ⟨z, hz, hlt⟩ := ha f.1 f.2 _ hw
      exact not_lt_of_ge (hmin f hz) hlt
    have hq (i : Fin d) : (-(pderiv i r)).totalDegree < 2 * Δ := by
      rw [totalDegree_neg]
      refine (Finset.sup_lt_iff hm).mpr fun u hu => ?_
      rw [mem_support_iff, coeff_pderiv] at hu
      have := (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hu))).trans hr
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at this
      exact this
    choose q hq' heq using fun i => grid_add i _ (hq i) (gridLevels n)
    have count : (univ.image y).card + W.card ≤ ((gridLevels n).card + 2 * Δ) ^ d := by
      rw [← card_union_of_disjoint hdis]
      refine grid_count _ _ q hq' fun x hx i =>
        sub_eq_zero.mp <| (heq i x).trans <| mul_eq_zero.mpr ?_
      rcases mem_union.mp hx with h | h
      · obtain ⟨f, _, rfl⟩ := mem_image.mp h
        exact (grid_critical (hy f) r (hmin f) i).imp (prod_eq_zero · (sub_self _)) sub_eq_zero.mpr
      · exact .inl (prod_eq_zero (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i) (sub_self _))
    have hc : (gridLevels n).card = n + 1 := by
      rw [gridLevels, card_image_of_injective _ fun a b h => by simpa using h, card_range]
    rw [hc] at count
    have split : (V.filter (fun v => eval v p = 0)).card + W.card = V.card :=
      card_filter_add_card_filter_not _
    have hV : V.card = (n + 1) ^ d := by simp [V, hc]
    have hz : (V.filter (fun v => eval v p = 0)).card ≤ Δ * (n + 1) ^ (d - 1) := by
      have z := schwartz_zippel_totalDegree hp (gridLevels n)
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity), ← pow_sub_one_mul hd.ne',
        ← mul_assoc] at z
      norm_cast at z
      exact (Nat.le_of_mul_le_mul_right z n.succ_pos).trans (Nat.mul_le_mul_right _ hdeg)
    refine (?_ : (hits p n).card ≤ 2 ^ d * (univ.image y).card).trans
      (Nat.mul_le_mul_left _ (by omega))
    -- 固定各坐标的奇偶性后，两个不同的立方体不能包含同一点。
    simpa using card_le_mul_card_image univ (f := y) (2 ^ d) fun z _ => by
      refine (card_le_card_of_injOn (t := univ) (fun f i => Fin.ofNat 2 (f.1 i))
        (fun _ _ => mem_univ _) fun f hf g hg e => ?_).trans (by simp)
      have hf' := (mem_filter.mp hf).2 ▸ hy f
      have hg' := (mem_filter.mp hg).2 ▸ hy g
      refine Subtype.ext (funext fun i => Fin.ext ?_)
      have h1 := (hf'.1 i).trans (hg'.2 i)
      have h2 := (hg'.1 i).trans (hf'.2 i)
      have h3 := Fin.val_eq_of_eq (congrFun e i)
      simp only [corner] at h1 h2
      norm_cast at h1 h2
      simp at h3
      omega
  /- 下界：平行超平面 Xᵢ = 2, 4, …, 2Δ。 -/
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    refine ⟨∏ k ∈ range Δ, (X 0 - C (2 * k + 2 : ℝ)), prod_ne_zero_iff.mpr fun k _ h => ?_,
      (totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · have := congrArg (eval 0) h
      simp at this
      linarith [k.cast_nonneg (α := ℝ)]
    · exact (sum_le_card_nsmul _ _ 1 fun k _ =>
        (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)).trans (by simp)
    have hcard : (Fintype.piFinset (Fin.cons (univ.filter fun j : Fin n => j.val < 2 * Δ)
        fun _ => univ : Fin (e + 1) → Finset (Fin n))).card = min n (2 * Δ) * n ^ e := by
      simp [Fin.prod_univ_succ, Fin.card_filter_val_lt]
    refine hcard.ge.trans (card_le_card fun f hf => ?_)
    have hfi : (f 0).val < 2 * Δ := by simpa using Fintype.mem_piFinset.mp hf 0
    obtain ⟨k, hk⟩ : ∃ k, k = (f 0).val / 2 := ⟨_, rfl⟩
    have h1 : corner f 0 ≤ 2 * k + 2 := by simp only [corner]; norm_cast; omega
    have h2 : (2 * k + 2 : ℝ) ≤ corner f 0 + 1 := by simp only [corner]; norm_cast; omega
    refine mem_filter.mpr ⟨mem_univ _, Function.update (corner f) 0 (2 * k + 2),
      ⟨le_update_iff.mpr ⟨h1, fun _ _ => le_rfl⟩, update_le_iff.mpr ⟨h2, fun _ _ => by simp⟩⟩, ?_⟩
    rw [map_prod]
    exact prod_eq_zero (mem_range.mpr (by omega : k < Δ)) (by simp)

end
