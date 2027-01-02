import OMAStatements.S_mo_510553_c2
open OMA.S_mo_510553_c2
open MvPolynomial Filter Topology
noncomputable section

namespace QuadSearch
variable {n m b k : ℕ}

/- 临界点坐标是矩阵的特征值。 -/
private lemma partial_bound (p : Q n) (hp : p.totalDegree ≤ 4) (i : V n) :
    (pderiv i p).totalDegree ≤ 4 := by
  apply Finset.sup_le
  intro d hd
  have h : d + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_pderiv] at hd
    exact left_ne_zero_of_mul hd
  have H : (d + Finsupp.single i 1).degree ≤ 4 := (le_totalDegree h).trans hp
  rw [map_add, Finsupp.degree_single] at H
  change d.degree ≤ 4
  omega

private lemma base_row (z : V n → ℝ) (u : ℝ) (d : V n →₀ ℕ) (hd : ∀ i, d i < 5) :
    (∑ e : Mon n, (unitRow d e).eval u * eval z (monomial (powers e) 1)) =
      eval z (monomial d 1) := by
  let a : Mon n := fun i => ⟨d i, hd i⟩
  have ha : powers a = d := by ext i; simp [powers, a]
  rw [Finset.sum_eq_single a]
  · simp [unitRow, ha]
  · intro e _ h
    have he : powers e ≠ d := by
      intro he
      apply h
      funext i
      apply Fin.ext
      simpa [powers, a] using DFunLike.congr_fun he i
    simp [unitRow, he]
  · simp

private lemma reduce_row (p : Q n) (hp : p.totalDegree ≤ 4)
    (z : V n → ℝ) (u : ℝ) (hz : ∀ i, z i ^ 5 = -u * eval z (pderiv i p))
    (r : ℕ) (d : V n →₀ ℕ) (hd : d.degree ≤ r) :
    (∑ e : Mon n, (row p r d e).eval u * eval z (monomial (powers e) 1)) =
      eval z (monomial d 1) := by
  induction r generalizing d with
  | zero =>
    simp only [row]
    exact base_row z u d fun i => lt_of_le_of_lt ((Finsupp.le_degree i d).trans hd) (by decide)
  | succ r ih =>
    let s := Finset.univ.filter fun i => 5 ≤ d i
    by_cases h : s.Nonempty
    · let i := s.min' h
      let q := monomial (d - Finsupp.single i 5) 1 * pderiv i p
      have hi : Finsupp.single i 5 ≤ d :=
        Finsupp.single_le_iff.mpr (Finset.mem_filter.mp (s.min'_mem h)).2
      have he : d - Finsupp.single i 5 + Finsupp.single i 5 = d := tsub_add_cancel_of_le hi
      have ht := congrArg Finsupp.degree he
      rw [map_add, Finsupp.degree_single] at ht
      have hb : q.totalDegree ≤ r := by
        apply (totalDegree_mul _ _).trans
        apply (Nat.add_le_add (totalDegree_monomial_le _ _) (partial_bound p hp i)).trans
        change (d - Finsupp.single i 5).degree + 4 ≤ r
        omega
      have eqm : (monomial d 1 : Q n) = monomial (d - Finsupp.single i 5) 1 * X i ^ 5 := by
        rw [← monomial_add_single, he]
      have eqr (e : Mon n) : row p (r + 1) d e =
          -Polynomial.X * ∑ f ∈ q.support, Polynomial.C (coeff f q) * row p r f e := by
        rw [row]
        exact dif_pos h
      simp only [eqr, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_C, mul_assoc, Finset.sum_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hs : (∑ f ∈ q.support, ∑ e : Mon n,
          coeff f q * (Polynomial.eval u (row p r f e) * eval z (monomial (powers e) 1))) =
          eval z q := by
        rw [eval_eq z q]
        apply Finset.sum_congr rfl
        intro f hf
        rw [← Finset.mul_sum, ih f ((le_totalDegree hf).trans hb)]
        simp [eval_monomial, Finsupp.prod]
      rw [hs, eqm, map_mul, map_mul, map_pow, eval_X, hz]
      ring
    · have eqr (e : Mon n) : row p (r + 1) d e = unitRow d e := by
        rw [row]
        exact dif_neg h
      simp only [eqr]
      exact base_row z u d fun i => lt_of_not_ge fun hi =>
        h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private lemma characteristic (p : Q n) (hp : p.totalDegree ≤ 4)
    (z : V n → ℝ) (u : ℝ) (hz : ∀ i, z i ^ 5 = -u * eval z (pderiv i p))
    (j : V n) :
    (multMatrix p j).charpoly.evalEval u (z j) = 0 := by
  let v := fun d : Mon n => eval z (monomial (powers d) 1)
  rw [← Polynomial.map_evalRingHom_eval, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have h0 : powers (0 : Mon n) = 0 := by ext i; simp [powers]
    have he := congrFun hv (0 : Mon n)
    simp [v, h0, eval_monomial] at he
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply]
  funext d
  rw [Matrix.mulVec_diagonal]
  let D := powers d + Finsupp.single j 1
  have he := reduce_row p hp z u hz D.degree D le_rfl
  rw [show eval z (monomial D 1) = z j * v d by
    simp [D, monomial_add_single, v, mul_comm]] at he
  exact he.symm

section Poly
open Polynomial
private lemma swapped_coeff (p : Polynomial (Polynomial ℝ)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial a r =>
    induction r using Polynomial.induction_on' with
    | add r s hr hs => simp [hr, hs]
    | monomial b x =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases ha : a = j <;> by_cases hb : b = i <;> simp [Polynomial.coeff_monomial, ha, hb]

private lemma degree_bound (p : Q n) (j : V n) :
    (eliminant p j).natDegree ≤ Fintype.card (Mon n) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  unfold eliminant Polynomial.leadingCoeff
  rw [swapped_coeff, coeff_eq_zero_of_natDegree_lt (p := (multMatrix p j).charpoly) (by rwa [Matrix.charpoly_natDegree_eq_dim])]
  simp

private lemma root_ne (p : Q n) (j : V n) : eliminant p j ≠ 0 :=
  leadingCoeff_ne_zero.mpr (by
    intro h
    exact (Matrix.charpoly_monic (multMatrix p j)).ne_zero
      (Bivariate.swap.injective (h.trans (map_zero Bivariate.swap).symm)))

private lemma cont_pair (p : Polynomial (Polynomial ℝ)) :
    Continuous (fun w : ℝ × ℝ => p.evalEval w.1 w.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add]; exact hp.add hq
  | monomial a r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
    exact (r.continuous.comp continuous_fst).mul (continuous_snd.pow _)

private lemma specialize (p : Polynomial (Polynomial ℝ)) (u x : ℝ) (hu : 0 < u)
    (h : p.evalEval u x = 0) : (Bivariate.swap p).reverse.evalEval x u⁻¹ = 0 := by
  let _ := invertibleOfNonzero hu.ne'
  have hh := Bivariate.aevalAeval_swap (R := ℝ) x u p
  rw [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval, h] at hh
  have he := Polynomial.eval₂_reverse_eq_zero_iff (evalRingHom x) u (Bivariate.swap p)
  rw [Polynomial.eval₂_evalRingHom, invOf_eq_inv] at he
  exact he.mpr hh

end Poly


/- 六次正则项使次水平集有界，其偏导给出五次幂。 -/
private def reg (n : ℕ) : Q n := ∑ i, X i ^ 6

private lemma reg_eval (z : V n → ℝ) : eval z (reg n) = ∑ i, z i ^ 6 := by
  simp [reg]

private lemma reg_partial (i : V n) (z : V n → ℝ) :
    eval z (pderiv i (reg n)) = 6 * z i ^ 5 := by
  unfold reg
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj]
  · simp

private lemma line_deriv (p : Q n) (z : V n → ℝ) (i : V n) :
    HasDerivAt (fun t => eval (Function.update z i t) p) (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (z i) a
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [Pi.mul_def, mul_comm, add_comm] using hp.mul (hasDerivAt_id' (z i))
    · simpa [pderiv_X_of_ne h, Function.update_of_ne h, mul_comm] using hp.mul_const (z j)

private lemma stationary (p : Q n) (u : ℝ) (z : V n → ℝ)
    (h : IsLocalMin (fun y => eval y (reg n) + 6 * u * eval y p) z) (i : V n) :
    z i ^ 5 = -u * eval z (pderiv i p) := by
  have ht : Tendsto (fun t => Function.update z i t) (𝓝 (z i)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases e : j = i
    · subst j; simp only [Function.update_self]; exact tendsto_id
    · simp only [Function.update_of_ne e]; exact tendsto_const_nhds
  have hm : IsLocalMin (fun t => eval (Function.update z i t) (reg n) +
      6 * u * eval (Function.update z i t) p) (z i) := by
    unfold IsLocalMin IsMinFilter
    simpa using ht.eventually h
  have he := hm.hasDerivAt_eq_zero
    ((line_deriv (reg n) z i).add ((line_deriv p z i).const_mul (6 * u)))
  rw [reg_partial] at he
  linarith

private lemma lift_deg (a : Atom n) : (liftAtom a).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le ((totalDegree_rename_le _ _).trans a.deg)
  split
  · exact (totalDegree_pow _ 2).trans (by simp)
  · simp

private lemma piece_deg (g : Idx m k → Q n) (hg : ∀ i, (g i).totalDegree ≤ 2)
    (a : Idx m k → Bool) : (piece g a).totalDegree ≤ 4 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_pow _ _).trans
    have hl : (link n).totalDegree ≤ 2 := by
      apply (totalDegree_sub _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)
    exact Nat.mul_le_mul_left 2 hl
  · apply totalDegree_finsetSum_le
    intro i _
    split
    · exact (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hg i))
    · simp

private def loss (g : Idx m k → Q n) (z : V n → ℝ) : ℝ :=
  eval z (link n) ^ 2 + ∑ i, min (eval z (g i)) 0 ^ 2

private lemma loss_cont (g : Idx m k → Q n) : Continuous (loss g) := by
  unfold loss
  exact ((link n).continuous_eval.pow 2).add (continuous_finsetSum _ fun i _ =>
    ((g i).continuous_eval.min continuous_const).pow 2)

private lemma loss_nn (g : Idx m k → Q n) (z : V n → ℝ) : 0 ≤ loss g z :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma zero_loss (g : Idx m k → Q n) (z : V n → ℝ) :
    loss g z = 0 ↔ eval z (link n) = 0 ∧ ∀ i, 0 ≤ eval z (g i) := by
  unfold loss
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/- 在极小点处冻结活动集。等号处也取平方项，于是得到局部上界且在该点取等号。 -/
private lemma freeze (g : Idx m k → Q n) (z : V n → ℝ) (u : ℝ) (hu : 0 < u)
    (hm : ∀ y, eval z (reg n) + 6 * u * loss g z ≤ eval y (reg n) + 6 * u * loss g y) :
    ∃ a, ∀ i, z i ^ 5 = -u * eval z (pderiv i (piece g a)) := by
  let a := fun i => decide (eval z (g i) ≤ 0)
  have hz : eval z (piece g a) = loss g z := by
    simp only [piece, loss, map_add, map_pow, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : eval z (g i) ≤ 0
    · simp [a, hi]
    · simp [a, hi, min_eq_right (le_of_not_ge hi)]
  have hev : ∀ᶠ y in 𝓝 z, ∀ i, 0 < eval z (g i) → 0 < eval y (g i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < eval z (g i)
    · exact (((g i).continuous_eval.continuousAt).eventually (eventually_gt_nhds hi)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  refine ⟨a, stationary _ u z ?_⟩
  change ∀ᶠ y in 𝓝 z, eval z (reg n) + 6 * u * eval z (piece g a) ≤
    eval y (reg n) + 6 * u * eval y (piece g a)
  rw [hz]
  filter_upwards [hev] with y hy
  apply (hm y).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [loss, piece, map_add, map_sum, map_pow]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : eval z (g i) ≤ 0
  · simp only [a, decide_eq_true hi, ↓reduceIte, map_pow]
    rcases le_total (eval y (g i)) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; simpa using sq_nonneg (eval y (g i))
  · simp [a, hi, min_eq_right (hy i (lt_of_not_ge hi)).le]


private lemma reg_nn (z : V n → ℝ) : 0 ≤ eval z (reg n) := by
  rw [reg_eval]
  exact Finset.sum_nonneg fun _ _ => by positivity

private lemma reg_ball {z : V n → ℝ} {r : ℝ} (h : eval z (reg n) ≤ r) :
    z ∈ Metric.closedBall 0 (r + 1) := by
  have hr := (reg_nn z).trans h
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  by_cases hi : |z i| ≤ 1
  · linarith
  calc
    |z i| = |z i| ^ 1 := by simp
    _ ≤ |z i| ^ 6 := pow_le_pow_right₀ (le_of_not_ge hi) (by decide)
    _ = z i ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ eval z (reg n) := by
      rw [reg_eval]
      exact Finset.single_le_sum (f := fun j => z j ^ 6) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    _ ≤ _ := by linarith

private lemma minimize (g : Idx m k → Q n) (w : V n → ℝ) (hw : loss g w = 0)
    (u : ℝ) (hu : 0 < u) :
    ∃ z, z ∈ Metric.closedBall (0 : V n → ℝ) (eval w (reg n) + 1) ∧
      loss g z ≤ eval w (reg n) * u⁻¹ ∧
      ∃ a, ∀ i, z i ^ 5 = -u * eval z (pderiv i (piece g a)) := by
  let f := fun z => eval z (reg n) + 6 * u * loss g z
  have hc : Continuous f := (reg n).continuous_eval.add (continuous_const.mul (loss_cont g))
  have fw : f w = eval w (reg n) := by simp [f, hw]
  have sub : {z | f z ≤ f w} ⊆ Metric.closedBall 0 (eval w (reg n) + 1) := by
    intro z hz
    change f z ≤ f w at hz
    rw [fw] at hz
    exact reg_ball (le_trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (loss_nn g z))) hz)
  obtain ⟨z, hz⟩ := hc.exists_forall_le_of_isBounded w (Metric.isBounded_closedBall.subset sub)
  refine ⟨z, sub (hz w), ?_, freeze g z u hu hz⟩
  rw [le_mul_inv_iff₀ hu]
  have h := hz w
  rw [fw] at h
  unfold f at h
  linarith [reg_nn z, mul_nonneg hu.le (loss_nn g z)]

/- 同一活动集沿收敛子列频繁出现。把特征方程按 u 反转，再令 1/u 趋于零。 -/
private lemma capture (g : Idx m k → Q n) (hg : ∀ i, (g i).totalDegree ≤ 2)
    (w : V n → ℝ) (hw : loss g w = 0) :
    ∃ z : V n → ℝ, loss g z = 0 ∧ ∃ a, z ∘ orig ∈ grid (piece g a) := by
  let u := fun l : ℕ => (l : ℝ) + 1
  have hu (l : ℕ) : 0 < u l := by unfold u; positivity
  have ht : Tendsto (fun l => (u l)⁻¹) atTop (𝓝 0) := by
    simpa [u, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose y hy hy' ha using fun l => minimize g w hw (u l) (hu l)
  obtain ⟨z, _, φ, hφ, hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hy
  have ht' := ht.comp hφ.tendsto_atTop
  have hl : loss g z = 0 := by
    have hle := le_of_tendsto_of_tendsto ((loss_cont g).continuousAt.tendsto.comp hz)
      (tendsto_const_nhds.mul ht' (a := eval w (reg n)))
      (Eventually.of_forall fun l => hy' (φ l))
    rw [mul_zero] at hle
    exact le_antisymm hle (loss_nn g _)
  obtain ⟨a, hfreq⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp
    (Eventually.of_forall (fun l => ha (φ l))).frequently
  refine ⟨z, hl, a, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  let p := piece g a
  let P := Polynomial.Bivariate.swap (multMatrix p (orig j)).charpoly
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (root_ne _ _)]
  have he : P.reverse.evalEval (z (orig j)) 0 = 0 := by
    have hj := (tendsto_pi_nhds.mp hz (orig j)).prodMk_nhds ht'
    have hlim := (cont_pair P.reverse).continuousAt.tendsto.comp hj
    apply (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto _ hlim
    exact hfreq.mono fun l h => specialize _ _ _ (hu (φ l))
      (characteristic p (piece_deg g hg a) _ _ h (orig j))
  rw [Polynomial.evalEval, map_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero_reverse] at he
  exact he


/- 对同一分支里的所有严格约束选取统一的正裕量，故只需增加两个坐标。 -/
private def extend (x : Fin n → ℝ) (t : ℝ) : V n → ℝ :=
  fun v => Option.elim v t (fun o => Option.elim o t⁻¹ x)

private lemma lifted (a : Atom n) (z : V n → ℝ) :
    0 ≤ eval z (liftAtom a) ↔
      (if a.strict then z (margin n) ^ 2 else 0) ≤ eval (z ∘ orig) a.q := by
  cases h : a.strict <;> simp [liftAtom, h, eval_rename, sub_nonneg]

private lemma realize (A : Input n m b k) (d : Fin m → Fin b) (x : Fin n → ℝ)
    (hx : ∀ i l, (A i (d i) l).holds x) : ∃ w, loss (branch A d) w = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ eval (extend x t) (branch A d i) := by
    apply eventually_all.mpr
    rintro ⟨i,l⟩
    let a := A i (d i) l
    have h : a.holds x := hx i l
    change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ eval (extend x t) (liftAtom a)
    simp only [lifted]
    change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (if a.strict then t ^ 2 else 0) ≤ eval x a.q
    unfold Atom.holds at h
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi (0 : ℝ)) (tendsto_id.pow 2 : Tendsto (fun t : ℝ => t ^ 2)
            (𝓝 0) (𝓝 ((0 : ℝ) ^ 2))))
      exact (ht.eventually (eventually_lt_nhds h)).mono fun _ ht' => ht'.le
    · rename_i ha
      simp [ha, h]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hit⟩ := (hpos.and he).exists
  refine ⟨extend x t, (zero_loss _ _).mpr ⟨?_, hit⟩⟩
  simp only [link, map_sub, map_mul, eval_X, map_one]
  exact sub_eq_zero.mpr (mul_inv_cancel₀ ht.ne')

private lemma project (A : Input n m b k) (d : Fin m → Fin b) (z : V n → ℝ)
    (hz : loss (branch A d) z = 0) :
    ∀ i, ∃ j, ∀ l, (A i j l).holds (z ∘ orig) := by
  obtain ⟨hl, hi⟩ := (zero_loss _ _).mp hz
  simp only [link, map_sub, map_mul, eval_X, map_one, sub_eq_zero] at hl
  have hn : z (margin n) ≠ 0 := left_ne_zero_of_mul_eq_one hl
  intro i
  refine ⟨d i, fun l => ?_⟩
  have h := (lifted (A i (d i) l) z).mp (hi (i,l))
  unfold Atom.holds
  split
  · rename_i e
    rw [if_pos e] at h
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hn) h
  · rename_i e
    rwa [if_neg e] at h

private lemma complete_search (A : Input n m b k) (h : (⋂ i, region A i).Nonempty) :
    (solve A).Nonempty := by
  obtain ⟨x, hx⟩ := h
  rw [Set.mem_iInter] at hx
  change ∀ i, ∃ j, ∀ l, (A i j l).holds x at hx
  choose d hd using hx
  obtain ⟨w, hw⟩ := realize A d x hd
  obtain ⟨z, hz, a, ha⟩ := capture (branch A d) (fun _ => lift_deg _) w hw
  refine ⟨z ∘ orig, Finset.mem_filter.mpr ⟨?_, project A d z hz⟩⟩
  exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ha⟩⟩

private lemma matrix_size (n : ℕ) : Fintype.card (Mon n) = 5 ^ (n + 2) := by
  change Fintype.card (Option (Option (Fin n)) → Fin 5) = _
  simp

private lemma grid_bound (p : Q n) : (grid p).card ≤ Fintype.card (Mon n) ^ n := by
  rw [grid, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Fin n, Fintype.card (Mon n) := by
      apply Finset.prod_le_prod'
      intro j _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (degree_bound p (orig j)))
    _ = _ := by simp

private lemma count (A : Input n m b k) :
    (candidates A).card ≤ b ^ m * 2 ^ (m * k) * (5 ^ (n + 2)) ^ n := by
  let M := Fintype.card (Mon n) ^ n
  have hb (d : Fin m → Fin b) :
      (Finset.univ.biUnion fun a : Idx m k → Bool => grid (piece (branch A d) a)).card ≤
        2 ^ (m * k) * M := by
    apply (Finset.card_biUnion_le_card_mul _ _ M (fun _ _ => grid_bound _)).trans
    simp [Idx]
  apply (Finset.card_biUnion_le_card_mul _ _ _ (fun d _ => hb d)).trans
  unfold M
  rw [matrix_size]
  simp [mul_assoc]

end QuadSearch

theorem OMA.solution : type_of% @OMA.S_mo_510553_c2.main := by
  intro n m b k A
  have hs : ∀ x ∈ solve A, x ∈ ⋂ i, region A i := by
    intro x hx
    exact Set.mem_iInter.mpr (Finset.mem_filter.mp hx).2
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨x, hs x hx⟩, QuadSearch.complete_search A⟩, hs, ?_, QuadSearch.count A⟩
  intro d a j
  exact ⟨QuadSearch.root_ne _ _, (QuadSearch.degree_bound _ _).trans_eq (QuadSearch.matrix_size n)⟩

end

