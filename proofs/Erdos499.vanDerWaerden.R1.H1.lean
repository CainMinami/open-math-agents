import OMAReductions.R_Erdos499_vanDerWaerden_R1

-- Step Erdos499.vanDerWaerden.R1.H1: hypothesis H1 of reduction Erdos499.vanDerWaerden.R1
-- Credit: @LordMike
-- H1 := for nonnegative vectors v, w and a nonnegative matrix C, the permanent of the matrix whose
-- first k columns are v + t w and whose other columns are those of C is, as a function of t, of the
-- form a * prod (t + r i) with a >= 0, at most k factors and all r i >= 0 (Gurvits; Laurent-Schrijver).
-- Proof idea: for strictly positive data, the permanent with k columns equal to a complex vector u
-- does not vanish when all entries of u lie in an open half plane containing the positive reals
-- (downward induction on k from n; the step is the Gauss-Lucas theorem applied to the polynomial
-- s -> perm with k+1 columns u + s c, whose derivative at 0 is (k+1) times the permanent at level k
-- by symmetry under column swaps, and whose top coefficient is a permanent of the same kind). Hence
-- the polynomial t -> perm has only real nonpositive complex roots.
-- The nonnegative case follows by a limit: the factored form gives a uniform lower bound
-- |p(t)| >= delta^k * |p(s)| for t off the nonpositive real axis and |s| <= 1, a closed condition.

section

open Matrix Finset Polynomial

namespace OMA

variable {n : ℕ}

/-- The matrix whose columns of index below `k` all equal `u`, the others being those of `D`. -/
def colMat {R : Type} (k : ℕ) (u : Fin n → R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (j : ℕ) < k then u i else D i j

/-- The permanent with `k` columns equal to `u + X c`, the other columns being those of `D`. -/
noncomputable def q (k : ℕ) (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  (colMat k (fun i => C (u i) + X * C (c i)) (D.map C)).permanent

lemma eval_q (k : ℕ) (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    eval s (q k u c D) = (colMat k (fun i => u i + c i * s) D).permanent := by
  simp [q, colMat, permanent, eval_finsetSum, eval_prod, apply_ite (eval s)]

lemma natDegree_q (k : ℕ) (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    (q k u c D).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_prod_le _ _).trans <|
    (sum_le_sum (g := fun j : Fin n => if (j : ℕ) < k then 1 else 0) fun j _ => by
      simp only [colMat, of_apply, map_apply]; split_ifs <;> compute_degree).trans <| by
    simp [Fin.card_filter_val_lt]

/-- Top coefficient. -/
lemma coeff_q (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : k ≤ n) :
    (q k u c D).coeff k = (colMat k c D).permanent := by
  simp only [q, colMat, permanent, finsetSum_coeff, of_apply, map_apply, prod_ite,
    ← map_prod C, coeff_mul_C]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  have := coeff_prod_of_natDegree_le (s := univ.filter fun x : Fin n => (x : ℕ) < k)
    (fun x => C (u (σ x)) + X * C (c (σ x))) 1 fun _ _ => by compute_degree
  rw [Fin.card_filter_val_lt, min_eq_right hk, mul_one] at this
  simpa using this

/-- Derivative at `0` of the permanent along a line in the repeated column. -/
lemma deriv_q (u : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (K : Fin n)
    (hK : (K : ℕ) = k) :
    eval 0 (derivative (q (k + 1) u (D · K) D)) = (k + 1) * (colMat k u D).permanent := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ[X], eval 0 (derivative M.permanent)
      = ∑ l, ((M.map (eval 0)).updateCol l fun i => eval 0 (derivative (M i l))).permanent := by
    intro M
    simp only [permanent, derivative_sum, derivative_prod_finset, eval_finsetSum, eval_mul,
      eval_prod]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun σ _ => ?_
    rw [← prod_erase_mul univ _ (mem_univ l), updateCol_self]
    exact congr_arg (· * _) (prod_congr rfl fun j hj =>
      (updateCol_ne (M := M.map (eval 0)) (ne_of_mem_erase hj)).symm)
  have e : (colMat (k + 1) (fun i => C (u i) + X * C (D i K)) (D.map C)).map (eval 0)
      = colMat (k + 1) u D := by
    ext; simp [colMat, apply_ite (eval (0 : ℂ))]
  have h : ∀ l : Fin n, ((colMat (k + 1) u D).updateCol l fun i => eval 0 (derivative
        (colMat (k + 1) (fun i => C (u i) + X * C (D i K)) (D.map C) i l))).permanent
      = if (l : ℕ) < k + 1 then (colMat k u D).permanent else 0 := by
    intro l
    split_ifs with hl
    · rw [← permanent_permute_rows (Equiv.swap l K) (colMat k u D)]
      congr 1
      ext i j
      by_cases hj : j = l
      · simp [hj, Nat.le_of_lt_succ hl, colMat, hK]
      by_cases hjK : j = K
      · rw [hjK] at hj ⊢
        have := Fin.val_ne_of_ne hj
        have : (l : ℕ) < k := by omega
        simp [hj, colMat, hK, this]
      · have := Fin.val_ne_of_ne hjK
        simp [hj, colMat, Equiv.swap_apply_of_ne_of_ne hj hjK,
          show (j : ℕ) ≤ k ↔ (j : ℕ) < k by omega]
    · exact sum_eq_zero fun σ _ => prod_eq_zero (mem_univ l) (by simp [colMat, show ¬ (l : ℕ) ≤ k by omega])
  simp only [q, key, e, h]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, Fin.card_filter_val_lt,
    min_eq_right (by omega), nsmul_eq_mul, Nat.cast_add_one]

/-- Stability: the permanent with `k` columns equal to `u` and the other columns positive does not
vanish when all entries of `u` lie in an open half plane containing the positive reals. -/
lemma stab (lam : ℂ) (hlam : 0 < lam.re) (Dr : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 < Dr i j) (k : ℕ) (u : Fin n → ℂ) (hu : ∀ i, 0 < (lam * u i).re) :
    (colMat k u (Dr.map Complex.ofReal)).permanent ≠ 0 := by
  induction h : n - k generalizing k u with
  | zero =>
    have hk : ∀ j : Fin n, (j : ℕ) < k := fun j => by omega
    simp only [permanent, colMat, of_apply, hk, if_true, Equiv.prod_comp _ u, sum_const, card_univ,
      nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (prod_ne_zero_iff.2 fun i _ h => by simpa [h] using hu i)
  | succ d ih =>
    have hk : k < n := by omega
    set D := Dr.map Complex.ofReal with hDdef
    set K : Fin n := ⟨k, hk⟩
    have hc : ∀ i, 0 < (lam * D i K).re := fun i => by
      simpa [hDdef] using mul_pos hlam (hD i K)
    have hroots : ∀ s : ℂ, eval s (q (k + 1) u (D · K) D) = 0 → (lam * s).re < 0 := fun s hs => by
      by_contra! hcon
      rw [eval_q] at hs
      refine ih (k + 1) (fun i => u i + D i K * s) (fun i => ?_) (by omega) hs
      rw [show lam * (u i + D i K * s) = lam * u i + Dr i K * (lam * s) by simp [hDdef]; ring,
        Complex.add_re, Complex.re_ofReal_mul]
      exact add_pos_of_pos_of_nonneg (hu i) (mul_nonneg (hD i K).le hcon)
    intro hzero
    have hdeg : 0 < (q (k + 1) u (D · K) D).degree :=
      natDegree_pos_iff_degree_pos.1 <| (Nat.succ_pos k).trans_le <| le_natDegree_of_ne_zero <| by
        rw [coeff_q _ _ _ _ hk]; exact ih _ _ hc (by omega)
    have : (0 : ℂ) ∈ {s : ℂ | (lam * s).re < 0} := by
      rw [eq_centerMass_of_eval_derivative_eq_zero (z := 0) hdeg
        (by rw [deriv_q u D k K rfl, hzero, mul_zero])]
      exact ((convex_halfSpace_re_lt 0).linear_preimage (LinearMap.mulLeft ℝ lam)).centerMass_mem
        (fun _ _ => derivRootWeight_nonneg _ _ _) (sum_derivRootWeight_pos hdeg 0)
        fun i hi => hroots i (mem_roots'.1 (Multiset.mem_toFinset.1 hi)).2
    simp at this

lemma exists_lam (t : ℂ) (ht : t.im ≠ 0 ∨ 0 < t.re) :
    ∃ lam : ℂ, 0 < lam.re ∧ 0 < (lam * t).re := by
  by_cases h : 0 < t.re
  · exact ⟨1, by simp, by simpa⟩
  · refine ⟨⟨1, -((|t.re| + 1) / t.im)⟩, one_pos, ?_⟩
    have := div_mul_cancel₀ (|t.re| + 1) (ht.resolve_right h)
    have := neg_abs_le t.re
    simp only [Complex.mul_re]
    linarith

/-- Factorisation of a polynomial all of whose roots are real and nonpositive. -/
lemma fac (p : ℂ[X]) (h : ∀ z ∈ p.roots, z.im = 0 ∧ z.re ≤ 0) :
    ∃ m ≤ p.natDegree, ∃ r : Fin m → ℝ, (∀ i, 0 ≤ r i) ∧
      ∀ x, eval x p = p.leadingCoeff * ∏ i, (x + r i) := by
  have h' := fun i : Fin p.roots.toList.length => h _ (Multiset.mem_toList.1 (List.getElem_mem i.2))
  refine ⟨_, p.roots.length_toList.trans_le p.card_roots', fun i => -(p.roots.toList[i.1]).re,
    fun i => neg_nonneg.2 (h' i).2, fun x => ?_⟩
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots]
  congr 1
  conv_lhs => rw [← p.roots.coe_toList, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_fun_getElem]
  exact prod_congr rfl fun i _ => Complex.ext (by simp [sub_eq_add_neg]) (by simp [(h' i).1])

/-- Nonnegative data: a root off the nonpositive real axis forces the polynomial to vanish. -/
lemma key (v w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (t : ℂ) (ht : t.im ≠ 0 ∨ 0 < t.re)
    (h : eval t (q k (v ·) (w ·) (A.map Complex.ofReal)) = 0) :
    q k (v ·) (w ·) (A.map Complex.ofReal) = 0 := by
  obtain ⟨lam, h1, h2⟩ := exists_lam t ht
  have h0 : 0 < ‖lam‖ := h1.trans_le (Complex.re_le_norm _)
  set m := min (lam * t).re lam.re
  have hm : 0 < m := lt_min h2 h1
  set δ := m / ‖lam‖ with hδ
  have δ0 : 0 < δ := div_pos hm h0
  have δ1 : δ ≤ 1 := (div_le_one h0).2 ((min_le_right _ _).trans (Complex.re_le_norm _))
  refine eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds 0
    (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)).mono fun s hs => ?_)
  rw [mem_closedBall_zero_iff] at hs
  have hb : ∀ r : ℝ, 0 ≤ r → δ * ‖s + r‖ ≤ ‖t + r‖ := fun r hr => by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀' h0, ← norm_mul]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [mul_add, Complex.add_re, Complex.re_mul_ofReal]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add hs (Complex.norm_of_nonneg hr).le)) hm.le).trans ?_
    rw [mul_one_add]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hr)
  let p : ℝ → ℂ[X] := fun ε => q k (fun i => (v i + ε : ℝ)) (fun i => (w i + ε : ℝ))
    (A.map fun a => (a + ε : ℝ))
  have hf : ∀ x, Continuous fun ε => ‖eval x (p ε)‖ := fun x => by
    simp only [p, eval_q, permanent, colMat, of_apply, map_apply]
    exact (continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => by
      split_ifs <;> fun_prop).norm
  have hsub : Set.Ioi 0 ⊆ {ε | δ ^ k * ‖eval s (p ε)‖ ≤ ‖eval t (p ε)‖} := fun ε (hε : 0 < ε) => by
    have hv' : ∀ i, 0 < v i + ε := fun i => add_pos_of_nonneg_of_pos (hv i) hε
    have hw' : ∀ i, 0 < w i + ε := fun i => add_pos_of_nonneg_of_pos (hw i) hε
    have hroot : ∀ z ∈ (p ε).roots, z.im = 0 ∧ z.re ≤ 0 := fun z hz => by
      by_contra hcon
      obtain ⟨lam, h1, h2⟩ := exists_lam z ((not_and_or.1 hcon).imp id not_le.1)
      refine stab lam h1 (A.map (· + ε)) (fun i j => add_pos_of_nonneg_of_pos (hA i j) hε) k _
        (fun i => ?_) ((eval_q ..).symm.trans (mem_roots'.1 hz).2)
      rw [show lam * (((v i + ε : ℝ) : ℂ) + (w i + ε : ℝ) * z)
          = (v i + ε : ℝ) * lam + (w i + ε : ℝ) * (lam * z) by ring,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact add_pos (mul_pos (hv' i) h1) (mul_pos (hw' i) h2)
    obtain ⟨d, hd, r, hr, he⟩ := fac _ hroot
    show δ ^ k * ‖eval s (p ε)‖ ≤ ‖eval t (p ε)‖
    rw [he, he, norm_mul, norm_mul, norm_prod, norm_prod, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one δ0.le δ1 (hd.trans (natDegree_q ..)))
      (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => by positivity) fun i _ => hb _ (hr i)
  have h00 : δ ^ k * ‖eval s (p 0)‖ ≤ ‖eval t (p 0)‖ :=
    (isClosed_le ((hf s).const_mul _) (hf t)).closure_subset_iff.2 hsub
      (closure_Ioi (0 : ℝ) ▸ Set.self_mem_Ici)
  have e : p 0 = q k (v ·) (w ·) (A.map Complex.ofReal) := by
    simp only [p, add_zero]
  rw [e, h, norm_zero] at h00
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h00 (pow_pos δ0 k))

end OMA

theorem OMA.solution : OMA.R_Erdos499_vanDerWaerden_R1.H1 := by
  intro n k v w A hv hw hA
  set p := OMA.q k (v ·) (w ·) (A.map Complex.ofReal) with hp
  obtain ⟨m, hm, r, hr, he⟩ := OMA.fac p fun z hz => by
    by_contra h
    exact (mem_roots'.1 hz).1 (OMA.key v w A hv hw hA k z ((not_and_or.1 h).imp id not_le.1)
      (mem_roots'.1 hz).2)
  have h1 : ∀ t : ℝ, ((OMA.colMat k (fun i => v i + t * w i) A).permanent : ℂ)
      = p.leadingCoeff * (∏ i, (t + r i) : ℝ) := fun t => by
    simp only [Complex.ofReal_prod, Complex.ofReal_add, ← he]
    rw [hp, OMA.eval_q]
    simp [OMA.colMat, permanent, apply_ite Complex.ofReal, mul_comm]
  have hP : 0 < ∏ i, (1 + r i) := prod_pos fun i _ => by linarith [hr i]
  refine ⟨m, hm.trans (OMA.natDegree_q ..),
    (OMA.colMat k (fun i => v i + 1 * w i) A).permanent / ∏ i, (1 + r i),
    div_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => ?_) hP.le, r, hr,
    fun t => Complex.ofReal_injective ?_⟩
  · simp only [OMA.colMat, of_apply]
    split_ifs
    · linarith [hv (σ i), hw (σ i)]
    · exact hA _ _
  · refine (h1 t).trans ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, h1,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hP.ne')]

end
