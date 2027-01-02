import OMAStatements.S_mo_486714

/-! Keep the monomial perturbation from the previous proof. Vieta preserves
the second moment about 3, so its real part still sums to zero.
Credit: @connoranderson (statement), MikeG (MO 486714). -/
namespace OMA.S_mo_486714
open Polynomial Filter Multiset


private noncomputable def f (n : ℕ) : ℂ[X] := (X-C 3)^n
private noncomputable def g (n : ℕ) : ℂ[X] :=
  if 0<n ∧ Even n then f n - X^(n/2) else f n

lemma i (n : ℕ) :
    (f n).Monic ∧ (g n).Monic ∧ (f n).natDegree=n ∧ (g n).natDegree=n := by
  have hm : (f n).Monic := (monic_X_sub_C (3:ℂ)).pow n
  have hd : (f n).natDegree=n := by simp [f,natDegree_pow]
  unfold g
  split_ifs with h
  · have J : ((X:ℂ[X])^(n/2)).natDegree < (f n).natDegree := by
      rw [hd,natDegree_X_pow]
      omega
    exact ⟨hm,hm.sub_of_left (degree_lt_degree J),hd,(natDegree_sub_eq_left_of_natDegree_lt J).trans hd⟩
  · exact ⟨hm,hm,hd,hd⟩

lemma u (n : ℕ) (z : ℂ) (h : (f n).IsRoot z ∨ (g n).IsRoot z) : 1 ≤ ‖z‖ := by
  by_contra! hz
  have B : 1 < ‖z-3‖ := by
    have k := norm_add_le (3-z) z
    rw [sub_add_cancel,norm_sub_rev] at k
    norm_num at k
    linarith
  have hf : ¬ (f n).IsRoot z := by
    simpa [f,IsRoot] using pow_ne_zero n (show z-3 ≠ 0 by intro he; rw [he,norm_zero] at B; linarith)
  rcases h with h | h
  · exact hf h
  unfold g at h
  split_ifs at h with hn
  · have he : (z-3)^n = z^(n/2) := by simpa [f,IsRoot,sub_eq_zero] using h
    have he' := congrArg norm he
    simp only [norm_pow] at he'
    have := one_lt_pow₀ B hn.1.ne'
    have hle : ‖z‖^(n/2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
    linarith
  · exact hf h

lemma d (r : ℝ) (hr : 0<r) (hr' : r<1) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖≤r → ‖(f n).eval z-(g n).eval z‖<ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp
    (Nat.tendsto_div_const_atTop (n:=2) (by decide))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds hε))
  refine ⟨N,fun n hn z hz => ?_⟩
  unfold g
  split_ifs
  · simp only [eval_sub,eval_pow,eval_X,sub_sub_cancel,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans_lt (hN n hn)
  · simpa using hε


private lemma moment (s : Multiset ℂ) :
    (s.map fun z => (z-3)^2).sum =
      s.esymm 1 ^ 2 - 2*s.esymm 2 - 6*s.esymm 1 + 9*s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm,powersetCard_zero_right]
  | cons z s ih =>
    rw [map_cons,sum_cons,ih,card_cons]
    have e : (s.map fun x => z*x).sum = z*s.sum := (map_multiset_sum (AddMonoidHom.mulLeft z) s).symm
    simp [esymm,powersetCard_cons,powersetCard_one,e]
    ring

private lemma vanish (m : ℕ) (hm : 2 < m) :
    ((g (2*m)).roots.map fun z => (z-3)^2).sum = 0 := by
  obtain ⟨a,b,c,d⟩ := i (2*m)
  have he (k : ℕ) (hk : k ≤ 2) :
      (g (2*m)).roots.esymm k = (f (2*m)).roots.esymm k := by
    have e : (g (2*m)).coeff (2*m-k) = (f (2*m)).coeff (2*m-k) := by
      rw [g,if_pos ⟨by omega,even_two_mul _⟩,coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero]
    rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by omega),
        coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits (f (2*m))) (by omega),
        a.leadingCoeff,b.leadingCoeff,c,d,show 2*m-(2*m-k)=k by omega] at e
    exact mul_left_cancel₀ (by simp) e
  rw [moment,he 1 (by decide),he 2 (by decide),
    show (g (2*m)).roots.card = (f (2*m)).roots.card by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,c,d],← moment]
  simp [f,roots_pow,nsmul_singleton]

private lemma total (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖z‖ ∧ ‖z-3‖^2 = ‖z‖) :
    (s.card:ℝ) ≤ 24*(s.map angular).sum + (s.map fun z => (z-3)^2).sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨l,e⟩ := h z (mem_cons_self ..)
    have t := norm_add_le (z-3) 3
    rw [sub_add_cancel] at t
    norm_num at t
    have r : ‖z-3‖ ≤ 3 := by nlinarith
    have a : |z.im| ≤ 3 := by simpa using (Complex.abs_im_le_norm (z-3)).trans r
    have b : |z.im| ≤ 6*angular z := by
      unfold angular
      rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < ‖z‖),mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have c := Complex.sq_norm_sub_sq_im (z-3)
    have d := ih fun w hw => h w (mem_cons_of_mem hw)
    simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Complex.add_re,
      pow_two (z-3),Complex.mul_re]
    norm_num at c ⊢
    have j : 2*z.im^2 ≤ 4*|z.im| + ‖z‖ - 1 := by
      by_cases h2 : |z.im| ≤ 2
      · nlinarith [sq_abs z.im,abs_nonneg z.im]
      · nlinarith [sq_abs z.im,sq_nonneg (z.re-3)]
    nlinarith

lemma y (m : ℕ) (hm : 2 < m) :
    (1:ℝ)/24 ≤ |angularMean (f (2*m))-angularMean (g (2*m))| := by
  have hf : angularMean (f (2*m))=0 := by
    simp [angularMean,f,roots_pow,Multiset.nsmul_singleton,angular]
  have h := total (g (2*m)).roots (by
    intro z hz
    have H := isRoot_of_mem_roots hz
    refine ⟨u _ z (.inr H), (pow_left_inj₀ (by positivity) (norm_nonneg z) (show m ≠ 0 by omega)).mp ?_⟩
    rw [← pow_mul]
    have e : (z-3)^(2*m) = z^m := by simpa [g,f,IsRoot,sub_eq_zero,show 0<2*m by omega] using H
    simpa only [norm_pow] using congrArg norm e)
  rw [vanish m hm,Complex.zero_re,add_zero,← (IsAlgClosed.splits _).natDegree_eq_card_roots] at h
  rw [hf,zero_sub,abs_neg]
  apply le_trans _ (le_abs_self _)
  unfold angularMean
  have hp : 0 < (g (2*m)).natDegree := by rw [(i _).2.2.2]; omega
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma result : type_of% @main := by
  refine ⟨f,g,i,u,d,1/24,by norm_num,?_⟩
  intro N
  exact ⟨2*(N+3),by omega,y (N+3) (by omega)⟩

end OMA.S_mo_486714

theorem OMA.solution : type_of% @OMA.S_mo_486714.main := OMA.S_mo_486714.result
