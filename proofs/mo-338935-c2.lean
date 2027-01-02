import OMAStatements.S_mo_338935_c2
open Polynomial Filter

private lemma countZeros {K : Type} [Field K] (R : K[X]) (hn : R ≠ 0)
    (s : Finset K) (h : ∀ x ∈ s, R.eval x = 0) : s.card ≤ R.natDegree := by
  classical
  have hs : s ⊆ R.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h x hx))
  exact (Finset.card_le_card hs).trans (R.roots.toFinset_card_le.trans (card_roots' R))

private lemma restrictCurve {K : Type} [Field K] (c : K) (P : MvPolynomial (Fin 2) K) :
    ∃ R : K[X], R.natDegree ≤ 3 * P.totalDegree ∧
      ∀ t : K, R.eval t = MvPolynomial.eval ![t^3,c*t] P := by
  let e := fun d : Fin 2 →₀ ℕ => 3 * d 0 + d 1
  refine ⟨∑ d ∈ P.support, C (P.coeff d * c ^ d 1) * X ^ e d, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro d hd
    have h := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
    apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow]
    unfold e
    omega
  · intro t
    conv_rhs => rw [MvPolynomial.as_sum P]
    rw [eval_finsetSum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [e, pow_add, pow_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_338935_c2.main := by
  intro ε _ hε B _ N
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (6 * B)))
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N M)
    (q := 3) (a := 2) (by decide) (by decide)
  let : Fact p.Prime := ⟨pr⟩
  change p % 3 = 2 at hm
  let m := (2*p-1)/3
  let f := fun x : ZMod p => x ^ m
  have inv : ∀ x : ZMod p, (f x)^3 = x := by
    intro x
    by_cases hx : x = 0
    · have h : m ≠ 0 := by unfold m; omega
      simp [f,hx,h]
    unfold f
    rw [← pow_mul, show m*3 = (p-1)*2+1 by unfold m; omega, pow_succ,
      pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have rev : ∀ t : ZMod p, f (t^3) = t := by
    intro t
    unfold f
    rw [← pow_mul, mul_comm, pow_mul]
    exact inv t
  have hard : ∀ c : ZMod p, OMA.S_mo_338935_c2.Hard ε B (fun x => c * f x) := by
    intro c
    rintro P ⟨a,ha,hu⟩
    obtain ⟨R,hR,he⟩ := restrictCurve c P
    have hn : R ≠ 0 := by
      intro hz
      apply ha
      simpa [hz, inv] using (he (f a)).symm
    have hc := countZeros R hn (Finset.univ.erase (f a)) (by
      intro t ht'
      rw [he]
      by_contra h
      have heq := hu (t^3) (by simpa only [rev] using h)
      exact (Finset.mem_erase.mp ht').1 ((rev t).symm.trans (congrArg f heq))
      )
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc
    have hp2 := pr.two_le
    have hl : (p : ℝ) ≤ 6 * (P.totalDegree : ℝ) := by
      exact_mod_cast (show p ≤ 6 * P.totalDegree by omega)
    have hpos : 0 < (p : ℝ) := by exact_mod_cast pr.pos
    have h := mul_lt_mul_of_pos_right (hM p (by omega))
      (Real.rpow_pos_of_pos hpos (1 / 2 + ε))
    change 6 * B * _ < (p : ℝ) ^ (1 / 2 - ε) * _ at h
    rw [← Real.rpow_add hpos, show (1 / 2 - ε + (1 / 2 + ε)) = 1 by ring,
      Real.rpow_one] at h
    linarith
  refine ⟨p, inferInstance, by omega, ⟨fun _ => 0, ?_, by simpa using hard 0⟩,
    ⟨f, ?_, by simpa using hard 1⟩⟩
  · intro Q hQ
    apply (countZeros Q hQ _ ?_).trans
    · omega
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.symm
  · intro Q
    have hn : Q^3 - X ≠ 0 := by
      intro he
      have h := congrArg natDegree (sub_eq_zero.mp he)
      rw [natDegree_pow, natDegree_X] at h
      omega
    apply (countZeros _ hn _ ?_).trans
    · apply (natDegree_sub_le _ _).trans
      rw [natDegree_pow, natDegree_X]
      omega
    · intro x hx
      rw [eval_sub, eval_pow, eval_X, ← (Finset.mem_filter.mp hx).2, inv, sub_self]
