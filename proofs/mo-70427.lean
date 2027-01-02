import OMAStatements.S_mo_70427

section

open MvPolynomial

/-- A translation invariant space of polynomials is closed under `pderiv`. -/
private lemma pderiv_mem {n} (W : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hW : ∀ a : Fin n → ℝ, ∀ f ∈ W, OMA.S_mo_70427.translate a f ∈ W)
    (i : Fin n) {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ W) : pderiv i f ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  -- translating by `t` along `xᵢ` is evaluating at `t` a polynomial with coefficients `f, ∂ᵢf, …`
  let s : Fin n → Polynomial (MvPolynomial (Fin n) ℝ) := fun j =>
    .C (X j) + if j = i then .X else 0
  have h : ∀ g, (aeval s g).coeff 0 = g ∧ (aeval s g).coeff 1 = pderiv i g ∧
      ∀ t : ℝ, (aeval s g).eval (C t) = OMA.S_mo_70427.translate (Pi.single i t) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | mul_X p j hp =>
      rcases eq_or_ne j i with rfl | hj <;>
        simp_all [s, OMA.S_mo_70427.translate, Polynomial.mul_coeff_one, add_comm, mul_comm]
    | _ => simp_all [OMA.S_mo_70427.translate, Polynomial.algebraMap_apply, Polynomial.coeff_C]
  have := congr_arg (Polynomial.coeff · 1) (Polynomial.zero_of_eval_zero
    (∑ k ∈ .range ((aeval s f).natDegree + 2), .monomial k (φ ((aeval s f).coeff k))) fun t => ?_)
  · simpa [Polynomial.coeff_monomial, (h f).2.1] using this
  refine .trans ?_ ((Submodule.mem_dualAnnihilator φ).1 hφ _ (hW (Pi.single i t) f hf))
  rw [← (h f).2.2, Polynomial.eval_eq_sum_range' (lt_add_of_pos_right (aeval s f).natDegree two_pos)]
  simp [Polynomial.eval_finsetSum, C_eq_smul_one, smul_pow, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70427.main) := by
  rintro ⟨n, V, htrans, hanti⟩
  let m : MonomialOrder (Fin n) := .lex
  -- the leading exponents of each `V l` form a lower set
  have lower : ∀ l δ β, (∃ f ∈ V l, f ≠ 0 ∧ m.degree f = δ + β) →
      ∃ f ∈ V l, f ≠ 0 ∧ m.degree f = β := by
    intro l δ
    induction δ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => exact fun β h => hb β (ha _ (by rwa [← add_assoc]))
    | single i c =>
      induction c with
      | zero => simp
      | succ c ih =>
        intro β h
        rw [Finsupp.single_add, add_assoc] at h
        obtain ⟨f, hf, h0, hd⟩ := ih _ h
        have hβ : β ∈ (pderiv i f).support := by
          rw [mem_support_iff, coeff_pderiv, add_comm β, ← hd]
          exact mul_ne_zero (m.coeff_degree_ne_zero_iff.2 h0) (by positivity)
        refine ⟨_, pderiv_mem _ (htrans l) i hf, support_nonempty.1 ⟨β, hβ⟩,
          m.toSyn.injective ((m.degree_le_iff.2 fun c hc => ?_).antisymm (m.le_degree hβ))⟩
        rw [mem_support_iff, coeff_pderiv] at hc
        have := m.le_degree (mem_support_iff.2 (left_ne_zero_of_mul hc))
        rwa [hd, add_comm, map_add, map_add, add_le_add_iff_left] at this
  -- take `g k ∈ V k \ V (k + 1)` of least leading exponent, and apply Dickson's lemma
  choose g hg hmin using fun k =>
    (InvImage.wf (fun g => m.toSyn (m.degree g)) wellFounded_lt).has_min
      {g | g ∈ V k ∧ g ∉ V (k + 1)} (SetLike.exists_of_lt (hanti k.lt_succ_self))
  obtain ⟨k, l, hkl, hle⟩ := wellQuasiOrdered_le fun k => m.degree (g k)
  obtain ⟨h, hh, h0, hd⟩ := lower l (m.degree (g l) - m.degree (g k)) _
    ⟨g l, (hg l).1, fun e => (hg l).2 (e ▸ zero_mem _), (tsub_add_cancel_of_le hle).symm⟩
  have hS : m.sPolynomial (g k) h = m.leadingCoeff h • g k - m.leadingCoeff (g k) • h := by
    simp [MonomialOrder.sPolynomial, hd, C_mul']
  have hnot : m.sPolynomial (g k) h ∉ V (k + 1) := by
    rw [hS, (V _).sub_mem_iff_left ((V _).smul_mem _ (hanti.antitone hkl hh)),
      (V _).smul_mem_iff (m.leadingCoeff_ne_zero_iff.2 h0)]
    exact (hg k).2
  refine hmin k _ ⟨?_, hnot⟩
    (m.sPolynomial_lt_of_degree_ne_zero_of_degree_eq hd.symm fun e => hnot (e ▸ zero_mem _))
  exact hS ▸ sub_mem ((V k).smul_mem _ (hg k).1) ((V k).smul_mem _ (hanti.antitone hkl.le hh))

end
