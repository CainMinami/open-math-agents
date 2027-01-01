import OMAStatements.S_mo_368359_c2
open OMA.S_mo_368359_c2 MvPolynomial Matrix
variable {K : Type} [Field K]

private lemma expansion (x v : V K) (p : MvPolynomial (Fin 3) K) :
    let q := (aeval (fun j => Polynomial.C (x j) + Polynomial.X * Polynomial.C (v j))
      p : Polynomial K)
    q.coeff 0 = eval x p ∧ q.coeff 1 = ∑ j, eval x (pderiv j p) * v j := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp.1, hp.2, hq.1, hq.2, add_mul, Finset.sum_add_distrib, and_self]
  | mul_X p a h =>
    simp only [map_mul, aeval_X, mul_add, ← mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X,
      h.1, h.2, zero_mul, add_zero, eval_X, pderiv_mul, map_add, pderiv_X,
      Pi.single_apply, apply_ite (eval x), map_zero, mul_ite, mul_one,
      add_mul, ite_mul, Finset.sum_add_distrib]
    simp [Finset.sum_mul, mul_right_comm]

theorem OMA.solution : type_of% @OMA.S_mo_368359_c2.main := by
  intro k inst d F hf x hx hy
  let y := value F x
  let L := (jac F x).mulVecLin
  have e : L x = (d : k) • y := by
    funext i
    change (∑ j, eval x (pderiv j (F i)) * x j) = (d : k) * eval x (F i)
    simpa [map_sum, nsmul_eq_mul, mul_comm] using
      congrArg (eval x) (hf i).sum_X_mul_pderiv
  have a : ∀ v, arc F x v 1 = L v := fun v => funext fun i => (expansion x v (F i)).2
  refine ⟨fun v => ⟨funext fun i => (expansion x v (F i)).1, a v⟩, e, ?_⟩
  have h : radial x ≤ (radial y).comap L := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change L (c • x) ∈ radial y
    rw [map_smul, e, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  let D := (radial x).mapQ (radial y) L h
  refine ⟨D, fun v => by rw [a]; rfl, ?_⟩
  have z (u v : V k) : (radial u).mkQ v = 0 ↔ ∃ c : k, c • u = v :=
    Submodule.Quotient.mk_eq_zero _ |>.trans Submodule.mem_span_singleton
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    change L v = 0 at he
    by_cases hd : (d : k) = 0
    · exact Or.inl hd
    right
    intro hi
    have hz : (radial x).mkQ v = 0 := by
      apply hi
      rw [map_zero]
      change (radial y).mkQ (L v) = 0
      rw [he, map_zero]
    obtain ⟨c, rfl⟩ := (z x v).mp hz
    rw [map_smul, e, smul_smul] at he
    have hc := (mul_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hy)).resolve_right hd
    exact hv (by rw [hc, zero_smul])
  · intro hor
    by_cases hd : (d : k) = 0
    · exact ⟨x, hx, e.trans (by rw [hd, zero_smul])⟩
    by_contra hex
    apply hor.resolve_left hd
    intro u w huw
    apply sub_eq_zero.mp
    obtain ⟨v, hv⟩ := (radial x).mkQ_surjective (u - w)
    have hz : (radial y).mkQ (L v) = 0 := by
      change D ((radial x).mkQ v) = 0
      rw [hv, map_sub, huw, sub_self]
    obtain ⟨c, hc⟩ := (z y _).mp hz
    rw [← hv]
    by_contra hn
    apply hex
    refine ⟨v - (c / (d : k)) • x, ?_, ?_⟩
    · intro he
      exact hn ((z x v).mpr ⟨_, (sub_eq_zero.mp he).symm⟩)
    · change L (v - (c / (d : k)) • x) = 0
      rw [map_sub, map_smul, e, smul_smul, div_mul_cancel₀ _ hd, hc, sub_self]
