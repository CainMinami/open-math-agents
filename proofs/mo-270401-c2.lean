import OMAStatements.S_mo_270401_c2

open MvPolynomial

namespace CurveProof

private abbrev P (K : Type) [CommSemiring K] := MvPolynomial (Fin 2) K
private noncomputable abbrev base : P ℚ →+* P ℝ := MvPolynomial.map (algebraMap ℚ ℝ)

private lemma positive {K : Type} [Field K] {r : P K} (hr : Irreducible r) :
    0 < r.totalDegree := by
  by_contra! h
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hn : coeff 0 r ≠ 0 := by
    intro hz
    exact hr.ne_zero (by simpa [hz] using e)
  exact hr.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C (σ := Fin 2)))

private lemma derivative {r : P ℚ} (hr : Irreducible r) :
    ∃ i, ¬ r ∣ pderiv i r := by
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ r.support, m ≠ 0 := by
    by_contra! h
    apply (positive hr).not_ge
    refine Finset.sup_le fun m hm => ?_
    simp [h m hm]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
  refine ⟨i, fun hd => ?_⟩
  have hn : pderiv i r ≠ 0 := by
    have hc : coeff (m - Finsupp.single i 1) (pderiv i r) ≠ 0 := by
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
      exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
    intro he
    simp [he] at hc
  apply (totalDegree_le_of_dvd_of_isDomain hd hn).not_gt
  refine (Finset.sup_lt_iff (positive hr)).mpr ?_
  intro n hn'
  rw [mem_support_iff, coeff_pderiv] at hn'
  have h := le_totalDegree (p := r) (mem_support_iff.mpr (left_ne_zero_of_mul hn'))
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h
  exact h

private noncomputable def project (f : Module.Dual ℚ ℝ) (a : P ℝ) : P ℚ :=
  AddMonoidAlgebra.map f.toAddMonoidHom a

private lemma project_mul (f : Module.Dual ℚ ℝ) (a : P ℚ) (b : P ℝ) :
    project f (base a * b) = a * project f b := by
  ext n
  simp only [project, base, coeff_addMonoidAlgebraMap, LinearMap.toAddMonoidHom_coe,
    coeff_mul, coeff_map, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [smul_eq_mul, Algebra.smul_def] using
    f.map_smul (coeff x.1 a) (coeff x.2 b)

-- A repeated factor t divides every partial derivative. Multiplication by
-- r/t therefore annihilates the derivative modulo r, even after projection.
set_option maxHeartbeats 500000 in
private lemma squarefree_base {r : P ℚ} (hr : Irreducible r) : Squarefree (base r) := by
  have hn : base r ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective)).mpr hr.ne_zero
  apply (squarefree_iff_no_irreducibles hn).mpr
  rintro t ht ⟨u, hu⟩
  obtain ⟨i, hi⟩ := derivative hr
  have hd : t ∣ base (pderiv i r) := by
    unfold base
    rw [← pderiv_map, hu, pderiv_mul, pderiv_mul]
    exact ⟨(pderiv i t + pderiv i t) * u + t * pderiv i u, by ring⟩
  obtain ⟨v, hv⟩ := hd
  have he : base (pderiv i r) * (t * u) = base r * v := by rw [hv, hu]; ring
  rw [mul_assoc] at hu
  have htu : t * u ≠ 0 := right_ne_zero_of_mul (hu ▸ hn : t * (t * u) ≠ 0)
  obtain ⟨m, hm⟩ := support_nonempty.mpr htu
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (mem_support_iff.mp hm)
  have hp : project f (t * u) ≠ 0 := by
    intro hz
    change coeff m (project f (t * u)) ≠ 0 at hf
    simp [hz] at hf
  have eq := congrArg (project f) he
  rw [project_mul, project_mul] at eq
  have hdvd := (hr.prime.dvd_or_dvd (show r ∣ pderiv i r * project f (t * u) from
    ⟨_, eq⟩)).resolve_left hi
  have h1 := totalDegree_le_of_dvd_of_isDomain hdvd hp
  have h2 : (project f (t * u)).totalDegree ≤ (t * u).totalDegree := by
    apply Finset.sup_mono
    intro n h
    rw [mem_support_iff] at h ⊢
    intro hz
    simp [project, hz] at h
  have h3 : (base r).totalDegree ≤ r.totalDegree :=
    Finset.sup_mono (support_map_subset (algebraMap ℚ ℝ) r)
  rw [hu, totalDegree_mul_of_isDomain ht.ne_zero htu] at h3
  exact (Nat.not_lt_of_ge (h3.trans (h1.trans h2))) (Nat.lt_add_of_pos_left (positive ht))

end CurveProof

open CurveProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401_c2.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h (X 0) (X 0 * X 1) (by simp)
    (by rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]; simp) (by simp)
  have hs := squarefree_base hr
  let x : P ℝ := X 0
  let y : P ℝ := X 1
  let b : P ℝ := base (X 0 * (X 0 * X 1))
  have hb : b = x * (x * y) := by simp [b, base, x, y]
  let I := Ideal.span ({b} : Set (P ℝ))
  let z := Ideal.Quotient.mk I (x * y)
  have hz : z ^ 2 = 0 := by
    unfold z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [hb]
    exact ⟨y, by ring⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm z)
  have ha2 : Ideal.Quotient.mk (Ideal.span {base r}) (a ^ 2) = 0 := by
    rw [map_pow]
    exact (congrArg (fun w => w ^ 2) ha).trans ((map_pow e.symm z 2).symm.trans (by rw [hz, map_zero]))
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at ha2
  have ha0 : Ideal.Quotient.mk (Ideal.span {base r}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha2)
  have hz0 : z = 0 := e.symm.injective (ha.symm.trans (ha0.trans (map_zero _).symm))
  rw [show z = Ideal.Quotient.mk I (x * y) from rfl, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, hb] at hz0
  have hxy : x * y ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  have hd := totalDegree_le_of_dvd_of_isDomain hz0 hxy
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hxy, totalDegree_X] at hd
  omega
