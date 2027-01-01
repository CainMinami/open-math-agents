import OMAStatements.S_mo_421717_c2

open Polynomial Finset OMA.S_mo_421717_c2

private lemma inBox {q : ℤ[X]} {d b : ℕ} (hd : q.natDegree ≤ d)
    (hb : ∀ i, |q.coeff i| ≤ (b : ℤ)) : q ∈ box d b := by
  let a : Fin (d + 1) → ↥(Finset.Icc (-(b : ℤ)) (b : ℤ)) :=
    fun i => ⟨q.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hb i))⟩
  refine mem_image.mpr ⟨a, mem_univ _, ?_⟩
  refine Eq.trans ?_ (q.as_sum_range_C_mul_X_pow' (n := d + 1) (by omega)).symm
  refine sum_congr rfl fun i hi => ?_
  rw [dif_pos (mem_range.mp hi)]

private lemma smallFactor {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    (hd : q.natDegree ≤ p.natDegree / 2) (h : q ∣ p) :
    q ∈ box (p.natDegree / 2) (bound p) := by
  obtain ⟨r, hr⟩ := h
  have mr := hq.of_mul_monic_left (hr ▸ hp : (q * r).Monic)
  let f := Int.castRingHom ℂ
  have hm : 1 ≤ (r.map f).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [(mr.map f).leadingCoeff, norm_one])
  refine inBox hd fun i => ?_
  have e := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (q.map f) (r.map f) hm
  rw [← Polynomial.map_mul, ← hr, hq.natDegree_map, coeff_map] at e
  have hu := mahlerMeasure_le_sum_norm_coeff (p.map f)
  rw [sum_over_range _ (by simp), hp.natDegree_map] at hu
  have hc := (Nat.choose_le_two_pow q.natDegree i).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have he : ‖f (q.coeff i)‖ ≤ (bound p : ℝ) := by
    apply e.trans
    unfold bound
    push_cast
    apply mul_le_mul (by exact_mod_cast hc) _ (mahlerMeasure_nonneg _) (by positivity)
    apply hu.trans
    refine sum_le_sum fun j _ => ?_
    rw [coeff_map]
    change ‖(p.coeff j : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    simpa only [Int.cast_natCast, Int.cast_abs] using
      (congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (p.coeff j))).symm.le
  change ‖(q.coeff i : ℂ)‖ ≤ _ at he
  rw [Complex.norm_intCast] at he
  exact_mod_cast he

private lemma sieve {p : ℤ[X]} (hp : p.Monic) (hn : p ≠ 1) :
    Irreducible (p.map (Int.castRingHom ℚ)) ↔ ∀ q ∈ tests p, p %ₘ q ≠ 0 := by
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive,
    hp.irreducible_iff_lt_natDegree_lt hn]
  constructor
  · intro h q hq
    obtain ⟨_, mq, hd⟩ := mem_filter.mp hq
    exact fun he => h q mq hd ((modByMonic_eq_zero_iff_dvd mq).mp he)
  · intro h q mq hd hq
    exact h q (mem_filter.mpr ⟨smallFactor hp mq (mem_Ioc.mp hd).2 hq, mq, hd⟩)
      ((modByMonic_eq_zero_iff_dvd mq).mpr hq)

theorem OMA.solution : type_of% @OMA.S_mo_421717_c2.main := by
  classical
  intro n hn
  rw [Finset.card_filter]
  refine sum_congr rfl fun s hs => ?_
  have hl : (∑ i ∈ s, (X : ℤ[X]) ^ i).natDegree ≤ n - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [natDegree_X_pow]
    have := mem_range.mp (mem_powerset.mp hs hi)
    omega
  have hlt : (∑ i ∈ s, (X : ℤ[X]) ^ i).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have hm : (binary n s).Monic := monic_X_pow_add (by
    simpa using degree_lt_degree hlt)
  have hne : binary n s ≠ 1 := by
    have hd : (binary n s).natDegree = n :=
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow n)
    intro he
    rw [he, natDegree_one] at hd
    omega
  simp only [sieve hm hne]
  refine Eq.trans prod_boole.symm (prod_congr rfl fun q _ => ?_)
  simp [ne_eq]
