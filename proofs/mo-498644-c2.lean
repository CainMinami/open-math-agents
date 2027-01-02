import OMAStatements.S_mo_498644_c2

open OMA.S_mo_498644_c2

namespace ProjectiveDivisors

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}
  {x : Fin (n + 1) → Fˣ} {d : Principal k x}

/-- 任一包含底域的赋值环都包含某张标准图的坐标环。
取赋值的乘法记号下值最大的坐标作分母。 -/
lemma integral_of_regular {y : F} (hy : ∀ i, y ∈ chart k x i) : IsIntegral k y := by
  change y ∈ (integralClosure k F).toSubring
  by_contra h
  obtain ⟨V, hV, hmiss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  let B : Subalgebra k F :=
    { V.toSubring.toSubsemiring with
      algebraMap_mem' := fun r => hV ((integralClosure k F).algebraMap_mem r) }
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun j => V.valuation (x j : F)) Finset.univ_nonempty
  have hle : chart k x i ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (hi j (Finset.mem_univ j))
    change (x j : F) / (x i : F) ∈ B
    rw [← ha, mul_div_cancel_right₀ _ (x i).ne_zero]
    exact a.property
  exact hmiss (hle (hy i))

/-- 有效主除子必为零。正规性将无极点转化为各图上的正则性，
再用代数性说明逆函数也正则。 -/
lemma effective_principal (h : normalModel k x d) (f : Additive Fˣ)
    (hf : ∀ P, 0 ≤ d f P) (P : PrimeDiv k x) : d f P = 0 := by
  obtain ⟨_, hinter, hord, _⟩ := h
  have hreg : ∀ i, (f.toMul : F) ∈ chart k x i := by
    intro i
    apply (hinter i _).mpr
    intro R hR
    let Q : PrimeDiv k x := ⟨R, i, hR⟩
    exact (hord Q f).mp (hf Q)
  have hint := integral_of_regular hreg
  have hinv : 0 ≤ d (-f) P := by
    apply (hord P (-f)).mpr
    obtain ⟨i, p, hp, _, he⟩ := P.property
    change (↑(f.toMul⁻¹) : F) ∈ P.val
    rw [he, Units.val_inv_eq_inv_val]
    exact LocalSubring.le_ofPrime _ p (hint.inv_mem (hreg i))
  rw [map_neg, Finsupp.neg_apply] at hinv
  exact le_antisymm (neg_nonneg.mp hinv) (hf P)

/-- 有限类群使每个素除子的类被群阶消去，故不存在素除子。 -/
lemma no_prime [Fintype (Cl k x d)] (h : normalModel k x d) (P : PrimeDiv k x) : False := by
  classical
  let m := Fintype.card (Cl k x d)
  have hm : 0 < m := Fintype.card_pos
  let E : Weil k x := Finsupp.single P 1
  have hmem : m • E ∈ d.range := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero
  obtain ⟨f, hf⟩ := hmem
  have hpos : ∀ Q, 0 ≤ d f Q := by
    intro Q
    rw [hf, Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (by positivity) (by simp [E, Finsupp.single_apply]; split <;> simp)
  have hz := effective_principal h f hpos P
  rw [hf, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_eq_same, mul_one] at hz
  exact (ne_of_gt (show 0 < (m : ℤ) by exact_mod_cast hm)) hz

/-- 唯一的次数是零，卷积只剩域中两个非零元素与一个单位的乘积。 -/
lemma cox_domain [Fintype (Cl k x d)] (h : normalModel k x d) :
    ¬ nonIntegralCox k x d := by
  rintro ⟨D, χ, δ, _, hrep, _, _, u, v, _, _, hu, hv, hz⟩
  have hzero (a : Cl k x d) : a = 0 := by
    have hD : D a = 0 := by
      ext P
      exact (no_prime h P).elim
    rw [← hrep a, hD, map_zero]
  let : Unique (Cl k x d) := ⟨⟨0⟩, hzero⟩
  have hne (w : Cl k x d → F) (hw : w ≠ 0) (a : Cl k x d) : w a ≠ 0 := by
    intro ha
    apply hw
    funext b
    rw [Subsingleton.elim b a]
    exact ha
  specialize hz 0
  rw [Fintype.sum_unique] at hz
  exact mul_ne_zero (mul_ne_zero (hne u hu _) (hne v hv _)) (Units.ne_zero _) hz

end ProjectiveDivisors

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498644_c2.main) := by
  rintro ⟨k, hk, p, hp, hc, F, hF, ha, n, x, d, h, _, hfin, hcox⟩
  exact ProjectiveDivisors.cox_domain h hcox
