import OMAStatements.S_mo_465877_c2

open OMA.S_mo_465877_c2
open Finset ArithmeticFunction

namespace ValuationLattice

private lemma psi_apply (q : ℚ) (p : ℕ) :
    psi q p = (q.num.natAbs.factorization p : ℤ) - q.den.factorization p := by
  simp [psi]

private lemma psi_support (q : ℚ) : ∀ p ∈ (psi q).support, Nat.Prime p := by
  intro p hp
  by_contra h
  exact Finsupp.mem_support_iff.mp hp (by simp [psi_apply, Nat.factorization_eq_zero_of_not_prime _ h])

/- 交叉相乘，说明任意正分数的指数之差与约分后的定义一致。 -/
private lemma psi_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) :
    psi ((m : ℚ) / n) p = (m.factorization p : ℤ) - n.factorization p := by
  let q := (m : ℚ) / n
  have hq : 0 < q := by unfold q; positivity
  have hnum := Rat.num_pos.mpr hq
  have hden := q.den_ne_zero
  have hrat : (q.num.natAbs : ℚ) / q.den = (m : ℚ) / n := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le, Rat.num_div_den]
  have heq : q.num.natAbs * n = m * q.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hden) (by positivity)).mp hrat
  have he := congrArg Nat.factorization heq
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hnum.ne') hn.ne',
    Nat.factorization_mul hm.ne' hden] at he
  have hp := DFunLike.congr_fun he p
  simp only [Finsupp.add_apply] at hp
  change psi q p = _
  rw [psi_apply]
  omega

private lemma realize (x : ℕ →₀ ℤ) (hx : ∀ p ∈ x.support, Nat.Prime p) :
    ∃ q : ℚ, 0 < q ∧ psi q = x := by
  let a := x.mapRange Int.toNat rfl
  let b := x.mapRange (fun k => (-k).toNat) (by simp)
  have ha : ∀ p ∈ a.support, Nat.Prime p :=
    fun p hp => hx p (Finsupp.support_mapRange hp)
  have hb : ∀ p ∈ b.support, Nat.Prime p :=
    fun p hp => hx p (Finsupp.support_mapRange hp)
  have pos (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, Nat.Prime p) :
      0 < f.prod (· ^ ·) :=
    Finset.prod_pos fun p hp => pow_pos (hf p hp).pos _
  refine ⟨((a.prod (· ^ ·) : ℕ) : ℚ) / (b.prod (· ^ ·) : ℕ),
    div_pos (by exact_mod_cast pos a ha) (by exact_mod_cast pos b hb), ?_⟩
  ext p
  rw [psi_div (pos a ha) (pos b hb), Nat.prod_pow_factorization_eq_self ha,
    Nat.prod_pow_factorization_eq_self hb]
  simp only [a, b, Finsupp.mapRange_apply]
  omega

private noncomputable def total : (ℕ →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

private lemma parity (x : ℕ →₀ ℤ) : Even (normSq x) ↔ Even (total x) := by
  change Even (∑ p ∈ x.support, (x p) ^ 2) ↔ Even (∑ p ∈ x.support, x p)
  induction x.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Int.even_add', Int.even_add', Int.odd_pow' (by decide)]
    simp only [← Int.not_even_iff_odd, ih]

private lemma classification :
    Gamma = {x : ℕ →₀ ℤ | (∀ p ∈ x.support, Nat.Prime p) ∧ Even (total x)} := by
  ext x
  constructor
  · rintro ⟨q, _, rfl, h⟩
    exact ⟨psi_support q, (parity _).mp h⟩
  · rintro ⟨hp, he⟩
    obtain ⟨q, hq, hx⟩ := realize x hp
    exact ⟨q, hq, hx, (parity _).mpr he⟩

private noncomputable def e (i : ℕ) : ℕ →₀ ℤ := Finsupp.single i 1

private lemma total_e (i : ℕ) : total (e i) = 1 := by
  simp [total, e]

private lemma of_span {S : Set ℕ} {x : ℕ →₀ ℤ} (h : x ∈ rootLatticeD S) :
    (∀ p ∉ S, x p = 0) ∧ Even (total x) := by
  unfold rootLatticeD at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, j, hj, _, h⟩ := hx
    have hz (p : ℕ) (hp : p ∉ S) : e i p = 0 ∧ e j p = 0 := by
      have hi' : i ≠ p := fun w => hp (w ▸ hi)
      have hj' : j ≠ p := fun w => hp (w ▸ hj)
      simp [e, hi', hj']
    change x = e i - e j ∨ x = e i + e j at h
    rcases h with rfl | rfl
    · exact ⟨fun p hp => by simp [(hz p hp).1, (hz p hp).2], by simp [total_e]⟩
    · exact ⟨fun p hp => by simp [(hz p hp).1, (hz p hp).2], by simp [total_e]⟩
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨fun p hp => by simp [hx.1 p hp, hy.1 p hp], by rw [map_add]; exact hx.2.add hy.2⟩
  | smul a x _ hx =>
    exact ⟨fun p hp => by simp [hx.1 p hp],
      by rw [map_smul, smul_eq_mul]; exact hx.2.mul_left a⟩

/- 选定两个坐标 i,j。先沿根 e_p - e_i 把总和移到 i，
   再用 (e_i + e_j) + (e_i - e_j) 表示 2e_i。 -/
private lemma in_span {S : Set ℕ} (hS : S.Nontrivial) (x : ℕ →₀ ℤ)
    (hs : ↑x.support ⊆ S) (he : Even (total x)) : x ∈ rootLatticeD S := by
  obtain ⟨i, hi, j, hj, hij⟩ := hS
  have hdiff (p : ℕ) (hp : p ∈ S) : e p - e i ∈ rootLatticeD S := by
    by_cases h : p = i
    · rw [h, sub_self]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨p, hp, i, hi, h, Or.inl rfl⟩
  have hpair : e i + e i ∈ rootLatticeD S := by
    have h₁ : e i + e j ∈ rootLatticeD S :=
      Submodule.subset_span ⟨i, hi, j, hj, hij, Or.inr rfl⟩
    have h₂ : e i - e j ∈ rootLatticeD S :=
      Submodule.subset_span ⟨i, hi, j, hj, hij, Or.inl rfl⟩
    convert (rootLatticeD S).add_mem h₁ h₂ using 1
    abel
  have hrest : total x • e i ∈ rootLatticeD S := by
    obtain ⟨a, ha⟩ := he
    rw [ha, add_smul, ← smul_add]
    exact (rootLatticeD S).smul_mem _ hpair
  have hx : (∑ p ∈ x.support, x p • (e p - e i)) ∈ rootLatticeD S :=
    Submodule.sum_mem _ (fun p hp => (rootLatticeD S).smul_mem _ (hdiff p (hs hp)))
  have hsingle : ∑ p ∈ x.support, x p • e p = x := by
    simp only [e, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single x
  simp only [smul_sub, sum_sub_distrib, hsingle, ← sum_smul] at hx
  change x - total x • e i ∈ rootLatticeD S at hx
  simpa using (rootLatticeD S).add_mem hx hrest

private lemma sections (S : Set ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (hS : S.Nontrivial) :
    {x ∈ Gamma | ↑x.support ⊆ S} = (rootLatticeD S : Set (ℕ →₀ ℤ)) := by
  rw [classification]
  ext x
  constructor
  · rintro ⟨⟨_, he⟩, hs⟩
    exact in_span hS x hs he
  · intro h
    obtain ⟨hz, he⟩ := of_span h
    have hs : ↑x.support ⊆ S := fun p hxp =>
      Classical.byContradiction fun hps => Finsupp.mem_support_iff.mp hxp (hz p hps)
    exact ⟨⟨fun p hxp => hp p (hs hxp), he⟩, hs⟩

private lemma union_sections :
    Gamma = (⋃ N : ℕ, ⋃ (_ : 7 ≤ N),
      (rootLatticeD {p | Nat.Prime p ∧ p ≤ N} : Set (ℕ →₀ ℤ))) := by
  have hsec (N : ℕ) (hN : 7 ≤ N) :=
    sections {p | Nat.Prime p ∧ p ≤ N} (fun _ hp => hp.1)
      ⟨2, ⟨Nat.prime_two, by omega⟩, 3, ⟨Nat.prime_three, by omega⟩, by decide⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    let N := max 7 (x.support.sup id)
    have hN : 7 ≤ N := le_max_left _ _
    refine ⟨N, hN, ?_⟩
    rw [← hsec N hN]
    refine ⟨hx, ?_⟩
    rw [classification] at hx
    refine fun p hp => ⟨hx.1 p hp, ?_⟩
    have hle : p ≤ x.support.sup id := Finset.le_sup (f := id) (show p ∈ x.support from hp)
    exact hle.trans (le_max_right _ _)
  · rintro ⟨N, hN, hx⟩
    rw [← hsec N hN] at hx
    exact hx.1

private lemma total_nat (n : ℕ) : total (psi n) = (cardFactors n : ℤ) := by
  rw [cardFactors_eq_sum_factorization]
  simp only [psi, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.factorization_one,
    Finsupp.mapRange_zero, sub_zero, total, Finsupp.lsum_apply]
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

private lemma eta_eq (n : ℕ) : eta n = liouville n := by
  by_cases hn : n = 0
  · simp [hn, eta]
  rw [eta, if_neg hn, liouville_apply hn]
  simp only [neg_one_pow_eq_ite, Int.natAbs_even, parity, total_nat, Int.even_coe_nat]

private lemma eta_mul (m n : ℕ) : eta (m * n) = eta m * eta n := by
  simp only [eta_eq, liouville_apply_mul]

open Complex Filter Topology Asymptotics MeasureTheory

/- 在实部大于 1 的半平面，完全乘法性给出 Euler 乘积。 -/
private noncomputable def coeff : ℕ →*₀ ℂ where
  toFun n := (eta n : ℂ)
  map_zero' := by simp [eta_eq]
  map_one' := by simp [eta_eq, liouville_apply_one]
  map_mul' m n := by simp [eta_mul]

private lemma coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  change ‖(eta n : ℂ)‖ ≤ 1
  simp [eta_eq, liouville_apply hn, norm_pow]

private lemma coeff_prime (p : Nat.Primes) : coeff p = -1 := by
  change (eta p : ℂ) = -1
  simp [eta_eq, liouville_apply p.property.ne_zero, cardFactors_apply_prime p.property]

private noncomputable def summand {s : ℂ} (h : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := coeff n * riemannZetaSummandHom h n
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp only [map_mul]; ring

private lemma summand_eq {s : ℂ} (h : s ≠ 0) :
    LSeries.term (⇑coeff) s = ⇑(summand h) := by
  funext n
  rw [LSeries.term_def₀ (map_zero coeff)]
  rfl

private lemma summand_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => ‖summand (ne_zero_of_one_lt_re hs) n‖ := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  change ‖coeff n * _‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le n)

private lemma series_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (⇑coeff) s := by
  rw [LSeriesSummable, summand_eq (ne_zero_of_one_lt_re hs)]
  exact (summand_summable hs).of_norm

private lemma twice_re {s : ℂ} (hs : 1 / 2 < s.re) : 1 < (2 * s).re := by
  rw [two_mul, add_re]
  linarith

private lemma euler {s : ℂ} (hs : 1 < s.re) :
    LSeries (⇑coeff) s * riemannZeta s = riemannZeta (2 * s) := by
  rw [LSeries, summand_eq (ne_zero_of_one_lt_re hs)]
  have h := (EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (summand_summable hs)).mul (riemannZeta_eulerProduct_hasProd hs)
  refine h.unique ((riemannZeta_eulerProduct_hasProd (twice_re (by linarith : 1 / 2 < s.re))).congr_fun ?_)
  intro p
  change (1 - coeff p * (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-s))⁻¹ =
    (1 - (p : ℂ) ^ (-(2 * s)))⁻¹
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [coeff_prime, two_mul, neg_add, cpow_add _ _ hp, ← mul_inv]
  congr 1
  ring

/- 对部分和的 Mellin 变换使用原题中每个 ε 的估计，
   把级数延拓到实部大于 1/2 的半平面。 -/
private lemma growth (h : cancellation eta) {r : ℝ} (hr : 1 / 2 < r) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, coeff k) =O[atTop] fun n => (n : ℝ) ^ r := by
  have ht := h (r - 1 / 2) (by linarith)
  rw [show 1 / 2 + (r - 1 / 2) = r by ring] at ht
  have ho : (fun n : ℕ => ∑ k ∈ Icc 1 n, (eta k : ℝ)) =o[atTop]
      fun n => (n : ℝ) ^ r := by
    refine isLittleO_of_tendsto ?_ ht
    intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    exact False.elim ((by positivity : (n : ℝ) ^ r ≠ 0) hn)
  refine IsBigO.of_norm_left (ho.isBigO.norm_left.congr' ?_ EventuallyEq.rfl)
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← Complex.norm_real, Complex.ofReal_sum]
  simp only [ofReal_intCast]
  rfl

private noncomputable def partialSum (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, coeff k

private lemma partial_zero {t : ℝ} (ht : t < 1) : partialSum t = 0 := by
  simp [partialSum, Nat.floor_eq_zero.mpr ht]

private noncomputable def continuation (s : ℂ) : ℂ := s * mellin partialSum (-s)

private lemma continuation_diff (h : cancellation eta) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ continuation s := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hloc : LocallyIntegrableOn partialSum (Set.Ioi 0) := by
    have h1 : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
      continuousOn_const.locallyIntegrableOn measurableSet_Ici
    have h2 := locallyIntegrableOn_mul_sum_Icc (⇑coeff) (m := 1) le_rfl h1
    unfold partialSum
    simpa only [one_mul] using h2.mono_set Set.Ioi_subset_Ici_self
  have ht : partialSum =O[atTop] fun t : ℝ => t ^ (- -r) := by
    rw [neg_neg]
    exact ((growth h hr).comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow (by linarith : 0 ≤ r) (eventually_ge_atTop 0))
  have hb : partialSum =O[𝓝[>] 0] fun t : ℝ => t ^ (-((-s).re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with t ht1 using (partial_zero ht1).symm
  have hm : DifferentiableAt ℂ (mellin partialSum) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := (-s).re - 1)
      hloc ht (by rw [neg_re]; linarith) hb (by linarith)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

private lemma continuation_eq (h : cancellation eta) {s : ℂ} (hs : 1 < s.re) :
    continuation s = LSeries (⇑coeff) s := by
  rw [LSeries_eq_mul_integral (⇑coeff) zero_le_one hs (series_summable hs)
    (growth h (by norm_num)), continuation, mellin]
  let f (t : ℝ) := partialSum t * (t : ℂ) ^ (-(s + 1))
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • partialSum t) = f := by
    funext t
    simp only [f, smul_eq_mul, neg_add, sub_eq_add_neg, mul_comm]
  rw [hf]
  change s * (∫ t in Set.Ioi (0 : ℝ), f t) = s * ∫ t in Set.Ioi (1 : ℝ), f t
  have hz (t : ℝ) (ht : t < 1) : f t = 0 := by simp [f, partial_zero ht]
  rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioi (0 : ℝ)) (f := f) (fun t ht => hz t ((not_lt.mp ht).trans_lt zero_lt_one)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ici (1 : ℝ)) (f := f) (fun t ht => hz t (not_le.mp ht))]

/- 先消去 ζ 在 1 的极点，这样就能在整个凸半平面上应用恒等定理。 -/
private noncomputable def regular (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) * (Gammaℝ s)⁻¹

private lemma regular_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regular s = (s - 1) * riemannZeta s := by
  rw [regular, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq,
    div_eq_mul_inv _ (Gammaℝ s), ← mul_assoc]
  congr 1
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

private lemma regular_diff {s : ℂ} (hs : s ≠ 0) : DifferentiableAt ℂ regular s := by
  exact (((differentiableAt_id.sub_const 1).mul
    ((differentiable_completedZeta₀ s).sub
      (differentiableAt_const _ |>.div differentiableAt_id hs))).add_const 1).mul
    (differentiable_Gammaℝ_inv s)

private lemma continued_product (h : cancellation eta) {s : ℂ} (hs : 1 / 2 < s.re) :
    continuation s * regular s = (s - 1) * riemannZeta (2 * s) := by
  let U := {z : ℂ | 1 / 2 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear (1 / 2)).isPreconnected
  have hl : AnalyticOnNhd ℂ (fun z => continuation z * regular z) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    change 1 / 2 < z.re at hz
    exact ((continuation_diff h hz).mul
      (regular_diff (ne_zero_of_re_pos (by linarith : 0 < z.re)))).differentiableWithinAt
  have hr : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta (2 * z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hne : 2 * z ≠ 1 := by
      have hz' := twice_re hz
      intro heq
      rw [heq, one_re] at hz'
      exact lt_irrefl _ hz'
    exact ((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_riemannZeta hne).comp z
        (differentiableAt_id.const_mul 2))).differentiableWithinAt
  have ht : (2 : ℂ) ∈ U := by change 1 / 2 < (2 : ℂ).re; norm_num
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr hc ht ?_ (show s ∈ U from hs)
  have hh : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hh] with z hz
  have hne : z ≠ 1 := by
    intro heq
    rw [heq, one_re] at hz
    exact lt_irrefl _ hz
  rw [continuation_eq h hz, regular_eq (ne_zero_of_one_lt_re hz) hne, ← euler hz]
  ring

private lemma zero_free (h : cancellation eta) {s : ℂ} (hs : 1 / 2 < s.re)
    (h1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have he := continued_product h hs
  rw [regular_eq (ne_zero_of_re_pos (by linarith : 0 < s.re)) h1, hz, mul_zero, mul_zero] at he
  exact (mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_lt_re (twice_re hs))) he.symm

/- 排除 Γℝ 的零点后，完备 ζ 的函数方程将左半边的零点反射到右半边。 -/
private lemma rh_of_cancellation (h : cancellation eta) : RiemannHypothesis := by
  intro s hz htriv h1
  have h0 : s ≠ 0 := by
    intro he
    rw [he, riemannZeta_zero] at hz
    norm_num at hz
  apply le_antisymm
  · exact le_of_not_gt fun hs => zero_free h hs h1 hz
  · by_contra! hs
    have hg : Gammaℝ s ≠ 0 := by
      intro hg0
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg0
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n => exact htriv ⟨n, by rw [hn, Nat.cast_succ]; ring⟩
    rw [riemannZeta_def_of_ne_zero h0] at hz
    have hc : completedRiemannZeta s = 0 := (div_eq_zero_iff.mp hz).resolve_right hg
    have hr : 1 / 2 < (1 - s).re := by rw [sub_re, one_re]; linarith
    have h10 : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
    have h11 : 1 - s ≠ 1 := fun he => h0 (by linear_combination -he)
    apply zero_free h hr h11
    rw [riemannZeta_def_of_ne_zero h10, completedRiemannZeta_one_sub, hc, zero_div]

end ValuationLattice

open ValuationLattice in
theorem OMA.solution : type_of% @OMA.S_mo_465877_c2.main :=
  ⟨classification, sections, union_sections, eta_eq, eta_mul, rh_of_cancellation⟩

