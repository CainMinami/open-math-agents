import OMAStatements.S_mo_469749_c2

open OMA.S_mo_469749_c2
open Filter Topology

namespace AdelicLog

private lemma real_pos (t : IdeleQ) : 0 < ‖(t : AdeleQ).1‖ := by
  have h : (t : AdeleQ).1 * (↑t⁻¹ : AdeleQ).1 = 1 :=
    congrArg Prod.fst t.val_inv
  exact norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one h)

private lemma local_prod (t : IdeleQ) (p : Nat.Primes) :
    ‖(t : AdeleQ).2 p‖ * ‖(↑t⁻¹ : AdeleQ).2 p‖ = 1 := by
  rw [← norm_mul, show (t : AdeleQ).2 p * (↑t⁻¹ : AdeleQ).2 p = 1 from
    congrArg (fun a : AdeleQ => a.2 p) t.val_inv, norm_one]

private lemma local_pos (t : IdeleQ) (p : Nat.Primes) : 0 < ‖(t : AdeleQ).2 p‖ :=
  lt_of_le_of_ne (norm_nonneg _) (left_ne_zero_of_mul_eq_one (local_prod t p)).symm

private lemma finite_support (t : IdeleQ) :
    Function.HasFiniteMulSupport (fun p : Nat.Primes => ‖(t : AdeleQ).2 p‖) := by
  apply (Filter.eventually_cofinite (p := fun p : Nat.Primes => ‖(t : AdeleQ).2 p‖ = 1)).mp
  filter_upwards [(t : AdeleQ).2.2, (↑t⁻¹ : AdeleQ).2.2] with p h hi
  change ‖(t : AdeleQ).2 p‖ ≤ 1 at h
  change ‖(↑t⁻¹ : AdeleQ).2 p‖ ≤ 1 at hi
  exact le_antisymm h (calc
    1 = ‖(t : AdeleQ).2 p‖ * ‖(↑t⁻¹ : AdeleQ).2 p‖ := (local_prod t p).symm
    _ ≤ ‖(t : AdeleQ).2 p‖ := mul_le_of_le_one_right (norm_nonneg _) hi)

private lemma modulus_pos (t : IdeleQ) : 0 < modulus t := by
  classical
  refine mul_pos (real_pos t) ?_
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (finite_support t).toFinset)
    (fun _ hp => (finite_support t).mem_toFinset.mpr hp)]
  exact Finset.prod_pos fun p _ => local_pos t p

private lemma modulus_mul (s t : IdeleQ) : modulus (s * t) = modulus s * modulus t := by
  unfold modulus
  change ‖(s : AdeleQ).1 * (t : AdeleQ).1‖ *
    (∏ᶠ p : Nat.Primes, ‖(s : AdeleQ).2 p * (t : AdeleQ).2 p‖) = _
  simp only [norm_mul, finprod_mul_distrib (finite_support s) (finite_support t)]
  ring

/- B ∩ K 上的正值连续乘法函数取到最大值。分别乘以 b 和 b⁻¹ 即得等式。 -/
private lemma compact_trivial {G : Type} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (f : B → ℝ) (hf : Continuous f) (hp : ∀ z, 0 < f z)
    (hm : ∀ z w, f (z * w) = f z * f w) (b : B) (hb : b.val ∈ K) :
    f b = 1 := by
  have hc : IsCompact {z : B | z.val ∈ K} :=
    hB.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn ⟨b, hb⟩ hf.continuousOn
  change z.val ∈ K at hz
  have h₁ : f (z * b) ≤ f z := hmax (show (z * b).val ∈ K from K.mul_mem hz hb)
  have h₂ : f (z * b⁻¹) ≤ f z :=
    hmax (show (z * b⁻¹).val ∈ K from K.mul_mem hz (K.inv_mem hb))
  rw [hm] at h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂ (hp b).le
  rw [← hm, inv_mul_cancel_right] at h₃
  exact mul_left_cancel₀ (hp z).ne' ((le_antisymm h₁ h₃).trans (mul_one _).symm)

private lemma trivial_on_inter {G : Type} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (φ : B →* IdeleQ) (hφ : Continuous φ) (b : B) (hb : b.val ∈ K) :
    modulus (φ b) = 1 := by
  have hc : Continuous (fun z => (φ z : AdeleQ)) := Units.continuous_val.comp hφ
  have hr : ‖(φ b : AdeleQ).1‖ = 1 := by
    refine compact_trivial hB hK (fun z => ‖(φ z : AdeleQ).1‖) hc.fst.norm
      (fun z => real_pos _) ?_ b hb
    intro z w
    rw [map_mul]
    exact norm_mul _ _
  have hf (p : Nat.Primes) : ‖(φ b : AdeleQ).2 p‖ = 1 := by
    refine compact_trivial hB hK (fun z => ‖(φ z : AdeleQ).2 p‖)
      ((RestrictedProduct.continuous_eval p).comp hc.snd).norm
      (fun z => local_pos _ _) ?_ b hb
    intro z w
    rw [map_mul]
    exact norm_mul _ _
  simp [modulus, hr, hf]

private lemma independent {G : Type} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (φ : B →* IdeleQ) (hφ : Continuous φ) (b c : B) (k l : K)
    (h : b.val * k.val = c.val * l.val) :
    modulus (φ b) = modulus (φ c) := by
  have hmem : (c⁻¹ * b).val ∈ K := by
    change c.val⁻¹ * b.val ∈ K
    rw [inv_mul_eq_iff_eq_mul.mpr (show b.val = c.val * (l.val * k.val⁻¹) by
      rw [← mul_assoc, ← h, mul_inv_cancel_right])]
    exact K.mul_mem l.property (K.inv_mem k.property)
  have hunit := trivial_on_inter hB hK φ hφ _ hmem
  calc
    modulus (φ b) = modulus (φ (c * (c⁻¹ * b))) := by rw [mul_inv_cancel_left]
    _ = modulus (φ c) := by rw [map_mul, modulus_mul, hunit, mul_one]

private lemma logarithm {G : Type} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} {N A : Subgroup B} {X : Type} [AddCommGroup X]
    (χ : X → B →* IdeleQ)
    (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (hBK : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (hNA : ∀ b : B, ∃ n : N, ∃ a : A, b = n.val * a.val)
    (hc : ∀ x, Continuous (χ x))
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hN : ∀ (x : X) (n : N), χ x n.val = 1) :
    ∃! H : G → (X →+ ℝ), ∀ (n : N) (a : A) (k : K) (x : X),
      Real.exp (H ((n.val * a.val : B).val * k.val) x) = modulus (χ x a.val) := by
  choose b k h using hBK
  have add (g : G) (x y : X) :
      Real.log (modulus (χ (x + y) (b g))) =
      Real.log (modulus (χ x (b g))) + Real.log (modulus (χ y (b g))) := by
    rw [hadd, MonoidHom.mul_apply, modulus_mul,
      Real.log_mul (modulus_pos _).ne' (modulus_pos _).ne']
  let H : G → X →+ ℝ := fun g =>
    { toFun := fun x => Real.log (modulus (χ x (b g)))
      map_zero' := by
        have hz := add g 0 0
        rw [zero_add] at hz
        exact add_left_cancel (hz.symm.trans (add_zero _).symm)
      map_add' := add g }
  have he (n : N) (a : A) (l : K) (x : X) :
      Real.exp (H ((n.val * a.val : B).val * l.val) x) = modulus (χ x a.val) := by
    let g := (n.val * a.val : B).val * l.val
    change Real.exp (Real.log (modulus (χ x (b g)))) = _
    rw [Real.exp_log (modulus_pos _),
      independent hB hK (χ x) (hc x) (b g) (n.val * a.val) (k g) l (h g).symm,
      map_mul, hN, one_mul]
  refine ⟨H, he, ?_⟩
  intro H' he'
  funext g
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n, a, ha⟩ := hNA (b g)
  rw [h g, ha]
  exact Real.exp_injective ((he' n a (k g) x).trans (he n a (k g) x).symm)

/- 若指数级数收敛，通项趋于零，而阶乘的 p 进范数至多为 1。
因此自变量的范数小于 1。再用 vₚ(n!) < n 控制每个非常数项。 -/
private lemma exp_unit {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (h : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℚ_[p])) y) :
    ‖y‖ = 1 := by
  let f (n : ℕ) := x ^ n / (n.factorial : ℚ_[p])
  have hf (n : ℕ) : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hx : ‖x‖ < 1 := by
    obtain ⟨n, hn⟩ := (h.summable.tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℚ_[p])‖ < 1 by simp))).exists
    change ‖x ^ n / (n.factorial : ℚ_[p])‖ < 1 at hn
    rw [norm_div, norm_pow, div_lt_one (norm_pos_iff.mpr (hf n))] at hn
    have hle : ‖(n.factorial : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) (n.factorial : ℤ)
    by_contra! hge
    exact (not_lt_of_ge (one_le_pow₀ hge)) (hn.trans_le hle)
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hxp : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [Padic.norm_p]
    simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).mpr (by simpa using hx)
  have hsmall (n : ℕ) (hn : n ≠ 0) : ‖f n‖ < 1 := by
    unfold f
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hf n))]
    calc
      ‖x ^ n‖ ≤ ‖(p : ℚ_[p]) ^ n‖ := by
        rw [norm_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hxp _
      _ < ‖(n.factorial : ℚ_[p])‖ := by
        rw [Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation (hf n),
          Padic.valuation_natCast, zpow_lt_zpow_iff_right₀ hp', neg_lt_neg_iff]
        exact_mod_cast padicValNat_factorial_lt_of_ne_zero p hn
  have hsum (n : ℕ) : ‖∑ i ∈ Finset.range (n + 1), f i‖ = 1 := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (Padic.norm_eq_of_norm_sub_lt_right ?_).trans ih
      rw [add_sub_cancel_left, ih]
      exact hsmall _ (Nat.succ_ne_zero _)
  apply tendsto_nhds_unique_of_eventuallyEq h.tendsto_sum_nat.norm tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact hsum m

private lemma obstruction (p : Nat.Primes) : ∃ t : IdeleQ, (t : AdeleQ).1 = 1 ∧
    (t : AdeleQ).2 p = (p.1 : ℚ_[p.1]) ∧
    Real.log (modulus t) = -Real.log (p.1 : ℝ) ∧ ¬ ∃ u : AdeleQ, IsExponential u t := by
  classical
  let e : ℚ_[p.1] → FiniteQ :=
    RestrictedProduct.mulSingle (fun q : Nat.Primes => PadicInt.subring q.1) p
  let r : ℚ_[p.1] := p.1
  have hr : r ≠ 0 := by
    unfold r
    exact_mod_cast p.property.ne_zero
  have hu : ((1, e r) : AdeleQ) * (1, e r⁻¹) = 1 := by
    apply Prod.ext
    · exact one_mul _
    change e r * e r⁻¹ = 1
    unfold e
    rw [← RestrictedProduct.mulSingle_mul, mul_inv_cancel₀ hr, RestrictedProduct.mulSingle_one]
  let t : IdeleQ := Units.mkOfMulEqOne _ _ hu
  have hs : (t : AdeleQ).2 p = (p.1 : ℚ_[p.1]) :=
    RestrictedProduct.mulSingle_eq_same _ _ _
  have hother (q : Nat.Primes) (hq : q ≠ p) : ‖(t : AdeleQ).2 q‖ = 1 := by
    change ‖e r q‖ = 1
    unfold e
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hq, norm_one]
  refine ⟨t, rfl, hs, ?_, ?_⟩
  · rw [modulus, finprod_eq_single _ p hother, hs, Padic.norm_p,
      show (t : AdeleQ).1 = 1 from rfl, norm_one, one_mul, Real.log_inv]
  · rintro ⟨u, hu'⟩
    have he := exp_unit (hu'.2 p)
    rw [hs] at he
    exact Padic.norm_p_lt_one.ne he

end AdelicLog

theorem OMA.solution : type_of% @OMA.S_mo_469749_c2.main := by
  constructor
  · intro G _ _ _ B K N A X _ _ _ χ hB hK hBK hNA hc hadd hN
    exact AdelicLog.logarithm χ hB hK hBK hNA hc hadd hN
  · exact AdelicLog.obstruction
