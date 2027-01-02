import OMAReductions.R_arxiv_2509_20144_R1

/-! Logarithmic product formula for p-units in number fields via CRT and the Iwasawa p-adic logarithm. -/

-- Credit: @Qwert-ly

namespace OMA.S_arxiv_2509_20144
noncomputable section

open Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

-- The logarithm series is the limit of ((1 + h) ^ p ^ n - 1) / p ^ n, which is visibly additive.
private lemma log_limit {h : ℚ_[p]} (hh : ‖h‖ < 1) :
    Tendsto (fun n => ((1 + h) ^ p ^ n - 1) / (p : ℚ_[p]) ^ n) atTop
      (𝓝 (∑' k : ℕ, (-1 : ℚ_[p]) ^ k * h ^ (k + 1) / ((k : ℚ_[p]) + 1))) := by
  have hp := (Fact.out : p.Prime).pos
  have h1 : Tendsto (fun n => ((p ^ n - 1 : ℕ) : ℚ_[p])) atTop (𝓝 (-1)) := by
    simpa [Nat.cast_sub (Nat.one_le_pow _ _ hp)] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).sub_const 1
  have hc (k : ℕ) : Tendsto (fun n => ((p ^ n - 1).choose k : ℚ_[p])) atTop (𝓝 ((-1) ^ k)) := by
    have e := ascPochhammer_eval_neg_eq_descPochhammer _ (-1 : ℚ_[p]) k
    rw [neg_neg, ascPochhammer_eval_one] at e
    have := (((descPochhammer ℚ_[p] k).continuous.tendsto _).comp h1).div_const (k.factorial : ℚ_[p])
    simp only [Function.comp_def, ← Nat.cast_choose_eq_descPochhammer_div] at this
    convert this using 2
    rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), e]
    simp [← mul_assoc, ← mul_pow]
  have ht := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖‖h‖‖ < 1 by rwa [norm_norm])
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun n k : ℕ => ((p ^ n - 1).choose k : ℚ_[p]) * h ^ (k + 1) / ((k : ℚ_[p]) + 1))
    ((summable_nat_add_iff 1).mpr ht)
    (fun k => ((hc k).mul_const _).div_const _)
    (Eventually.of_forall fun n k => ?_)).congr fun n => ?_
  · rw [norm_div, norm_mul, norm_pow, pow_one, ← Nat.cast_add_one,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr k.succ_ne_zero), Padic.valuation_natCast,
      zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..))
      (mod_cast Nat.le_of_dvd k.succ_pos (pow_padicValNat_dvd (p := p))) (by positivity) (by positivity)
  · obtain ⟨M, hM⟩ : ∃ M, p ^ n = M + 1 := Nat.exists_eq_add_one.mpr (pow_pos hp n)
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), Nat.cast_zero, zero_mul, zero_div],
      ← Nat.cast_pow, hM, eq_div_iff (Nat.cast_ne_zero.mpr M.succ_ne_zero), add_comm 1 h, add_pow,
      Finset.sum_range_succ' _ (M + 1), Finset.sum_mul]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_mul_div, div_eq_iff (Nat.cast_add_one_ne_zero k)]
    have := congrArg (Nat.cast : ℕ → ℚ_[p]) (Nat.add_one_mul_choose_eq M k)
    push_cast at this ⊢
    linear_combination h ^ (k + 1) * this

private def small (x : ℚ_[p]) := (x * (p : ℚ_[p]) ^ (-x.valuation)) ^ (p - 1) - 1

private lemma small_lt {x : ℚ_[p]} (hx : x ≠ 0) : ‖small x‖ < 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu : ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow,
      ← zpow_add₀ hp, add_neg_cancel, zpow_zero]
  let u : ℤ_[p] := ⟨_, hu.le⟩
  have hu' : IsUnit u := PadicInt.isUnit_iff.mpr hu
  change ‖u ^ (p - 1) - 1‖ < 1
  rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one (hu'.map PadicInt.toZMod).ne_zero, sub_self]

private lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    iwasawaLog p (x * y) = iwasawaLog p x + iwasawaLog p y := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : 1 + small (x * y) = (1 + small x) * (1 + small y) := by
    simp only [small, add_sub_cancel]
    rw [Padic.valuation_mul hx hy, neg_add, zpow_add₀ hp, mul_mul_mul_comm, mul_pow]
  have hl := log_limit (small_lt hx)
  have := hl.add (((hl.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)).add_const 1).mul
    (log_limit (small_lt hy)))
  rw [mul_zero, zero_add, one_mul] at this
  simp only [iwasawaLog]
  rw [← add_div]
  congr 1
  refine tendsto_nhds_unique (log_limit (small_lt (mul_ne_zero hx hy))) (this.congr fun n => ?_)
  erw [he, mul_pow]
  field_simp
  ring

private lemma log_pow (n : ℕ) : iwasawaLog p ((p : ℚ_[p]) ^ n) = 0 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp [iwasawaLog, hp]

private lemma log_prod {ι : Type} (f : ι → ℚ_[p]) (s : Finset ι)
    (h : ∏ i ∈ s, f i ≠ 0) :
    ∑ i ∈ s, iwasawaLog p (f i) = iwasawaLog p (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (log_pow (p := p) 0).symm
  | cons a s ha ih =>
    rw [Finset.prod_cons, mul_ne_zero_iff] at h
    rw [Finset.sum_cons, Finset.prod_cons, log_mul h.1 h.2, ih h.2]

-- The CRT decomposition on geometric points groups the embeddings by
-- the minimal polynomial of the image of the generator over the local field.
private lemma norm_roots {K : Type} [Field K] [CharZero K]
    (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] [DecidableEq E]
    {f : Polynomial K} (hf : f.Monic) (hi : Irreducible f) (q : Polynomial K) :
    algebraMap K E (Algebra.norm K (aeval (AdjoinRoot.root f) q)) =
      ∏ z : {z : E // z ∈ f.aroots E}, aeval z.val q := by
  have : Fact (Irreducible f) := ⟨hi⟩
  have := hf.finite_adjoinRoot
  rw [Algebra.norm_eq_prod_embeddings K E]
  exact Fintype.prod_equiv (AdjoinRoot.equiv E K f hf.ne_zero) _ _ fun σ => (aeval_algHom_apply σ _ _).symm

variable {g : Polynomial ℚ}

private lemma norm_product (hg : g.Monic) (hi : Irreducible g)
    [Fintype (LocalFactor p g)] (q : Polynomial ℚ) :
    ∏ f : LocalFactor p g, Algebra.norm ℚ_[p] (aeval (AdjoinRoot.root f.val) (q.map (algebraMap ℚ ℚ_[p]))) =
      algebraMap ℚ ℚ_[p] (Algebra.norm ℚ (aeval (AdjoinRoot.root g) q)) := by
  classical
  let E := AlgebraicClosure ℚ_[p]
  apply (algebraMap ℚ_[p] E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply ℚ ℚ_[p] E, norm_roots E hg hi]
  have min (f : LocalFactor p g) {z : E} (hz : z ∈ f.val.aroots E) : f.val = minpoly ℚ_[p] z :=
    minpoly.eq_of_irreducible_of_monic f.2.2.1 (mem_aroots.mp hz).2 f.2.1
  have root (z : E) : z ∈ g.aroots E ↔ aeval z (g.map (algebraMap ℚ ℚ_[p])) = 0 := by
    rw [aeval_map_algebraMap, mem_aroots, and_iff_right hg.ne_zero]
  let j (a : Σ f : LocalFactor p g, {z : E // z ∈ f.val.aroots E}) : {z : E // z ∈ g.aroots E} :=
    ⟨a.2.val, (root _).mpr (aeval_eq_zero_of_dvd_aeval_eq_zero a.1.2.2.2 (mem_aroots.mp a.2.2).2)⟩
  have bij : j.Bijective := by
    refine ⟨fun a b e => ?_, fun z => ?_⟩
    · have e : a.2.val = b.2.val := congrArg Subtype.val e
      exact Sigma.subtype_ext (Subtype.ext (by rw [min _ a.2.2, min _ b.2.2, e])) e
    · have he := (root _).mp z.2
      have hz : IsIntegral ℚ_[p] z.val := ⟨_, hg.map _, he⟩
      exact ⟨⟨⟨_, minpoly.monic hz, minpoly.irreducible hz, minpoly.dvd _ _ he⟩, z.val,
        mem_aroots.mpr ⟨minpoly.ne_zero hz, minpoly.aeval ℚ_[p] z.val⟩⟩, rfl⟩
  refine Eq.trans ?_ (Fintype.prod_bijective j bij (fun a => aeval a.2.val q) _ fun _ => rfl)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [norm_roots E f.2.1 f.2.2.1]
  exact Finset.prod_congr rfl fun z _ => aeval_map_algebraMap ℚ_[p] z.val q

private lemma clear_norm [Fact (Irreducible g)] {x : AdjoinRoot g}
    (hx : ∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * x)) :
    ∃ (m : ℕ) (a : ℤ), (a : ℚ) = (p : ℚ) ^ m * Algebra.norm ℚ x := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hm)
  rw [map_mul, map_pow, Algebra.norm_natCast, ← pow_mul] at ha
  exact ⟨_, a, ha⟩

private lemma log_integer {a : ℤ} {n : ℕ} (ha : a.natAbs ∣ p ^ n) :
    iwasawaLog p (a : ℚ_[p]) = 0 := by
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ha
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : (a : ℚ_[p]) * a = (p : ℚ_[p]) ^ (r * 2) := by
    rw [pow_mul, sq]
    exact_mod_cast show a * a = (p : ℤ) ^ r * p ^ r by
      rw [← Int.natAbs_mul_self' a, hr]; push_cast; rfl
  have hn : (a : ℚ_[p]) ≠ 0 := left_ne_zero_of_mul (he.trans_ne (pow_ne_zero _ hp))
  have hz := log_pow (p := p) (r * 2)
  rw [← he, log_mul hn hn, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private lemma global_log (hi : Irreducible g) {x : AdjoinRoot g} (hx : IsPUnit p x) :
    let t := algebraMap ℚ ℚ_[p] (Algebra.norm ℚ x)
    t ≠ 0 ∧ iwasawaLog p t = 0 := by
  have : Fact (Irreducible g) := ⟨hi⟩
  obtain ⟨y, hy, hx', hy'⟩ := hx
  obtain ⟨m, a, ha⟩ := clear_norm hx'
  obtain ⟨n, b, hb⟩ := clear_norm hy'
  have hxy : Algebra.norm ℚ x * Algebra.norm ℚ y = 1 := by rw [← map_mul, hy, map_one]
  have hab : (a : ℚ) * (b : ℚ) = (p : ℚ) ^ (m + n) := by
    rw [ha, hb, mul_mul_mul_comm, hxy, mul_one, pow_add]
  have hd : a ∣ ((p ^ (m + n) : ℕ) : ℤ) := ⟨b, by exact_mod_cast hab.symm⟩
  have hz := log_integer (p := p) (Int.dvd_natCast.mp hd)
  have he := congrArg (algebraMap ℚ ℚ_[p]) ha
  rw [map_intCast, map_mul, map_pow, map_natCast] at he
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht := (_root_.map_ne_zero (algebraMap ℚ ℚ_[p])).mpr (left_ne_zero_of_mul_eq_one hxy)
  rw [he, log_mul (pow_ne_zero m hp) ht, log_pow, zero_add] at hz
  exact ⟨ht, hz⟩

end
end OMA.S_arxiv_2509_20144

section
open OMA.S_arxiv_2509_20144

theorem OMA.solution : OMA.R_arxiv_2509_20144_R1.H2 := by
  intro p _ g hg hi _ x hx
  have he := norm_product (p := p) hg hi (AdjoinRoot.modByMonicHom hg x)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_leftInverse hg x] at he
  obtain ⟨hn, hz⟩ := global_log hi hx
  rw [← he] at hn hz
  simp only [logNorm, Finset.sum_neg_distrib, neg_eq_zero]
  exact (log_prod _ _ hn).trans hz

end
