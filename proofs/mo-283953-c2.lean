import OMAStatements.S_mo_283953_c2
import Mathlib

namespace P283953
open OMA.S_mo_283953_c2 Polynomial Filter Topology

lemma coeff_le (f : ℤ[X]) (i : ℕ) : (f.coeff i).natAbs ≤ height f := by
  by_cases h : f.coeff i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun i => (f.coeff i).natAbs) (mem_support_iff.2 h)

lemma height_le (f : ℤ[X]) (n : ℕ) (h : ∀ i, (f.coeff i).natAbs ≤ n) : height f ≤ n :=
  Finset.sup_le fun i _ => h i

lemma one_le_height (f : ℤ[X]) (h : f ≠ 0) : 1 ≤ height f := by
  refine le_trans ?_ (coeff_le f f.natDegree)
  have : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.2 h
  omega

lemma deg {K : Type} [Field K] [NumberField K] {α : K} (ha : IntermediateField.adjoin ℚ {α} = ⊤)
    {f : ℤ[X]} (hf : IsMinPoly α f) : f.natDegree = Module.finrank ℚ K := by
  obtain ⟨hi, hp, h0⟩ := hf
  have hd : f.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h] at h0 hp
    rw [leadingCoeff_C] at hp
    rw [aeval_C] at h0
    have : f.coeff 0 = 0 := by simpa using h0
    omega
  have hprim := hi.isPrimitive hd
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).1 hi
  have h0' : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by
    rw [← h0]; exact aeval_map_algebraMap ℚ α f
  have hm := minpoly.eq_of_irreducible hq h0'
  have hfin := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  rw [ha, IntermediateField.finrank_top'] at hfin
  rw [hfin, ← hm, natDegree_mul_C (by
    simpa using hq.ne_zero), natDegree_map_eq_of_injective (RingHom.injective_int _)]

lemma lin_irred (b : ℤ) : Irreducible (X + C b : ℤ[X]) := by
  have := irreducible_X_sub_C (-b)
  simpa using this

lemma top1 (K : Type) [Field K] [NumberField K] (h : Module.finrank ℚ K = 1) (β : K) :
    IntermediateField.adjoin ℚ {β} = ⊤ := by
  have hb : (⊥ : Subalgebra ℚ K) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  refine top_le_iff.1 fun x _ => ?_
  have hx : x ∈ (⊥ : Subalgebra ℚ K) := hb ▸ Algebra.mem_top
  obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hx
  exact IntermediateField.algebraMap_mem _ q

lemma min_lin {K : Type} [Field K] [NumberField K] (b : ℤ) : IsMinPoly (-(b:K)) (X + C b) := by
  refine ⟨lin_irred b, ?_, by simp⟩
  rw [leadingCoeff_X_add_C]; norm_num

lemma height_lin (b : ℤ) (hb : b.natAbs ≤ 1) : height (X + C b : ℤ[X]) ≤ 1 := by
  refine height_le _ _ fun i => ?_
  rcases i with _ | _ | i
  · simpa using hb
  · simp only [coeff_add, coeff_X, coeff_C]; simp
  · simp only [coeff_add, coeff_X, coeff_C]; simp

lemma set1 : minPolys 1 = {X, X - 1, X + 1} := by
  have key : minPolys 1 = {f | ∃ b : ℤ, b.natAbs ≤ 1 ∧ f = X + C b} := by
    ext f
    constructor
    · rintro ⟨K, _, _, h1, α, ha, hf, hmin⟩
      have hd := deg ha hf
      rw [h1] at hd
      have hh : height f ≤ 1 := by
        have h := hmin (-((0:ℤ):K)) (X + C 0) (top1 K h1 _) (min_lin 0)
        exact h.trans (height_lin 0 (by simp))
      refine ⟨f.coeff 0, (coeff_le f 0).trans hh, ?_⟩
      have hl : f.coeff 1 = 1 := by
        have h1 := (coeff_le f 1).trans hh
        have h2 := hf.2.1
        rw [leadingCoeff, hd] at h2
        omega
      have := eq_X_add_C_of_natDegree_le_one hd.le
      rw [hl] at this
      simpa using this
    · rintro ⟨b, hb, rfl⟩
      refine ⟨ℚ, inferInstance, inferInstance, Module.finrank_self ℚ, -(b:ℚ),
        top1 ℚ (Module.finrank_self ℚ) _, min_lin b, fun β g _ hg => ?_⟩
      exact (height_lin b hb).trans (one_le_height g hg.1.ne_zero)
  rw [key]
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have : b = 0 ∨ b = -1 ∨ b = 1 := by omega
    rcases this with rfl | rfl | rfl
    · left; simp
    · right; left; simp [sub_eq_add_neg]
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp [sub_eq_add_neg]⟩
    · exact ⟨1, by simp, by simp⟩

lemma cnt1 (x : ℕ) (hx : 1 ≤ x) : count 1 x = 3 := by
  have : {f ∈ minPolys 1 | height f ≤ x} = {X, X - 1, X + 1} := by
    rw [set1]
    ext f
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hf
    refine le_trans ?_ hx
    rcases hf with rfl | rfl | rfl
    · simpa using height_lin 0 (by simp)
    · simpa [sub_eq_add_neg] using height_lin (-1) (by simp)
    · simpa using height_lin 1 (by simp)
  rw [count, this, Set.ncard_eq_toFinset_card']
  have h1 : (X : ℤ[X]) ≠ X - 1 := fun h => by simpa using congrArg (eval 0) h
  have h2 : (X : ℤ[X]) ≠ X + 1 := fun h => by simpa using congrArg (eval 0) h
  have h3 : (X - 1 : ℤ[X]) ≠ X + 1 := fun h => by
    have := congrArg (eval 0) h
    norm_num at this
  simp [h1, h2, h3]

lemma bound (n x : ℕ) : {f ∈ minPolys n | height f ≤ x}.Finite ∧ count n x ≤ x * (2 * x + 1) ^ n := by
  let T : Finset ((Fin n → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ => Finset.Icc (-(x:ℤ)) x) ×ˢ Finset.Icc (1:ℤ) x
  let φ : ℤ[X] → (Fin n → ℤ) × ℤ := fun f => (fun i => f.coeff i, f.coeff n)
  have hdeg : ∀ f ∈ {f ∈ minPolys n | height f ≤ x}, f.natDegree = n := by
    rintro f ⟨⟨K, _, _, h1, α, ha, hf, -⟩, -⟩
    rw [deg ha hf, h1]
  have hmap : Set.MapsTo φ {f ∈ minPolys n | height f ≤ x} (T : Set _) := by
    intro f hf
    have hd := hdeg f hf
    obtain ⟨⟨K, _, _, h1, α, ha, hm, -⟩, hh⟩ := hf
    have hc := fun i => (coeff_le f i).trans hh
    have hl := hm.2.1
    rw [leadingCoeff, hd] at hl
    simp only [T, φ, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, ?_⟩
    · have := hc i; omega
    · have := hc n; omega
  have hinj : Set.InjOn φ {f ∈ minPolys n | height f ≤ x} := by
    intro f hf g hg h
    have hf' := hdeg f hf
    have hg' := hdeg g hg
    simp only [φ, Prod.mk.injEq] at h
    ext i
    rcases lt_trichotomy i n with hi | hi | hi
    · exact congrFun h.1 ⟨i, hi⟩
    · rw [hi]; exact h.2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨Set.Finite.of_injOn hmap hinj T.finite_toSet, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn φ hmap hinj T.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]
  refine le_of_eq ?_
  congr 1
  · omega
  · congr 1; omega

lemma lim2 (n : ℕ) : Tendsto (fun x : ℕ => (2 + 1 / (x:ℝ)) ^ n) atTop (𝓝 (2 ^ n)) := by
  have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (2:ℝ)
  simpa using this.pow n

lemma ls (n : ℕ) : limsup (fun x : ℕ => (count n x : ℝ) / (x : ℝ) ^ (n + 1)) atTop ≤ 2 ^ n := by
  rw [← (lim2 n).limsup_eq]
  refine limsup_le_limsup ?_ ?_ (lim2 n).isBoundedUnder_le
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    have h : (count n x : ℝ) ≤ x * (2 * x + 1) ^ n := by exact_mod_cast (bound n x).2
    rw [div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    have : (2 * (x:ℝ) + 1) = (2 + 1 / x) * x := by field_simp
    rw [this, mul_pow]; ring
  · exact IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun x => by positivity)

end P283953

theorem OMA.solution : type_of% @OMA.S_mo_283953_c2.main := by
  refine ⟨P283953.set1, P283953.cnt1, ?_, P283953.bound, P283953.ls⟩
  have h : Filter.Tendsto (fun x : ℕ => (3:ℝ) / (x:ℝ) ^ 2) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    exact (Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  rw [P283953.cnt1 x hx]; norm_num
