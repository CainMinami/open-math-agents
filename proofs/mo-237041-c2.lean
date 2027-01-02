import OMAStatements.S_mo_237041_c2

open OMA.S_mo_237041_c2 Polynomial NumberField Matrix
open scoped NumberField ComplexOrder

noncomputable section
namespace HankelProof

/- 下文将验证 p 正是整数例子的 Gram 特征多项式。
   在 5 处用 Eisenstein 判据，在 3 处构造根集上的对换。 -/
def p : ℤ[X] :=
  X^5 - C 45 * X^4 + C 720 * X^3 - C 4890 * X^2 + C 12140 * X - C 2085

abbrev q := p.map (algebraMap ℤ ℚ)

lemma deg : p.natDegree = 5 := by
  unfold p
  compute_degree!

lemma mon : p.Monic := by
  rw [Monic, leadingCoeff, deg]
  norm_num [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

lemma irr : Irreducible q := by
  apply mon.irreducible_iff_irreducible_map_fraction_map.mp
  have hp : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr (by norm_num)
  have hd : p.degree = 5 := by rw [degree_eq_natDegree mon.ne_zero, deg]; norm_num
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ mon.isPrimitive
  · rw [mon.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro i hi
    have hi' : i < 5 := by rw [hd] at hi; exact_mod_cast hi
    interval_cases i <;>
      norm_num [Ideal.mem_span_singleton, p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  · rw [hd]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [p]

/- 模 3 时，五个根互异，其中恰有三个被 Frobenius 固定。 -/
lemma swap_mod {K ι : Type} [CommRing K] [IsDomain K] [Fintype ι] [DecidableEq ι]
    (h3 : (3 : K) = 0) (hc : Fintype.card ι = 5)
    (f : ι → K) (σ : Equiv.Perm ι)
    (h : (∏ i, (X - C (f i))) = X^5 - X)
    (hs : ∀ i, f (σ i) = f i ^ 3) : σ.IsSwap := by
  classical
  have hsep : (X^5 - X : K[X]).Separable := by
    have ht : (3 : K[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : K →+* K[X]) h3
    refine ⟨-25 * X^3, 5 * X^4 - 1, ?_⟩
    rw [derivative_sub, derivative_X_pow, derivative_X]
    norm_num [map_ofNat]
    linear_combination 5 * X^4 * ht
  have hn := nodup_roots hsep
  rw [← h, Finset.prod_eq_multiset_prod] at hn
  have hn' : (Finset.univ.val.map f).Nodup := by
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map f), Multiset.map_map]
    exact hn
  have inj : Function.Injective f := fun i j hij =>
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hn' i (Finset.mem_univ _)
      j (Finset.mem_univ _) hij
  have him : (σ.supportᶜ.image f) = {0, 1, -1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_compl, Equiv.Perm.mem_support,
      not_not, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have he := hs i
      rw [hi] at he
      have hz : f i * (f i - 1) * (f i + 1) = 0 := by linear_combination -he
      simpa [mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero, or_assoc] using hz
    · intro hx
      have hz : x ^ 5 - x = 0 := by rcases hx with rfl | rfl | rfl <;> norm_num
      have hprod := congrArg (Polynomial.eval x) h
      simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, hz] at hprod
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
      have e : f i = x := (sub_eq_zero.mp hi).symm
      refine ⟨i, inj ?_, e⟩
      rw [hs, e]
      rcases hx with rfl | rfl | rfl <;> norm_num
  have hne : (1 : K) ≠ -1 := by
    intro he
    exact one_ne_zero (show (1 : K) = 0 by linear_combination h3 - he)
  have hf := Finset.card_image_of_injective σ.supportᶜ inj
  rw [him, Finset.card_compl, hc] at hf
  have hu : ({0, 1, -1} : Finset K).card = 3 := by simp [hne]
  rw [hu] at hf
  rw [← Equiv.Perm.card_support_eq_two]
  omega

section
variable (L : Type) [Field L] [NumberField L]
  [hsplit : Fact ((q.map (algebraMap ℚ L)).Splits)]

def integralRoot (x : q.rootSet L) : 𝓞 L :=
  ⟨x.val, p, mon, by rw [← aeval_def, ← aeval_map_algebraMap ℚ]; exact (mem_rootSet.mp x.prop).2⟩

lemma factor :
    (∏ x : q.rootSet L, (X - C (integralRoot L x))) = p.map (algebraMap ℤ (𝓞 L)) := by
  classical
  apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]
  have he := hsplit.out.eq_prod_roots_of_monic ((mon.map _).map _)
  rw [show p.map (algebraMap ℤ L) = q.map (algebraMap ℚ L) by
    rw [q, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]]
  refine Eq.trans ?_ he.symm
  change (∏ x : q.rootSet L, (X - C x.val)) = _
  rw [← Finset.prod_subtype (q.rootSet L).toFinset (by simp) (fun x => X - C x)]
  simp only [Finset.prod_eq_multiset_prod, rootSet_def, Finset.toFinset_coe,
    Multiset.toFinset_val, aroots_def, (nodup_roots irr.separable.map).dedup]

lemma card_five : Fintype.card (q.rootSet L) = 5 := by
  rw [card_rootSet_eq_natDegree irr.separable hsplit.out, q, natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℚ), deg]

open scoped Classical
variable [IsGalois ℚ L]

/- 在包含全部根的 Galois 数域中，取 3 上方的素理想并提升 Frobenius。 -/
lemma has_swap : ∃ τ ∈ (Gal.galActionHom q L).range, τ.IsSwap := by
  classical
  let P := Ideal.span {(3 : ℤ)}
  have : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr (by norm_num)
  obtain ⟨Q, -, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L))
    (by rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))]
        exact bot_le)
  have hm : (3 : 𝓞 L) ∈ Q := by
    have hh : (3 : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 L)) Q := by
      rw [he]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa only [Ideal.mem_comap, map_ofNat] using hh
  have hn : Q ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.mem_bot] at hm
    norm_num at hm
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  let := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (Gal(L/ℚ)) Q
  let π := Ideal.Quotient.mk Q
  have ht : (3 : 𝓞 L ⧸ Q) = 0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  refine ⟨_, ⟨Gal.restrict q L g, rfl⟩, swap_mod ht (card_five L)
    (fun x => π (integralRoot L x)) _ ?_ ?_⟩
  · have hr := congrArg (Polynomial.map π) (factor L)
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hr
    rw [hr]
    simp only [p, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C]
    simp only [map_ofNat]
    have ht' : (3 : (𝓞 L ⧸ Q)[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : _ →+* (𝓞 L ⧸ Q)[X]) ht
    linear_combination (-15 * X^4 + 240 * X^3 - 1630 * X^2 + 4047 * X - 695) * ht'
  · intro x
    have hc : Nat.card (ℤ ⧸ Q.under ℤ) = 3 := by
      rw [show Q.under ℤ = P from he]
      exact (Nat.card_congr (Int.quotientSpanNatEquivZMod 3).toEquiv).trans
        (by rw [Nat.card_eq_fintype_card, ZMod.card])
    have ha : integralRoot L ((Gal.galActionHom q L (Gal.restrict q L g)) x) =
        g • integralRoot L x := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      exact (Gal.galActionHom_restrict q L g x).trans
        (algebraMap_galRestrict_apply ℤ g (integralRoot L x)).symm
    rw [ha, ← hc, ← map_pow, Ideal.Quotient.eq]
    exact hg _

/- 五次不可约性保证群阶被 5 整除，结合对换得到整个对称群。 -/
include L in
lemma nonsolvable_aux : ¬ Group.IsSolvable q.Gal := by
  classical
  intro h
  have hc := card_five L
  obtain ⟨τ, hm, ht⟩ := has_swap L
  have top : (Gal.galActionHom q L).range = ⊤ := by
    apply Equiv.Perm.subgroup_eq_top_of_swap_mem _ _ hm ht
    · rw [hc]; decide
    · rw [card_rootSet_eq_natDegree irr.separable hsplit.out]
      have hd : q.natDegree = 5 := by
        rwa [card_rootSet_eq_natDegree irr.separable hsplit.out] at hc
      simpa only [Fintype.card_eq_nat_card,
        Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective q L)).toEquiv.symm]
        using Gal.prime_degree_dvd_card irr (by rw [hd]; decide)
  exact Equiv.Perm.not_isSolvable (q.rootSet L)
    (by rw [Cardinal.mk_fintype, hc]; norm_num)
    (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp top))
end

lemma splitting_gal {F : Type} [Field F] {f : F[X]} (h : f.Separable) :
    IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field h

lemma nonsolvable : ¬ Group.IsSolvable q.Gal := by
  have : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  have : NumberField q.SplittingField := NumberField.of_module_finite ℚ _
  have : IsGalois ℚ q.SplittingField := splitting_gal irr.separable
  exact nonsolvable_aux q.SplittingField

/- 卷积关系前补零与后补零都给出更宽窗口上的关系。
   若原核非零，前补零的像严格小于新核。 -/
def shift (m : ℕ) : (Fin m → ℂ) →ₗ[ℂ] (Fin (m+1) → ℂ) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' t x := by ext i; cases i using Fin.cases <;> simp

lemma rank_step (n m : ℕ) (c : ℕ → ℂ) (h : (hankel (n+1) m c).rank < m) :
    (hankel n (m+1) c).rank ≤ (hankel (n+1) m c).rank := by
  let K := LinearMap.ker (hankel (n+1) m c).mulVecLin
  let J := LinearMap.ker (hankel n (m+1) c).mulVecLin
  have hi : Function.Injective (shift m) := by
    intro x y he
    funext j
    simpa [shift] using congrFun he j.succ
  have hs : K.map (shift m) ≤ J := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change (∑ j : Fin (m+1), c (i.val+j.val) * (Fin.cons 0 x : Fin (m+1) → ℂ) j) = 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, Fin.val_succ]
    have hh := congrFun (LinearMap.mem_ker.mp hx) i.succ
    change (∑ j : Fin m, c (i.val + 1 + j.val) * x j) = 0 at hh
    simpa only [Nat.add_assoc, Nat.add_comm 1] using hh
  have ht (x : Fin m → ℂ) (hx : x ∈ K) : (Fin.snoc x 0 : Fin (m+1) → ℂ) ∈ J := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (∑ j : Fin (m+1), c (i.val+j.val) * (Fin.snoc x 0 : Fin (m+1) → ℂ) j) = 0
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Fin.val_castSucc]
    exact congrFun (LinearMap.mem_ker.mp hx) i.castSucc
  have hd (a b : ℕ) : (hankel a b c).rank +
      Module.finrank ℂ (LinearMap.ker (hankel a b c).mulVecLin) = b := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      (hankel a b c).mulVecLin.finrank_range_add_finrank_ker
  have hd₁ : (hankel (n+1) m c).rank + Module.finrank ℂ K = m := hd _ _
  have hd₂ : (hankel n (m+1) c).rank + Module.finrank ℂ J = m+1 := hd _ _
  have hlt : K.map (shift m) < J := by
    refine lt_of_le_not_ge hs ?_
    intro hle
    have zero : ∀ i : ℕ, ∀ hi : i < m, ∀ x ∈ K, x ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero =>
        intro hj x hx
        obtain ⟨y, _, hy⟩ := hle (ht x hx)
        have e := congrFun hy (Fin.castSucc (⟨0, hj⟩ : Fin m))
        rw [Fin.snoc_castSucc] at e
        exact e.symm
      | succ i ih =>
        intro hj x hx
        obtain ⟨y, hy, he⟩ := hle (ht x hx)
        have e := congrFun he (Fin.castSucc (⟨i+1, hj⟩ : Fin m))
        rw [Fin.snoc_castSucc] at e
        let k : Fin m := ⟨i, by omega⟩
        change (Fin.cons 0 y : Fin (m+1) → ℂ) k.succ = _ at e
        rw [Fin.cons_succ] at e
        exact e.symm.trans (ih k.isLt y hy)
    have hb : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      exact funext fun i => zero i i.isLt x hx
    rw [hb, finrank_bot] at hd₁
    omega
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [← (Submodule.equivMapOfInjective _ hi K).finrank_eq] at hdim
  omega

lemma rank_le_of_wider {a b u v r : ℕ} {c : ℕ → ℂ}
    (hs : a + b = u + v) (hle : b ≤ v) (hr : r < b)
    (h : (hankel a b c).rank ≤ r) : (hankel u v c).rank ≤ r := by
  induction hle generalizing u with
  | refl =>
    have : u = a := by omega
    rwa [this]
  | @step v hv ih =>
    have hh := ih (u := u+1) (by omega)
    exact (rank_step u v c (lt_of_le_of_lt hh (lt_of_lt_of_le hr hv))).trans hh

/- 保持样本总长度不变。一个方向将窗口扩至 n+ℓ-r-1 再转置，
   另一个方向从 r+1 列直接扩至 ℓ 列。 -/
lemma short_rank (n ℓ : ℕ) (c : ℕ → ℂ) (r : ℕ) (hl : ℓ < n) (hr : r < ℓ) :
    (hankel n ℓ c).rank ≤ r ↔
      ∃ a : Fin (r+1) → ℂ, a ≠ 0 ∧
        ∀ i : Fin (n + ℓ - (r+1)), ∑ j : Fin (r+1), c (i.val + j.val) * a j = 0 := by
  let m := n + ℓ - (r+1)
  have he : (hankel n ℓ c).rank ≤ r ↔ (hankel m (r+1) c).rank ≤ r := by
    constructor
    · intro h
      have ht : (hankel m (r+1) c) = (hankel (r+1) m c)ᵀ := by
        apply Matrix.ext
        intro i j
        exact congrArg c (Nat.add_comm _ _)
      rw [ht, Matrix.rank_transpose]
      exact rank_le_of_wider (by omega) (by omega) hr h
    · intro h
      exact rank_le_of_wider (by omega) (by omega) (by omega) h
  rw [he]
  let T := (hankel m (r+1) c).mulVecLin
  have hd : (hankel m (r+1) c).rank + Module.finrank ℂ (LinearMap.ker T) = r+1 := by
    simpa only [Matrix.rank, T, Module.finrank_pi, Fintype.card_fin] using
      T.finrank_range_add_finrank_ker
  have hk : (hankel m (r+1) c).rank ≤ r ↔ 0 < Module.finrank ℂ (LinearMap.ker T) := by
    omega
  rw [hk, Module.finrank_pos_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.ker T)
    exact ⟨x.val, fun h0 => hx (Subtype.ext h0), fun i =>
      congrFun (LinearMap.mem_ker.mp x.prop) i⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, LinearMap.mem_ker.mpr (funext h)⟩, 0, fun hh => hx (congrArg Subtype.val hh)⟩

def dataSeq : ℕ → ℤ := fun i => [1, 0, 1, 2, -1, 0, -2, 0, 0, 2].getD i 0

def H := hankel 6 5 (fun i => dataSeq i)

def G : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    ([[7, 0, 2, -2, -3], [0, 10, 0, 1, -8], [2, 0, 10, 0, 1],
      [-2, 1, 0, 9, -2], [-3, -8, 1, -2, 9]].getD i.val []).getD j.val 0

set_option maxHeartbeats 1200000 in
lemma gram : Hᴴ * H = G := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, hankel, dataSeq, G, Matrix.mul_apply, Fin.sum_univ_succ,
      List.getD]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2800000 in
lemma gram_poly : (Hᴴ * H).charpoly = q.map (algebraMap ℚ ℂ) := by
  rw [q, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [gram, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Matrix.submatrix_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num [G, Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.succAbove, Fin.lt_def,
    Fin.ext_iff, Fin.val_ofNat, List.getD,
    p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, map_ofNat]
  ring

end HankelProof

open HankelProof

theorem OMA.solution : type_of% @OMA.S_mo_237041_c2.main := by
  constructor
  swap
  · intro n ℓ _ hl c r hr
    exact short_rank n ℓ c r hl hr
  have hp := Matrix.posSemidef_conjTranspose_mul_self H
  let t := hp.isHermitian.eigenvalues (0 : Fin 5)
  let s := Real.sqrt t
  have he : (s : ℂ)^2 = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hp.eigenvalues_nonneg _)]
  have hz : (Hᴴ * H).charpoly.IsRoot ((s : ℂ)^2) := by
    rw [he, hp.isHermitian.charpoly_eq, Polynomial.IsRoot.def, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5))
    rw [eval_sub, eval_X, eval_C]
    exact sub_self _
  refine ⟨6, 5, by decide, by decide, dataSeq, s, Real.sqrt_nonneg _, hz, ?_⟩
  intro h
  apply nonsolvable
  apply isSolvable_gal_of_irreducible ((solvableByRad ℚ ℂ).pow_mem h 2) irr
  rwa [gram_poly, Polynomial.IsRoot.def, eval_map_algebraMap] at hz
