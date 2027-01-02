import OMAStatements.S_mo_378422_c2

namespace CompactProjections

open Set Metric Topology Filter
open scoped Ring

variable {A : Type} [CStarAlgebra A] {p q : A}

def P (A : Type) [CStarAlgebra A] : Set A :=
  {x | IsStarProjection x ∧ x ≠ 0 ∧ x ≠ 1}

lemma compl_mem (hp : p ∈ P A) : 1 - p ∈ P A :=
  ⟨hp.1.one_sub, sub_ne_zero.mpr hp.2.2.symm, fun h => hp.2.1 (sub_eq_self.mp h)⟩

-- 相近投影由可逆元 yx + (1-y)(1-x) 共轭。连通性将相似关系推广到整个 P。
lemma similar (hc : IsConnected (P A)) (hp : p ∈ P A) (hq : q ∈ P A) : IsConj p q := by
  refine hc.2.induction₂ IsConj (fun x hx => ?_) (fun _ _ _ _ _ _ => .trans)
    (fun _ _ _ _ => .symm) hp hq
  have xx : x * x = x := hx.1.isIdempotentElem
  have h : ∀ᶠ y in 𝓝 x, IsUnit (y * x + (1 - y) * (1 - x)) :=
    (by fun_prop : Continuous fun y => y * x + (1 - y) * (1 - x)).tendsto' x 1
      (by simp [xx, hx.1.one_sub.isIdempotentElem.eq]) (Units.nhds 1)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  have yy : y * y = y := hy'.1.isIdempotentElem
  refine ⟨hy.unit, ?_⟩
  simp only [SemiconjBy, IsUnit.unit_spec, add_mul, mul_add, mul_assoc, xx, sub_mul, one_mul,
    mul_sub, mul_one, yy, sub_self, add_zero, ← mul_assoc y y x]

noncomputable def off (p : A) : Submodule ℂ A :=
  LinearMap.eqLocus (.mulRight ℂ p) .id ⊓ LinearMap.ker (.mulLeft ℂ p)

-- 将 (1-p)Ap 的一个小闭球实现为紧集的闭子集，再用 Riesz 定理。
-- 图投影的构造参考 leslie townes 在 https://mathoverflow.net/a/514747 的回答。
lemma off_finite (hk : IsCompact (P A)) (hp : p ∈ P A) : FiniteDimensional ℂ (off p) := by
  have pp : p * p = p := hp.1.isIdempotentElem
  have sp := hp.1.isSelfAdjoint.star_eq
  have cd : Continuous fun r : A => r * p + (1 - p) := by fun_prop
  obtain ⟨ε, he, he'⟩ := nhds_basis_closedBall.mem_iff.mp
    (cd.tendsto' p 1 (by simp [pp]) (Units.nhds 1))
  let f (r : A) := (1 - p) * r * p * (r * p + (1 - p))⁻¹ʳ
  have cf : ContinuousOn f (insert 0 (insert 1 (P A)) ∩ closedBall p ε) := fun r hr =>
    ((by fun_prop : Continuous fun y => (1 - p) * y * p).continuousAt.mul
      ((NormedRing.inverse_continuousAt (he' hr.2).unit).comp_of_eq cd.continuousAt
        (he' hr.2).unit_spec.symm)).continuousWithinAt
  have hK := (((hk.insert 1).insert 0).inter_right isClosed_closedBall).image_of_continuousOn cf
  let g (x : A) := (p + x) * (1 + star x * x)⁻¹ʳ * star (p + x)
  have cb : Continuous fun x : A => 1 + star x * x := by fun_prop
  have g0 : g 0 = p := by simp [g, sp, pp]
  have cg : Tendsto g (𝓝 0) (𝓝 p) := g0 ▸
    ((by fun_prop : Continuous fun x => p + x).continuousAt.mul
      ((NormedRing.inverse_continuousAt 1).comp_of_eq cb.continuousAt (by simp))).mul
      (by fun_prop : Continuous fun x => star (p + x)).continuousAt
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (cb.tendsto' 0 1 (by simp) (Units.nhds 1))
      (cg (closedBall_mem_nhds p he)))
  have emb : IsClosedEmbedding ((↑) : off p → A) :=
    ((isClosed_eq (continuous_mul_const p) continuous_id).inter
      (isClosed_eq (continuous_const_mul p) continuous_const)).isClosedEmbedding_subtypeVal
  apply FiniteDimensional.of_isCompact_closedBall ℂ hδ (c := (0 : off p))
  refine (emb.isCompact_preimage hK).of_isClosed_subset isClosed_closedBall ?_
  rintro ⟨x, (xp : x * p = x), (px : p * x = 0)⟩ h
  obtain ⟨hu, hr⟩ := sub (a := x) h
  have h' : star x * p = 0 := by simpa [sp] using congrArg star px
  have k : g x * (p + x) = p + x := by
    have e : star (p + x) * (p + x) = (1 + star x * x) * p := by
      simp [add_mul, mul_add, sp, pp, px, h', mul_assoc, xp]
    rw [mul_assoc, e, ← mul_assoc, Ring.inverse_mul_cancel_right _ _ hu, add_mul, pp, xp]
  have hg : IsStarProjection (g x) :=
    ⟨show g x * ((p + x) * _ * _) = g x by rw [← mul_assoc, ← mul_assoc, k],
      ((IsSelfAdjoint.one A).add (.star_mul_self x)).ringInverse.conjugate _⟩
  refine ⟨g x, ⟨by simp [P, hg]; tauto, hr⟩, ?_⟩
  have xx : x * x = 0 := by simpa [mul_assoc, px] using congrArg (· * x) xp.symm
  have a : (1 - p) * (p + x) = x * (p + x) := by
    simp [sub_mul, mul_add, pp, px, xp, xx]
  have : (1 - p) * g x = x * g x := by simp only [g, ← mul_assoc, a]
  have e : (1 - p) * g x * p = x * (g x * p + (1 - p)) := by
    simp [this, mul_add, mul_sub, xp, mul_assoc]
  simp only [f, e]
  exact Ring.mul_inverse_cancel_right _ _ (he' hr)

-- 由 up = (1-p)u，x 由四个元素 (1-p)axbp (a, b ∈ {1, u}) 决定。
lemma finite_alg (hk : IsCompact (P A)) (hc : IsConnected (P A)) (hp : p ∈ P A) :
    FiniteDimensional ℂ A := by
  have := off_finite hk hp
  obtain ⟨u, hu⟩ := similar hc hp (compl_mem hp)
  have pp : p * p = p := hp.1.isIdempotentElem
  let F (a b : A) : A →ₗ[ℂ] off p :=
    (.mulLeft ℂ ((1 - p) * a) ∘ₗ .mulRight ℂ (b * p)).codRestrict (off p) fun x =>
      ⟨by simp [mul_assoc, pp], by simp [← mul_assoc, mul_sub, pp]⟩
  apply Module.Finite.of_injective ((F 1 1).prod ((F u 1).prod ((F 1 u).prod (F u u))))
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  have L (z : A) (h : (1 - p) * 1 * z = 0) (h' : (1 - p) * u * z = 0) : z = 0 := by
    rw [mul_one, sub_mul, one_mul, sub_eq_zero] at h
    rwa [← hu.eq, mul_assoc, ← h, u.mul_right_eq_zero] at h'
  have h₁ : x * (1 * p) = 0 := L _ (congrArg (·.1.1) h) (congrArg (·.2.1.1) h)
  have h₂ : x * (u * p) = 0 := L _ (congrArg (·.2.2.1.1) h) (congrArg (·.2.2.2.1) h)
  rw [one_mul] at h₁
  rwa [hu.eq, ← mul_assoc, u.mul_left_eq_zero, mul_sub, mul_one, h₁, sub_zero] at h₂

-- 相似性保证 Ap 和 Aq 维数相同。若 q 是 p 的子投影，则 Aq ⊆ Ap，只能取等。
lemma minimal [FiniteDimensional ℂ A] (hc : IsConnected (P A)) (hp : p ∈ P A)
    (hq : IsStarProjection q) (h0 : q ≠ 0) (h : q * p = q) : q = p := by
  obtain ⟨u, hu⟩ := similar hc ⟨hq, h0, by rintro rfl; rw [one_mul] at h; exact hp.2.2 h⟩ hp
  let R (r : A) := LinearMap.eqLocus (.mulRight ℂ r) (.id : A →ₗ[ℂ] A)
  let F : R p →ₗ[ℂ] R q := (LinearMap.mulRight ℂ (u : A)).restrict fun x (hx : x * p = x) =>
    show x * u * q = x * u by rw [mul_assoc, hu.eq, ← mul_assoc, hx]
  have eq := Submodule.eq_of_le_of_finrank_le
    (show R q ≤ R p from fun x (hx : x * q = x) => show x * p = x by rw [← hx, mul_assoc, h])
    (LinearMap.finrank_le_finrank_of_injective (f := F) fun x y e =>
      Subtype.ext (u.isUnit.mul_left_inj.mp (congrArg Subtype.val e)))
  have pq : p * q = p := show p ∈ R q from eq.symm ▸ (hp.1.isIdempotentElem : p * p = p)
  simpa [hp.1.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, pq] using (congrArg star h).symm


-- 非零谱点的示性函数给出 p 的非零子投影，由极小性可知它等于 p。
lemma scalar_sa [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A)
    {x : A} (hs : IsSelfAdjoint x) (hx : x * p = x) (hne : x ≠ 0) :
    ∃ t ∈ spectrum ℝ x, t ≠ 0 ∧ x = t • p := by
  have := FiniteDimensional.complexToReal A
  obtain ⟨t, ht, tn⟩ : ∃ t ∈ spectrum ℝ x, t ≠ 0 := by
    by_contra! H
    exact hne (CFC.eq_zero_of_spectrum_subset_zero (R := ℝ) x H)
  have fin : (spectrum ℝ x).Finite :=
    (Module.End.finite_spectrum (Algebra.lmul ℝ A x)).subset fun t ht h =>
      ht (Algebra.lmul_isUnit_iff.mp (by rwa [map_sub, AlgHom.commutes]))
  have cf (f : ℝ → ℝ) := fin.continuousOn f
  let f : ℝ → ℝ := fun z => if z = t then 1 else 0
  let r := cfc f x
  have hr : IsStarProjection r := by
    refine ⟨?_, IsSelfAdjoint.cfc⟩
    show cfc f x * cfc f x = cfc f x
    rw [← cfc_mul f f x (cf _) (cf _)]
    exact cfc_congr fun z _ => by simp [f]
  have rn : r ≠ 0 := fun h => by
    simpa [f] using eqOn_of_cfc_eq_cfc (h.trans (cfc_zero ℝ x).symm) (cf _) (cf _) hs ht
  have rx : r * x = t • r := by
    show cfc f x * x = t • cfc f x
    nth_rw 2 [← cfc_id ℝ x hs]
    rw [← cfc_mul f id x (cf _) (cf _), ← cfc_smul t f x (cf _)]
    exact cfc_congr fun z _ => by simp +contextual [f]
  have rp : r * p = r := smul_right_injective A tn <|
    show t • (r * p) = t • r by rw [← smul_mul_assoc, ← rx, mul_assoc, hx]
  have px : p * x = x := by simpa [hs.star_eq, hp.1.isSelfAdjoint.star_eq] using congrArg star hx
  rw [minimal hc hp hr rn rp, px] at rx
  exact ⟨t, ht, tn, rx⟩

end CompactProjections

open CompactProjections in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378422_c2.main) := by
  rintro ⟨A, _, hno, ⟨p, hp⟩, hk, hc⟩
  have : Nontrivial A := ⟨p, 0, hp.2.1⟩
  have := finite_alg hk hc hp
  have pp : p * p = p := hp.1.isIdempotentElem
  have sp := hp.1.isSelfAdjoint.star_eq
  -- pAp = ℂp
  have sc (x : A) : p * x * p ∈ ℂ ∙ p := by
    have : Submodule.span ℂ (selfAdjoint A : Set A) ≤ (ℂ ∙ p).comap (.mulLeftRight ℂ (p, p)) :=
      Submodule.span_le.mpr fun y (hy : IsSelfAdjoint y) => show p * y * p ∈ ℂ ∙ p by
        by_cases h : p * y * p = 0
        · simp [h]
        obtain ⟨t, _, _, ht⟩ := scalar_sa hc hp (hy.conjugate_self hp.1.isSelfAdjoint)
          (by simp [mul_assoc, pp]) h
        exact ht ▸ Submodule.smul_of_tower_mem _ t (Submodule.mem_span_singleton_self p)
    exact this (span_selfAdjoint (A := A) ▸ Submodule.mem_top)
  -- 部分等距 v，满足 v*v = p 且 vv* = 1-p。
  obtain ⟨u, hu⟩ := similar hc hp (compl_mem hp)
  let x := (u : A) * p
  have xp : x * p = x := by simp only [x, mul_assoc, pp]
  have px : p * x = 0 := by
    simp only [x, hu.eq, ← mul_assoc, mul_sub, mul_one, pp, sub_self, zero_mul]
  have xn : star x * x ≠ 0 :=
    mt ((CStarRing.star_mul_self_eq_zero_iff x).trans u.mul_right_eq_zero).mp hp.2.1
  obtain ⟨t, ht, tn, eq⟩ := scalar_sa hc hp (.star_mul_self x) (by rw [mul_assoc, xp]) xn
  let v := (Real.sqrt t)⁻¹ • x
  have vp : v * p = v := by rw [smul_mul_assoc, xp]
  have pv : p * v = 0 := by rw [mul_smul_comm, px, smul_zero]
  have vv : star v * v = p := by
    rw [star_smul, star_trivial, smul_mul_smul_comm, eq, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (spectrum_star_mul_self_nonneg t ht), inv_mul_cancel₀ tn, one_smul]
  have sv : star v * p = 0 := by simpa [sp] using congrArg star pv
  have vvv : v * star v * v = v := by rw [mul_assoc, vv, vp]
  have vv' : v * star v = 1 - p :=
    minimal hc (compl_mem hp) ⟨by rw [IsIdempotentElem, ← mul_assoc, vvv], .mul_star_self v⟩
      (fun h => hp.2.1 (by rw [← vv, (CStarRing.mul_star_self_eq_zero_iff v).mp h, mul_zero]))
      (by rw [mul_sub, mul_one, mul_assoc, sv, mul_zero, sub_zero])
  -- 矩阵单位 eᵢ eⱼ* 给出 M₂ 到 A 的 *-同构。
  let e : Fin 2 → A := ![p, v]
  have ep (i) : e i * p = e i := by fin_cases i <;> simp [e, pp, vp]
  have orth (i j) : star (e i) * e j = if i = j then p else 0 := by
    fin_cases i <;> fin_cases j <;> simp [e, pp, sp, sv, pv, vv]
  have total : ∑ i, e i * star (e i) = 1 := by simp [e, sp, pp, vv']
  have orth' (i j x) : star (e i) * (e j * x) = (if i = j then p else 0) * x := by
    rw [← mul_assoc, orth]
  have m4 (i j k l) :
      e i * star (e j) * (e k * star (e l)) = if j = k then e i * star (e l) else 0 := by
    rw [mul_assoc, orth']
    split_ifs
    · rw [← mul_assoc, ep]
    · simp
  let G : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] A :=
    { toFun := fun m => ∑ i, ∑ j, m i j • (e i * star (e j))
      map_smul' := fun z m => by simp [smul_smul]
      map_zero' := by simp
      map_add' := fun m n => by simp [add_smul, Finset.sum_add_distrib]
      map_mul' := fun m n => by
        simp [Matrix.mul_apply, add_mul, mul_add, m4]
        module
      map_star' := fun m => by
        simp
        abel }
  refine hno ⟨(StarAlgEquiv.ofBijective G
    ⟨(injective_iff_map_eq_zero G).mpr fun m h => Matrix.ext fun i j => ?_, fun y => ?_⟩).symm⟩
  · simpa [-Fin.sum_univ_two, G, Finset.mul_sum, Finset.sum_mul, mul_assoc, orth', orth, pp,
      hp.2.1] using congrArg (star (e i) * · * e j) h
  choose c h using fun x => Submodule.mem_span_singleton.mp (sc x)
  refine ⟨fun i j => c (star (e i) * y * e j), ?_⟩
  have key (i j) : c (star (e i) * y * e j) • (e i * star (e j)) =
      e i * star (e i) * y * (e j * star (e j)) := by
    have pe : p * star (e j) = star (e j) := by simpa [sp] using congrArg star (ep j)
    rw [show e i * star (e j) = e i * p * star (e j) by rw [ep], ← smul_mul_assoc,
      ← mul_smul_comm, h]
    simp only [mul_assoc, pe]
    rw [← mul_assoc _ p, ep]
  simp [-Fin.sum_univ_two, G, key, ← Finset.mul_sum, ← Finset.sum_mul, total]
