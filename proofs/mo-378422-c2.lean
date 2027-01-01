import OMAStatements.S_mo_378422_c2

open Set Metric Topology Filter
open scoped Ring

namespace CompactProjections

variable {A : Type} [CStarAlgebra A] {p q : A}

def P (A : Type) [CStarAlgebra A] : Set A :=
  {x | IsStarProjection x ∧ x ≠ 0 ∧ x ≠ 1}

lemma compl_mem (hp : p ∈ P A) : 1 - p ∈ P A :=
  ⟨hp.1.one_sub, sub_ne_zero.mpr hp.2.2.symm, fun h => hp.2.1 (sub_eq_self.mp h)⟩

-- 相近投影由可逆元 yx + (1-y)(1-x) 共轭。连通性将相似关系推广到整个 P。
lemma similar (hc : IsConnected (P A)) (hp : p ∈ P A) (hq : q ∈ P A) :
    ∃ u : Aˣ, (u : A) * p = q * u := by
  refine hc.2.induction₂ (fun x y => ∃ u : Aˣ, (u : A) * x = y * u) ?_ ?_ ?_ hp hq
  · intro x hx
    let f (y : A) := y * x + (1 - y) * (1 - x)
    have xx : x * x = x := hx.1.isIdempotentElem
    have fx : f x = 1 := by
      unfold f
      rw [xx, show (1 - x) * (1 - x) = 1 - x from hx.1.one_sub.isIdempotentElem]
      abel
    have h : ∀ᶠ y in 𝓝 x, IsUnit (f y) :=
      (show Continuous f by unfold f; fun_prop).continuousAt
        (Units.isOpen.mem_nhds (by change IsUnit (f x); rw [fx]; exact isUnit_one))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    refine ⟨hy.unit, ?_⟩
    rw [hy.unit_spec]
    have yy : y * y = y := hy'.1.isIdempotentElem
    simp only [f, add_mul, mul_add, mul_assoc, xx, sub_mul, one_mul, mul_sub,
      mul_one, yy, sub_self, add_zero, ← mul_assoc y y x]
  · rintro x y z _ _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨v * u, by rw [Units.val_mul, mul_assoc, hu, ← mul_assoc, hv, mul_assoc]⟩
  · rintro x y _ _ ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    apply u.isUnit.mul_right_inj.mp
    rw [← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, hu, mul_assoc, Units.mul_inv, mul_one]

def off (p : A) : Submodule ℂ A where
  carrier := {x | x * p = x ∧ p * x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h, h'⟩ ⟨g, g'⟩
    simp [add_mul, mul_add, h, h', g, g']
  smul_mem' := by
    rintro c x ⟨h, h'⟩
    simp [h, h']

-- 图投影的构造参考 leslie townes 在 https://mathoverflow.net/a/514747 的回答。
-- 这里只需在 (1-p)Ap 的零点附近构造连续左逆。
noncomputable def graph (p x : A) :=
  (p + x) * (1 + star x * x)⁻¹ʳ * star (p + x)

lemma graph_proj (hp : IsStarProjection p) {x : A} (hx : x ∈ off p)
    (hu : IsUnit (1 + star x * x)) : IsStarProjection (graph p x) := by
  obtain ⟨h, g⟩ := hx
  have h' : star x * p = 0 := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star g
  have e : star (p + x) * (p + x) = (1 + star x * x) * p := by
    rw [star_add, hp.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
      show p * p = p from hp.isIdempotentElem, g, h', add_mul, one_mul, mul_assoc, h]
    simp
  have k : graph p x * (p + x) = p + x := by
    unfold graph
    rw [mul_assoc, e, ← mul_assoc, mul_assoc (p + x), Ring.inverse_mul_cancel _ hu,
      mul_one, add_mul, show p * p = p from hp.isIdempotentElem, h]
  constructor
  · change graph p x * ((p + x) * _ * _) = _
    rw [← mul_assoc, ← mul_assoc, k]
    rfl
  · simp only [isSelfAdjoint_iff, graph, star_mul, star_star, ← Ring.inverse_star,
      star_add, star_one, mul_assoc]

lemma inv_cont {a : A} (ha : IsUnit a) : ContinuousAt Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  exact NormedRing.inverse_continuousAt u

-- 将 (1-p)Ap 的一个小闭球实现为紧集的闭子集，再用 Riesz 定理。
lemma off_finite (hk : IsCompact (P A)) (hp : p ∈ P A) :
    FiniteDimensional ℂ (off p) := by
  have pp : p * p = p := hp.1.isIdempotentElem
  let d (r : A) := r * p + (1 - p)
  have dp : d p = 1 := by unfold d; rw [pp]; abel
  have cd : Continuous d := by unfold d; fun_prop
  have hd : {r | IsUnit (d r)} ∈ 𝓝 p :=
    (Units.isOpen.preimage cd).mem_nhds (by change IsUnit (d p); rw [dp]; exact isUnit_one)
  obtain ⟨ε, he, he'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  let S : Set A := (insert 0 (insert 1 (P A))) ∩ closedBall p ε
  let f (r : A) := (1 - p) * r * p * (d r)⁻¹ʳ
  have cf : ContinuousOn f S := by
    intro r hr
    have hi := (inv_cont (show IsUnit (d r) from he' hr.2)).comp cd.continuousAt
    exact ((show Continuous (fun y : A => (1 - p) * y * p) by fun_prop).continuousAt.mul
      hi).continuousWithinAt
  have hK : IsCompact (f '' S) :=
    (((hk.insert 1).insert 0).inter_right isClosed_closedBall).image_of_continuousOn cf
  let b (x : A) := 1 + star x * x
  have cb : Continuous b := by unfold b; fun_prop
  have b0 : IsUnit (b 0) := by simp [b]
  have g0 : graph p 0 = p := by simp [graph, hp.1.isSelfAdjoint.star_eq, pp]
  have cg : ContinuousAt (graph p) 0 :=
    ((show Continuous (fun x : A => p + x) by fun_prop).continuousAt.mul
      ((inv_cont b0).comp cb.continuousAt)).mul
      (show Continuous (fun x : A => star (p + x)) by fun_prop).continuousAt
  have hnb : {x | IsUnit (b x)} ∈ 𝓝 (0 : A) := (Units.isOpen.preimage cb).mem_nhds b0
  have hng : graph p ⁻¹' closedBall p ε ∈ 𝓝 (0 : A) :=
    cg.preimage_mem_nhds (by rw [g0]; exact closedBall_mem_nhds _ he)
  obtain ⟨δ, hδ, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hnb hng)
  have cl : IsClosed (off p : Set A) :=
    (isClosed_eq (show Continuous (fun x : A => x * p) by fun_prop) continuous_id).inter
      (isClosed_eq (show Continuous (fun x : A => p * x) by fun_prop) continuous_const)
  have emb : IsClosedEmbedding ((↑) : off p → A) := cl.isClosedEmbedding_subtypeVal
  apply FiniteDimensional.of_isCompact_closedBall ℂ hδ (c := (0 : off p))
  rw [emb.isInducing.isCompact_iff]
  refine hK.of_isClosed_subset (emb.isClosedMap _ isClosed_closedBall) ?_
  rintro _ ⟨⟨x,hx⟩, h, rfl⟩
  have hxδ : x ∈ closedBall (0 : A) δ := by
    rw [mem_closedBall, dist_zero_right] at h ⊢
    exact h
  have hg : IsStarProjection (graph p x) := graph_proj hp.1 hx (sub hxδ).1
  have hr : graph p x ∈ closedBall p ε := (sub hxδ).2
  refine ⟨graph p x, ⟨?_, hr⟩, ?_⟩
  · by_cases h0 : graph p x = 0
    · exact Or.inl h0
    by_cases h1 : graph p x = 1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr ⟨hg, h0, h1⟩)
  · obtain ⟨xp, px⟩ := hx
    have eq : (1 - p) * graph p x = x * graph p x := by
      unfold graph
      have a : (1 - p) * (p + x) = x * (p + x) := by
        rw [mul_add, sub_mul, sub_mul, one_mul, one_mul, pp, px, sub_self, sub_zero,
          zero_add, mul_add, xp]
        have xx : x * x = 0 := by calc
          _ = x * (p * x) := by rw [← mul_assoc, xp]
          _ = 0 := by rw [px, mul_zero]
        rw [xx, add_zero]
      rw [← mul_assoc, ← mul_assoc, a]
      simp only [mul_assoc]
    have eq' : (1 - p) * graph p x * p = x * d (graph p x) := by
      unfold d
      rw [eq, mul_add, mul_sub, mul_one, xp,
        sub_self, add_zero, mul_assoc]
    unfold f
    rw [eq', mul_assoc, Ring.mul_inverse_cancel _ (he' hr), mul_one]


def col (p : A) : Submodule ℂ A where
  carrier := {x | x * p = x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y p).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro c x hx
    exact (smul_mul_assoc c x p).trans (congrArg (c • ·) hx)

-- 由 up = (1-p)u，映射 x ↦ ((1-p)x, (1-p)ux) 将 Ap 嵌入两个 (1-p)Ap 的直积。
lemma col_finite (hk : IsCompact (P A)) (hc : IsConnected (P A)) (hp : p ∈ P A) :
    FiniteDimensional ℂ (col p) := by
  have := off_finite hk hp
  obtain ⟨u, hu⟩ := similar hc hp (compl_mem hp)
  have pp : p * p = p := hp.1.isIdempotentElem
  let F (a : A) : col p →ₗ[ℂ] off p :=
    ((LinearMap.mulLeft ℂ ((1 - p) * a)).comp (col p).subtype).codRestrict (off p) (by
      intro x
      change ((1 - p) * a * (x : A)) * p = (1 - p) * a * (x : A) ∧ p * ((1 - p) * a * (x : A)) = 0
      have xp : (x : A) * p = x := x.property
      exact ⟨by rw [mul_assoc, xp],
        by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, pp, sub_self, zero_mul, zero_mul]⟩)
  apply Module.Finite.of_injective ((F 1).prod (F u))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h₁ : (1 - p) * 1 * (x : A) = 0 := congrArg (fun z => (z.1 : A)) hx
  have h₂ : (1 - p) * (u : A) * (x : A) = 0 := congrArg (fun z => (z.2 : A)) hx
  rw [mul_one, sub_mul, one_mul] at h₁
  rw [← hu, mul_assoc, ← sub_eq_zero.mp h₁] at h₂
  exact Subtype.ext (u.isUnit.mul_right_inj.mp (h₂.trans (mul_zero _).symm))

lemma finite_alg (hk : IsCompact (P A)) (hc : IsConnected (P A)) (hp : p ∈ P A) :
    FiniteDimensional ℂ A := by
  have := col_finite hk hc hp
  have := col_finite hk hc (compl_mem hp)
  let G (r : A) (hr : IsStarProjection r) : A →ₗ[ℂ] col r :=
    (LinearMap.mulRight ℂ r).codRestrict (col r) (by
      intro x
      change x * r * r = x * r
      rw [mul_assoc, show r * r = r from hr.isIdempotentElem])
  apply Module.Finite.of_injective ((G p hp.1).prod (G (1 - p) hp.1.one_sub))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h₁ : x * p = 0 := congrArg (fun z => (z.1 : A)) hx
  have h₂ : x * (1 - p) = 0 := congrArg (fun z => (z.2 : A)) hx
  rwa [mul_sub, mul_one, h₁, sub_zero] at h₂

-- 相似性保证 Ap 和 Aq 维数相同。若 q 是 p 的子投影，则 Aq ⊆ Ap，只能取等。
lemma minimal [FiniteDimensional ℂ A] (hc : IsConnected (P A)) (hp : p ∈ P A)
    (hq : IsStarProjection q) (h0 : q ≠ 0) (h : q * p = q) : q = p := by
  have hq' : q ∈ P A := ⟨hq, h0, by
    rintro rfl
    rw [one_mul] at h
    exact hp.2.2 h⟩
  obtain ⟨u, hu⟩ := similar hc hq' hp
  let F : col p →ₗ[ℂ] col q :=
    ((LinearMap.mulRight ℂ (u : A)).comp (col p).subtype).codRestrict (col q) (by
      intro x
      have xp : (x : A) * p = x := x.property
      change (x : A) * u * q = (x : A) * u
      rw [mul_assoc, hu, ← mul_assoc, xp])
  have hi : Function.Injective F := by
    intro x y e
    exact Subtype.ext (u.isUnit.mul_left_inj.mp (congrArg Subtype.val e))
  have le : col q ≤ col p := by
    intro x hx
    change x * q = x at hx
    change x * p = x
    calc
      _ = x * q * p := by rw [hx]
      _ = x := by rw [mul_assoc, h, hx]
  have eq := Submodule.eq_of_le_of_finrank_le le (LinearMap.finrank_le_finrank_of_injective hi)
  have pq : p * q = p := show p ∈ col q from eq.symm ▸
    (show p ∈ col p from hp.1.isIdempotentElem)
  have pq' : p * q = q := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h
  exact pq'.symm.trans pq


open scoped CStarAlgebra

lemma finite_spec [Nontrivial A] [FiniteDimensional ℝ A] (x : A) :
    (spectrum ℝ x).Finite := by
  classical
  let f := minpoly ℝ x
  have hn : f ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℝ x)
  apply (f.roots.toFinset.finite_toSet).subset
  intro t ht
  have h : f.eval t ∈ spectrum ℝ (Polynomial.aeval x f) :=
    spectrum.subset_polynomial_aeval x f ⟨t, ht, rfl⟩
  rw [show Polynomial.aeval x f = 0 from minpoly.aeval ℝ x, spectrum.zero_eq] at h
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr h)

-- 非零谱点的示性函数给出 p 的非零子投影，由极小性可知它等于 p。
lemma scalar_sa [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A)
    {x : A} (hs : IsSelfAdjoint x) (hx : x * p = x) (hne : x ≠ 0) :
    ∃ t ∈ spectrum ℝ x, t ≠ 0 ∧ x = t • p := by
  have : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  have hex : ∃ t ∈ spectrum ℝ x, t ≠ 0 := by
    by_contra! H
    apply hne
    calc
      x = cfc (id : ℝ → ℝ) x := (cfc_id ℝ x hs).symm
      _ = cfc (0 : ℝ → ℝ) x := cfc_congr fun t ht => H t ht
      _ = 0 := cfc_zero ℝ x
  obtain ⟨t, ht, tn⟩ := hex
  let f : ℝ → ℝ := fun z => if z = t then 1 else 0
  have cf := (finite_spec x).continuousOn f
  let r := cfc f x
  have hr : IsStarProjection r := by
    refine ⟨?_, IsSelfAdjoint.cfc⟩
    change cfc f x * cfc f x = cfc f x
    rw [← cfc_mul f f x cf cf]
    apply cfc_congr
    intro z _
    by_cases h : z = t <;> simp [f, h]
  have rn : r ≠ 0 := by
    intro h
    have e : cfc f x = cfc (0 : ℝ → ℝ) x := h.trans (cfc_zero ℝ x).symm
    have := eqOn_of_cfc_eq_cfc e cf (finite_spec x |>.continuousOn _) hs ht
    simp [f] at this
  have rx : r * x = t • r := by
    calc
      _ = cfc (fun z => f z * id z) x := by
        rw [cfc_mul f id x cf continuousOn_id, cfc_id ℝ x hs]
      _ = cfc (fun z => t • f z) x := by
        apply cfc_congr
        intro z _
        by_cases h : z = t <;> simp [f, h]
      _ = _ := cfc_smul t f x cf
  have rp : r * p = r := by
    apply smul_right_injective A tn
    change t • (r * p) = t • r
    rw [← smul_mul_assoc, ← rx, mul_assoc, hx]
  have e := minimal hc hp hr rn rp
  have px : p * x = x := by
    simpa only [star_mul, hs.star_eq, hp.1.isSelfAdjoint.star_eq] using congrArg star hx
  rw [e, px] at rx
  exact ⟨t, ht, tn, rx⟩

lemma scalar [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A) (x : A) :
    ∃ z : ℂ, p * x * p = z • p := by
  have pp : p * p = p := hp.1.isIdempotentElem
  have aux (y : selfAdjoint A) : ∃ z : ℂ, p * (y : A) * p = z • p := by
    by_cases h : p * (y : A) * p = 0
    · exact ⟨0, by rw [h, zero_smul]⟩
    have hs : IsSelfAdjoint (p * (y : A) * p) := by
      rw [isSelfAdjoint_iff, star_mul, star_mul, hp.1.isSelfAdjoint.star_eq,
        y.property.star_eq, mul_assoc]
    obtain ⟨t, _, _, ht⟩ := scalar_sa hc hp hs (by rw [mul_assoc _ p p, pp]) h
    exact ⟨t, by rw [Complex.coe_smul, ht]⟩
  obtain ⟨a, ha⟩ := aux (realPart x)
  obtain ⟨b, hb⟩ := aux (imaginaryPart x)
  refine ⟨a + Complex.I * b, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ha, hb, add_smul, mul_smul]


lemma partial_isometry [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A) :
    ∃ v : A, v * p = v ∧ p * v = 0 ∧ star v * v = p ∧ v * star v = 1 - p := by
  have hq := compl_mem hp
  obtain ⟨u, hu⟩ := similar hc hp hq
  let x := (u : A) * p
  have xn : x ≠ 0 := fun h => hp.2.1 (u.isUnit.mul_right_inj.mp (h.trans (mul_zero _).symm))
  have xp : x * p = x := by
    unfold x
    rw [mul_assoc, show p * p = p from hp.1.isIdempotentElem]
  have px : p * x = 0 := by
    unfold x
    rw [hu, ← mul_assoc, mul_sub, mul_one, show p * p = p from hp.1.isIdempotentElem,
      sub_self, zero_mul]
  have nz : star x * x ≠ 0 := mt (CStarRing.star_mul_self_eq_zero_iff x).mp xn
  obtain ⟨t, ht, tn, eq⟩ := scalar_sa hc hp (show IsSelfAdjoint (star x * x) by simp)
    (by rw [mul_assoc, xp]) nz
  have ht' := spectrum_star_mul_self_nonneg t ht
  let v := (Real.sqrt t)⁻¹ • x
  have vp : v * p = v := by unfold v; rw [smul_mul_assoc, xp]
  have pv : p * v = 0 := by unfold v; rw [mul_smul_comm, px, smul_zero]
  have vv : star v * v = p := by
    unfold v
    rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, eq,
      smul_smul, smul_smul]
    rw [← sq, inv_pow, Real.sq_sqrt ht', inv_mul_cancel₀ tn, one_smul]
  refine ⟨v, vp, pv, vv, ?_⟩
  have e : v * star v * v = v := by rw [mul_assoc, vv, vp]
  have hr : IsStarProjection (v * star v) :=
    ⟨by change v * star v * (v * star v) = _; rw [← mul_assoc, e], by simp⟩
  apply minimal hc hq hr
  · intro h
    rw [h, zero_mul] at e
    exact hp.2.1 (by rw [← vv, ← e, mul_zero])
  · have h : star v * p = 0 := by
      simpa only [star_mul, hp.1.isSelfAdjoint.star_eq, star_zero] using congrArg star pv
    rw [mul_sub, mul_one, mul_assoc, h, mul_zero, sub_zero]

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

lemma matrix_units [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A) :
    ∃ e : Fin 2 → A, (∀ i, e i * p = e i) ∧
      (∀ i j, star (e i) * e j = if i = j then p else 0) ∧
      ∑ i, e i * star (e i) = 1 := by
  obtain ⟨v, vp, pv, vv, vv'⟩ := partial_isometry hc hp
  have pp : p * p = p := hp.1.isIdempotentElem
  have sp := hp.1.isSelfAdjoint.star_eq
  have sv : star v * p = 0 := by simpa only [star_mul, sp, star_zero] using congrArg star pv
  refine ⟨![p, v], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [pp, vp]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pp, sp, sv, pv, vv]
  · simp [Fin.sum_univ_two, sp, pp, vv']


-- 用 eᵢ* x eⱼ 在 ℂp 中的系数定义矩阵，并用矩阵单位 eᵢ eⱼ* 显式构造逆映射。
lemma classify [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (P A)) (hp : p ∈ P A) : Nonempty (A ≃⋆ₐ[ℂ] M₂) := by
  obtain ⟨e, ep, orth, total⟩ := matrix_units hc hp
  have pe (i : Fin 2) : p * star (e i) = star (e i) := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star (ep i)
  have pp : p * p = p := hp.1.isIdempotentElem
  choose c h using scalar hc hp
  let F : A → M₂ := fun x i j => c (star (e i) * x * e j)
  let G : M₂ → A := fun m => ∑ i, ∑ j, m i j • (e i * star (e j))
  have entry (x : A) (i j : Fin 2) : F x i j • p = star (e i) * x * e j := by
    unfold F
    rw [← h, ← mul_assoc p, ← mul_assoc p, pe, mul_assoc _ (e j), ep]
  have left (x : A) : G (F x) = x := by
    have expand (i j : Fin 2) :
        F x i j • (e i * star (e j)) = e i * star (e i) * x * (e j * star (e j)) := by
      calc
        _ = e i * (F x i j • p) * star (e j) := by
          rw [mul_smul_comm, ep, smul_mul_assoc]
        _ = _ := by rw [entry]; simp only [mul_assoc]
    unfold G
    simp only [expand, ← Finset.mul_sum, mul_one, ← Finset.sum_mul, total, one_mul]
  have right (m : M₂) : F (G m) = m := by
    apply Matrix.ext
    intro i j
    apply smul_left_injective ℂ hp.2.1
    change F (G m) i j • p = m i j • p
    rw [entry]
    have block (k l : Fin 2) :
        star (e i) * (m k l • (e k * star (e l))) * e j =
          m k l • ((star (e i) * e k) * (star (e l) * e j)) := by
      rw [mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    unfold G
    simp only [Finset.mul_sum, Finset.sum_mul, block, orth]
    simp [ite_mul, mul_ite, pp]
  have same (x : A) (m : M₂)
      (hm : ∀ i j, star (e i) * x * e j = m i j • p) : F x = m := by
    apply Matrix.ext
    intro i j
    exact smul_left_injective ℂ hp.2.1 ((entry x i j).trans (hm i j))
  refine ⟨{ toFun := F
            invFun := G
            left_inv := left
            right_inv := right
            map_mul' := ?_
            map_add' := ?_
            map_star' := ?_
            map_smul' := ?_ }⟩
  · intro x y
    apply same
    intro i j
    rw [Matrix.mul_apply, Finset.sum_smul]
    have term (k : Fin 2) :
        (F x i k * F y k j) • p =
          (star (e i) * x) * (e k * star (e k)) * (y * e j) := by
      calc
        _ = (F x i k • p) * (F y k j • p) := by
          rw [smul_mul_assoc, mul_smul_comm, pp, mul_smul]
        _ = _ := by rw [entry, entry]; simp only [mul_assoc]
    simp only [term, ← Finset.sum_mul, ← Finset.mul_sum, total, mul_one]
    simp only [mul_assoc]
  · intro x y
    apply same
    intro i j
    rw [Matrix.add_apply, add_smul, entry, entry, mul_add, add_mul]
  · intro x
    apply same
    intro i j
    rw [Matrix.star_apply]
    simpa only [star_smul, hp.1.isSelfAdjoint.star_eq, star_mul, star_star, mul_assoc]
      using congrArg star (entry x j i).symm
  · intro z x
    apply same
    intro i j
    rw [Matrix.smul_apply, smul_assoc, entry, mul_smul_comm, smul_mul_assoc]

end CompactProjections

open CompactProjections in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378422_c2.main) := by
  rintro ⟨A, alg, hno, ⟨p, hp⟩, hk, hc⟩
  let : CStarAlgebra A := alg
  have : Nontrivial A := ⟨p, 0, hp.2.1⟩
  have : FiniteDimensional ℂ A := finite_alg hk hc hp
  exact hno (classify hc hp)

