import OMAStatements.S_mo_461266_c2
import Mathlib

namespace OMAProof461266
open OMA.S_mo_461266_c2
open scoped TensorProduct ComplexConjugate Manifold ContDiff
open Bundle Module

noncomputable def sg {I : Type} [LinearOrder I] (s t : Finset I) : ℤ :=
  if h : Disjoint s t then
    ((Set.powersetCard.permOfDisjoint (s := Set.powersetCard.ofCard (rfl : s.card = s.card))
      (t := Set.powersetCard.ofCard (rfl : t.card = t.card)) h).sign : ℤ)
  else 0

lemma mul_basis {I R M : Type} [LinearOrder I] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) (s t : Finset I) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t = ((sg s t : ℤ) : R) • b.ExteriorAlgebra (s ∪ t) := by
  by_cases h : Disjoint s t
  · have := ExteriorAlgebra.basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (rfl : s.card = s.card))
      (Set.powersetCard.ofCard (rfl : t.card = t.card)) h
    rw [sg, dif_pos h, ← Finset.disjUnion_eq_union s t h, Int.cast_smul_eq_zsmul, ← Units.smul_def]
    exact this
  · rw [sg, dif_neg h, Int.cast_zero, zero_smul]
    exact ExteriorAlgebra.basis_mul_of_not_disjoint b
      (Set.powersetCard.ofCard (rfl : s.card = s.card))
      (Set.powersetCard.ofCard (rfl : t.card = t.card)) h

noncomputable def cU {n : ℕ} (s t : Index n) : ℂ :=
  ∑ j : Fin n, Complex.I * ((sg (block j) t : ℤ) : ℂ) * (if block j ∪ t = s then 1 else 0)

variable {T : Type} [AddCommGroup T] [Module ℂ T] {n : ℕ}

lemma coord_up (b : Frame T n) (s t : Index n) :
    b.mono.repr (up b (b.mono t)) s = cU s t := by
  rw [up, LinearMap.mul_apply', fundamental, Finset.sum_mul]
  simp only [smul_mul_assoc, Frame.mono,
    mul_basis, map_sum, map_smul, Basis.repr_self, cU, smul_eq_mul, Finsupp.smul_apply,
    Finsupp.single_apply, Finset.sum_apply, Finsupp.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

lemma coord_up_apply (b : Frame T n) (v : Ext T) (t : Index n) :
    b.mono.repr (up b v) t = ∑ s, cU t s * b.mono.repr v s := by
  conv_lhs => rw [← b.mono.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    coord_up, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma coord_down_apply (b : Frame T n) (w : Ext T) (s : Index n) :
    b.mono.repr (down b w) s = ∑ t, conj (cU t s) * b.mono.repr w t := by
  simp [down, Finsupp.single_apply, coord_up]

lemma coord_down (b : Frame T n) (s t : Index n) :
    b.mono.repr (down b (b.mono s)) t = conj (cU s t) := by
  simp [coord_down_apply, Finsupp.single_apply]

lemma up_eq (b b' : Frame T n) (h : fundamental b = fundamental b') : up b = up b' := by
  simp only [up, h]

lemma metric_adj (b : Frame T n) (w v : Ext T) :
    metric b (down b w) v = metric b w (up b v) := by
  simp only [metric, Basis.coord_apply, coord_down_apply, coord_up_apply, map_sum, map_mul,
    Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma metric_sub_left (b : Frame T n) (u u' v : Ext T) :
    metric b (u - u') v = metric b u v - metric b u' v := by
  simp [metric, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma metric_self_eq_zero (b : Frame T n) (w : Ext T) (h : metric b w w = 0) : w = 0 := by
  have key : ((∑ s, Complex.normSq (b.mono.repr w s) : ℝ) : ℂ) = 0 := by
    rw [← h, metric]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Basis.coord_apply, mul_comm, Complex.mul_conj]
  have key2 : ∑ s, Complex.normSq (b.mono.repr w s) = 0 := by exact_mod_cast key
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Complex.normSq_nonneg _)] at key2
  have h3 : ∀ s, b.mono.repr w s = 0 := fun s =>
    Complex.normSq_eq_zero.mp (key2 s (Finset.mem_univ _))
  exact b.mono.ext_elem (fun s => by simp [h3])

lemma down_eq (b b' : Frame T n) (hf : fundamental b = fundamental b') (hm : metric b = metric b') :
    down b = down b' := by
  have hup : up b = up b' := up_eq b b' hf
  apply LinearMap.ext
  intro w
  rw [← sub_eq_zero]
  apply metric_self_eq_zero b
  have key : ∀ X, metric b (down b w - down b' w) X = 0 := by
    intro X
    rw [metric_sub_left, metric_adj b, hm, metric_adj b', hup, sub_self]
  exact key _

variable {W : Type} [AddCommGroup W] [Module ℂ W]

lemma coeff_rTensor (b : Frame T n) (f : Ext T →ₗ[ℂ] Ext T) (u : Ext T ⊗[ℂ] W) (s : Index n) :
    coeff b (f.rTensor W u) s = ∑ t, b.mono.repr (f (b.mono t)) s • coeff b u t := by
  induction u using TensorProduct.induction_on with
  | zero => simp [coeff]
  | tmul e w =>
    simp only [coeff, LinearMap.rTensor_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← b.mono.sum_repr e]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | add x y hx hy =>
    simp only [coeff] at hx hy ⊢
    simp only [map_add, Finsupp.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]

lemma degree_block_union (j : Fin n) (t : Index n) (h : Disjoint (block j) t) (k : Bool) :
    degree (block j ∪ t) k = degree t k + 1 := by
  unfold degree
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  have : ((block j).filter fun a => (ofLex a).2 = k).card = 1 := by
    cases k <;> simp [block, hol, anti, Finset.filter_insert, Finset.filter_singleton]
  omega

lemma cU_ne {s t : Index n} (h : cU s t ≠ 0) : ∃ j, Disjoint (block j) t ∧ block j ∪ t = s := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨j, ?_, ?_⟩
  · by_contra hd
    apply hj
    simp [sg, hd]
  · by_contra he
    apply hj
    simp [he]

lemma hasType_up (b : Frame T n) (u : Ext T ⊗[ℂ] W) (p q : ℕ) (hu : HasType b u p q) :
    HasType b ((up b).rTensor W u) (p + 1) (q + 1) := by
  intro s hs
  rw [coeff_rTensor] at hs
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [coord_up] at ht
  have h1 : cU s t ≠ 0 := fun h0 => ht (by rw [h0, zero_smul])
  have h2 : coeff b u t ≠ 0 := fun h0 => ht (by rw [h0, smul_zero])
  obtain ⟨j, hd, rfl⟩ := cU_ne h1
  obtain ⟨hp, hq⟩ := hu t h2
  rw [degree_block_union j t hd, degree_block_union j t hd, hp, hq]
  exact ⟨rfl, rfl⟩

lemma type_down (b : Frame T n) (u : Ext T ⊗[ℂ] W) (p q : ℕ) (hu : HasType b u p q) (s : Index n)
    (hs : coeff b ((down b).rTensor W u) s ≠ 0) :
    degree s false + 1 = p ∧ degree s true + 1 = q := by
  rw [coeff_rTensor] at hs
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [coord_down] at ht
  have h1 : cU t s ≠ 0 := fun h0 => ht (by rw [h0, map_zero, zero_smul])
  have h2 : coeff b u t ≠ 0 := fun h0 => ht (by rw [h0, smul_zero])
  obtain ⟨j, hd, rfl⟩ := cU_ne h1
  obtain ⟨hp, hq⟩ := hu _ h2
  rw [degree_block_union j s hd] at hp
  rw [degree_block_union j s hd] at hq
  exact ⟨hp, hq⟩

lemma pairing_adj {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : Frame T n) (u v : Ext T ⊗[ℂ] F) :
    pairing b ((up b).rTensor F u) v = pairing b u ((down b).rTensor F v) := by
  simp only [pairing, coeff_rTensor, coord_up, coord_down, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  rw [Finset.sum_comm]

lemma smooth_const_mul {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} {S : Set M} (c : ℂ)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f S) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => c * f y) S :=
  (((ContinuousLinearMap.mul ℝ ℂ c).contMDiff (n := ∞)).comp_contMDiffOn hf).congr
    (fun y _ => by simp)

end OMAProof461266

open OMAProof461266 in
theorem OMA.solution : type_of% @OMA.S_mo_461266_c2.main := by
  intro n r X _ _ _ a V _ _ _ _ _ _ hV u
  have h5 : ∀ p q, (∀ x, OMA.S_mo_461266_c2.HasType (a.frame x x) (u x) p q) →
      (∀ x, OMA.S_mo_461266_c2.HasType (a.frame x x) (OMA.S_mo_461266_c2.L a u x) (p+1) (q+1)) ∧
      (∀ x s, OMA.S_mo_461266_c2.coeff (a.frame x x) (OMA.S_mo_461266_c2.Λ a u x) s ≠ 0 →
        OMA.S_mo_461266_c2.degree s false + 1 = p ∧ OMA.S_mo_461266_c2.degree s true + 1 = q) :=
    fun p q h => ⟨fun x => hasType_up _ _ p q (h x), fun x s hs => type_down _ _ p q (h x) s hs⟩
  refine ⟨?_, ?_, ?_, ?_, h5, ?_⟩
  · intro hu
    constructor
    · intro x z s j e
      have hu' : ∀ t, _ := fun t => hu x z t j
      dsimp only at hu'
      refine (contMDiffOn_finsetSum (t := Finset.univ)
        (fun t _ => smooth_const_mul (cU s t) (hu' t))).congr ?_
      intro y hy
      simp only [OMA.S_mo_461266_c2.L]
      rw [← up_eq _ _ (a.sameForm x y hy.1), coeff_rTensor]
      simp only [coord_up, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    · intro x z s j e
      have hu' : ∀ t, _ := fun t => hu x z t j
      dsimp only at hu'
      refine (contMDiffOn_finsetSum (t := Finset.univ)
        (fun t _ => smooth_const_mul ((starRingEnd ℂ) (cU t s)) (hu' t))).congr ?_
      intro y hy
      simp only [OMA.S_mo_461266_c2.Λ]
      rw [← down_eq _ _ (a.sameForm x y hy.1) (a.sameMetric x y hy.1), coeff_rTensor]
      simp only [coord_down, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
  · intro x y hy
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_461266_c2.L]
      rw [up_eq _ _ (a.sameForm x y hy)]
    · simp only [OMA.S_mo_461266_c2.Λ]
      rw [down_eq _ _ (a.sameForm x y hy) (a.sameMetric x y hy)]
  · intro x v
    exact pairing_adj _ _ _
  · intro x F _ _ f
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_461266_c2.L]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    · simp only [OMA.S_mo_461266_c2.Λ]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
  · intro h
    funext x
    have hx := (h5 0 1 h).2 x
    apply (TensorProduct.equivFinsuppOfBasisLeft (a.frame x x).mono).injective
    rw [Pi.zero_apply, map_zero]
    ext s
    by_contra hs
    have := hx s hs
    omega
