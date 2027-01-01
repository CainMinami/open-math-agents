import OMAStatements.S_mo_511454_c2

open OMA.S_mo_511454_c2 Bialgebra
open scoped TensorProduct

namespace KacProof

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H]
  {h : H →ₗ[ℂ] ℂ} {K : Subalgebra ℂ H}

lemma nonneg (hh : IsHaarTrace h) (x : H) : 0 ≤ (h (star x * x)).re := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hh.pos x hx).le

/-- Give K the inner product induced by h, without presupposing an involution on K. -/
lemma basis_exists [StarModule ℂ H] [Module.Finite ℂ H] (hh : IsHaarTrace h)
    (K : Subalgebra ℂ H) :
    ∃ (n : ℕ) (e : Fin n → H), (∀ i, e i ∈ K) ∧
      (∀ i j, h (star (e i) * e j) = if i = j then 1 else 0) ∧
      ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x := by
  let c : InnerProductSpace.Core ℂ K :=
    { inner := fun x y => h (star (x : H) * (y : H))
      conj_inner_symm := by
        intro x y
        change star (h (star (y : H) * (x : H))) = _
        rw [hh.hermitian, star_mul, star_star]
      re_inner_nonneg := fun x => nonneg hh x
      add_left := by
        intro x y z
        simp only [Subalgebra.coe_add, star_add, add_mul, map_add]
      smul_left := by
        intro x y r
        change h (star (r • (x : H)) * (y : H)) = star r * _
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
      definite := by
        intro x hx
        apply Subtype.ext
        change (x : H) = 0
        by_contra hn
        have hp := hh.pos x hn
        rw [hx] at hp
        exact lt_irrefl _ hp }
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ K
  refine ⟨_, fun i => b i, fun i => (b i).property, fun i j => b.inner_eq_ite i j, ?_⟩
  intro x hx
  have he := congrArg K.val (b.sum_repr' ⟨x, hx⟩)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

variable {n : ℕ} {e : Fin n → H}

lemma coordinates (hK : IsLeftCoidealSubalgebra K)
    (he : ∀ i, e i ∈ K)
    (hs : ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x) :
    ∃ u : Fin n → Fin n → H, ∀ i,
      comulAlgHom ℂ H (e i) = ∑ j, u i j ⊗ₜ[ℂ] e j := by
  refine Classical.axiomOfChoice (r := fun (i : Fin n) (v : Fin n → H) =>
    comulAlgHom ℂ H (e i) = ∑ j, v j ⊗ₜ[ℂ] e j) ?_
  intro i
  obtain ⟨t, ht⟩ := hK _ (he i)
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | tmul a b =>
    refine ⟨fun j => h (star (e j) * (b : H)) • a, ?_⟩
    rw [Algebra.TensorProduct.map_tmul]
    change a ⊗ₜ[ℂ] (b : H) = _
    have eq := congrArg (fun y : H => a ⊗ₜ[ℂ] y) (hs b b.property)
    simpa only [TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul] using eq.symm
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨fun j => v j + w j, by
      simp only [map_add, hv, hw, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

/-- Right invariance makes the conjugated coefficient matrix a coisometry.
Finite dimensionality upgrades the one-sided inverse to a two-sided one. -/
lemma columns [StarModule ℂ H] [Module.Finite ℂ H] (hh : IsHaarTrace h)
    (hstar : ∀ x : H, comulAlgHom ℂ H (star x) = star (comulAlgHom ℂ H x))
    (ho : ∀ i j, h (star (e i) * e j) = if i = j then 1 else 0)
    {u : Fin n → Fin n → H}
    (hu : ∀ i, comulAlgHom ℂ H (e i) = ∑ j, u i j ⊗ₜ[ℂ] e j) :
    ∀ j k, ∑ i, u i j * star (u i k) = if j = k then 1 else 0 := by
  let A : Matrix (Fin n) (Fin n) H := Matrix.of fun i j => star (u i j)
  let B : Matrix (Fin n) (Fin n) H := Matrix.of fun i j => u j i
  have hab : A * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply]
    have heq := hh.right (star (e i) * e k)
    rw [map_mul, hstar, hu, hu, ho] at heq
    simp only [star_sum, TensorProduct.star_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.rid_tmul, ho] at heq
    simpa [ite_smul] using heq
  have : IsArtinianRing (Matrix (Fin n) (Fin n) H) := isArtinian_of_tower ℂ inferInstance
  have hba : B * A = 1 := mul_eq_one_comm.mp hab
  intro j k
  simpa only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) H => M j k) hba

/-- The sum of the range products of an orthonormal basis is scalar. -/
lemma scalar_sum [StarModule ℂ H] [Module.Finite ℂ H] (hh : IsHaarTrace h)
    (hstar : ∀ x : H, comulAlgHom ℂ H (star x) = star (comulAlgHom ℂ H x))
    (hK : IsLeftCoidealSubalgebra K)
    (he : ∀ i, e i ∈ K)
    (ho : ∀ i j, h (star (e i) * e j) = if i = j then 1 else 0)
    (hs : ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x) :
    ∃ c : ℂ, ∑ i, e i * star (e i) = c • (1 : H) := by
  obtain ⟨u, hu⟩ := coordinates hK he hs
  have hc := columns hh hstar ho hu
  let S := ∑ i, e i * star (e i)
  have hd : comulAlgHom ℂ H S = (1 : H) ⊗ₜ[ℂ] S := by
    unfold S
    simp only [map_sum, map_mul, hstar, hu, star_sum, TensorProduct.star_tmul,
      Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← TensorProduct.sum_tmul, hc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  refine ⟨h S, ?_⟩
  have hinv := hh.left S
  rw [hd, TensorProduct.map_tmul, TensorProduct.lid_tmul, hh.unit,
    one_smul, LinearMap.id_apply] at hinv
  exact hinv

/-- Both left multiplication by a and by its adjoint have the same total
squared norm on the given basis. -/
lemma energy (hh : IsHaarTrace h) {c : ℂ}
    (hc : ∑ j, e j * star (e j) = c • (1 : H)) (a : H) :
    ∑ j, h (star (a * e j) * (a * e j)) = c * h (star a * a) := by
  calc
    _ = ∑ j, h ((star a * a) * (e j * star (e j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul, mul_assoc, hh.trace (star (e j))]
      simp only [mul_assoc]
    _ = _ := by
      rw [← map_sum, ← Finset.mul_sum, hc, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

noncomputable def proj (h : H →ₗ[ℂ] ℂ) (e : Fin n → H) (x : H) :=
  ∑ k, h (star (e k) * x) • e k

lemma error_formula [StarModule ℂ H]
    (ho : ∀ i j, h (star (e i) * e j) = if i = j then 1 else 0) (z : H) :
    h (star (z - proj h e z) * (z - proj h e z)) =
      h (star z * z) - ∑ k, h (star (e k) * z) * h (star z * e k) := by
  have horth (i : Fin n) : h (star (e i) * (z - proj h e z)) = 0 := by
    simp [proj, mul_sub, Finset.mul_sum, ho]
  have hzero : h (star (proj h e z) * (z - proj h e z)) = 0 := by
    unfold proj at *
    simp only [star_sum, star_smul, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      horth, smul_zero, Finset.sum_const_zero]
  rw [star_sub, sub_mul, map_sub, hzero, sub_zero, mul_sub, map_sub]
  simp only [proj, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

/-- Reorder the matrix coefficients using the adjoint relation.
Here the subalgebra hypothesis is used on a * e k. -/
lemma projected_energy (he : ∀ i, e i ∈ K)
    (hs : ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x)
    {a : H} (ha : a ∈ K) :
    (∑ j, ∑ k, h (star (e k) * (star a * e j)) * h (star (star a * e j) * e k)) =
      ∑ k, h (star (a * e k) * (a * e k)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum := congrArg (fun y : H => h (star (a * e k) * y)) (hs _ (K.mul_mem ha (he k)))
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp only [star_mul, star_star, mul_assoc]

/-- Vanishing of the total projection error forces each adjoint product into K. -/
lemma adjoint_mem [StarModule ℂ H] (hh : IsHaarTrace h)
    (he : ∀ i, e i ∈ K)
    (ho : ∀ i j, h (star (e i) * e j) = if i = j then 1 else 0)
    (hs : ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x)
    {c : ℂ} (hc : ∑ j, e j * star (e j) = c • (1 : H))
    {a : H} (ha : a ∈ K) : star a ∈ K := by
  let d := fun j => star a * e j - proj h e (star a * e j)
  have htotal : ∑ j, h (star (d j) * d j) = 0 := by
    unfold d
    simp_rw [error_formula ho]
    rw [Finset.sum_sub_distrib, projected_energy he hs ha, energy hh hc,
      energy hh hc, star_star, hh.trace a, sub_self]
  have hre := congrArg Complex.re htotal
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => nonneg hh (d j))).mp hre
  have hm (j : Fin n) : star a * e j ∈ K := by
    have hd : d j = 0 := by
      by_contra hn
      exact (hh.pos _ hn).ne' (hz j (Finset.mem_univ j))
    rw [show star a * e j = proj h e (star a * e j) from sub_eq_zero.mp hd]
    exact K.sum_mem fun k _ => K.smul_mem (he k) _
  have hone := congrArg (fun y : H => star a * y) (hs 1 K.one_mem)
  simp only [Finset.mul_sum, mul_smul_comm, mul_one] at hone
  rw [← hone]
  exact K.sum_mem fun i _ => K.smul_mem (hm i) _

end KacProof

theorem OMA.solution : type_of% @OMA.S_mo_511454_c2.main := by
  intro H inst hk K hK x hx
  have := hk.finite
  obtain ⟨h, hh⟩ := hk.haar
  obtain ⟨n, e, he, ho, hs⟩ := KacProof.basis_exists hh K
  obtain ⟨c, hc⟩ := KacProof.scalar_sum hh hk.comul_star hK he ho hs
  exact KacProof.adjoint_mem hh he ho hs hc hx

