import OMAStatements.S_mo_511454_c2

open OMA.S_mo_511454_c2 Bialgebra TensorProduct in
lemma key {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H] [Module.Finite ℂ H]
    {h : H →ₗ[ℂ] ℂ} (hh : IsHaarTrace h) {K : Subalgebra ℂ H} (hK : IsLeftCoidealSubalgebra K)
    (hstar : ∀ x : H, comulAlgHom ℂ H (star x) = star (comulAlgHom ℂ H x))
    {a : H} (ha : a ∈ K) : star a ∈ K := by
  have nonneg x : 0 ≤ (h (star x * x)).re :=
    (eq_or_ne x 0).elim (fun hx => by simp [hx]) fun hx => (hh.pos x hx).le
  let c : InnerProductSpace.Core ℂ K :=
    { inner := fun x y => h (star (x : H) * y)
      conj_inner_symm := fun x y => (hh.hermitian _).trans (by simp)
      re_inner_nonneg := fun x => nonneg x
      add_left := fun x y z => by simp [add_mul]
      smul_left := fun x y r => by simp
      definite := fun x hx => Subtype.ext <| by_contra fun hn => (hh.pos _ hn).ne' (congrArg Complex.re hx) }
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ K
  let e i : H := b i
  have ho : ∀ i j, h (star (e i) * e j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hs : ∀ x ∈ K, ∑ i, h (star (e i) * x) • e i = x := fun x hx => by
    have := congrArg K.val (b.sum_repr' ⟨x, hx⟩)
    rwa [map_sum] at this
  have hu : ∀ i, ∃ u : _ → H, comulAlgHom ℂ H (e i) = ∑ j, u j ⊗ₜ[ℂ] e j := fun i => by
    obtain ⟨t, ht⟩ := hK _ (b i).2
    obtain ⟨f, rfl⟩ := eq_repr_basis_right b.toBasis t
    exact ⟨f, ht.symm.trans (by simp [Finsupp.sum_fintype, e])⟩
  choose u hu using hu
  have := IsArtinianRing.of_finite ℂ H
  have hc : ∀ j k, ∑ i, u i j * star (u i k) = if j = k then 1 else 0 :=
    Matrix.ext_iff.2 (mul_eq_one_comm.1 (show (Matrix.of fun i j => star (u i j)) * Matrix.of (fun i j => u j i) = 1 from
      Matrix.ext fun i k => by
        simpa [-comulAlgHom_apply, hstar, hu, ho, Finset.sum_mul, Finset.mul_sum, ite_smul, Matrix.mul_apply, Matrix.one_apply] using hh.right (star (e i) * e k)))
  let S := ∑ i, e i * star (e i)
  obtain ⟨c, hS⟩ : ∃ c : ℂ, S = c • 1 := by
    have := hh.left S
    rw [show comulAlgHom ℂ H S = 1 ⊗ₜ S from ?_] at this
    exact ⟨_, by simpa [hh.unit] using this⟩
    simp only [S, map_sum, map_mul, hstar, hu, star_sum, star_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, tmul_sum]
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    simp [← sum_tmul, hc, ite_tmul]
  have energy x : ∑ j, h (star (x * e j) * (x * e j)) = h (star x * x * S) := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [star_mul, mul_assoc, ← mul_assoc (star x), hh.trace, mul_assoc]
  let p z := ∑ k, h (star (e k) * z) • e k
  have err z : h (star (z - p z) * (z - p z)) = h (star z * z) - ∑ k, h (star (e k) * z) * h (star z * e k) := by
    rw [star_sub, sub_mul, map_sub, show h (star (p z) * (z - p z)) = 0 by
      simp [p, mul_sub, Finset.sum_mul, Finset.mul_sum, ho, mul_comm], sub_zero]
    simp [p, mul_sub, Finset.mul_sum]
  have total : ∑ j, h (star (star a * e j - p (star a * e j)) * (star a * e j - p (star a * e j))) = 0 := by
    simp_rw [err]
    rw [Finset.sum_sub_distrib, energy, Finset.sum_comm, sub_eq_zero,
      Finset.sum_congr rfl fun k _ => show _ = h (star (a * e k) * (a * e k)) by
        simpa [Finset.mul_sum, mul_assoc, mul_comm] using
          congrArg (fun y => h (star (a * e k) * y)) (hs _ (K.mul_mem ha (b k).2)), energy, hS]
    simp [hh.trace a]
  have hm j : star a * e j ∈ K := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg (star a * e j - p (star a * e j))).1
      (by rw [← Complex.re_sum, total, Complex.zero_re]) j (Finset.mem_univ j)
    rw [sub_eq_zero.1 (by_contra fun hn => (hh.pos _ hn).ne' this)]
    exact sum_mem fun k _ => K.smul_mem (b k).2 _
  rw [← mul_one (star a), ← hs 1 K.one_mem, Finset.mul_sum]
  simp only [mul_smul_comm]
  exact sum_mem fun i _ => K.smul_mem (hm i) _

theorem OMA.solution : type_of% @OMA.S_mo_511454_c2.main := by
  intro H _ hk K hK x hx
  have := hk.finite
  obtain ⟨h, hh⟩ := hk.haar
  exact key hh hK hk.comul_star hx
