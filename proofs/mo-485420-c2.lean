import OMAStatements.S_mo_485420_c2

open Matrix OMA.S_mo_485420_c2

namespace Orthogonality
variable {G K n : Type} [Group G] [Fintype G] [Field K] [Fintype n] [DecidableEq n]
    (T : G →* Matrix n n K)

omit [Fintype G] in
lemma commuteD (B : D T) (g : G) : T g * B.val = B.val * T g :=
  (Subalgebra.mem_centralizer_iff K).mp B.property _ ⟨g, rfl⟩

lemma invariant (j l : n) : correlation T j l ∈ D T := by
  apply (Subalgebra.mem_centralizer_iff K).mpr
  rintro _ ⟨h, rfl⟩
  unfold correlation
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h)
    (fun g : G => T g * single j l 1 * T g⁻¹ * T h)]
  apply Finset.sum_congr rfl
  intro g _
  rw [show Equiv.mulLeft h g = h * g from rfl]
  simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
  rw [← map_mul, inv_mul_cancel, map_one, mul_one]

lemma pairing (hc : (Fintype.card G : K) ≠ 0) (B : D T) (j l : n) :
    (correlation T j l * B.val).trace = B.val l j := by
  have ht (g : G) : (T g * single j l 1 * T g⁻¹ * B.val).trace = B.val l j := by
    rw [mul_assoc, commuteD T B, ← mul_assoc, trace_mul_cycle,
      ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, trace_single_mul, one_smul]
  unfold correlation
  rw [smul_mul_assoc, Finset.sum_mul, trace_smul, trace_sum]
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ hc _

noncomputable def dualMap : D T →ₗ[K] Module.Dual K (D T) where
  toFun B :=
    { toFun := fun A => (A.val * B.val).trace
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp

lemma entry (i j k l : n) : correlation T j l i k =
    (∑ g : G, T g i j * T g⁻¹ l k) / (Fintype.card G : K) := by
  rw [correlation, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp [Matrix.mul_apply, single_apply, ite_and, mul_ite, ite_mul]

end Orthogonality
open Orthogonality

theorem OMA.solution : type_of% @OMA.S_mo_485420_c2.main := by
  intro G K n _ _ _ _ _ T _ hc irr
  constructor
  · intro b
    have hinj : Function.Injective (dualMap T) := by
      intro X Y h
      apply Subtype.ext
      ext l j
      rw [← pairing T hc X j l, ← pairing T hc Y j l]
      exact DFunLike.congr_fun h (⟨correlation T j l, invariant T j l⟩ : D T)
    let e := LinearEquiv.ofInjectiveOfFinrankEq (dualMap T) hinj
      (by simp [Module.Dual])
    let c := fun a => e.symm (b.coord a)
    have he (a) (A : D T) : (A.val * (c a).val).trace = b.repr A a :=
      DFunLike.congr_fun (e.apply_symm_apply (b.coord a)) A
    refine ⟨c, ?_, ?_⟩
    · intro a r
      rw [he, b.repr_self, Finsupp.single_apply]
    · intro i j k l
      let A : D T := ⟨correlation T j l, invariant T j l⟩
      have h := congrArg (D T).val.toLinearMap (b.sum_repr A)
      rw [map_sum] at h
      simp only [map_smul] at h
      rw [← entry T]
      change (D T).val.toLinearMap A i k = _
      rw [← h]
      simp only [Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [← he, mul_comm]
      change (b a).val i k * (correlation T j l * (c a).val).trace = _
      rw [pairing T hc]
  · intro j l
    let A : D T := ⟨correlation T j l, invariant T j l⟩
    have hs : ∀ g (v : n → K), v ∈ LinearMap.range (toLin' A.val) →
        (T g).mulVec v ∈ LinearMap.range (toLin' A.val) := by
      rintro g _ ⟨w, rfl⟩
      refine ⟨(T g).mulVec w, ?_⟩
      simp only [toLin'_apply, mulVec_mulVec, commuteD T A]
    rcases irr _ hs with h | h
    · left
      have hz : correlation T j l = 0 := by
        apply toLin'.injective
        rw [map_zero]
        exact LinearMap.range_eq_bot.mp h
      refine ⟨hz, fun B => ?_⟩
      rw [← pairing T hc B j l, hz, zero_mul, trace_zero]
    · right
      change Module.finrank K (LinearMap.range (toLin' A.val)) = _
      rw [h, finrank_top]
