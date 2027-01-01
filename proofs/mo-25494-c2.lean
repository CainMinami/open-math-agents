import OMAStatements.S_mo_25494_c2
open OMA.S_mo_25494_c2

namespace GridProof
noncomputable section
variable {n : ℕ} (σ : Cell n → Bool → ℝ) (p : Node n)

private theorem constant_of_energy (hn : 0 < n) (hs : ∀ t b, 0 < σ t b)
    (u : Node n → ℝ) (h : form σ u u + u p * u p = 0) : u = 0 := by
  have pos (e : Edge n) : 0 ≤ σ e.1 e.2.1 / 2 * (u (tip e) - u (base e)) *
      (u (tip e) - u (base e)) := by
    rw [mul_assoc]
    exact mul_nonneg (by exact div_nonneg (hs _ _).le (by norm_num)) (mul_self_nonneg _)
  have hf : 0 ≤ form σ u u := Finset.sum_nonneg fun e _ => pos e
  have hp : u p = 0 := by nlinarith
  have hz : form σ u u = 0 := by rw [hp] at h; simpa using h
  have eq (e : Edge n) : u (tip e) = u (base e) := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => pos e)).mp hz e (Finset.mem_univ e)
    have hw : 0 < σ e.1 e.2.1 / 2 := half_pos (hs _ _)
    simp only [mul_eq_zero, hw.ne', false_or, or_self, sub_eq_zero] at he
    exact he
  let z : Fin n := ⟨0, hn⟩
  have vert (j : Fin (n+1)) : u (0,j) = u (0,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (eq ((z,j),false,false)).trans ih
  have all (q : Node n) : u q = u (0,0) := by
    obtain ⟨i,j⟩ := q
    induction i using Fin.induction with
    | zero => exact vert j
    | succ i ih =>
      refine Eq.trans ?_ ih
      cases j using Fin.cases with
      | zero => exact eq ((i,z),false,true)
      | succ j => exact (eq ((i,j),true,false)).symm
  funext q
  exact (all q).trans ((all p).symm.trans hp)

private def A : (Node n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Node n → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v : Node n → ℝ => form σ u v + u p * v p)
    (by
      intro a b c
      simp only [form, Pi.add_apply, add_sub_add_comm, mul_add, add_mul, Finset.sum_add_distrib]
      ring)
    (by
      intro r a b
      simp only [form, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intros; ring
      · ring)
    (by
      intro a b c
      simp only [form, Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro r a b
      simp only [form, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intros; ring
      · ring)

private def load (I : Fin (n+1) → ℝ) : Module.Dual ℝ (Node n → ℝ) where
  toFun v := ∑ i, I i * v (i, 0)
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring

private theorem shift (u : Node n → ℝ) {I : Fin (n+1) → ℝ} (hu : Solves σ I u)
    (c : ℝ) : Solves σ I (fun q => u q + c) := by
  intro v
  simpa [form] using hu v

end
end GridProof
open GridProof

theorem OMA.solution : type_of% @OMA.S_mo_25494_c2.main := by
  intro n hn σ hs I p
  have inj : Function.Injective (A σ p) := by
    intro u w h
    have he : A σ p (u - w) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    apply constant_of_energy σ p hn hs
    exact DFunLike.congr_fun he (u - w)
  have sur : Function.Surjective (A σ p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A σ p) (by rw [Subspace.dual_finrank_eq])).mp inj
  have normEq (u : Node n → ℝ) (hu : Solves σ I u) (hp : u p = 0) :
      A σ p u = load I := by
    apply LinearMap.ext
    intro v
    change form σ u v + u p * v p = ∑ i, I i * v (i, 0)
    rw [hp, zero_mul, add_zero, hu v]
  have ex (h : ∑ i, I i = 0) : ∃! u, Solves σ I u ∧ u p = 0 := by
    obtain ⟨u, hu⟩ := sur (load I)
    have he (v : Node n → ℝ) : form σ u v + u p * v p = ∑ i, I i * v (i, 0) :=
      DFunLike.congr_fun hu v
    have hp : u p = 0 := by simpa [form, h] using he (fun _ => 1)
    refine ⟨u, ⟨fun v => ?_, hp⟩, fun w hw => inj ((normEq w hw.1 hw.2).trans hu.symm)⟩
    simpa [hp] using he v
  refine ⟨⟨?_, fun h => ⟨_, (ex h).exists.choose_spec.1⟩⟩, ex, ?_⟩
  · rintro ⟨u, hu⟩
    simpa [form] using (hu (fun _ => 1)).symm
  intro u hu w
  constructor
  · intro hw
    have e := inj ((normEq _ (shift σ w hw (-w p)) (by simp)).trans
      (normEq _ (shift σ u hu (-u p)) (by simp)).symm)
    refine ⟨w p - u p, fun q => ?_⟩
    have eq := congrFun e q
    linarith
  · rintro ⟨c, hc⟩
    rw [funext hc]
    exact shift σ u hu c
