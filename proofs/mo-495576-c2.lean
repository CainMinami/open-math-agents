import OMAStatements.S_mo_495576_c2

open OMA.S_mo_495576_c2 Set Finset

namespace CrossExample

abbrev Plane := ℝ × ℝ

def axes : Set Plane := {x | x.1 = 0 ∨ x.2 = 0}

noncomputable def dataJet : Jet Plane
  | 1 => fun x => x.1 • ContinuousMultilinearMap.ofSubsingleton ℝ Plane ℝ
      (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  | _ => fun _ => 0

lemma first (x : Plane) (v : Fin 1 → Plane) :
    dataJet 1 x v = x.1 * (v 0).2 := rfl

lemma compatible : TaylorCompatible dataJet 1 axes := by
  intro K _ k hk ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx y hy _ hd v hv
  have h₁ : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have h₂ : |y.2 - x.2| ≤ dist x y := by
    rw [abs_sub_comm, Prod.dist_eq, Real.dist_eq (x.2)]
    exact le_max_right _ _
  interval_cases k
  · have ha : Fin.append v (fun _ : Fin 1 => y - x) 0 = y - x :=
      Fin.append_right v (fun _ : Fin 1 => y - x) 0
    have hz (z : Plane) (w : Fin 0 → Plane) : dataJet 0 z w = 0 := rfl
    simp [Finset.sum_range_succ, hz, first, ha]
    rcases hx.1 with hx | hx
    · rw [hx, abs_zero, zero_mul]
      exact mul_nonneg hε.le dist_nonneg
    rcases hy.1 with hy | hy
    · rw [hy, sub_zero] at h₁
      exact mul_le_mul (h₁.trans hd.le) h₂ (abs_nonneg _) hε.le
    · simp [hx, hy, mul_nonneg hε.le dist_nonneg]
  · have ha : Fin.append v (fun _ : Fin 0 => y - x) 0 = v 0 :=
      Fin.append_left v (fun _ : Fin 0 => y - x) 0
    have hb : |(v 0).2| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (v 0)).trans (hv 0)
    simp [first, ha, ← sub_mul, abs_sub_comm y.1 x.1]
    exact (mul_le_mul (h₁.trans hd.le) hb (abs_nonneg _) hε.le).trans (mul_one ε).le

set_option maxHeartbeats 1000000 in
lemma impossible (g : Plane → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hj : EqOn (iteratedFDeriv ℝ 1 g) (dataJet 1) axes) : False := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have mixed (u v : Plane) (hu : u ∈ axes) :
      fderiv ℝ (fderiv ℝ g) 0 u v = u.1 * v.2 := by
    have line : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    have he : (fun t : ℝ => fderiv ℝ g (t • u) v) = fun t => t * (u.1 * v.2) := by
      funext t
      have ht : t • u ∈ axes := by
        rcases hu with h | h <;> simp [axes, h]
      rw [← iteratedFDeriv_one_apply (fun _ => v) (f := g) (𝕜 := ℝ) (x := t • u),
        hj ht, first]
      simp [mul_assoc]
    have hh := (((hd ((0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • u) 0 line).clm_apply
      (hasDerivAt_const (0 : ℝ) v))
    simp only [Function.comp_apply, zero_smul, map_zero, add_zero] at hh
    rw [he] at hh
    simpa using hh.unique ((hasDerivAt_id' (0 : ℝ)).mul_const (u.1 * v.2))
  have hs := (hg.contDiffAt (x := 0)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  have h := hs.eq (1, 0) (0, 1)
  rw [mixed _ _ (Or.inr rfl), mixed _ _ (Or.inl rfl)] at h
  norm_num at h

end CrossExample

open CrossExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576_c2.main) := by
  intro claim
  have hc : IsClosed axes :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  have hs : ∀ k ≤ 1, ContDiff ℝ (⊤ : ℕ∞) (dataJet k) := by
    intro k hk
    interval_cases k
    · exact contDiff_const
    · exact contDiff_fst.smul contDiff_const
  obtain ⟨g, hg, hj⟩ := claim Plane 1 axes dataJet hc (by
    intro k hk x _ σ v
    interval_cases k <;> rw [show v ∘ σ = v from funext fun i =>
      congrArg v (Subsingleton.elim (σ i) i)]) (by
    intro k hk x _
    exact ⟨univ, isOpen_univ, mem_univ _, dataJet k, (hs k hk).contDiffOn,
      fun _ _ => rfl⟩) compatible
  exact impossible g hg (hj 1 le_rfl)
