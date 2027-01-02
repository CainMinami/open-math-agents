-- Credit: @CainMinami
import OMAReductions.R_fixed_angle_chain_flat_state_connected_R3

namespace OMA.Proof_fixed_angle_chain_flat_state_connected_R3_H1

open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

/-- From a flat configuration in `E3`, extract an orthonormal frame `(e₁, e₂, n)`
such that every vertex difference is orthogonal to `n`. -/
private lemma exists_frame_of_isFlat {m : ℕ} {v : Fin (m + 1) → E3} (hf : IsFlat v) :
    ∃ e₁ e₂ n : E3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖n‖ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, n⟫ = 0 ∧ ⟪e₂, n⟫ = 0 ∧
      (∀ x : E3, x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪n, x⟫ • n) ∧
      (∀ i j : Fin (m + 1), ⟪n, v i - v j⟫ = 0) := by
  set V : Submodule ℝ E3 := vectorSpan ℝ (Set.range v)
  have hfinE3 : Module.finrank ℝ E3 = 3 := by
    simp [E3]
  have hV_le : Module.finrank ℝ V ≤ 2 := hf
  have hV_orth : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal V, hfinE3]
  have hV_orth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV_orth
    omega
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne
  set n : E3 := ‖n₀‖⁻¹ • n₀
  have hn_norm : ‖n‖ = 1 := by
    have hpos : 0 < ‖n₀‖ := norm_pos_iff.mpr hn₀_ne
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn_norm
    norm_num at hn_norm
  have hn_mem : n ∈ Vᗮ := Vᗮ.smul_mem ‖n₀‖⁻¹ hn₀_mem
  have hn_vsub : ∀ i j : Fin (m + 1), ⟪n, v i - v j⟫ = 0 := by
    intro i j
    have hmem : v i - v j ∈ V :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal V n).mp hn_mem (v i - v j) hmem
  set S : Submodule ℝ E3 := (Submodule.span ℝ ({n} : Set E3))ᗮ
  have hspan_fin : Module.finrank ℝ (Submodule.span ℝ ({n} : Set E3)) = 1 :=
    finrank_span_singleton hn_ne
  have hS_fin : Module.finrank ℝ S = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n} : Set E3))
    change Module.finrank ℝ (Submodule.span ℝ ({n} : Set E3)) + Module.finrank ℝ S =
      Module.finrank ℝ E3 at h
    rw [hspan_fin, hfinE3] at h
    omega
  let b : OrthonormalBasis (Fin 2) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hS_fin)
  let e₁ : E3 := (b 0 : E3)
  let e₂ : E3 := (b 1 : E3)
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 0
  have he₂_norm : ‖e₂‖ = 1 := b.orthonormal.1 1
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)
  have he₁n : ⟪e₁, n⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2)
  have he₂n : ⟪e₂, n⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 1).2)
  have hexpand : ∀ x : E3, x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪n, x⟫ • n := by
    intro x
    set r : E3 := x - (⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪n, x⟫ • n)
    have hrn : ⟪n, r⟫ = 0 := by
      have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm]; norm_num
      have hne₁ : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁n
      have hne₂ : ⟪n, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂n
      simp only [r, inner_sub_right, inner_add_right, inner_smul_right, hne₁, hne₂, hnn]
      ring
    have hre₁ : ⟪e₁, r⟫ = 0 := by
      have he₁e₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm]; norm_num
      simp only [r, inner_sub_right, inner_add_right, inner_smul_right, he₁e₁, he₁₂, he₁n]
      ring
    have hre₂ : ⟪e₂, r⟫ = 0 := by
      have he₂e₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm]; norm_num
      have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
      simp only [r, inner_sub_right, inner_add_right, inner_smul_right, he₂₁, he₂e₂, he₂n]
      ring
    have hrS : r ∈ S := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hrn
    have hr_zero : (⟨r, hrS⟩ : S) = 0 := by
      rw [← b.sum_repr ⟨r, hrS⟩]
      rw [Fin.sum_univ_two]
      have h0 : ⟪b 0, (⟨r, hrS⟩ : S)⟫ = 0 := hre₁
      have h1 : ⟪b 1, (⟨r, hrS⟩ : S)⟫ = 0 := hre₂
      simp [b.repr_apply_apply, h0, h1]
    have hr0 : r = 0 := congrArg Subtype.val hr_zero
    exact sub_eq_zero.mp hr0
  exact ⟨e₁, e₂, n, he₁_norm, he₂_norm, hn_norm, he₁₂, he₁n, he₂n, hexpand, hn_vsub⟩

/-- Inner product of two linear combinations in an orthonormal triple `(e₁, e₂, n)`. -/
private lemma inner_frame_combo {e₁ e₂ n : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪a₁ • e₁ + a₂ • e₂ + a₃ • n, b₁ • e₁ + b₂ • e₂ + b₃ • n⟫ =
      a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hn1 : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm]; exact h1n
  have hn2 : ⟪n, e₂⟫ = 0 := by rw [real_inner_comm]; exact h2n
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, hnn, h12, h21, h1n, hn1, h2n, hn2]
  ring

/-- Squared norm of a linear combination in an orthonormal triple. -/
private lemma norm_sq_frame_combo {e₁ e₂ n : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0)
    (a₁ a₂ a₃ : ℝ) :
    ‖a₁ • e₁ + a₂ • e₂ + a₃ • n‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    inner_frame_combo he₁ he₂ hn h12 h1n h2n a₁ a₂ a₃ a₁ a₂ a₃]
  ring

/-- Positive lower bound below `1/2` for finitely many positive reals. -/
private lemma exists_pos_le_half_and_le (N : ℕ) (P : ℕ → ℝ) (hP : ∀ i < N, 0 < P i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ i < N, δ ≤ P i := by
  induction N with
  | zero =>
    exact ⟨1 / 2, by norm_num, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨δ, hδ_pos, hδ_half, hδ_le⟩ := ih (fun i hi => hP i (Nat.lt_succ_of_lt hi))
    refine ⟨min δ (P N), lt_min hδ_pos (hP N (Nat.lt_succ_self N)),
      le_trans (min_le_left _ _) hδ_half, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact le_trans (min_le_left _ _) (hδ_le i hlt)
    · exact min_le_right _ _

/-- A chain strictly monotone along a unit vector `n` has no adjacent or non-adjacent
self-intersections. -/
private lemma self_avoid_of_strictMono_height {m : ℕ} {w : Fin (m + 1) → E3} {n : E3}
    (hstep : ∀ e : Fin m, ⟪n, w e.castSucc⟫ < ⟪n, w e.succ⟫) :
    (∀ e f : Fin m, f.val = e.val + 1 → edge w e ∩ edge w f ⊆ {w e.succ}) ∧
    (∀ e f : Fin m, e.val + 1 < f.val → Disjoint (edge w e) (edge w f)) := by
  have hmono : StrictMono (fun i : Fin (m + 1) => ⟪n, w i⟫) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact hstep i
  have hseg_bounds : ∀ (e : Fin m) (x : E3), x ∈ edge w e →
      ⟪n, w e.castSucc⟫ ≤ ⟪n, x⟫ ∧ ⟪n, x⟫ ≤ ⟪n, w e.succ⟫ ∧
      (⟪n, x⟫ = ⟪n, w e.succ⟫ → x = w e.succ) := by
    intro e x hx
    rcases hx with ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hinner : ⟪n, α • w e.castSucc + β • w e.succ⟫ =
        α * ⟪n, w e.castSucc⟫ + β * ⟪n, w e.succ⟫ := by
      simp [inner_add_right, inner_smul_right]
    have hlt := hstep e
    have hdiff_pos : 0 < ⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫ := sub_pos.mpr hlt
    rw [hinner]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : α * ⟪n, w e.castSucc⟫ + β * ⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫ =
          β * (⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫) := by
        rw [show α = 1 - β by linarith]; ring
      linarith [mul_nonneg hβ hdiff_pos.le]
    · have h2 : ⟪n, w e.succ⟫ - (α * ⟪n, w e.castSucc⟫ + β * ⟪n, w e.succ⟫) =
          α * (⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫) := by
        rw [show β = 1 - α by linarith]; ring
      linarith [mul_nonneg hα hdiff_pos.le]
    · intro heq
      have h2 : ⟪n, w e.succ⟫ - (α * ⟪n, w e.castSucc⟫ + β * ⟪n, w e.succ⟫) =
          α * (⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫) := by
        rw [show β = 1 - α by linarith]; ring
      have hprod : α * (⟪n, w e.succ⟫ - ⟪n, w e.castSucc⟫) = 0 := by linarith
      have hα0 : α = 0 := (mul_eq_zero.mp hprod).resolve_right hdiff_pos.ne'
      have hβ1 : β = 1 := by linarith
      simp [hα0, hβ1]
  constructor
  · intro e f hfe x ⟨hxe, hxf⟩
    have he := hseg_bounds e x hxe
    have hf := hseg_bounds f x hxf
    have hfc : f.castSucc = e.succ := Fin.ext hfe
    rw [hfc] at hf
    have heq : ⟪n, x⟫ = ⟪n, w e.succ⟫ := le_antisymm he.2.1 hf.1
    exact Set.mem_singleton_iff.mpr (he.2.2 heq)
  · intro e f hef
    rw [Set.disjoint_left]
    intro x hxe hxf
    have he := (hseg_bounds e x hxe).2.1
    have hf := (hseg_bounds f x hxf).1
    have hlt : ⟪n, w e.succ⟫ < ⟪n, w f.castSucc⟫ :=
      hmono (show e.succ < f.castSucc from hef)
    linarith

private lemma main_proof : OMA.R_fixed_angle_chain_flat_state_connected_R3.H1 := by
  intro m l a hl ha v hv hf ε hε
  -- Handle the degenerate 0-edge chain immediately.
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨v, hv, fun i => by simpa using hε, ⟨0, fun e => Fin.elim0 e⟩, JoinedIn.refl hv⟩
  -- Extract an orthonormal frame `(e₁, e₂, n)` with the chain lying orthogonal to `n`.
  obtain ⟨e₁, e₂, n, he₁, he₂, hn, h12, h1n, h2n, hexpand, hn_vsub⟩ :=
    exists_frame_of_isFlat hf
  -- Safe positive bound `sMax ≤ 1/2` so that `(c k - s^2) / (1 - s^2) ∈ [-1, 1]` for all `s ∈ [0, sMax]`.
  have hcos_pos : ∀ k < m - 1, 0 < (1 - Real.cos (a k)) / 2 := by
    intro k hk
    have hka := ha k (by omega)
    have hcos_lt : Real.cos (a k) < 1 := by
      have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hka.1.le, hka.2⟩ hka.1
      simpa using h
    linarith
  obtain ⟨sMax, hsMax_pos, hsMax_half, hsMax_le⟩ :=
    exists_pos_le_half_and_le (m - 1) (fun k => (1 - Real.cos (a k)) / 2) hcos_pos
  -- Auxiliary `ℕ`-indexed edge lengths and original unit edge directions.
  let lNat : ℕ → ℝ := fun k => if h : k < m then l ⟨k, h⟩ else 1
  let uOrig : ℕ → E3 := fun k =>
    if h : k < m then
      (l ⟨k, h⟩)⁻¹ • (v ⟨k + 1, Nat.succ_lt_succ h⟩ - v ⟨k, Nat.lt_succ_of_lt h⟩)
    else e₁
  have huOrig_norm : ∀ k < m, ‖uOrig k‖ = 1 := by
    intro k hk
    simp only [uOrig, dif_pos hk]
    have hle : 0 < l ⟨k, hk⟩ := hl ⟨k, hk⟩
    have hdist : ‖v ⟨k + 1, Nat.succ_lt_succ hk⟩ - v ⟨k, Nat.lt_succ_of_lt hk⟩‖ = l ⟨k, hk⟩ := by
      rw [← dist_eq_norm, dist_comm]
      exact hv.1 ⟨k, hk⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hle, hdist, inv_mul_cancel₀ hle.ne']
  have huOrig_n : ∀ k < m, ⟪n, uOrig k⟫ = 0 := by
    intro k hk
    simp only [uOrig, dif_pos hk, inner_smul_right]
    rw [hn_vsub, mul_zero]
  have huOrig_expand : ∀ k < m, uOrig k = ⟪e₁, uOrig k⟫ • e₁ + ⟪e₂, uOrig k⟫ • e₂ := by
    intro k hk
    have h := hexpand (uOrig k)
    rw [huOrig_n k hk, zero_smul, add_zero] at h
    exact h
  -- Complex representation of planar unit edge directions.
  let zOrig : ℕ → ℂ := fun k => ⟨⟪e₁, uOrig k⟫, ⟪e₂, uOrig k⟫⟩
  have hzOrig_normSq : ∀ k < m, Complex.normSq (zOrig k) = 1 := by
    intro k hk
    rw [Complex.normSq_apply]
    have h1 : ‖uOrig k‖ ^ 2 = 1 := by rw [huOrig_norm k hk]; norm_num
    have h2 : ‖⟪e₁, uOrig k⟫ • e₁ + ⟪e₂, uOrig k⟫ • e₂ + (0 : ℝ) • n‖ ^ 2 =
        ⟪e₁, uOrig k⟫ ^ 2 + ⟪e₂, uOrig k⟫ ^ 2 + 0 ^ 2 :=
      norm_sq_frame_combo he₁ he₂ hn h12 h1n h2n _ _ 0
    rw [zero_smul, add_zero, ← huOrig_expand k hk, h1] at h2
    simp only [zOrig]
    nlinarith
  have huOrig_inner : ∀ k, k + 1 < m → ⟪uOrig k, uOrig (k + 1)⟫ = -Real.cos (a k) := by
    intro k hk
    let e : Fin m := ⟨k, by omega⟩
    let f : Fin m := ⟨k + 1, hk⟩
    have hang : EuclideanGeometry.angle (v e.castSucc) (v e.succ) (v f.succ) = a k :=
      hv.2.1 e f rfl
    have hcos := congrArg Real.cos hang
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle] at hcos
    have hve : v e.castSucc -ᵥ v e.succ = -(l e • uOrig k) := by
      change v e.castSucc - v e.succ = -(l e • uOrig k)
      have hpos : (l e) ≠ 0 := (hl e).ne'
      simp only [uOrig, dif_pos (show k < m by omega), smul_smul]
      rw [mul_inv_cancel₀ hpos, one_smul]
      change v ⟨k, Nat.lt_succ_of_lt (by omega)⟩ - v ⟨k + 1, Nat.succ_lt_succ (by omega)⟩ =
        -(v ⟨k + 1, Nat.succ_lt_succ (by omega)⟩ - v ⟨k, Nat.lt_succ_of_lt (by omega)⟩)
      abel
    have hvf : v f.succ -ᵥ v e.succ = l f • uOrig (k + 1) := by
      change v f.succ - v e.succ = l f • uOrig (k + 1)
      have hpos : (l f) ≠ 0 := (hl f).ne'
      simp only [uOrig, dif_pos hk, smul_smul]
      rw [mul_inv_cancel₀ hpos, one_smul]
      rfl
    rw [hve, hvf] at hcos
    have hne : ‖-(l e • uOrig k)‖ = l e := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hl e), huOrig_norm k (by omega),
        mul_one]
    have hnf : ‖l f • uOrig (k + 1)‖ = l f := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl f), huOrig_norm (k + 1) hk, mul_one]
    rw [hne, hnf, inner_neg_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hcos
    have hprod_ne : l e * l f ≠ 0 := mul_ne_zero (hl e).ne' (hl f).ne'
    have hsimp : -(l e * (l f * ⟪uOrig k, uOrig (k + 1)⟫)) / (l e * l f) =
        -⟪uOrig k, uOrig (k + 1)⟫ := by
      rw [show -(l e * (l f * ⟪uOrig k, uOrig (k + 1)⟫)) =
          (l e * l f) * (-⟪uOrig k, uOrig (k + 1)⟫) by ring,
        mul_div_cancel_left₀ _ hprod_ne]
    rw [hsimp] at hcos
    linarith
  have hzOrig_ratio_re : ∀ k, k + 1 < m →
      (zOrig (k + 1) * starRingEnd ℂ (zOrig k)).re = -Real.cos (a k) := by
    intro k hk
    have hre : (zOrig (k + 1) * starRingEnd ℂ (zOrig k)).re =
        ⟪e₁, uOrig k⟫ * ⟪e₁, uOrig (k + 1)⟫ + ⟪e₂, uOrig k⟫ * ⟪e₂, uOrig (k + 1)⟫ := by
      simp [zOrig, Complex.mul_re]
      ring
    have hinner : ⟪uOrig k, uOrig (k + 1)⟫ =
        ⟪e₁, uOrig k⟫ * ⟪e₁, uOrig (k + 1)⟫ + ⟪e₂, uOrig k⟫ * ⟪e₂, uOrig (k + 1)⟫ := by
      have h := inner_frame_combo he₁ he₂ hn h12 h1n h2n
        ⟪e₁, uOrig k⟫ ⟪e₂, uOrig k⟫ 0 ⟪e₁, uOrig (k + 1)⟫ ⟪e₂, uOrig (k + 1)⟫ 0
      rw [zero_smul, add_zero, add_zero,
        ← huOrig_expand k (by omega), ← huOrig_expand (k + 1) hk] at h
      linarith
    rw [hre, ← hinner, huOrig_inner k hk]
  -- Algebraic elevation deformation in `ℂ`.
  let c : ℕ → ℝ := fun k => -Real.cos (a k)
  let σ : ℕ → ℝ := fun k => if 0 ≤ (zOrig (k + 1) * starRingEnd ℂ (zOrig k)).im then 1 else -1
  let r : ℕ → ℝ → ℝ := fun k s => (c k - s ^ 2) / (1 - s ^ 2)
  let Q : ℕ → ℝ → ℂ := fun k s => ⟨r k s, σ k * Real.sqrt (1 - (r k s) ^ 2)⟩
  let Z : ℕ → ℝ → ℂ := fun k s =>
    Nat.rec (zOrig 0) (fun j zj => zj * Q j s) k
  have hZ_zero_step : ∀ s, Z 0 s = zOrig 0 := fun _ => rfl
  have hZ_succ_step : ∀ k s, Z (k + 1) s = Z k s * Q k s := fun _ _ => rfl
  have hdenom_pos : ∀ s ∈ Set.Icc 0 sMax, 0 < 1 - s ^ 2 := by
    intro s ⟨hs0, hss⟩
    have hs_half : s ≤ 1 / 2 := le_trans hss hsMax_half
    nlinarith
  have hr_bounds : ∀ k, k + 1 < m → ∀ s ∈ Set.Icc 0 sMax, -1 ≤ r k s ∧ r k s ≤ 1 := by
    intro k hk s hs
    have hden : 0 < 1 - s ^ 2 := hdenom_pos s hs
    have hcos_ge : -1 ≤ Real.cos (a k) := Real.neg_one_le_cos (a k)
    have h2s : 2 * s ^ 2 ≤ 1 - Real.cos (a k) := by
      have h1 : s ≤ sMax := hs.2
      have h2 : sMax ≤ (1 - Real.cos (a k)) / 2 := hsMax_le k (by omega)
      nlinarith [hs.1, hsMax_half]
    simp only [r, c]
    constructor
    · rw [le_div_iff₀ hden]
      linarith
    · rw [div_le_iff₀ hden]
      linarith
  have hσ_sq : ∀ k, (σ k) ^ 2 = 1 := by
    intro k
    dsimp only [σ]
    split_ifs <;> norm_num
  have hQ_normSq : ∀ k, k + 1 < m → ∀ s ∈ Set.Icc 0 sMax, Complex.normSq (Q k s) = 1 := by
    intro k hk s hs
    have ⟨hr1, hr2⟩ := hr_bounds k hk s hs
    have hnn : 0 ≤ 1 - (r k s) ^ 2 := by nlinarith
    rw [Complex.normSq_apply]
    simp only [Q]
    calc
      r k s * r k s + σ k * Real.sqrt (1 - r k s ^ 2) * (σ k * Real.sqrt (1 - r k s ^ 2))
          = r k s ^ 2 + (σ k) ^ 2 * (Real.sqrt (1 - r k s ^ 2)) ^ 2 := by ring
      _ = r k s ^ 2 + 1 * (1 - r k s ^ 2) := by rw [hσ_sq, Real.sq_sqrt hnn]
      _ = 1 := by ring
  have hQ_zero : ∀ k, k + 1 < m → Q k 0 = zOrig (k + 1) * starRingEnd ℂ (zOrig k) := by
    intro k hk
    set q : ℂ := zOrig (k + 1) * starRingEnd ℂ (zOrig k)
    have hq_re : q.re = c k := hzOrig_ratio_re k hk
    have hq_normSq : Complex.normSq q = 1 := by
      simp only [q, map_mul, Complex.normSq_conj, hzOrig_normSq (k + 1) hk,
        hzOrig_normSq k (by omega), mul_one]
    have hq_sq : q.re ^ 2 + q.im ^ 2 = 1 := by
      rw [Complex.normSq_apply] at hq_normSq
      linarith
    have hr0 : r k 0 = c k := by simp [r]
    apply Complex.ext
    · simp only [Q, hr0, hq_re]
    · simp only [Q, hr0]
      have hsub : 1 - (c k) ^ 2 = q.im ^ 2 := by rw [← hq_re]; linarith
      rw [hsub, Real.sqrt_sq_eq_abs]
      dsimp only [σ]
      change (if 0 ≤ q.im then (1 : ℝ) else -1) * |q.im| = q.im
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hZ_normSq : ∀ k < m, ∀ s ∈ Set.Icc 0 sMax, Complex.normSq (Z k s) = 1 := by
    intro k
    induction k with
    | zero =>
      intro hk s _
      rw [hZ_zero_step]
      exact hzOrig_normSq 0 hk
    | succ k ih =>
      intro hk s hs
      rw [hZ_succ_step, map_mul, ih (by omega) s hs, hQ_normSq k hk s hs, mul_one]
  have hZ_zero : ∀ k < m, Z k 0 = zOrig k := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [hZ_succ_step, ih (by omega), hQ_zero k hk]
      have hmc : zOrig k * starRingEnd ℂ (zOrig k) = 1 := by
        rw [Complex.mul_conj, hzOrig_normSq k (by omega)]
        norm_num
      calc
        zOrig k * (zOrig (k + 1) * starRingEnd ℂ (zOrig k))
            = zOrig (k + 1) * (zOrig k * starRingEnd ℂ (zOrig k)) := by ring
        _ = zOrig (k + 1) := by rw [hmc, mul_one]
  have hQ_cont : ∀ k, k + 1 < m → ContinuousOn (Q k) (Set.Icc 0 sMax) := by
    intro k _
    have hr_cont : ContinuousOn (r k) (Set.Icc 0 sMax) := by
      refine ContinuousOn.div ?_ ?_ (fun s hs => (hdenom_pos s hs).ne')
      · exact continuousOn_const.sub (continuousOn_id.pow 2)
      · exact continuousOn_const.sub (continuousOn_id.pow 2)
    have him_cont : ContinuousOn (fun s => σ k * Real.sqrt (1 - (r k s) ^ 2)) (Set.Icc 0 sMax) :=
      continuousOn_const.mul ((continuousOn_const.sub (hr_cont.pow 2)).sqrt)
    have hQ_eq : Q k = fun s =>
        ((r k s : ℂ) + ((σ k * Real.sqrt (1 - (r k s) ^ 2) : ℝ) : ℂ) * Complex.I) := by
      funext s
      apply Complex.ext <;> simp [Q]
    rw [hQ_eq]
    exact (Complex.continuous_ofReal.comp_continuousOn hr_cont).add
      ((Complex.continuous_ofReal.comp_continuousOn him_cont).mul continuousOn_const)
  have hZ_cont : ∀ k < m, ContinuousOn (Z k) (Set.Icc 0 sMax) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact continuousOn_const
    | succ k ih =>
      intro hk
      exact (ih (by omega)).mul (hQ_cont k hk)
  -- Lifted unit edge directions and deformed chain `W s`.
  let dir : ℕ → ℝ → E3 := fun k s =>
    (Real.sqrt (1 - s ^ 2) * (Z k s).re) • e₁ +
      (Real.sqrt (1 - s ^ 2) * (Z k s).im) • e₂ + s • n
  let W : ℝ → Fin (m + 1) → E3 := fun s i =>
    v 0 + ∑ k ∈ Finset.range i.val, lNat k • dir k s
  have hdir_norm : ∀ k < m, ∀ s ∈ Set.Icc 0 sMax, ‖dir k s‖ = 1 := by
    intro k hk s hs
    have hden_nn : 0 ≤ 1 - s ^ 2 := (hdenom_pos s hs).le
    have hsq : ‖dir k s‖ ^ 2 = 1 := by
      rw [norm_sq_frame_combo he₁ he₂ hn h12 h1n h2n]
      have hz := hZ_normSq k hk s hs
      rw [Complex.normSq_apply] at hz
      calc
        (Real.sqrt (1 - s ^ 2) * (Z k s).re) ^ 2 + (Real.sqrt (1 - s ^ 2) * (Z k s).im) ^ 2 +
            s ^ 2
            = (Real.sqrt (1 - s ^ 2)) ^ 2 * ((Z k s).re * (Z k s).re + (Z k s).im * (Z k s).im) +
                s ^ 2 := by ring
        _ = (1 - s ^ 2) * 1 + s ^ 2 := by rw [Real.sq_sqrt hden_nn, hz]
        _ = 1 := by ring
    nlinarith [norm_nonneg (dir k s)]
  have hdir_inner_n : ∀ k s, ⟪n, dir k s⟫ = s := by
    intro k s
    have h := inner_frame_combo he₁ he₂ hn h12 h1n h2n 0 0 1
      (Real.sqrt (1 - s ^ 2) * (Z k s).re) (Real.sqrt (1 - s ^ 2) * (Z k s).im) s
    simpa [dir] using h
  have hdir_inner_succ : ∀ k, k + 1 < m → ∀ s ∈ Set.Icc 0 sMax,
      ⟪dir k s, dir (k + 1) s⟫ = -Real.cos (a k) := by
    intro k hk s hs
    have hden_pos : 0 < 1 - s ^ 2 := hdenom_pos s hs
    have hden_nn : 0 ≤ 1 - s ^ 2 := hden_pos.le
    rw [inner_frame_combo he₁ he₂ hn h12 h1n h2n]
    have hZsucc : Z (k + 1) s = Z k s * Q k s := hZ_succ_step k s
    have hre_succ : (Z (k + 1) s).re =
        (Z k s).re * (Q k s).re - (Z k s).im * (Q k s).im := by
      rw [hZsucc, Complex.mul_re]
    have him_succ : (Z (k + 1) s).im =
        (Z k s).re * (Q k s).im + (Z k s).im * (Q k s).re := by
      rw [hZsucc, Complex.mul_im]
    have hz := hZ_normSq k (by omega) s hs
    rw [Complex.normSq_apply] at hz
    have hdot : (Z k s).re * (Z (k + 1) s).re + (Z k s).im * (Z (k + 1) s).im = r k s := by
      rw [hre_succ, him_succ]
      have hQre : (Q k s).re = r k s := rfl
      rw [hQre]
      calc
        (Z k s).re * ((Z k s).re * r k s - (Z k s).im * (Q k s).im) +
            (Z k s).im * ((Z k s).re * (Q k s).im + (Z k s).im * r k s)
            = ((Z k s).re * (Z k s).re + (Z k s).im * (Z k s).im) * r k s := by ring
        _ = 1 * r k s := by rw [hz]
        _ = r k s := one_mul _
    calc
      Real.sqrt (1 - s ^ 2) * (Z k s).re * (Real.sqrt (1 - s ^ 2) * (Z (k + 1) s).re) +
          Real.sqrt (1 - s ^ 2) * (Z k s).im * (Real.sqrt (1 - s ^ 2) * (Z (k + 1) s).im) +
          s * s
          = (Real.sqrt (1 - s ^ 2)) ^ 2 *
              ((Z k s).re * (Z (k + 1) s).re + (Z k s).im * (Z (k + 1) s).im) + s ^ 2 := by ring
      _ = (1 - s ^ 2) * r k s + s ^ 2 := by rw [Real.sq_sqrt hden_nn, hdot]
      _ = c k := by
          dsimp only [r]
          field_simp [hden_pos.ne']
          ring
      _ = -Real.cos (a k) := rfl
  have hdir_zero : ∀ k < m, dir k 0 = uOrig k := by
    intro k hk
    dsimp only [dir]
    rw [hZ_zero k hk]
    simp only [zOrig, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, one_mul,
      zero_smul, add_zero]
    exact (huOrig_expand k hk).symm
  have hW_edge : ∀ s (e : Fin m), W s e.succ - W s e.castSucc = l e • dir e.val s := by
    intro s e
    dsimp only [W]
    rw [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
    have hl_eq : lNat e.val = l e := dif_pos e.isLt
    rw [hl_eq]
    abel
  have hW_zero : W 0 = v := by
    funext i
    rcases i with ⟨j, hj⟩
    induction j with
    | zero =>
      simp [W]
    | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_lt_succ hj
      have hprev := ih (Nat.lt_succ_of_lt hj_lt)
      have hedge := hW_edge 0 ⟨j, hj_lt⟩
      change W 0 ⟨j + 1, hj⟩ - W 0 ⟨j, Nat.lt_succ_of_lt hj_lt⟩ = l ⟨j, hj_lt⟩ • dir j 0 at hedge
      rw [hprev, hdir_zero j hj_lt] at hedge
      have hpos : l ⟨j, hj_lt⟩ ≠ 0 := (hl ⟨j, hj_lt⟩).ne'
      simp only [uOrig, dif_pos hj_lt, smul_smul] at hedge
      rw [mul_inv_cancel₀ hpos, one_smul] at hedge
      have hgoal : W 0 ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_succ_of_lt hj_lt⟩ +
          (v ⟨j + 1, hj⟩ - v ⟨j, Nat.lt_succ_of_lt hj_lt⟩) := eq_add_of_sub_eq' hedge
      rw [hgoal]
      abel
  have hW_config : ∀ s, 0 < s → s ≤ sMax → W s ∈ configurations l a := by
    intro s hs_pos hs_le
    have hs : s ∈ Set.Icc 0 sMax := ⟨hs_pos.le, hs_le⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e
      rw [dist_comm, dist_eq_norm, hW_edge s e, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hl e), hdir_norm e.val e.isLt s hs, mul_one]
    · intro e f hfe
      have hfc : f.castSucc = e.succ := Fin.ext hfe
      have hve : W s e.castSucc -ᵥ W s e.succ = -(l e • dir e.val s) := by
        change W s e.castSucc - W s e.succ = -(l e • dir e.val s)
        rw [← neg_sub, hW_edge s e]
      have hvf : W s f.succ -ᵥ W s e.succ = l f • dir (e.val + 1) s := by
        change W s f.succ - W s e.succ = l f • dir (e.val + 1) s
        rw [← hfc, hW_edge s f, hfe]
      rw [EuclideanGeometry.angle, InnerProductGeometry.angle, hve, hvf]
      have hne : ‖-(l e • dir e.val s)‖ = l e := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hl e),
          hdir_norm e.val e.isLt s hs, mul_one]
      have hnf : ‖l f • dir (e.val + 1) s‖ = l f := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl f),
          hdir_norm (e.val + 1) (hfe ▸ f.isLt) s hs, mul_one]
      rw [hne, hnf, inner_neg_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hdir_inner_succ e.val (hfe ▸ f.isLt) s hs]
      have hprod_ne : l e * l f ≠ 0 := mul_ne_zero (hl e).ne' (hl f).ne'
      have hsimp : -(l e * (l f * -Real.cos (a e.val))) / (l e * l f) = Real.cos (a e.val) := by
        rw [show -(l e * (l f * -Real.cos (a e.val))) = (l e * l f) * Real.cos (a e.val) by ring,
          mul_div_cancel_left₀ _ hprod_ne]
      rw [hsimp]
      have hae := ha e.val (hfe ▸ f.isLt)
      exact Real.arccos_cos hae.1.le hae.2
    · apply self_avoid_of_strictMono_height (n := n)
      intro e
      have hdiff : ⟪n, W s e.succ⟫ - ⟪n, W s e.castSucc⟫ = l e * s := by
        rw [← inner_sub_right, hW_edge s e, inner_smul_right, hdir_inner_n]
      have hpos : 0 < l e * s := mul_pos (hl e) hs_pos
      linarith
  have hdir_cont : ∀ k < m, ContinuousOn (dir k) (Set.Icc 0 sMax) := by
    intro k hk
    have hsqrt_cont : ContinuousOn (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (Set.Icc 0 sMax) :=
      (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
    have hre_cont : ContinuousOn (fun s => (Z k s).re) (Set.Icc 0 sMax) :=
      Complex.continuous_re.comp_continuousOn (hZ_cont k hk)
    have him_cont : ContinuousOn (fun s => (Z k s).im) (Set.Icc 0 sMax) :=
      Complex.continuous_im.comp_continuousOn (hZ_cont k hk)
    exact (((hsqrt_cont.mul hre_cont).smul continuousOn_const).add
      ((hsqrt_cont.mul him_cont).smul continuousOn_const)).add
      (continuousOn_id.smul continuousOn_const)
  have hW_cont : ContinuousOn W (Set.Icc 0 sMax) := by
    rw [continuousOn_pi]
    intro i
    refine continuousOn_const.add ?_
    refine continuousOn_finsetSum _ ?_
    intro k hk
    have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ i.isLt)
    exact (hdir_cont k hkm).const_smul (lNat k)
  -- Pick `s₁ ∈ (0, sMax]` small enough that `dist (W s₁ i) (v i) < ε` for every vertex `i`.
  have hcont0 : ContinuousWithinAt W (Set.Icc 0 sMax) 0 :=
    hW_cont 0 ⟨le_rfl, hsMax_pos.le⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont0 ε hε
  let s₁ : ℝ := min sMax (δ / 2)
  have hs₁_pos : 0 < s₁ := lt_min hsMax_pos (half_pos hδ_pos)
  have hs₁_le : s₁ ≤ sMax := min_le_left _ _
  have hs₁_mem : s₁ ∈ Set.Icc 0 sMax := ⟨hs₁_pos.le, hs₁_le⟩
  have hs₁_dist : dist s₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hW_close : ∀ i : Fin (m + 1), dist (W s₁ i) (v i) < ε := by
    intro i
    have hpi : dist (W s₁) (W 0) < ε := hδ hs₁_mem hs₁_dist
    rw [hW_zero] at hpi
    exact lt_of_le_of_lt (dist_le_pi_dist (W s₁) v i) hpi
  -- Linear height functional giving rise `l e` on every edge `e`.
  let fLin : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => s₁⁻¹ * ⟪n, x⟫
      map_add' := fun x y => by rw [inner_add_right, mul_add]
      map_smul' := fun r x => by simp [inner_smul_right]; ring }
  have hfLin : ∀ e : Fin m, fLin (W s₁ e.succ) - fLin (W s₁ e.castSucc) = l e := by
    intro e
    change s₁⁻¹ * ⟪n, W s₁ e.succ⟫ - s₁⁻¹ * ⟪n, W s₁ e.castSucc⟫ = l e
    rw [← mul_sub, ← inner_sub_right, hW_edge s₁ e, inner_smul_right, hdir_inner_n]
    field_simp [hs₁_pos.ne']
  -- Path from `v` to `W s₁` inside `configurations l a`.
  have hpath_cont : Continuous (fun t : unitInterval => W ((t : ℝ) * s₁)) := by
    have hmap_cont : Continuous (fun t : unitInterval => (t : ℝ) * s₁) :=
      continuous_subtype_val.mul continuous_const
    have hmap_mem : ∀ t : unitInterval, (t : ℝ) * s₁ ∈ Set.Icc 0 sMax := fun t =>
      ⟨mul_nonneg t.2.1 hs₁_pos.le,
        le_trans (mul_le_of_le_one_left hs₁_pos.le t.2.2) hs₁_le⟩
    exact hW_cont.comp_continuous hmap_cont hmap_mem
  let γ : Path v (W s₁) :=
    { toFun := fun t => W ((t : ℝ) * s₁)
      continuous_toFun := hpath_cont
      source' := by simp [hW_zero]
      target' := by simp }
  have hγ_mem : ∀ t : unitInterval, γ t ∈ configurations l a := by
    intro t
    by_cases ht : (t : ℝ) = 0
    · change W ((t : ℝ) * s₁) ∈ configurations l a
      rw [ht, zero_mul, hW_zero]
      exact hv
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      exact hW_config ((t : ℝ) * s₁) (mul_pos ht_pos hs₁_pos)
        (le_trans (mul_le_of_le_one_left hs₁_pos.le t.2.2) hs₁_le)
  exact ⟨W s₁, hW_config s₁ hs₁_pos hs₁_le, hW_close, ⟨fLin, hfLin⟩, ⟨γ, hγ_mem⟩⟩

end OMA.Proof_fixed_angle_chain_flat_state_connected_R3_H1

theorem OMA.solution : OMA.R_fixed_angle_chain_flat_state_connected_R3.H1 :=
  OMA.Proof_fixed_angle_chain_flat_state_connected_R3_H1.main_proof
