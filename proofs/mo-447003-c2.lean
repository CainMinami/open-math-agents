import OMAStatements.S_mo_447003_c2

open OMA.S_mo_447003_c2 Module
open LinearMap (BilinForm)
open scoped Manifold ContDiff

namespace Reconstruction

variable {d : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
  {η : Matrix (Fin d) (Fin d) ℝ}

lemma gram (b : Basis (Fin d) ℝ E) (r : ℝ) (hr : 0 < r) (hu : |η.det| = 1) :
    |(LinearMap.BilinForm.toMatrix b (r • η.toBilin b)).det| = r ^ d := by
  rw [map_smul, LinearMap.BilinForm.toMatrix_toBilin, Matrix.det_smul, Fintype.card_fin,
    abs_mul, hu, mul_one, abs_of_pos (pow_pos hr _)]

lemma transfer (g : BilinForm ℝ E) (b c : Basis (Fin d) ℝ E) :
    |(g.toMatrix c).det| = |(b.toMatrix c).det| ^ 2 * |(g.toMatrix b).det| := by
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c g, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, abs_mul, abs_mul]
  ring

lemma normalize (b : Basis (Fin d) ℝ E) (s : ℝ) (hs : 0 < s) :
    ∃ c : Basis (Fin d) ℝ E, η.toBilin c = s ^ 2 • η.toBilin b := by
  let u : ℝˣ := Units.mk0 s hs.ne'
  let c := u⁻¹ • b
  refine ⟨c, (LinearMap.BilinForm.toMatrix c).injective ?_⟩
  rw [LinearMap.BilinForm.toMatrix_toBilin, map_smul]
  ext i j
  rw [Matrix.smul_apply, LinearMap.BilinForm.toMatrix_apply]
  have hc (k) : c k = s⁻¹ • b k := by
    change (↑(u⁻¹) : ℝ) • b k = _
    rw [Units.val_inv_eq_inv_val]
    rfl
  rw [hc, hc, map_smul, map_smul, LinearMap.smul_apply,
    ← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]
  simp only [smul_eq_mul]
  field_simp

end Reconstruction

open Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_447003_c2.main := by
  intro d hd M _ _ _ η sym hu C D hC hD
  have root (x : M) (b : Frame d x) :
      0 < D x b ^ (d : ℝ)⁻¹ ∧ (D x b ^ (d : ℝ)⁻¹) ^ d = D x b :=
    ⟨Real.rpow_pos_of_pos (hD.1 x b) _, Real.rpow_inv_natCast_pow (hD.1 x b).le hd.ne'⟩
  have vol (x : M) (b c : Frame d x) (g : BilinForm ℝ (T d x))
      (h : |(g.toMatrix b).det| = D x b ^ 2) :
      |(g.toMatrix c).det| = D x c ^ 2 := by
    rw [transfer g b c, h, hD.2.1 x b c, mul_pow]
  have common (x : M) : ∃ b ∈ C x, D x b = 1 := by
    obtain ⟨B, hB, _⟩ := hC.1 x
    let b := B x
    obtain ⟨hs, he⟩ := root x b
    obtain ⟨c, hc⟩ := normalize (η := η) b _ hs
    refine ⟨c, (hC.2 x b (hB x) c).mpr ⟨_, pow_pos hs 2, hc⟩, ?_⟩
    have hv : |((η.toBilin c).toMatrix b).det| = D x b ^ 2 := by
      rw [hc, gram b _ (pow_pos hs 2) hu, pow_right_comm, he]
    have hh := vol x b c _ hv
    rw [LinearMap.BilinForm.toMatrix_toBilin, hu] at hh
    exact (pow_left_inj₀ (hD.1 x c).le zero_le_one (by decide : 2 ≠ 0)).mp
      (hh.symm.trans (one_pow 2).symm)
  refine ⟨common, ?_⟩
  choose a ha using common
  let g : ∀ x : M, BilinForm ℝ (T d x) := fun x => η.toBilin (a x)
  have ga (x : M) : (g x).toMatrix (a x) = η := LinearMap.BilinForm.toMatrix_toBilin _ _
  have gv (x : M) (b : Frame d x) : |((g x).toMatrix b).det| = D x b ^ 2 := by
    apply vol x (a x)
    rw [ga, hu, (ha x).2, one_pow]
  have formula (x : M) (b : Frame d x) (hb : b ∈ C x) :
      g x = (D x b ^ (d : ℝ)⁻¹) ^ 2 • η.toBilin b := by
    obtain ⟨r, hr, eq⟩ := (hC.2 x b hb (a x)).mp (ha x).1
    obtain ⟨hs, he⟩ := root x b
    have hv := gv x b
    change g x = r • η.toBilin b at eq
    rw [eq, gram b r hr hu] at hv
    have er := (pow_left_inj₀ hr.le (sq_nonneg (D x b ^ (d : ℝ)⁻¹)) hd.ne').mp
      (by rw [hv, pow_right_comm, he])
    rw [eq, er]
  refine ⟨g, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x
    refine ⟨(LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm (a x)).mp ?_,
      (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (a x)).mpr ?_⟩
    · rwa [ga]
    · rw [ga]
      exact abs_pos.mp (by rw [hu]; norm_num)
  · intro x V W hV hW
    obtain ⟨b, hb, hs⟩ := hC.1 x
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (d : ℝ)⁻¹) (D x (b x)) :=
      contDiffAt_id.rpow_const_of_ne (hD.1 x (b x)).ne'
    have hroot := hr.contMDiffAt.comp x (hD.2.2 x b hs)
    simp_rw [fun y => formula y (b y) (hb y), LinearMap.smul_apply, smul_eq_mul,
      Matrix.toBilin_apply]
    apply ContMDiffAt.mul
    · rw [show (fun y => (D y (b y) ^ (d : ℝ)⁻¹) ^ 2) =
          (fun y => D y (b y) ^ (d : ℝ)⁻¹ * D y (b y) ^ (d : ℝ)⁻¹) by ext; rw [sq]]
      exact hroot.mul hroot
    apply contMDiffAt_finsetSum
    intro i _
    apply contMDiffAt_finsetSum
    intro j _
    exact ((hs.2 V hV i).mul contMDiffAt_const).mul (hs.2 W hW j)
  · intro x b
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, gv x b⟩
    · have hv := gv x b
      rw [h, hu] at hv
      refine ⟨(hC.2 x (a x) (ha x).1 b).mpr ⟨1, one_pos, ?_⟩,
        (pow_left_inj₀ (hD.1 x b).le zero_le_one (by decide : 2 ≠ 0)).mp
          (hv.symm.trans (one_pow 2).symm)⟩
      rw [one_smul]
      change η.toBilin b = g x
      exact (LinearMap.BilinForm.toMatrix b).injective (by rw [LinearMap.BilinForm.toMatrix_toBilin, h])
    · rw [formula x b h.1, h.2, Real.one_rpow, one_pow, one_smul, LinearMap.BilinForm.toMatrix_toBilin]
  · intro f hf
    funext x
    exact (LinearMap.BilinForm.toMatrix (a x)).injective (((hf.2 x (a x)).1.mpr (ha x)).trans (ga x).symm)
