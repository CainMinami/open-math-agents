import OMAStatements.S_mo_118432_c2

open OMA.S_mo_118432_c2
open scoped ContDiff

private lemma smoothV (f : V) : ContDiff ℝ ∞ f.val := f.property

private lemma d_one (v : Plane) : D v 1 = 0 := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (fun _ : Plane => (1 : ℂ)) p v = 0
  simp

private lemma d_mul (v : Plane) (f g : V) :
    D v (f*g) = f * D v g + D v f * g := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (f.val * g.val) p v =
    f.val p * fderiv ℝ g.val p v + fderiv ℝ f.val p v * g.val p
  rw [fderiv_mul ((smoothV f).differentiable (by simp) p)
    ((smoothV g).differentiable (by simp) p)]
  simp [mul_comm]

private lemma second (v w : Plane) (f : V) (p : Plane) :
    (D v (D w f)).val p = fderiv ℝ (fderiv ℝ f.val) p v w := by
  change fderiv ℝ (fun x => fderiv ℝ f.val x w) p v = _
  rw [fderiv_clm_apply (((smoothV f).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p) (differentiableAt_const w)]
  simp

private lemma xy : Commute X Y := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  change (D (1,0) (D (0,1) f)).val p = (D (0,1) (D (1,0) f)).val p
  rw [second, second]
  exact (smoothV f).contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _

private lemma commX (T : Module.End ℂ V)
    (h : T ∈ Algebra.adjoin ℂ ({X,Y} : Set (Module.End ℂ V))) : Commute T X := by
  induction h using Algebra.adjoin_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact Commute.refl _
    · exact xy.symm
  | algebraMap c => exact Algebra.commutes c X
  | add _ _ _ _ ha hb => exact ha.add_left hb
  | mul _ _ _ _ ha hb => exact ha.mul_left hb

private lemma divided (z : ℂ) (t : List ℂ) (q : V) :
    X (N z t q) = P t q - value z t • q + z • N z t q := by
  induction t with
  | nil => simp [N,P,value]
  | cons a t ih =>
    simp only [N,P,value,map_add,map_smul,ih]
    module

private lemma spectral (k : ℂ) (t : List ℂ) (q u : V) (h : A k u = q) :
    P t u = value (lam k) t • u + N (lam k) t q := by
  have hu : X u = q + lam k • u := sub_eq_iff_eq_add.mp h
  induction t with
  | nil => simp [P,value,N]
  | cons a t ih =>
    simp only [P,value,N,ih,map_add,map_smul,hu,divided]
    module

private lemma curvature (k : ℂ) (t : List ℂ) (q : V) (φ : V × V) :
    (dt (L k q φ) - L k q (dt φ)) +
      (L k q (B k t q φ) - B k t q (L k q φ)) = ((P t q - Y q) * φ.2, 0) := by
  have yx (u : V) : Y (X u) = X (Y u) := DFunLike.congr_fun xy.symm.eq u
  have dx (f g : V) : X (f*g) = f * X g + X f * g := d_mul _ _ _
  have dy (f g : V) : Y (f*g) = f * Y g + Y f * g := d_mul _ _ _
  apply Prod.ext <;>
    simp only [dt,L,B,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      map_sub,map_add,map_smul,map_zero,dx,dy,yx,divided,mul_zero,smul_zero,
      sub_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub] <;> abel

theorem OMA.solution : type_of% @OMA.S_mo_118432_c2.main := by
  refine ⟨?_, ?_, ⟨d_one _, ?_⟩, ?_⟩
  · intro M k q μ
    have hc : M.val (X μ) = X (M.val μ) :=
      DFunLike.congr_fun (commX M.val M.property).eq μ
    have he : A k (M.val μ) - M.val (A k μ - q) = M.val q := by
      simp only [A,map_sub,map_smul,hc]
      abel
    refine ⟨he, ?_⟩
    intro hq hm
    rw [← he, hq, hm]
    simp [A]
  · rintro M k q hq ⟨S,T,z,h⟩
    have hz : A k 0 = q := ((h 0).mp (by simp)).1
    exact hq (by simpa [A] using hz.symm)
  · rintro ⟨μ, h, hx⟩
    simp [A,lam,hx] at h
  · intro t k q
    constructor
    · intro μ
      have hx : X 1 = 0 := d_one _
      have hy : Y 1 = 0 := d_one _
      simp only [L,B,dt,Prod.smul_mk,Prod.mk.injEq,mul_one,
        hx,hy,zero_add,and_true]
      have eqv : X μ - q = lam k • μ ↔ A k μ = q := by
        rw [A, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm]
      rw [eqv]
      exact and_congr_right fun ha => by rw [spectral k t q μ ha]
    · simp_rw [curvature]
      constructor
      · intro h
        have he := congrArg Prod.fst (h (0,1))
        exact (sub_eq_zero.mp (show P t q - Y q = 0 by simpa using he)).symm
      · intro h φ
        simp [h]
