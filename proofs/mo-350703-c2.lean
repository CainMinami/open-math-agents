import OMAStatements.S_mo_350703_c2
import Mathlib

namespace Sphere350703
open OMA.S_mo_350703_c2 Real
open scoped Manifold ContDiff

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- rotation by the angle `θ` about the vertical axis -/
private noncomputable def rotE (q : ℝ × E3) : E3 :=
  !₂[cos q.1 * q.2 0 - sin q.1 * q.2 1, sin q.1 * q.2 0 + cos q.1 * q.2 1, q.2 2]

private lemma rotE_smooth : ContDiff ℝ ∞ rotE := by
  rw [contDiff_euclidean]
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : ℝ × E3 => q.2 i) := fun i =>
    (contDiff_euclidean.1 contDiff_snd) i
  have hc : ContDiff ℝ ∞ (fun q : ℝ × E3 => cos q.1) := contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : ℝ × E3 => sin q.1) := contDiff_sin.comp contDiff_fst
  intro i
  fin_cases i
  · exact (hc.mul (h 0)).sub (hs.mul (h 1))
  · exact (hs.mul (h 0)).add (hc.mul (h 1))
  · exact h 2

private lemma sph (x : E3) : x ∈ Metric.sphere (0 : E3) 1 ↔ x 0^2 + x 1^2 + x 2^2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp

private lemma rot_mem (θ : ℝ) (x : S2) : rotE (θ, x) ∈ Metric.sphere (0 : E3) 1 := by
  have hx := (sph x).1 x.2
  rw [sph]
  change (cos θ * x.1 0 - sin θ * x.1 1)^2 + (sin θ * x.1 0 + cos θ * x.1 1)^2 + x.1 2^2 = 1
  linear_combination hx + (x.1 0^2 + x.1 1^2) * sin_sq_add_cos_sq θ

private noncomputable def rot (θ : ℝ) (x : S2) : S2 := ⟨rotE (θ, x), rot_mem θ x⟩

private lemma rot_z (θ : ℝ) (x : S2) : (rot θ x).1 2 = x.1 2 := rfl

private lemma rot_zero (x : S2) : rot 0 x = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change cos 0 * x.1 0 - sin 0 * x.1 1 = x.1 0; simp
  · change sin 0 * x.1 0 + cos 0 * x.1 1 = x.1 1; simp
  · rfl

private lemma rot_neg (θ : ℝ) (x : S2) : rot (-θ) (rot θ x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change cos (-θ) * (cos θ * x.1 0 - sin θ * x.1 1)
      - sin (-θ) * (sin θ * x.1 0 + cos θ * x.1 1) = x.1 0
    rw [cos_neg, sin_neg]; linear_combination x.1 0 * sin_sq_add_cos_sq θ
  · change sin (-θ) * (cos θ * x.1 0 - sin θ * x.1 1)
      + cos (-θ) * (sin θ * x.1 0 + cos θ * x.1 1) = x.1 1
    rw [cos_neg, sin_neg]; linear_combination x.1 1 * sin_sq_add_cos_sq θ
  · rfl

/-- the isotopy -/
private noncomputable def H (w : ℝ × (S2 × S2)) : S2 × S2 :=
  (rot (w.1 * w.2.2.1 2) w.2.1, rot (w.1 * w.2.1.1 2) w.2.2)

private instance factE3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private noncomputable abbrev J := (𝓡 2).prod (𝓡 2)

private lemma coe_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (fun x : S2 => (x : E3)) :=
  contMDiff_coe_sphere

private lemma coord_smooth (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x : S2 => x.1 i) :=
  (contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (E := E3)) i).contMDiff.comp coe_smooth

private lemma rot_smooth {a b : ℝ × (S2 × S2) → S2}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡 2) ∞ a) (hb : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡 2) ∞ b) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡 2) ∞ (fun w => rot (w.1 * (b w).1 2) (a w)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × (S2 × S2) => w.1 * (b w).1 2) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.comp
      (contMDiff_fst.prodMk_space ((coord_smooth 2).comp hb))
  have h2 := rotE_smooth.contMDiff.comp (h1.prodMk_space (coe_smooth.comp ha))
  exact ContMDiff.codRestrict_sphere h2 (fun w => rot_mem _ _)

private lemma H_smooth : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ H := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡 2) ∞ (fun w : ℝ × (S2 × S2) => w.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡 2) ∞ (fun w : ℝ × (S2 × S2) => w.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  exact (rot_smooth h1 h2).prodMk (rot_smooth h2 h1)

private lemma H_inv (t : ℝ) (z : S2 × S2) : H (-t, H (t, z)) = z := by
  obtain ⟨x, y⟩ := z
  change (rot (-t * y.1 2) (rot (t * y.1 2) x), rot (-t * x.1 2) (rot (t * x.1 2) y)) = (x, y)
  rw [neg_mul, neg_mul, rot_neg, rot_neg]

private lemma slice (t : ℝ) : ContMDiff J J ∞ (fun z => H (t, z)) :=
  H_smooth.comp (contMDiff_const.prodMk contMDiff_id)

private noncomputable def D (t : ℝ) : Diff where
  toFun z := H (t, z)
  invFun z := H (-t, z)
  left_inv z := H_inv t z
  right_inv z := by have := H_inv (-t) z; rwa [neg_neg] at this
  contMDiff_toFun := slice t
  contMDiff_invFun := slice (-t)

private noncomputable def e1 : S2 := ⟨!₂[1, 0, 0], by rw [sph]; simp⟩
private noncomputable def e3 : S2 := ⟨!₂[0, 0, 1], by rw [sph]; simp⟩

private lemma D_fst (x y : S2) : (D 1 (x, y)).1 = rot (1 * y.1 2) x := rfl
private lemma D_snd (x y : S2) : (D 1 (x, y)).2 = rot (1 * x.1 2) y := rfl

private lemma ne1 : rot (1 * e1.1 2) e1 ≠ rot (1 * e3.1 2) e1 := by
  intro h
  have h' := congrArg (fun x : S2 => x.1 1) h
  change sin (1*0) * 1 + cos (1*0) * 0 = sin (1*1) * 1 + cos (1*1) * 0 at h'
  have := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
  simp at h'
  linarith

private lemma ne2 : rot (1 * e3.1 2) e1 ≠ rot (1 * e3.1 2) e3 := by
  intro h
  have h' := congrArg (fun x : S2 => x.1 2) h
  change (0:ℝ) = 1 at h'
  norm_num at h'

private lemma prod_diff (f : Diff) (g g' : S2 → S2) (h1 : ∀ z, (f z).1 = g z.1)
    (h2 : ∀ z, (f z).2 = g' z.2) :
    ∃ φ ψ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2, ∀ x y, f (x, y) = (φ x, ψ y) := by
  have hf : ∀ x y, f (x, y) = (g x, g' y) := fun x y => Prod.ext (h1 _) (h2 _)
  have i1 : ∀ x y, f.symm (g x, g' y) = (x, y) := fun x y => by
    rw [← hf]; exact f.symm_apply_apply _
  have s : ∀ x y, ∃ u v, g u = x ∧ g' v = y := fun x y => by
    obtain ⟨⟨u, v⟩, h⟩ := f.surjective (x, y)
    have h : f (u, v) = (x, y) := h
    rw [hf] at h
    exact ⟨u, v, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  refine ⟨⟨⟨g, fun x => (f.symm (x, g' e1)).1, fun x => by simp only [i1], fun x => ?_⟩, ?_, ?_⟩,
    ⟨⟨g', fun y => (f.symm (g e1, y)).2, fun y => by simp only [i1], fun y => ?_⟩, ?_, ?_⟩, hf⟩
  · obtain ⟨u, _, rfl, _⟩ := s x x
    simp only [i1]
  · have : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x => (f (x, e1)).1) :=
      contMDiff_fst.comp (f.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    simp only [hf] at this
    exact this
  · exact contMDiff_fst.comp (f.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  · obtain ⟨_, v, _, rfl⟩ := s y y
    simp only [i1]
  · have : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y => (f (e1, y)).2) :=
      contMDiff_snd.comp (f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    simp only [hf] at this
    exact this
  · exact contMDiff_snd.comp (f.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

end Sphere350703

open Sphere350703 in
theorem OMA.solution : type_of% @OMA.S_mo_350703_c2.main := by
  refine ⟨⟨D 1, ⟨H, H_smooth, fun z => ?_, fun z => rfl, fun t => ⟨D t, fun z => rfl⟩⟩,
    ?_, ?_, ?_, ?_⟩, fun f ⟨g, h1⟩ ⟨g', h2⟩ => prod_diff f g g' h1 h2⟩
  · obtain ⟨x, y⟩ := z
    change (rot (0 * y.1 2) x, rot (0 * x.1 2) y) = (x, y)
    rw [zero_mul, zero_mul, rot_zero, rot_zero]
  · rintro ⟨g, h⟩
    exact ne1 ((D_fst e1 e1).symm.trans ((h (e1, e1)).trans ((h (e1, e3)).symm.trans (D_fst e1 e3))))
  · rintro ⟨g, h⟩
    exact ne1 ((D_snd e1 e1).symm.trans ((h (e1, e1)).trans ((h (e3, e1)).symm.trans (D_snd e3 e1))))
  · rintro ⟨g, h⟩
    exact ne2 ((D_snd e3 e1).symm.trans ((h (e3, e1)).trans ((h (e3, e3)).symm.trans (D_snd e3 e3))))
  · rintro ⟨g, h⟩
    exact ne2 ((D_fst e1 e3).symm.trans ((h (e1, e3)).trans ((h (e3, e3)).symm.trans (D_fst e3 e3))))
