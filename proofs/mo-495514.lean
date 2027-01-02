import OMAStatements.S_mo_495514
import Mathlib

namespace OMA_mo_495514

noncomputable section

open QuadraticAlgebra IsLocalRing Polynomial

abbrev K := RatFunc (ZMod 2)
abbrev D := QuadraticAlgebra K 0 0
abbrev E := QuadraticAlgebra D ⟨0, 1⟩ 0
abbrev F := QuadraticAlgebra E ⟨⟨0, RatFunc.X⟩, 0⟩ 0
abbrev A := QuadraticAlgebra F 0 0

def res : A →+* K where
  toFun w := w.re.re.re.re
  map_one' := rfl
  map_mul' _ _ := by simp
  map_zero' := rfl
  map_add' _ _ := rfl

lemma sq_of_res (w : A) (h : res w = 0) :
    w * w = ⟨⟨⟨⟨0, RatFunc.X * w.re.im.re.re ^ 2 + w.re.re.im.re ^ 2⟩, 0⟩, 0⟩, 0⟩ := by
  change w.re.re.re.re = 0 at h
  ext <;> simp [h] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

lemma nil (w : A) (h : res w = 0) : IsNilpotent w :=
  ⟨2 * 2, by rw [pow_mul, sq, sq, sq_of_res w h]; ext <;> simp⟩

def sigma : K →+* A :=
  (algebraMap F A).comp ((algebraMap E F).comp ((algebraMap D E).comp (algebraMap K D)))

instance : IsLocalHom res :=
  ⟨fun w h => by
    simpa using (nil (w - sigma (res w)) (by rw [map_sub]; exact sub_self _)
      ).isUnit_add_left_of_commute (h.map sigma) (.all _ _)⟩

instance : IsLocalRing A := res.domain_isLocalRing

instance : IsArtinianRing A :=
  have : IsArtinianRing D := .of_finite K D
  have : IsArtinianRing E := .of_finite D E
  have : IsArtinianRing F := .of_finite E F
  .of_finite F A

lemma sec (s : K →+* A) (h : res.comp s = .id K) :
    (residue A).comp (s.comp (ResidueField.lift res)) = .id _ :=
  RingHom.ext fun _ => (ResidueField.lift res).injective (RingHom.congr_fun h _)

def g : (ZMod 2)[X] →+* A :=
  eval₂RingHom (sigma.comp (algebraMap _ K)) (sigma RatFunc.X + ⟨0, 1⟩)

lemma res_g : res.comp g = algebraMap _ K :=
  ringHom_ext' (RingHom.ext_zmod _ _) (by simp [g]; exact add_zero _)

def tau : K →+* A :=
  IsLocalization.lift (M := nonZeroDivisors (ZMod 2)[X]) (g := g) fun p =>
    isUnit_of_map_unit res _ <| by
      rw [← RingHom.comp_apply, res_g]; exact IsLocalization.map_units K p

lemma res_tau : res.comp tau = .id K :=
  IsLocalization.ringHom_ext (nonZeroDivisors (ZMod 2)[X]) <| by
    rw [RingHom.comp_assoc, tau, IsLocalization.lift_comp, res_g]; rfl

lemma eq_zero (a b : K) (h : RatFunc.X * a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  suffices a = 0 by simp_all
  by_contra ha
  replace h := eq_neg_of_add_eq_zero_left h
  have hb : b ≠ 0 := by rintro rfl; simp [ha, RatFunc.X_ne_zero] at h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_neg, sq, sq, RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero ha ha),
    RatFunc.intDegree_mul ha ha, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at this
  omega

lemma no_equiv (h : type_of% @OMA.S_mo_495514.main) : False := by
  obtain ⟨φ, hφ⟩ := h A _ _ (sec sigma rfl) (sec _ res_tau)
  have hk (r : K) : φ (sigma r) = tau r := by
    simpa [show res (sigma r) = r from rfl, ResidueField.lift_residue_apply] using
      RingHom.congr_fun hφ (residue A (sigma r))
  have hm (ψ : A ≃+* A) (w : A) (hw : res w = 0) : (ψ w).re.re.re.re = 0 :=
    (((nil w hw).map ψ).map res).eq_zero
  let x : A := ⟨⟨0, 1⟩, 0⟩
  let y : A := ⟨⟨⟨0, 1⟩, 0⟩, 0⟩
  let z : A := ⟨0, 1⟩
  have e := congrArg φ (show x * x = sigma RatFunc.X * (y * y) by ext <;> simp [x, y, sigma])
  have ht : tau (algebraMap (ZMod 2)[X] K X) = sigma RatFunc.X + z := by
    rw [tau, IsLocalization.lift_eq]; exact eval₂_X _ _
  rw [RatFunc.algebraMap_X] at ht
  simp only [map_mul, hk] at e
  rw [sq_of_res (φ x) (hm φ x rfl), sq_of_res (φ y) (hm φ y rfl), ht] at e
  have e1 := congrArg (fun w : A => w.im.re.re.im) e
  have e2 := congrArg (fun w : A => w.re.re.re.im) e
  simp [z, sigma] at e1 e2
  obtain ⟨hyb, hyc⟩ := eq_zero _ _ e1.symm
  rw [← e1, mul_zero] at e2
  obtain ⟨hxb, hxc⟩ := eq_zero _ _ e2
  have key (w : A) (hw : res w = 0) :
      (φ w).re.im.re.re = res (φ ⟨w.im, 0⟩) * (φ z).re.im.re.re ∧
      (φ w).re.re.im.re = res (φ ⟨w.im, 0⟩) * (φ z).re.re.im.re := by
    have d : w = ⟨⟨⟨w.re.re.im, ⟨w.re.re.re.im, 0⟩⟩, 0⟩, 0⟩ * y + ⟨⟨w.re.im, 0⟩, 0⟩ * x +
        ⟨w.im, 0⟩ * z := by
      change w.re.re.re.re = 0 at hw
      ext <;> simp [x, y, z, hw]
    replace d := congrArg φ d
    simp only [map_add, map_mul] at d
    simp [d, res, hm φ x rfl, hm φ y rfl, hm φ z rfl, hxb, hxc, hyb, hyc]
  have h1 := key (φ.symm x) (hm φ.symm x rfl)
  have h2 := key (φ.symm y) (hm φ.symm y rfl)
  rw [φ.apply_symm_apply] at h1 h2
  simp [x, y] at h1 h2
  rcases h1.2 with h | h <;> simp [h] at h1 h2

end

end OMA_mo_495514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495514.main) := by
  exact OMA_mo_495514.no_equiv
