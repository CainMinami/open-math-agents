import OMAStatements.S_mo_228147_c2
import Mathlib

namespace P228147
open CongruenceSubgroup UpperHalfPlane OMA.S_mo_228147_c2 Matrix

lemma pt_eq (N : ℕ) (z w : ℍ) :
    pt N z = pt N w ↔ ∃ g : SpecialLinearGroup (Fin 2) ℤ, g ∈ Gamma0 N ∧ g • w = z := by
  unfold pt
  rw [Quotient.eq'']
  change z ∈ MulAction.orbit _ w ↔ _
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g.1, g.2, hg⟩
  · rintro ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, h⟩

lemma induces_iff (N N' : ℕ) (d : {x : ℝ // 0 < x}) :
    Induces N N' d ↔ ∀ g ∈ Gamma0 N, ∀ z : ℍ, ∃ h ∈ Gamma0 N', h • (d • z) = d • (g • z) := by
  constructor
  · rintro ⟨f, hf⟩ g hg z
    have h1 : pt N (g • z) = pt N z := (pt_eq N _ _).mpr ⟨g, hg, rfl⟩
    have h2 := hf (g • z)
    rw [h1, hf z] at h2
    exact (pt_eq N' _ _).mp h2.symm
  · intro H
    refine ⟨Quotient.lift (fun z => pt N' (d • z)) ?_, fun z => rfl⟩
    intro a b hab
    obtain ⟨g, hg, rfl⟩ := (pt_eq N a b).mp (Quotient.sound hab)
    exact (pt_eq N' _ _).mpr (H g hg b)

lemma mem_iff (N : ℕ) (g : SpecialLinearGroup (Fin 2) ℤ) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma coe_act (g : SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
  rw [coe_specialLinearGroup_apply]; simp

lemma den_ne (g : SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hz := z.im_pos.ne'
  have hc : g 1 0 = 0 := h1.resolve_right hz
  rw [hc] at h2
  simp at h2
  have := g.det_coe
  rw [Matrix.det_fin_two, hc, h2] at this
  simp at this

lemma sq_add_four {x y : ℤ} (h : x ^ 2 + 4 * y ^ 2 = 1) : y = 0 := by
  by_contra hy
  have : 1 ≤ y ^ 2 := Int.one_le_abs hy |>.trans (by rw [← sq_abs]; nlinarith [Int.one_le_abs hy])
  nlinarith [sq_nonneg x]

lemma main1 (N N' : ℕ) (d : {x : ℝ // 0 < x}) (hN : 0 < N) :
    Induces N N' d ↔ ∃ n : ℕ, (d : ℝ) = n ∧ N' * n ∣ N := by
  rw [induces_iff]
  have hd := d.2
  constructor
  · intro H
    -- the translation `z ↦ z + 1`, tested at `d z = 2 i`
    have step1 : ∃ n : ℕ, (d : ℝ) = n := by
      let T : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp⟩
      let w : ℍ := ⟨2 * Complex.I, by simp⟩
      obtain ⟨h, -, e⟩ := H T ((mem_iff N T).mpr (dvd_zero _)) (d⁻¹ • w)
      rw [smul_inv_smul] at e
      have e1 := congrArg (fun z : ℍ => (z : ℂ)) e
      simp only [coe_pos_real_smul, coe_act] at e1
      have hdet := h.det_coe
      rw [Matrix.det_fin_two] at hdet
      rw [div_eq_iff (den_ne h w)] at e1
      have hd' : (d : ℝ) ≠ 0 := hd.ne'
      have hv : ((d⁻¹ : {x : ℝ // 0 < x}) : ℝ) = (d : ℝ)⁻¹ := rfl
      have e2 : (h 0 0 : ℂ) * (2 * Complex.I) + h 0 1
          = (2 * Complex.I + (d : ℝ)) * ((h 1 0 : ℂ) * (2 * Complex.I) + h 1 1) := by
        rw [show (w : ℂ) = 2 * Complex.I from rfl] at e1
        rw [e1]
        congr 1
        simp only [T, hv, Complex.real_smul]
        simp
        have : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd'
        field_simp
      have hre := congrArg Complex.re e2
      have him := congrArg Complex.im e2
      simp at hre him
      have hdet' : (h 0 0 : ℝ) * h 1 1 - h 0 1 * h 1 0 = 1 := by exact_mod_cast hdet
      have h5 : (h 1 1 : ℝ) ^ 2 + 4 * (h 1 0 : ℝ) ^ 2 = 1 := by
        rw [← hdet', hre]
        linear_combination (-(h 1 1 : ℝ) / 2) * him
      have hc := sq_add_four (x := h 1 1) (y := h 1 0) (by exact_mod_cast h5)
      rw [hc] at h5 hre
      simp at hre
      have h6 : (d : ℝ) = ((h 0 1 * h 1 1 : ℤ) : ℝ) := by
        push_cast
        rw [hre]
        simp at h5
        rcases h5 with h5 | h5 <;> rw [h5] <;> ring
      have h7 : (0 : ℤ) ≤ h 0 1 * h 1 1 := by
        have : (0 : ℝ) < ((h 0 1 * h 1 1 : ℤ) : ℝ) := h6 ▸ hd
        exact (by exact_mod_cast this : (0 : ℤ) < _).le
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h7
      exact ⟨n, by rw [h6, hn]; simp⟩
    obtain ⟨n, hn⟩ := step1
    refine ⟨n, hn, ?_⟩
    -- the element `z ↦ z / (N z + 1)`, tested at `d z = i / 2`
    let L : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; (N : ℤ), 1], by simp⟩
    let w : ℍ := ⟨Complex.I / 2, by simp⟩
    obtain ⟨h, hh, e⟩ := H L ((mem_iff N L).mpr (dvd_refl _)) (d⁻¹ • w)
    rw [smul_inv_smul] at e
    have hL := den_ne L (d⁻¹ • w)
    have e1 := congrArg (fun z : ℍ => (z : ℂ)) e
    simp only [coe_pos_real_smul, coe_act] at e1
    have hdet := h.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hn0 : (n : ℝ) ≠ 0 := by rw [← hn]; exact hd.ne'
    have hv : ((d⁻¹ : {x : ℝ // 0 < x}) : ℝ) = (n : ℝ)⁻¹ := by rw [← hn]; rfl
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hw : (w : ℂ) = Complex.I / 2 := rfl
    rw [coe_pos_real_smul, hv, hw] at hL
    have hden := den_ne h w
    rw [hw] at hden
    rw [hv, hw, hn] at e1
    simp only [L, Complex.real_smul] at hL e1
    simp at hL e1
    rw [← mul_div_assoc (n : ℂ) _ ((N : ℂ) * ((n : ℂ)⁻¹ * (Complex.I / 2)) + 1),
      div_eq_div_iff hden hL] at e1
    have e2 : ((h 0 0 : ℂ) * (Complex.I / 2) + h 0 1) * (N * (Complex.I / 2) + n)
        = n * (Complex.I / 2) * (h 1 0 * (Complex.I / 2) + h 1 1) := by
      field_simp at e1 ⊢
      linear_combination e1
    have hre := congrArg Complex.re e2
    have him := congrArg Complex.im e2
    simp at hre him
    have hdet' : (h 0 0 : ℝ) * h 1 1 - h 0 1 * h 1 0 = 1 := by exact_mod_cast hdet
    have h5 : (n : ℝ) * ((h 0 0 : ℝ) ^ 2 + 4 * (h 0 1 : ℝ) ^ 2) = n * 1 := by
      rw [← hdet']
      linear_combination (2 * (h 0 0 : ℝ)) * him + (4 * (h 0 1 : ℝ)) * hre
    have h6 := mul_left_cancel₀ hn0 h5
    have hb := sq_add_four (x := h 0 0) (y := h 0 1) (by exact_mod_cast h6)
    rw [hb] at h6 hre
    have ha : (h 0 0) ^ 2 = 1 := by
      have : ((h 0 0 : ℤ) : ℝ) ^ 2 = 1 := by simpa using h6
      exact_mod_cast this
    have h7 : (h 0 0 : ℝ) * N = n * h 1 0 := by
      simp at hre
      linarith
    have h8 : h 0 0 * (N : ℤ) = n * h 1 0 := by exact_mod_cast h7
    have h9 : (N : ℤ) = h 0 0 * (n * h 1 0) := by
      rw [← h8, ← mul_assoc, ← pow_two, ha, one_mul]
    obtain ⟨k, hk⟩ := (mem_iff N' h).mp hh
    have : ((N' * n : ℕ) : ℤ) ∣ (N : ℤ) := ⟨h 0 0 * k, by rw [h9, hk]; push_cast; ring⟩
    exact_mod_cast this
  · rintro ⟨n, hn, k, hk⟩ g hg z
    obtain ⟨c, hc⟩ := (mem_iff N g).mp hg
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hc' : g 1 0 = n * (N' * k * c) := by rw [hc, hk]; push_cast; ring
    let h : SpecialLinearGroup (Fin 2) ℤ := ⟨!![g 0 0, n * g 0 1; N' * k * c, g 1 1], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet + (g 0 1) * hc'⟩
    refine ⟨h, (mem_iff N' h).mpr ⟨k * c, mul_assoc _ _ _⟩, ?_⟩
    apply UpperHalfPlane.ext
    have h1 := den_ne h (d • z)
    have h2 := den_ne g z
    rw [coe_pos_real_smul, coe_act, coe_act]
    rw [coe_pos_real_smul, hn] at h1 ⊢
    simp only [h, Complex.real_smul] at h1 ⊢
    rw [hc'] at h2 ⊢
    simp at h1 h2 ⊢
    rw [← mul_div_assoc, div_eq_div_iff h1 h2]
    ring

end P228147

open P228147 OMA.S_mo_228147_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_228147_c2.main := by
  refine ⟨fun N N' d hN _ => main1 N N' d hN, ?_, ?_⟩
  · intro N p d hN hp
    rw [main1 _ _ _ (Nat.mul_pos hN (pow_pos hp.pos 2))]
    constructor
    · rintro ⟨n, hn, h⟩
      have h1 := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hN h)
      obtain ⟨k, hk, rfl⟩ := h1
      rw [hn]
      interval_cases k
      · left; simp
      · right; left; simp
      · right; right; simp
    · rintro (h | h | h)
      · exact ⟨1, by simp [h], by simp⟩
      · exact ⟨p, h, Nat.mul_dvd_mul_left _ (dvd_pow_self p two_ne_zero)⟩
      · exact ⟨p ^ 2, by rw [h]; simp, dvd_rfl⟩
  · intro N p d hN hp H
    obtain ⟨n, -, h⟩ := (main1 _ _ _ hN).mp H
    have h1 : N * p ^ 2 ∣ N * 1 := by rw [mul_one]; exact (Dvd.intro _ rfl).trans h
    have h2 := Nat.dvd_of_mul_dvd_mul_left hN h1
    have h3 := Nat.le_of_dvd one_pos h2
    nlinarith [hp.two_le]
