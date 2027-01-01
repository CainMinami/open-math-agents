import OMAStatements.S_mo_314057_c2
import Mathlib

namespace LsqC2

open Matrix

lemma expand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x h : Fin n → ℝ) :
    OMA.S_mo_314057_c2.loss A b (x + h) = OMA.S_mo_314057_c2.loss A b x
      + 2 * (h ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x - b))) + (A *ᵥ h) ⬝ᵥ (A *ᵥ h) := by
  unfold OMA.S_mo_314057_c2.loss
  have e : A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h := by
    rw [mulVec_add]; abel
  have key : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x - b)) := by
    rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  rw [e, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (A *ᵥ h) (A *ᵥ x - b), key]
  ring

lemma normal_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ Aᵀ *ᵥ (A *ᵥ x - b) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, sub_eq_zero]

lemma self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma char {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ ∀ y, OMA.S_mo_314057_c2.loss A b x ≤ OMA.S_mo_314057_c2.loss A b y := by
  rw [normal_iff]
  constructor
  · intro hg y
    have := expand A b x (y - x)
    rw [add_sub_cancel] at this
    rw [this, hg, dotProduct_zero]
    linarith [self_nonneg (A *ᵥ (y - x))]
  · intro hmin
    set g := Aᵀ *ᵥ (A *ᵥ x - b) with hgdef
    by_contra hne
    have gpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne (self_nonneg g) (fun h => hne (dotProduct_self_eq_zero.mp h.symm))
    set k := (A *ᵥ g) ⬝ᵥ (A *ᵥ g)
    have kn : 0 ≤ k := self_nonneg _
    set t : ℝ := -(g ⬝ᵥ g) / (k + 1)
    have h1 := hmin (x + t • g)
    rw [expand] at h1
    have e1 : (t • g) ⬝ᵥ g = t * (g ⬝ᵥ g) := by rw [smul_dotProduct, smul_eq_mul]
    have e2 : (A *ᵥ (t • g)) ⬝ᵥ (A *ᵥ (t • g)) = t * t * k := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [e1, e2] at h1
    have hk1 : 0 < k + 1 := by linarith
    have ht : t * (k + 1) = -(g ⬝ᵥ g) := by
      simp only [t]; field_simp
    have : 0 ≤ 2 * (t * (g ⬝ᵥ g)) + t * t * k := by linarith
    nlinarith [mul_pos gpos gpos, sq_nonneg t]

end LsqC2

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_314057_c2.main := by
  refine ⟨fun m n A b x => LsqC2.char A b x, fun m n A b hdet x => ?_⟩
  rw [← LsqC2.char]
  have hu : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr hdet
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
