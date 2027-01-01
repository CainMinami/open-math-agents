import OMAStatements.S_arxiv_2409_00805_c2
import Mathlib

namespace W04c

open OMA.S_arxiv_2409_00805_c2

lemma s_inv {s : ℂˣ} (h : s ^ 2 = 1) : s⁻¹ = s := by
  rw [inv_eq_iff_mul_eq_one, ← sq, h]

lemma theta_mem (r : ℕ) (z : SpinCenter r) :
    (z.val.1, z.val.2 * z.val.1⁻¹) ∈ SpinCenter r := by
  obtain ⟨⟨s, t⟩, h1, h2⟩ := z
  refine ⟨h1, ?_⟩
  change (t * s⁻¹) ^ 2 = s ^ r
  rw [mul_pow, h2, inv_pow, h1, inv_one, mul_one]

noncomputable def theta (r : ℕ) : SpinCenter r →* SpinCenter r where
  toFun z := ⟨_, theta_mem r z⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    apply Subtype.ext
    ext <;> simp <;> ring

lemma theta_theta (r : ℕ) (z : SpinCenter r) : theta r (theta r z) = z := by
  obtain ⟨⟨s, t⟩, h1, h2⟩ := z
  apply Subtype.ext
  change ((s, t * s⁻¹ * s⁻¹) : ℂˣ × ℂˣ) = (s, t)
  rw [mul_assoc, ← mul_inv, ← sq, h1, inv_one, mul_one]

end W04c

open OMA.S_arxiv_2409_00805_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805_c2.main := by
  intro r _
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨⟨s, t⟩, h1, h2⟩ := z
    apply Subtype.ext
    change ((s ^ 4, t ^ 4) : ℂˣ × ℂˣ) = (1, 1)
    have e1 : s ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h1, one_pow]
    have e2 : t ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, h2, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
    rw [e1, e2]
  · constructor
    · rintro ⟨k, rfl⟩ z
      obtain ⟨⟨s, t⟩, h1, h2⟩ := z
      apply Subtype.ext
      change ((s ^ 2, t ^ 2) : ℂˣ × ℂˣ) = (1, 1)
      rw [h1, h2, ← two_mul, pow_mul, h1, one_pow]
    · intro h
      by_contra hne
      have hodd : Odd r := Nat.not_even_iff_odd.mp hne
      let s : ℂˣ := -1
      let t : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
      have hz : (s, t) ∈ SpinCenter r := by
        refine ⟨by simp [s], ?_⟩
        change t ^ 2 = s ^ r
        rw [hodd.neg_one_pow]
        ext
        simp [t]
      have := congrArg (fun w : SpinCenter r => ((w.val.2 : ℂˣ) : ℂ)) (h ⟨(s, t), hz⟩)
      simp [t] at this
      norm_num at this
  · refine ⟨MulEquiv.ofBijective (W04c.theta r) ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x y hxy
      have := congrArg (W04c.theta r) hxy
      rwa [W04c.theta_theta, W04c.theta_theta] at this
    · intro y
      exact ⟨W04c.theta r y, W04c.theta_theta r y⟩
    · intro z; rfl
    · intro z; exact W04c.theta_theta r z
    · intro z
      obtain ⟨⟨s, t⟩, h1, h2⟩ := z
      change (⟨(s, t * s⁻¹), _⟩ : SpinCenter r) = ⟨(s, t), _⟩ ↔ s = 1
      constructor
      · intro h
        have := congrArg (fun w : SpinCenter r => w.val.2) h
        simp only at this
        have h' : t * s⁻¹ = t * 1 := by rw [this, mul_one]
        exact inv_eq_one.mp (mul_left_cancel h')
      · rintro rfl
        simp
