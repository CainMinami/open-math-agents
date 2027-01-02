import OMAStatements.S_mo_479359_c2
import Mathlib

namespace GysinProof
open OMA.S_mo_479359_c2 Polynomial

lemma pi_X : π X = (X, 0) := by simp [π]

lemma pi_inj : Function.Injective π := fun p q h => by
  have := congrArg Prod.fst h
  simpa [π] using this

lemma ker_i (h : ℚ[X] × ℚ) : i h = 0 ↔ ∃ h', h = π X * h' := by
  obtain ⟨p, c⟩ := h
  rw [pi_X]
  constructor
  · intro h0
    have h1 : p.eval 0 = 0 := by simpa [i] using congrArg Prod.fst h0
    have h2 : c = 0 := by simpa [i] using congrArg Prod.snd h0
    obtain ⟨q, hq⟩ : (X : ℚ[X]) ∣ p := X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; exact h1)
    exact ⟨(q, 0), by rw [h2, hq]; simp⟩
  · rintro ⟨⟨q, d⟩, h⟩
    rw [h]
    simp [i]

lemma separated_example (h : ℚ[X] × ℚ) (hd : ∀ n : ℕ, ∃ h', h = π X ^ n * h') : h = 0 := by
  obtain ⟨p, c⟩ := h
  have h2 : c = 0 := by
    obtain ⟨⟨q, d⟩, h⟩ := hd 1
    rw [pi_X, pow_one] at h
    simpa using congrArg Prod.snd h
  have h1 : p = 0 := by
    by_contra hp
    obtain ⟨⟨q, d⟩, h⟩ := hd (p.natDegree + 1)
    have h3 : p = X ^ (p.natDegree + 1) * q := by
      rw [pi_X] at h
      simpa using congrArg Prod.fst h
    have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at h3; exact hp h3
    have h4 := congrArg natDegree h3
    rw [natDegree_X_pow_mul _ hq] at h4
    omega
  rw [h1, h2]; rfl

section Abstract
variable {H V : Type} [AddCommGroup H] [Module ℚ[X] H] [AddCommGroup V] (j : H →+ V)

/-- Every nonzero element is a power of `X` times an element that `j` does not kill. -/
lemma exists_primitive (hker : ∀ h, j h = 0 ↔ ∃ h', h = (X : ℚ[X]) • h')
    (hsep : ∀ h : H, (∀ n : ℕ, ∃ h', h = (X : ℚ[X]) ^ n • h') → h = 0) (h : H) (hh : h ≠ 0) :
    ∃ (n : ℕ) (a : H), h = (X : ℚ[X]) ^ n • a ∧ j a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hh
  apply hsep
  intro n
  induction n with
  | zero => exact ⟨h, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := (hker a).1 (hcon n a ha)
    exact ⟨b, by rw [ha, hb, smul_smul, ← pow_succ]⟩

lemma X_injective (hker : ∀ h, j h = 0 ↔ ∃ h', h = (X : ℚ[X]) • h')
    (hsep : ∀ h : H, (∀ n : ℕ, ∃ h', h = (X : ℚ[X]) ^ n • h') → h = 0)
    (hall : ∀ a : H, j a ≠ 0 → NonTorsion a) (h : H) (h0 : (X : ℚ[X]) • h = 0) : h = 0 := by
  by_contra hh
  obtain ⟨n, a, h1, h2⟩ := exists_primitive j hker hsep h hh
  refine hall a h2 (X ^ (n + 1)) (pow_ne_zero _ X_ne_zero) ?_
  rw [pow_succ', ← smul_smul, ← h1, h0]

lemma torsion_free (hker : ∀ h, j h = 0 ↔ ∃ h', h = (X : ℚ[X]) • h')
    (hsep : ∀ h : H, (∀ n : ℕ, ∃ h', h = (X : ℚ[X]) ^ n • h') → h = 0)
    (hall : ∀ a : H, j a ≠ 0 → NonTorsion a) (h : H) (hh : h ≠ 0) : NonTorsion h := by
  intro r hr h0
  have hX := X_injective j hker hsep hall
  have hXn : ∀ (n : ℕ) (y : H), (X : ℚ[X]) ^ n • y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ, ← smul_smul] at hy
      exact hX y (ih _ hy)
  obtain ⟨s, hs1, hs2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 0
  rw [C_0, sub_zero] at hs1 hs2
  rw [hs1, ← smul_smul] at h0
  have hs0 := hXn _ _ h0
  have hc : s.coeff 0 ≠ 0 := fun h => hs2 (X_dvd_iff.2 h)
  -- `s = c + X q`, hence `h = X q' h`
  obtain ⟨q, hq⟩ : (X : ℚ[X]) ∣ 1 - C (s.coeff 0)⁻¹ * s := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, inv_mul_cancel₀ hc]; simp
  have h1 : h = (X * q) • h := by
    rw [← hq, sub_smul, one_smul, ← smul_smul, hs0, smul_zero, sub_zero]
  have h2 : ∀ n : ℕ, h = ((X * q) ^ n) • h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← smul_smul, ← h1]; exact ih
  apply hh
  apply hsep
  intro n
  exact ⟨q ^ n • h, by rw [smul_smul, ← mul_pow]; exact h2 n⟩

end Abstract

end GysinProof

theorem OMA.solution : type_of% @OMA.S_mo_479359_c2.main := by
  refine ⟨⟨GysinProof.pi_inj, GysinProof.ker_i, GysinProof.separated_example, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp [OMA.S_mo_479359_c2.i] at this
  · rw [GysinProof.pi_X]; simp
  · intro H V _ _ _ j hker hsep
    refine ⟨fun hall h hh => GysinProof.torsion_free j hker hsep hall h hh, fun hall a ha => hall a ?_⟩
    rintro rfl
    exact ha (map_zero j)
