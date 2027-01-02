import OMAStatements.S_mo_239685_c2
import Mathlib

namespace MO239685K
open OMA.S_mo_239685_c2 Finset Finset.HasAntidiagonal

variable {A : Type} [CommRing A]

lemma deriv_left (B : ℕ → A →+ A →+ A) (hB : IsStarProduct B) (n : ℕ)
    (h0 : ∀ k < n, ∀ f g, starComm B k f g = 0) (f g h : A) :
    starComm B n (f * g) h = f * starComm B n g h + starComm B n f h * g := by
  obtain ⟨hz, ha⟩ := hB
  have e1 := ha n f g h
  have e2 := ha n h f g
  have e3 := ha n f h g
  have L : ∑ p ∈ antidiagonal n, starComm B p.1 (B p.2 f g) h = starComm B n (f * g) h := by
    rw [sum_eq_single (n, 0)]
    · simp [hz]
    · rintro ⟨i, j⟩ hij hne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      refine h0 i ?_ _ _
      have : j ≠ 0 := by rintro rfl; apply hne; simp at hij; simp [hij]
      simp at hij; omega
    · intro h; simp at h
  have M : ∑ p ∈ antidiagonal n, B p.1 f (starComm B p.2 g h) = f * starComm B n g h := by
    rw [sum_eq_single (0, n)]
    · simp [hz]
    · rintro ⟨i, j⟩ hij hne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have : i ≠ 0 := by rintro rfl; apply hne; simp at hij; simp [hij]
      simp at hij
      show B i f (starComm B j g h) = 0
      rw [h0 j (by omega), map_zero]
    · intro h; simp at h
  have R : ∑ p ∈ antidiagonal n, B p.1 (starComm B p.2 f h) g = starComm B n f h * g := by
    rw [sum_eq_single (0, n)]
    · simp [hz]
    · rintro ⟨i, j⟩ hij hne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have : i ≠ 0 := by rintro rfl; apply hne; simp at hij; simp [hij]
      simp at hij
      show B i (starComm B j f h) g = 0
      rw [h0 j (by omega), map_zero, AddMonoidHom.zero_apply]
    · intro h; simp at h
  rw [← L, ← M, ← R]
  simp only [starComm, map_sub, AddMonoidHom.sub_apply, sum_sub_distrib]
  rw [e1, ← e2, e3]; abel

lemma comm_swap (B : ℕ → A →+ A →+ A) (n : ℕ) (f g : A) : starComm B n f g = - starComm B n g f := by
  simp [starComm]

lemma jac (B : ℕ → A →+ A →+ A) (hB : IsStarProduct B) (n : ℕ)
    (h0 : ∀ k < n, ∀ f g, starComm B k f g = 0) (f g h : A) :
    starComm B n (starComm B n f g) h + starComm B n (starComm B n g h) f + starComm B n (starComm B n h f) g = 0 := by
  have key : ∀ a b c : A, ∑ p ∈ antidiagonal (2 * n), starComm B p.1 (starComm B p.2 a b) c
      = starComm B n (starComm B n a b) c := by
    intro a b c
    rw [sum_eq_single (n, n)]
    · rintro ⟨i, j⟩ hij hne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij
      show starComm B i (starComm B j a b) c = 0
      by_cases hi : i < n
      · exact h0 i hi _ _
      · have hj : j < n := by
          by_contra hj
          apply hne; ext <;> simp <;> omega
        rw [h0 j hj]; simp [starComm]
    · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by ring)) h
  rw [← key, ← key, ← key]
  have a := hB.2 (2 * n)
  simp only [starComm, map_sub, AddMonoidHom.sub_apply, sum_sub_distrib]
  rw [a f g h, a g f h, a g h f, a h g f, a h f g, a f h g]
  abel

end MO239685K

open MO239685K OMA.S_mo_239685_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_239685_c2.main := by
  intro A _
  refine ⟨fun B hB n h0 => ⟨deriv_left B hB n h0, fun f g h => ?_, jac B hB n h0⟩,
    fun X hX => ⟨fun f => ?_, fun f g h => ?_, ?_⟩⟩
  · rw [comm_swap, deriv_left B hB n h0, comm_swap B n h g, comm_swap B n h f]; ring
  · simp only [vectorBracket]; ring
  · simp only [vectorBracket, map_sub, Derivation.leibniz, smul_eq_mul]; ring
  · rintro ⟨B, hB, h1, h2⟩
    apply hX
    ext a
    have h0 : ∀ k < 2, ∀ f g, starComm B k f g = 0 := by
      intro k hk f g
      interval_cases k
      · simp [starComm, hB.1, mul_comm]
      · exact h1 f g
    have := deriv_left B hB 2 h0 1 1 a
    simp only [h2, vectorBracket, mul_one, one_mul, Derivation.map_one_eq_zero, zero_mul,
      sub_zero] at this
    simpa using this
