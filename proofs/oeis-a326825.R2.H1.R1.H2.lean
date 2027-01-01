import OMAReductions.R_oeis_a326825_R2_H1_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Inverse-chain descent: doubling invariance gives `C (a 0)` from `C z`; each cut step preserves `C`, stays positive, and more than halves, so after `d ≥ r` steps `2^d * a d < 2^r * z`, hence `0 < a d < z` and `C (a d)`. -/
theorem OMA.solution : OMA.R_oeis_a326825_R2_H1_R1.H2 := by
  intro C hC z hz d r hd hr a b ha0 hstep
  obtain ⟨hdouble, hcut⟩ := hC
  have hC0 : C (a 0) := by
    have aux : ∀ k : ℕ, C (2^k * z) := by
      intro k
      induction k with
      | zero => simpa using hz
      | succ k ih =>
        have h := (hdouble (2^k * z)).mpr ih
        rw [pow_succ']
        rwa [mul_assoc]
    rw [ha0]; exact aux r
  have key : ∀ i, i ≤ d → C (a i) ∧ (i = 0 ∨ (0 < a i ∧ 2^i * a i < a 0)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hC0, Or.inl rfl⟩
    | succ i ih =>
      intro hi
      have hi' : i < d := by omega
      obtain ⟨hCi, hprev⟩ := ih (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := hstep i hi'
      obtain ⟨hpos, hlt, hiff⟩ := hcut (a i) (b i) h1 h2 h3
      refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [h4]; exact hiff.mp hCi
      · rw [h4]; exact hpos
      · have hstep_lt : 2 * a (i+1) < a i := by rw [h4]; exact hlt
        rcases hprev with rfl | ⟨_, hbound⟩
        · simpa using hstep_lt
        · calc 2^(i+1) * a (i+1) = 2^i * (2 * a (i+1)) := by ring
            _ < 2^i * a i := by
                exact (Nat.mul_lt_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) i)).mpr hstep_lt
            _ < a 0 := hbound
  obtain ⟨hCd, hrest⟩ := key d le_rfl
  obtain ⟨hpos, hbound⟩ := hrest.resolve_left (by omega)
  refine ⟨a d, hpos, ?_, hCd⟩
  rw [ha0] at hbound
  have h2r : 2^r ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hr
  by_contra hnot
  have hnot : z ≤ a d := Nat.le_of_not_gt hnot
  have : 2^d * z ≤ 2^d * a d := Nat.mul_le_mul_left _ hnot
  have : 2^r * z ≤ 2^d * a d := le_trans (Nat.mul_le_mul_right z h2r) this
  omega
