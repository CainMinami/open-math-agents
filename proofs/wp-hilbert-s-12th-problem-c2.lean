import OMAStatements.S_wp_hilbert_s_12th_problem_c2
import Mathlib

namespace W5h12
open OMA.S_wp_hilbert_s_12th_problem_c2

lemma zeta_pow (m k : ℕ) (hm : 0 < m) (hk : 0 < k) : zeta (m * k) ^ k = zeta m := by
  unfold zeta
  rw [← Complex.exp_nat_mul]; congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast; field_simp

lemma mem_self (m : ℕ) : zeta m ∈ cyc m := IntermediateField.mem_adjoin_simple_self ℚ _

lemma cyc_mono (m m' : ℕ) (hm : 0 < m) (hm' : 0 < m') (h : m ∣ m') : cyc m ≤ cyc m' := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm'
  unfold cyc
  rw [IntermediateField.adjoin_simple_le_iff, ← zeta_pow m k hm hk]
  exact pow_mem (mem_self _) _

lemma zeta4 : zeta 4 = Complex.I := by
  unfold zeta
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- The property that `d` has a square root in `ℚ(ζ_{8n})` whenever `|d|` divides `n`. -/
def Q (d : ℤ) : Prop := ∀ n : ℕ, 0 < n → d.natAbs ∣ n → ∃ x ∈ cyc (8 * n), x ^ 2 = (d : ℂ)

lemma Q_mul (a b : ℤ) (ha : Q a) (hb : Q b) : Q (a * b) := by
  intro n hn hd
  rw [Int.natAbs_mul] at hd
  obtain ⟨x, hx, hx2⟩ := ha n hn (dvd_trans (dvd_mul_right _ _) hd)
  obtain ⟨y, hy, hy2⟩ := hb n hn (dvd_trans (dvd_mul_left _ _) hd)
  exact ⟨x * y, mul_mem hx hy, by rw [mul_pow, hx2, hy2]; push_cast; ring⟩

lemma Q_neg_one : Q (-1) := by
  intro n hn _
  refine ⟨Complex.I, ?_, by simp⟩
  rw [← zeta4]
  exact cyc_mono 4 (8 * n) (by norm_num) (by omega) (Dvd.intro (2 * n) (by ring)) (mem_self 4)

lemma Q_two : Q 2 := by
  intro n hn hd
  have h8 : zeta 8 ^ 2 = Complex.I := by
    rw [← zeta4, show (8 : ℕ) = 4 * 2 from rfl, zeta_pow 4 2 (by norm_num) (by norm_num)]
  have h88 : zeta 8 ^ 8 = 1 := by
    rw [show (8 : ℕ) = 1 * 8 from rfl, zeta_pow 1 8 (by norm_num) (by norm_num)]
    unfold zeta; simp
  refine ⟨zeta 8 + zeta 8 ^ 7, ?_, ?_⟩
  · have := cyc_mono 8 (8 * n) (by norm_num) (by omega) (dvd_mul_right _ _) (mem_self 8)
    exact add_mem this (pow_mem this _)
  · have e : (zeta 8 + zeta 8 ^ 7) ^ 2 = zeta 8 ^ 2 + 2 * zeta 8 ^ 8 + zeta 8 ^ 8 * (zeta 8 ^ 2) ^ 3 := by ring
    rw [e, h8, h88, Complex.I_pow_three]; push_cast; ring

lemma gauss (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g ∈ cyc p, g ^ 2 = (p : ℂ) ∨ g ^ 2 = -(p : ℂ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ1 : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2
    (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have h := gaussSum_sq hχ1 hχ2 (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  refine ⟨gaussSum χ ZMod.stdAddChar, ?_, ?_⟩
  · unfold gaussSum
    refine sum_mem fun a _ => mul_mem ?_ ?_
    · rw [MulChar.ringHomComp_apply]; exact intCast_mem _ _
    · rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      have : Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p) = zeta p ^ a.val := by
        unfold zeta; rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [this]; exact pow_mem (mem_self p) _
  · have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    rcases hχ2 (-1) with h0 | h1 | h1
    · rw [h0] at hsq; simp at hsq
    · left; rw [h, h1, one_mul]
    · right; rw [h, h1]; ring

lemma Q_nat (n : ℕ) : n ≠ 0 → Q n := by
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ m hm _
    exact ⟨1, one_mem _, by simp⟩
  | prime p hp =>
    intro _
    rcases eq_or_ne p 2 with rfl | hp2
    · exact_mod_cast Q_two
    obtain ⟨g, hg, hg2⟩ := gauss p hp hp2
    have Qg : ∀ n : ℕ, 0 < n → p ∣ n → g ∈ cyc (8 * n) := fun n hn hd =>
      cyc_mono p (8 * n) hp.pos (by omega) (dvd_mul_of_dvd_right hd _) hg
    rcases hg2 with hg2 | hg2
    · intro n hn hd
      exact ⟨g, Qg n hn (by simpa using hd), by rw [hg2]; push_cast; ring⟩
    · have : Q (-(p : ℤ)) := by
        intro n hn hd
        exact ⟨g, Qg n hn (by simpa using hd), by rw [hg2]; push_cast; ring⟩
      have h2 := Q_mul _ _ Q_neg_one this
      simpa using h2
  | mul a b iha ihb =>
    intro hab
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have := Q_mul _ _ (iha ha) (ihb hb)
    simpa using this

end W5h12

open OMA.S_wp_hilbert_s_12th_problem_c2 W5h12 in
theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem_c2.main := by
  intro d hd
  have hQ : Q d := by
    rcases Int.natAbs_eq d with h | h
    · rw [h]; exact Q_nat _ (by simpa using hd)
    · rw [h]
      have := Q_mul _ _ Q_neg_one (Q_nat d.natAbs (by simpa using hd))
      simpa using this
  exact hQ d.natAbs (by simpa using hd) dvd_rfl
