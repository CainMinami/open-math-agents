import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Step `BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2`: for 75 < a ≤ 150,
`(a^k + b^k)/(a + b) = t^r` with `r = k` an odd prime other than 3 and 7, `a + b = s^k`,
`a, b > 0` coprime and `k ∣ a*b` is impossible.

Idea: `k` is odd, so `a + b ∣ a^k + b^k`, and `a^k + b^k = (a + b)*t^k = (s*t)^k = c^k` with
`c = s*t > b`, hence `b^{k-1} ≤ (b+1)^k - b^k ≤ a^k`.  If `k ≥ 11` and `b ≥ 300`, then
`150^k < 300^{k-1} ≤ b^{k-1} ≤ a^k ≤ 150^k`; so `b ≤ 299` and `a + b ≤ 449 < 2048 = 2^11 ≤ s^k`.
If `k = 5` and `b ≥ 525`, then `150^5 < 5*525^4 ≤ 5 b^4 ≤ a^5 ≤ 150^5`; so `b ≤ 524`,
`a + b ≤ 674 < 4^5`, whence `s = 3` and `a + b = 243`.  The kernel check `Aux.check` verifies that
for the 75 values `a ∈ [76,150]` none of `a^5 + (243-a)^5` equals `(3*t)^5` with `2 ≤ t ≤ 80`.

Adapted from the proof of the sibling step
`BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1` (the case a ≤ 75).
-/

namespace Aux

/-- `goT N n`: no `t` in `{2, ..., n+1}` has `(3*t)^5 = N`. -/
def goT (N : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => decide (N ≠ (3 * (n + 2)) ^ 5) && goT N n

/-- `goA m`: for the `m` values `a = 76, ..., 75 + m`, `goT` holds with `b = 243 - a`. -/
def goA : Nat → Bool
  | 0 => true
  | m + 1 => goT ((76 + m) ^ 5 + (167 - m) ^ 5) 79 && goA m

theorem check : goA 75 = true := by decide +kernel

theorem goT_spec (N : Nat) : ∀ n, goT N n = true → ∀ j, j < n → N ≠ (3 * (j + 2)) ^ 5 := by
  intro n
  induction n with
  | zero => intro h j hj; omega
  | succ n ih =>
    intro h j hj
    simp only [goT] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact ih h2 j hlt
    · rw [heq]; exact of_decide_eq_true h1

theorem goA_spec : ∀ m, goA m = true → ∀ i, i < m → ∀ t, 2 ≤ t → t ≤ 80 →
    (76 + i) ^ 5 + (167 - i) ^ 5 ≠ (3 * t) ^ 5 := by
  intro m
  induction m with
  | zero => intro h i hi; omega
  | succ m ih =>
    intro h i hi t ht2 ht80
    simp only [goA] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h2 i hlt t ht2 ht80
    · rw [heq]
      have hne := goT_spec ((76 + m) ^ 5 + (167 - m) ^ 5) 79 h1 (t - 2) (by omega)
      have ht' : t - 2 + 2 = t := by omega
      rwa [ht'] at hne

lemma step_ge {b k : Nat} (hk : 1 ≤ k) : b ^ k + b ^ (k - 1) ≤ (b + 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmono : b ^ j ≤ (b + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ b) j
  calc b ^ (j + 1) + b ^ j = b ^ j * (b + 1) := by rw [pow_succ]; ring
    _ ≤ (b + 1) ^ j * (b + 1) := Nat.mul_le_mul_right _ hmono
    _ = (b + 1) ^ (j + 1) := by rw [pow_succ]

lemma key_150_300 {k : Nat} (hk : 11 ≤ k) : 150 ^ k < 300 ^ (k - 1) := by
  have h1 : k - 1 = 10 + (k - 11) := by omega
  have h2 : k = 11 + (k - 11) := by omega
  have h3 : 300 ^ (k - 1) = 300 ^ 10 * 300 ^ (k - 11) := by
    conv_lhs => rw [h1]
    rw [pow_add]
  have h4 : 150 ^ (k - 11) ≤ 300 ^ (k - 11) := Nat.pow_le_pow_left (by decide) _
  have h5 : 150 ^ k = 150 ^ 11 * 150 ^ (k - 11) := by
    conv_lhs => rw [h2]
    rw [pow_add]
  have h6 : 150 ^ 11 < 300 ^ 10 := by norm_num
  have hpos : 0 < 150 ^ (k - 11) := Nat.pow_pos (by decide)
  rw [h3, h5]
  calc 150 ^ 11 * 150 ^ (k - 11) < 300 ^ 10 * 150 ^ (k - 11) :=
        Nat.mul_lt_mul_of_pos_right h6 hpos
    _ ≤ 300 ^ 10 * 300 ^ (k - 11) := Nat.mul_le_mul_left _ h4

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro a b k r s t ha75 ha150 ha hb hcop hk hodd hk7 hk3 hr hnotdiv hsum hrk ht hkab
  by_contra heq
  rw [hrk] at heq hsum
  have hk5 : 5 ≤ k := by
    have h2 := hk.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  have hs2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 0 ∨ s = 1 := by omega
    rcases hs1 with h0 | h1
    · rw [h0, Nat.zero_pow (by omega : 0 < k)] at hsum; omega
    · rw [h1, Nat.one_pow] at hsum; omega
  have hdiv : a + b ∣ a ^ k + b ^ k := hodd.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hck : a ^ k + b ^ k = (s * t) ^ k := by
    have hc := Nat.mul_div_cancel' hdiv
    rw [← hc, heq, hsum, Nat.mul_pow]
  have hcb : b < s * t := by
    by_contra hle
    have h1 : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    omega
  have hbpow : b ^ (k - 1) ≤ a ^ k := by
    have h1 := Aux.step_ge (b := b) (k := k) (by omega)
    have h2 : (b + 1) ^ k ≤ (s * t) ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  have hkcase : k = 5 ∨ 11 ≤ k := by
    by_cases h5 : k = 5
    · exact Or.inl h5
    · right
      have hk9 : k ≠ 9 := by
        intro h
        rw [h] at hk
        exact absurd hk (by decide)
      rcases hodd with ⟨m, hm⟩
      omega
  rcases hkcase with hk5eq | hk11
  · -- k = 5
    subst hk5eq
    have hb524 : b ≤ 524 := by
      by_contra hb1
      have hb525 : 525 ≤ b := by omega
      have hbd : 5 * b ^ 4 ≤ a ^ 5 := by
        have h1 : (b + 1) ^ 5 ≤ (s * t) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        have h2 : (b + 1) ^ 5 = b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1 := by
          ring
        omega
      have h4 : 525 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb525 4
      have h5 : a ^ 5 ≤ 150 ^ 5 := Nat.pow_le_pow_left ha150 5
      have h6 : 150 ^ 5 < 5 * 525 ^ 4 := by norm_num
      have h7 : 5 * 525 ^ 4 ≤ 5 * b ^ 4 := Nat.mul_le_mul_left 5 h4
      omega
    have hs_le : s ≤ 3 := by
      by_contra h3
      have hs4 : 4 ≤ s := by omega
      have h1 : 4 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs4 5
      omega
    have hs_eq : s = 3 := by
      rcases (show s = 2 ∨ s = 3 by omega) with h | h
      · rw [h] at hsum; norm_num at hsum; omega
      · exact h
    subst hs_eq
    norm_num at hsum
    have ha167 : a ≤ 167 := by omega
    have hb167 : b ≤ 167 := by omega
    have ht80 : t ≤ 80 := by
      have h1 : a ^ 5 ≤ 167 ^ 5 := Nat.pow_le_pow_left ha167 5
      have h2 : b ^ 5 ≤ 167 ^ 5 := Nat.pow_le_pow_left hb167 5
      have h3 : (3 * t) ^ 5 ≤ 167 ^ 5 + 167 ^ 5 := by omega
      have h4 : 167 ^ 5 + 167 ^ 5 < 243 ^ 5 := by norm_num
      have h5 : (3 * t) ^ 5 < 243 ^ 5 := lt_of_le_of_lt h3 h4
      have h6 : 3 * t < 243 := (Nat.pow_lt_pow_iff_left (by decide : (5 : Nat) ≠ 0)).mp h5
      omega
    have hscan := Aux.goA_spec 75 Aux.check (a - 76) (by omega) t ht ht80
    have hr1 : 76 + (a - 76) = a := by omega
    have hr2 : 167 - (a - 76) = b := by omega
    rw [hr1, hr2] at hscan
    exact hscan hck
  · -- k ≥ 11
    have hb299 : b ≤ 299 := by
      by_contra hb1
      have hb300 : 300 ≤ b := by omega
      have h1 : 300 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb300 (k - 1)
      have h2 := Aux.key_150_300 hk11
      have h3 : a ^ k ≤ 150 ^ k := Nat.pow_le_pow_left ha150 k
      omega
    have hbig : 2048 ≤ a + b := by
      have h1 : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      have h2 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk11
      have h2' : 2048 ≤ 2 ^ k := by
        rw [show (2 : Nat) ^ 11 = 2048 by norm_num] at h2
        exact h2
      omega
    omega
