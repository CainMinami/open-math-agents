import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1_H3_R1
import Mathlib

/-!
Proof of oeis-a262922.R2.H2.R2.H1.R1.H3.R1.H1:
An affine tail with at most two dividing residue classes modulo T and two
adjacent flat classes is impossible.
1. Every 4 consecutive steps contain a division (since 3 consecutive additions
   starting at an even index force two consecutive even indices to have odd
   values while advancing by an odd increment). Thus T ≤ 8.
2. Since 4 ≤ R and R + 3 ≤ T, we have T = 7 or T = 8.
3. For T = 7, removing at most 2 residue classes leaves 3 consecutive
   non-dividing classes mod 7; lifting to an even index >= N contradicts (1).
4. For T = 8, if m and m + 1 are both flat, then m must be a dividing step.
   With at most 2 dividing classes mod 8 and a division in every 4 consecutive
   steps, the dividing classes must be m and m + 4 (mod 8), so m+5, m+6, m+7
   and m+13, m+14, m+15 are all additions. Then a(m+8) = a(m+5) + 3m + 24 + 3R
   and a(m+16) = a(m+13) + 3m + 48 + 3R. Since m is flat, a(m+16) = a(m+8),
   giving a(m+13) + 24 = a(m+5), contradicting monotonicity a(m+5) ≤ a(m+13)
   of any affine tail in ℕ.
-/

namespace Sparks2_A262922_H3_H1

open OMA.S_oeis_a262922

private def up (R u n : ℕ) : Prop := (sequence R u n).gcd (n + 2) = 1

private lemma advance {R u n : ℕ} (h : up R u n) :
    sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
  unfold up at h
  simp only [OMA.S_oeis_a262922.sequence, h, if_true]

private lemma step_le_of_not_up {R u n : ℕ} (h : ¬ up R u n) :
    sequence R u (n + 1) ≤ sequence R u n := by
  unfold up at h
  simp only [OMA.S_oeis_a262922.sequence, h, if_false]
  exact Nat.div_le_self _ _

private lemma odd_of_up_even {R u n : ℕ} (hu : up R u n) (he : n % 2 = 0) :
    sequence R u n % 2 = 1 := by
  by_contra h
  have h0 : sequence R u n % 2 = 0 := by omega
  have hd : 2 ∣ (sequence R u n).gcd (n + 2) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero (by omega))
  unfold up at hu
  rw [hu] at hd
  omega

private lemma not_three_up_even {R u p : ℕ} (he : p % 2 = 0)
    (h0 : up R u p) (h1 : up R u (p + 1)) : ¬ up R u (p + 2) := by
  intro h2
  have o0 := odd_of_up_even h0 he
  have o2 := odd_of_up_even h2 (by omega)
  have e1 := advance h0
  have e2 : sequence R u (p + 2) = sequence R u (p + 1) + (p + 3) + R := advance h1
  omega

private lemma div_in_four (R u a : ℕ) :
    ∃ b, a ≤ b ∧ b ≤ a + 3 ∧ ¬ up R u b := by
  by_cases h0 : up R u a
  · by_cases h1 : up R u (a + 1)
    · by_cases h2 : up R u (a + 2)
      · have hodd : a % 2 ≠ 0 := fun he => not_three_up_even he h0 h1 h2
        exact ⟨a + 3, by omega, by omega, not_three_up_even (p := a + 1) (by omega) h1 h2⟩
      · exact ⟨a + 2, by omega, by omega, h2⟩
    · exact ⟨a + 1, by omega, by omega, h1⟩
  · exact ⟨a, by omega, by omega, h0⟩

private lemma mod_ne_of_lt_add {a b T : ℕ} (h1 : a < b) (h2 : b < a + T) :
    a % T ≠ b % T := by
  intro he
  have ha := Nat.mod_add_div a T
  have hb := Nat.mod_add_div b T
  by_cases hq : b / T ≤ a / T
  · have := Nat.mul_le_mul_left T hq
    omega
  · have := Nat.mul_le_mul_left T (show a / T + 1 ≤ b / T by omega)
    rw [Nat.mul_succ] at this
    omega

private lemma affine_le {a : ℕ → ℕ} {T N p : ℕ}
    (tail : ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T)) (hp : N ≤ p) :
    a p ≤ a (p + T) := by
  have diff : ∀ k : ℕ, a (p + k * T + T) + a p = a (p + k * T) + a (p + T) := by
    intro k
    induction k with
    | zero => simp [Nat.add_comm]
    | succ k ih =>
      have ht := tail (p + k * T) (by omega)
      rw [show p + k * T + 2 * T = p + k * T + T + T by omega] at ht
      rw [show p + (k + 1) * T = p + k * T + T by ring]
      omega
  by_contra hlt
  have fall : ∀ k : ℕ, a (p + k * T) + k ≤ a p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := diff k
      rw [show p + (k + 1) * T = p + k * T + T by ring]
      omega
  have := fall (a p + 1)
  omega

private lemma no_seven {R u N : ℕ}
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % 7 ≠ m % 7 → n % 7 ≠ l % 7 → m % 7 ≠ l % 7 →
      up R u n ∨ up R u m ∨ up R u l) : False := by
  obtain ⟨d1, hd1, _, nd1⟩ := div_in_four R u N
  obtain ⟨d2, hd2, _, nd2⟩ := div_in_four R u (d1 + 1)
  have hgap : ∃ r : ℕ, r < 7 ∧
      r % 7 ≠ d1 % 7 ∧ r % 7 ≠ d2 % 7 ∧
      (r + 1) % 7 ≠ d1 % 7 ∧ (r + 1) % 7 ≠ d2 % 7 ∧
      (r + 2) % 7 ≠ d1 % 7 ∧ (r + 2) % 7 ≠ d2 % 7 := by
    have h1 : d1 % 7 < 7 := Nat.mod_lt _ (by decide)
    have h2 : d2 % 7 < 7 := Nat.mod_lt _ (by decide)
    generalize d1 % 7 = x at h1
    generalize d2 % 7 = y at h2
    interval_cases x <;> interval_cases y <;>
      first
      | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
      | exact ⟨3, by omega⟩ | exact ⟨4, by omega⟩ | exact ⟨5, by omega⟩
      | exact ⟨6, by omega⟩
  obtain ⟨r, hr, r0a, r0b, r1a, r1b, r2a, r2b⟩ := hgap
  have hne12 : d1 % 7 ≠ d2 % 7 := mod_ne_of_lt_add (by omega) (by omega)
  let p0 := N + (r + 7 - N % 7) % 7
  let p := if p0 % 2 = 0 then p0 else p0 + 7
  have hpN : N ≤ p := by dsimp [p, p0]; split_ifs <;> omega
  have hpEven : p % 2 = 0 := by dsimp [p, p0]; split_ifs <;> omega
  have hpMod : p % 7 = r := by dsimp [p, p0]; split_ifs <;> omega
  have hup : ∀ j : ℕ, (r + j) % 7 ≠ d1 % 7 → (r + j) % 7 ≠ d2 % 7 → up R u (p + j) := by
    intro j hj1 hj2
    have hmod : (p + j) % 7 = (r + j) % 7 := by omega
    rcases few d1 d2 (p + j) hd1 (by omega) (by omega) hne12 (by omega) (by omega) with h | h | h
    · exact absurd h nd1
    · exact absurd h nd2
    · exact h
  exact not_three_up_even hpEven
    (by simpa using hup 0 r0a r0b)
    (hup 1 r1a r1b)
    (hup 2 r2a r2b)

private lemma no_eight {R u N : ℕ}
    (tail : ∀ n ≥ N, sequence R u (n + 2 * 8) + sequence R u n = 2 * sequence R u (n + 8))
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % 8 ≠ m % 8 → n % 8 ≠ l % 8 → m % 8 ≠ l % 8 →
      up R u n ∨ up R u m ∨ up R u l)
    {n : ℕ} (hn : N + 1 ≤ n)
    (hflat1 : sequence R u (n + 8) = sequence R u n)
    (hflat0 : sequence R u (n - 1 + 8) = sequence R u (n - 1)) : False := by
  let m := n - 1
  have hmN : N ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hf0 : sequence R u (m + 8) = sequence R u m := hflat0
  have hf1 : sequence R u (m + 9) = sequence R u (m + 1) := by
    rw [show m + 9 = n + 8 by omega, hmn]; exact hflat1
  have ndm : ¬ up R u m := by
    intro hm
    have e1 := advance hm
    by_cases hm8 : up R u (m + 8)
    · have e2 := advance hm8
      rw [show m + 8 + 1 = m + 9 by omega] at e2
      omega
    · have hle := step_le_of_not_up hm8
      rw [show m + 8 + 1 = m + 9 by omega] at hle
      omega
  obtain ⟨d, hd1, hd2, ndd⟩ := div_in_four R u (m + 1)
  have hd_eq : d = m + 4 := by
    by_contra hne
    obtain ⟨e, he1, he2, nde⟩ := div_in_four R u (d + 1)
    have hmd : m % 8 ≠ d % 8 := mod_ne_of_lt_add (by omega) (by omega)
    have hme : m % 8 ≠ e % 8 := mod_ne_of_lt_add (by omega) (by omega)
    have hde : d % 8 ≠ e % 8 := mod_ne_of_lt_add (by omega) (by omega)
    rcases few m d e hmN (by omega) (by omega) hmd hme hde with h | h | h
    · exact ndm h
    · exact ndd h
    · exact nde h
  have ndm4 : ¬ up R u (m + 4) := hd_eq ▸ ndd
  have hup : ∀ k : ℕ, N ≤ k → k % 8 ≠ m % 8 → k % 8 ≠ (m + 4) % 8 → up R u k := by
    intro k hk h1 h2
    rcases few m (m + 4) k hmN (by omega) hk (by omega) (by omega) (by omega) with h | h | h
    · exact absurd h ndm
    · exact absurd h ndm4
    · exact h
  have u5 : up R u (m + 5) := hup (m + 5) (by omega) (by omega) (by omega)
  have u6 : up R u (m + 6) := hup (m + 6) (by omega) (by omega) (by omega)
  have u7 : up R u (m + 7) := hup (m + 7) (by omega) (by omega) (by omega)
  have u13 : up R u (m + 13) := hup (m + 13) (by omega) (by omega) (by omega)
  have u14 : up R u (m + 14) := hup (m + 14) (by omega) (by omega) (by omega)
  have u15 : up R u (m + 15) := hup (m + 15) (by omega) (by omega) (by omega)
  have e6 := advance u5
  have e7 := advance u6
  have e8 := advance u7
  have e14 := advance u13
  have e15 := advance u14
  have e16 := advance u15
  have ht := tail m hmN
  have hmono : sequence R u (m + 5) ≤ sequence R u (m + 5 + 8) := affine_le tail (by omega)
  rw [show m + 5 + 8 = m + 13 by omega] at hmono
  rw [show m + 2 * 8 = m + 16 by omega] at ht
  rw [show m + 5 + 1 = m + 6 by omega] at e6
  rw [show m + 6 + 1 = m + 7 by omega] at e7
  rw [show m + 7 + 1 = m + 8 by omega] at e8
  rw [show m + 13 + 1 = m + 14 by omega] at e14
  rw [show m + 14 + 1 = m + 15 by omega] at e15
  rw [show m + 15 + 1 = m + 16 by omega] at e16
  omega

end Sparks2_A262922_H3_H1

theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H3_R1.H1 := by
  intro R u T N hR hu hT hRT _ tail _ _ adj few
  have hTle : T ≤ 8 := by
    by_contra hgt
    obtain ⟨n, hn, _, dn⟩ := Sparks2_A262922_H3_H1.div_in_four R u N
    obtain ⟨m, hm, _, dm⟩ := Sparks2_A262922_H3_H1.div_in_four R u (n + 1)
    obtain ⟨l, hl, _, dl⟩ := Sparks2_A262922_H3_H1.div_in_four R u (m + 1)
    rcases few n m l hn (by omega) (by omega)
        (Sparks2_A262922_H3_H1.mod_ne_of_lt_add (by omega) (by omega))
        (Sparks2_A262922_H3_H1.mod_ne_of_lt_add (by omega) (by omega))
        (Sparks2_A262922_H3_H1.mod_ne_of_lt_add (by omega) (by omega)) with h | h | h
    · exact dn h
    · exact dm h
    · exact dl h
  have hTcases : T = 7 ∨ T = 8 := by omega
  rcases hTcases with rfl | rfl
  · exact Sparks2_A262922_H3_H1.no_seven few
  · obtain ⟨n, hn, hf1, hf0⟩ := adj
    exact Sparks2_A262922_H3_H1.no_eight tail few hn hf1 hf0
