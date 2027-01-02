import OMAReductions.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1

/-!
Check the 7-smooth exponents at most 10^21 by scanning the powers of 2 and 3
for each fixed pair of powers of 5 and 7. Each step updates 6^e modulo 10^120
by a small power. Above 199 this suffix is part of the decimal expansion.
A separate congruence handles all multiples of 625.
-/

namespace SixLimit

def F (t : ℕ) := if t = 0 then 0 else (Nat.digits 10 (6^t / 10)).prod

def hasZero : ℕ → ℕ → Bool
  | 0, _ => false
  | j+1, x => (x%10 == 0) || hasZero j (x/10)

lemma soundZero (j x : ℕ) (hx : 10^j ≤ x)
    (hz : hasZero j (x % 10^j)) : 0 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero => simp [hasZero] at hz
  | succ j ih =>
    have h : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by decide : 1 < 10) h]
    simp only [hasZero, Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with hz | hz
    · have hd : 10 ∣ 10^(j+1) := dvd_pow_self _ (by omega)
      rw [Nat.mod_mod_of_dvd _ hd] at hz
      exact List.mem_cons.mpr (.inl hz.symm)
    · apply List.mem_cons_of_mem
      apply ih
      · rw [pow_succ] at hx
        exact (Nat.le_div_iff_mul_le (by decide)).mpr hx
      · simpa only [pow_succ, Nat.mod_mul_left_div_self] using hz

def good (e r : ℕ) : Bool :=
  (e < 200) || hasZero 119 (r / 10)

lemma good_sound {e : ℕ} (he : 200 ≤ e) (h : good e (6^e % 10^120)) : F e = 0 := by
  have hbig : 10^120 ≤ 6^e :=
    (by decide +kernel : 10^120 ≤ 6^200).trans (Nat.pow_le_pow_right (by decide) he)
  have hd : 10^119 ≤ 6^e / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr hbig
  have hz : hasZero 119 (6^e / 10 % 10^119) := by
    simpa only [good, decide_eq_false (not_lt.mpr he), Bool.false_or,
      show (120 : ℕ) = 119 + 1 by rfl, pow_succ 10 119, Nat.mod_mul_left_div_self] using h
  simp only [F, if_neg (by omega : e ≠ 0), List.prod_eq_zero (soundZero _ _ hd hz)]

def scan (p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, e, r => if e > 10^21 then true else
    f e r && scan p f k (e*p) (r^p % 10^120)

lemma scan_get (p : ℕ) (f : ℕ → ℕ → Bool) (hp : 0 < p)
    {k a e : ℕ} (ha : a < k) (he : e*p^a ≤ 10^21)
    (hs : scan p f k e (6^e % 10^120)) :
    f (e*p^a) (6^(e*p^a) % 10^120) := by
  induction k generalizing a e with
  | zero => omega
  | succ k ih =>
    have hn : ¬ e > 10^21 :=
      not_lt.mpr ((Nat.le_mul_of_pos_right e (pow_pos hp a)).trans he)
    rw [scan, if_neg hn, Bool.and_eq_true] at hs
    cases a with
    | zero => simpa using hs.1
    | succ a =>
      rw [pow_succ', ← mul_assoc] at he ⊢
      apply ih (by omega) he
      rw [pow_mul, Nat.pow_mod (6^e) p]
      exact hs.2

def raise (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => (raise p n x)^p % 10^120

lemma raise_eq (p n x : ℕ) (hx : x < 10^120) :
    raise p n x = x^(p^n) % 10^120 := by
  induction n with
  | zero => rw [raise, pow_zero, pow_one, Nat.mod_eq_of_lt hx]
  | succ n ih =>
    rw [raise, ih, pow_succ p, pow_mul, ← Nat.pow_mod]

def start (a b : ℕ) := raise 7 b (raise 5 a 6)

lemma start_eq (a b : ℕ) : start a b = 6^(5^a * 7^b) % 10^120 := by
  rw [start, raise_eq 5 a 6 (by decide), raise_eq 7 b _ (Nat.mod_lt _ (by decide)),
    pow_mul 6, ← Nat.pow_mod]

def row (i j : ℕ) := scan 3 (scan 2 good 70) 45 (5^i * 7^j) (start i j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked (i : Fin 4) (j : Fin 26) : row i.val j.val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

def Smooth (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7

lemma factor {n : ℕ} (hn : 0 < n) (hs : Smooth n) :
    ∃ i j k l : ℕ, n = 5^i * 7^j * 3^k * 2^l := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact ⟨0,0,0,0,by simpa using he⟩
    obtain ⟨p',hp',hdiv,hb'⟩ : ∃ q, Nat.Prime q ∧ q ∣ n ∧ q ≤ 7 :=
      ⟨n.minFac,Nat.minFac_prime he,Nat.minFac_dvd _,hs _ (Nat.minFac_prime he) (Nat.minFac_dvd _)⟩
    obtain ⟨m,hm⟩ := hdiv
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < p' * m)
    have hlt : m < n := by nlinarith [hp'.two_le]
    obtain ⟨i,j,k,l,h⟩ := ih m hlt hm0 (fun q hq hd => hs q hq (hm.symm ▸ dvd_mul_of_dvd_right hd p'))
    have hcases : p' = 2 ∨ p' = 3 ∨ p' = 5 ∨ p' = 7 := by
      have small : ∀ t : Fin 8, t.val.Prime → t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 := by decide
      exact small ⟨p',by omega⟩ hp'
    rw [hm,h]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨i,j,k,l+1,by rw [pow_succ]; ring⟩
    · exact ⟨i,j,k+1,l,by rw [pow_succ]; ring⟩
    · exact ⟨i+1,j,k,l,by rw [pow_succ]; ring⟩
    · exact ⟨i,j+1,k,l,by rw [pow_succ]; ring⟩

lemma bounded_zero {e : ℕ} (hl : 200 ≤ e) (hs : Smooth e) (hu : e ≤ 10^21) : F e = 0 := by
  by_cases hd : 625 ∣ e
  · simp only [F, if_neg (by omega : e ≠ 0), OMA.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1.many_fives (by omega : 0 < e) hd]
  obtain ⟨i,j,k,l,rfl⟩ := factor (by omega : 0 < e) hs
  have hi : i < 4 := by
    by_contra! hn
    exact hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (show 625 ∣ 5^i from pow_dvd_pow 5 hn) _) _) _)
  have hk' := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^l)).trans hu
  have hj' := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^k)).trans hk'
  have small (p a b : ℕ) (hp : 0 < p) (ha : p^a ≤ 10^21) (hb : 10^21 < p^b) : a < b := by
    by_contra! hn
    exact hb.not_ge ((Nat.pow_le_pow_right hp hn).trans ha)
  have hj := small 7 j 26 (by decide) ((Nat.le_mul_of_pos_left _ (by positivity)).trans hj') (by decide)
  have hk := small 3 k 45 (by decide) ((Nat.le_mul_of_pos_left _ (by positivity)).trans hk') (by decide)
  have hl' := small 2 l 70 (by decide) ((Nat.le_mul_of_pos_left _ (by positivity)).trans hu) (by decide)
  have a2 : row i j := checked ⟨i,hi⟩ ⟨j,hj⟩
  rw [row, start_eq] at a2
  have a3 := scan_get 3 _ (by decide) hk hk' a2
  exact good_sound hl (scan_get 2 _ (by decide) hl' hu a3)

lemma smooth_next {e : ℕ} (h : 0 < F e) : Smooth (F e) := by
  have hn : e ≠ 0 := by rintro rfl; simp [F] at h
  rw [F, if_neg hn] at h ⊢
  exact OMA.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1.smooth_prod _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma initial : ∀ e : Fin 200, e.val = 2 ∨ e.val = 3 ∨ F e.val ≤ 1 ∨ F e.val = 18 ∨
    200 ≤ F e.val ∧ F e.val ≤ 10^21 := by decide +kernel

lemma low {e : ℕ} (hs : Smooth e) (hu : e ≤ 10^21) :
    e = 2 ∨ e = 3 ∨ F e ≤ 1 ∨ F (F e) = 0 := by
  by_cases hl : 200 ≤ e
  · exact Or.inr (Or.inr (Or.inl (by rw [bounded_zero hl hs hu]; decide)))
  have hit := initial ⟨e,by omega⟩
  change e = 2 ∨ e = 3 ∨ F e ≤ 1 ∨ F e = 18 ∨ 200 ≤ F e ∧ F e ≤ 10^21 at hit
  rcases hit with h | h | h | h | ⟨hb,hc⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (by rw [h]; decide +kernel)))
  · exact .inr (.inr (.inr (bounded_zero hb (smooth_next (by omega)) hc)))
end SixLimit

theorem OMA.solution : OMA.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro e hs he
  exact SixLimit.low hs he

