import OMAReductions.R_mse_2161989_R3_H2_R1_H2_R1

-- Credit: @sashaMSU
/-! A certified mediant search for the least positive Pell denominator. -/
namespace PellRecord

def search (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, c, d =>
    let A := a+c
    let B := b+d
    let t := s * B^2 + 1
    if A^2 = t then B
    else if A^2 < t then search s fuel a b A B
    else search s fuel A B c d

def run (s : ℕ) := search s 300 1 0 0 1

def prior (s : ℕ) := if s ≤ 421 then 277 else 421

def limit (s : ℕ) := if s ≤ 421 then 10^18 else 10^21

def ok (s : ℕ) : Bool :=
  decide (s.Prime ∨ s.sqrt ^ 2 = s ∨ (0 < run s ∧ run s < limit s))

def check (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check start n && ok (start+n)

lemma checked (start k : ℕ) (h : check start k = true) (s : ℕ)
    (lo : start ≤ s) (hi : s < start+k) : ok s = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show s ≤ start+k by omega) with rfl | lt
    · exact h.2
    exact ih h.1 lt

set_option maxRecDepth 8192 in
private lemma block0 : check 347 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block1 : check 379 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block2 : check 411 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block3 : check 443 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block4 : check 475 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block5 : check 507 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block6 : check 539 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block7 : check 571 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block8 : check 603 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block9 : check 635 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private lemma block10 : check 667 26 = true := by decide +kernel

lemma verified (s : ℕ) (hs : 346 < s) (ht : s ≤ 692) : ok s = true := by
  by_cases h0 : s < 379
  · exact checked _ _ block0 s (by omega) h0
  by_cases h1 : s < 411
  · exact checked _ _ block1 s (by omega) h1
  by_cases h2 : s < 443
  · exact checked _ _ block2 s (by omega) h2
  by_cases h3 : s < 475
  · exact checked _ _ block3 s (by omega) h3
  by_cases h4 : s < 507
  · exact checked _ _ block4 s (by omega) h4
  by_cases h5 : s < 539
  · exact checked _ _ block5 s (by omega) h5
  by_cases h6 : s < 571
  · exact checked _ _ block6 s (by omega) h6
  by_cases h7 : s < 603
  · exact checked _ _ block7 s (by omega) h7
  by_cases h8 : s < 635
  · exact checked _ _ block8 s (by omega) h8
  by_cases h9 : s < 667
  · exact checked _ _ block9 s (by omega) h9
  exact checked _ _ block10 s (by omega) (by omega)

open OMA.S_mse_2161989

-- Neighboring fractions a/b and c/d enclose x/y. Their determinant is one,
-- so y is a positive integral combination of b and d.
lemma least {s x y : ℕ} (sol : x^2 = s*y^2+1)
    (fuel a b c d : ℕ) (det : a*d = b*c+1) (up : x*b < y*a) (lo : y*c < x*d) :
    search s fuel a b c d ≤ y := by
  induction fuel generalizing a b c d with
  | zero => simp [search]
  | succ k ih =>
    have h : b + d ≤ y := by
      have l := Nat.mul_le_mul_left b (Nat.succ_le_of_lt lo)
      have u := Nat.mul_le_mul_left d (Nat.succ_le_of_lt up)
      have z := congrArg (y * ·) det
      linarith only [l, u, z]
    rw [search]
    split
    · exact h
    split
    · next e =>
        refine ih a b (a+c) (b+d) (by linarith) up ?_
        apply lt_of_pow_lt_pow_left₀ 2 (by omega)
        rw [mul_pow, mul_pow, sol]
        have e' : (a+c)^2 ≤ s*(b+d)^2 := by omega
        have hd : 0 < d := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lo)
        linarith only [Nat.mul_le_mul_left (y^2) e',
          pow_pos (show 0 < b+d by omega) 2]
    · next ne e =>
        refine ih (a+c) (b+d) c d (by linarith) ?_ lo
        apply lt_of_pow_lt_pow_left₀ 2 (by omega)
        rw [mul_pow, mul_pow, sol]
        have e' : s*(b+d)^2 + 1 < (a+c)^2 := by omega
        have hy : 0 < y := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt up)
        linarith only [Nat.mul_lt_mul_of_pos_left e' (pow_pos hy 2),
          Nat.pow_le_pow_left h 2]

lemma found (s fuel a b c d : ℕ) (h : 0 < search s fuel a b c d) :
    IsSquare (s * (search s fuel a b c d)^2 + 1) := by
  induction fuel generalizing a b c d with
  | zero => simp [search] at h
  | succ k ih =>
    revert h
    rw [search]
    split
    · next he => exact fun _ => ⟨a+c, by rw [← sq, he]⟩
    split <;> exact ih _ _ _ _

lemma exact_run (s : ℕ) (hs : 0 < run s) : f s = run s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hs, found s 300 1 0 0 1 hs⟩, ?_⟩
  rintro y ⟨hy, x, hx⟩
  rw [← sq] at hx
  have hx' : 0 < x := by nlinarith
  exact least hx.symm 300 1 0 0 1 rfl (by simpa) (by simpa)

end PellRecord
open PellRecord OMA.S_mse_2161989

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_mse_2161989_R3_H2_R1_H2_R1.H1 := by
  intro s hs ht hp hsq _
  have e := verified s hs ht
  rw [ok, decide_eq_true_eq] at e
  have ns : s.sqrt ^ 2 ≠ s := fun h => hsq ⟨s.sqrt, by rw [← sq, h]⟩
  obtain ⟨pos, lt⟩ := (e.resolve_left hp).resolve_left ns
  have high : limit s ≤ run (prior s) := by
    unfold limit prior
    split <;> decide +kernel
  replace lt := lt.trans_le high
  refine ⟨prior s, ?_, ?_, ?_⟩
  · unfold prior
    split <;> norm_num
  · unfold prior
    split <;> omega
  · rwa [exact_run s pos, exact_run _ (pos.trans lt)]
