import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace Lengths900

def windows : List (ℕ × ℕ) :=
  [(303,111), (306,112), (308,113), (315,115), (320,116), (323,118), (326,119),
      (329,120), (336,122), (338,123), (341,124), (345,125), (350,126), (354,127),
      (359,128), (363,129), (366,130), (369,131), (371,132), (375,133), (378,134),
      (380,135), (384,136), (386,137), (393,138), (398,139), (404,140), (410,142),
      (413,144), (419,146), (426,147), (428,148), (431,150), (438,151), (440,152),
      (443,154), (451,155)]

/-- Integers in (44, 2024] with no divisor in [2,44] are prime. -/
def lowerCount : ℕ → ℕ
  | 0 => 14
  | n + 1 => lowerCount n + if Nat.gcd (44+n+1) (Nat.factorial 44) = 1 then 1 else 0

lemma lower (n : ℕ) (hn : 44+n ≤ 2024) : lowerCount n ≤ Nat.primeCounting (44+n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : Nat.primeCounting (44+n+1) = Nat.primeCounting (44+n) +
        if Nat.Prime (44+n+1) then 1 else 0 := Nat.count_succ Nat.Prime (44+n+1)
    rw [← Nat.add_assoc, h, lowerCount]
    apply Nat.add_le_add (ih (by omega))
    split_ifs with hg hp
    · exact le_rfl
    · have hf := Nat.minFac_prime (n := 44+n+1) (by omega)
      have hs := Nat.minFac_sq_le_self (by omega) hp
      have hle : Nat.minFac (44+n+1) ≤ 44 := by
        by_contra! ht
        have := Nat.pow_le_pow_left (show 45 ≤ Nat.minFac (44+n+1) by omega) 2
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd _) (hf.dvd_factorial.mpr hle)
      rw [hg] at hd
      exact (hf.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    all_goals exact Nat.zero_le _

def low (w : ℕ) := if w ≤ 44 then Nat.primeCounting w else lowerCount (w-44)

lemma low_le (w : ℕ) (hw : w ≤ 900) : low w ≤ Nat.primeCounting w := by
  unfold low
  split
  · exact le_rfl
  · have h := lower (w-44) (by omega)
    rw [show 44+(w-44) = w by omega] at h
    exact h

lemma prime_of_gcd (w : ℕ) (hl : 600 < w) (hw : w ≤ 901)
    (hg : Nat.gcd w (Nat.factorial 44) = 1) : Nat.Prime w := by
  by_contra hp
  have hf := Nat.minFac_prime (n := w) (by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have hle : Nat.minFac w ≤ 44 := by
    by_contra! ht
    have := Nat.pow_le_pow_left (show 45 ≤ Nat.minFac w by omega) 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd w) (hf.dvd_factorial.mpr hle)
  rw [hg] at hd
  exact hf.ne_one (Nat.eq_one_of_dvd_one hd)

def check (n : ℕ) := decide (n%2 ≠ 0 ∨ Nat.gcd (n+1) (Nat.factorial 44) = 1) ||
  windows.any (fun z => decide (n+1 < 2*z.1 ∧ z.2 ≤ low n + 1))

lemma checks (a b w : ℕ) (h : (List.range' a b).all check = true)
    (hl : a ≤ w) (hr : w < a+b) : check w = true := by
  apply List.all_eq_true.mp h
  simpa only [List.mem_range'_1] using And.intro hl hr

set_option maxRecDepth 5000 in
private def batch601 : PLift ((List.range' 601 75).all check = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
private def batch676 : PLift ((List.range' 676 75).all check = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
private def batch751 : PLift ((List.range' 751 75).all check = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
private def batch826 : PLift ((List.range' 826 75).all check = true) :=
  ⟨by decide +kernel⟩

lemma select (w : ℕ) (hl : 600 < w) (hw : w ≤ 900)
    (hev : w%2 = 0) (hcomp : ¬ Nat.Prime (w+1)) :
    ∃ p ∈ windows, w+1 < 2*p.1 ∧ p.2 ≤ Nat.primeCounting w + 1 := by
  have h' : check w = true := by
    by_cases h601 : w < 676
    · exact checks 601 75 w batch601.down (by omega) h601
    by_cases h676 : w < 751
    · exact checks 676 75 w batch676.down (by omega) h676
    by_cases h751 : w < 826
    · exact checks 751 75 w batch751.down (by omega) h751
    exact checks 826 75 w batch826.down (by omega) (by omega)
  rw [check, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h'
  rcases h' with h'|⟨p,hp,hc⟩
  · exact False.elim (h'.elim (by omega) (fun h => hcomp (prime_of_gcd (w+1) (by omega) (by omega) h)))
  rw [decide_eq_true_eq] at hc
  exact ⟨p, hp, hc.1, hc.2.trans (Nat.add_le_add (low_le w hw) (Nat.le_refl 1))⟩


end Lengths900

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := Lengths900.select

