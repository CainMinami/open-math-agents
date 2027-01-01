import OMAReductions.R_mo_80550_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @mikkolaaks0
-- Source: https://mathoverflow.net/questions/80550
-- This extends my landmark method in #415934.

-- A landmark prime p certifies every Y in [p, p + gap).
-- Below 177² one gcd with 176! tests all possible small divisors.
-- This combines the landmark argument of A058188 with the factorial
-- test used for A238645 and A232465 (PR #401642).
private lemma landmarkPrime {p : ℕ} (lo : 176 < p) (hi : p < 177 * 177)
    (cop : Nat.Coprime p (Nat.factorial 176)) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hs dvd
  have bound : p.sqrt < 177 := Nat.sqrt_lt.mpr hi
  have h := Nat.eq_one_of_dvd_coprimes cop dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

-- The next uncovered integer is start. The check neither enumerates all
-- primes nor assumes that the supplied list contains consecutive primes.
private def covers (gap stop start : ℕ) (ps : List ℕ) : Bool :=
  match ps with
  | [] => decide (stop ≤ start)
  | p :: rest =>
    decide (p ≤ start ∧ 176 < p ∧ p < 177 * 177 ∧ Nat.Coprime p (Nat.factorial 176)) &&
      covers gap stop (p + gap) rest

private lemma span (Y gap stop : ℕ) (hi : Y < stop) (ps : List ℕ)
    (start : ℕ) (lo : start ≤ Y) (cert : covers gap stop start ps = true) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ Y - p < gap := by
  induction ps generalizing start with
  | nil => simp only [covers, decide_eq_true_eq] at cert; omega
  | cons p rest ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at cert
    obtain ⟨⟨hs, a, b, cop⟩, tail⟩ := cert
    by_cases h : p + gap ≤ Y
    · exact ih (p + gap) h tail
    · exact ⟨p, landmarkPrime a b cop, hs.trans lo, by omega⟩

private lemma sharpAt (Y gap : ℕ) (lo : 176 + gap ≤ Y)
    (cert : ∀ i : Fin gap, ¬ Nat.Coprime (Y - i.val) (Nat.factorial 176)) :
    ∀ p : ℕ, p.Prime → p ≤ Y → gap ≤ Y - p := by
  intro p hp le
  by_contra! h
  have bad : ¬ Nat.Coprime (Y - (Y - p)) (Nat.factorial 176) := cert ⟨Y - p, h⟩
  rw [Nat.sub_sub_self le] at bad
  exact bad (hp.coprime_factorial_of_lt (by omega))

-- The two best strict bounds already have witnesses below 21200.
-- The second one continues to hold throughout the rest of its tier.
private theorem windows :
    (∀ Y : ℕ, 10600 ≤ Y → Y < 31000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ Y - p < if Y < 11000 then 32 else 52) ∧
    (∀ p : ℕ, p.Prime → p ≤ 10830 → 31 ≤ 10830 - p) ∧
    (∀ p : ℕ, p.Prime → p ≤ 19660 → 51 ≤ 19660 - p) := by
  refine ⟨?_, sharpAt 10830 31 (by decide) (by decide +kernel),
    sharpAt 19660 51 (by decide) (by decide +kernel)⟩
  intro Y lo hi
  by_cases h : Y < 11000
  · rw [if_pos h]
    exact span Y 32 11000 h
      [10597,10627,10657,10687,10711,10739,10771,10799,10831,10861,10891,10909,10939,10957,
       10987]
      10600 lo (by decide +kernel)
  rw [if_neg h]
  by_cases h1 : Y < 16059
  · exact span Y 52 16059 h1
      [10993,11027,11071,11119,11171,11213,11261,11311,11353,11399,11447,11497,11549,11597,
       11633,11681,11731,11783,11833,11867,11909,11959,12011,12049,12101,12149,12197,12241,
       12289,12329,12379,12421,12473,12517,12569,12619,12671,12721,12763,12809,12853,12899,
       12941,12983,13033,13063,13109,13159,13187,13229,13267,13313,13339,13381,13421,13469,
       13513,13553,13597,13649,13697,13729,13781,13831,13883,13933,13967,14011,14057,14107,
       14159,14207,14251,14303,14347,14389,14437,14489,14537,14563,14593,14639,14683,14731,
       14783,14831,14879,14929,14969,15017,15061,15107,15149,15199,15241,15289,15331,15383,
       15427,15473,15511,15559,15607,15649,15683,15733,15773,15823,15859,15907,15959,16007]
      11000 (by omega) (by decide +kernel)
  by_cases h2 : Y < 21083
  · exact span Y 52 21083 h2
      [16057,16103,16141,16193,16231,16273,16319,16369,16421,16453,16493,16529,16573,16619,
       16661,16703,16747,16787,16831,16883,16931,16981,17033,17077,17123,17167,17209,17257,
       17299,17351,17401,17449,17497,17539,17581,17627,17669,17713,17761,17807,17851,17903,
       17939,17989,18041,18089,18133,18181,18233,18269,18313,18353,18401,18451,18503,18553,
       18593,18637,18679,18731,18773,18803,18839,18869,18919,18959,19009,19051,19087,19139,
       19183,19231,19273,19319,19333,19381,19433,19483,19531,19583,19609,19661,19709,19759,
       19801,19853,19891,19937,19979,20029,20071,20123,20173,20219,20269,20297,20347,20399,
       20443,20483,20533,20563,20611,20663,20707,20759,20809,20857,20903,20947,20983,21031]
      16059 (by omega) (by decide +kernel)
  by_cases h3 : Y < 26033
  · exact span Y 52 26033 h3
      [21067,21107,21157,21193,21227,21277,21323,21347,21397,21433,21481,21529,21577,21617,
       21661,21713,21757,21803,21851,21893,21943,21991,22039,22091,22133,22171,22193,22229,
       22279,22307,22349,22397,22447,22483,22531,22573,22621,22669,22721,22769,22817,22861,
       22907,22943,22993,23041,23087,23131,23173,23209,23251,23297,23339,23371,23417,23459,
       23509,23561,23609,23633,23677,23719,23767,23819,23869,23917,23957,24007,24049,24097,
       24137,24181,24229,24281,24329,24379,24421,24473,24517,24551,24593,24631,24683,24733,
       24781,24821,24859,24907,24953,24989,25037,25087,25127,25171,25219,25261,25309,25357,
       25409,25457,25471,25523,25561,25609,25657,25703,25747,25799,25849,25889,25939,25981]
      21083 (by omega) (by decide +kernel)
  exact span Y 52 31000 hi
    [26029,26053,26099,26141,26189,26237,26267,26317,26357,26407,26459,26501,26539,26591,
     26641,26693,26737,26783,26833,26881,26927,26959,27011,27061,27109,27143,27191,27241,
     27283,27329,27367,27409,27457,27509,27551,27583,27631,27673,27701,27751,27803,27851,
     27901,27953,28001,28051,28099,28151,28201,28229,28279,28319,28351,28403,28447,28499,
     28549,28597,28649,28697,28729,28771,28817,28867,28909,28961,29009,29059,29101,29153,
     29201,29251,29303,29347,29399,29443,29483,29531,29581,29633,29683,29723,29761,29803,
     29851,29881,29927,29959,30011,30059,30109,30161,30211,30259,30307,30347,30391,30431,
     30469,30517,30559,30593,30643,30689,30727,30773,30817,30869,30911,30949]
    26033 (by omega) (by decide +kernel)

theorem OMA.solution : OMA.R_mo_80550_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro Y lo hi _
  have mid : Y < 31000 := by omega
  obtain ⟨p, hp, le, gap⟩ := windows.1 Y (by omega) mid
  refine ⟨p, hp, le, ?_⟩
  by_cases h : Y < 11000
  · rw [if_pos h] at gap ⊢
    omega
  · simpa only [if_neg h, if_pos mid] using gap
