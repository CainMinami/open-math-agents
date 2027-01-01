import OMAReductions.R_oeis_a236966_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! In this interval the conditions leave seven values of q, the safe primes
1307, 1319, 1487, 1823, 1907, 2063, 2099 (that q % 7 is none of 1, 2, 4 is
checked in the same finite list). For these we use the primes p = 5, 7, 11,
5, 5, 7, 13: Euler's criterion, verified by a modular computation, shows
(2^p - 1) ^ ((q-1)/2) = -1 mod q, so 2^p - 1 is a nonsquare modulo q. -/

namespace Aux

def L : ℕ := 30414093201713378043612608166064768844377641568960512000000000000

lemma L_eq : L = Nat.factorial 50 := by decide

def isP (x : ℕ) : Bool :=
  if x ≤ 50 then decide x.Prime else x.gcd L == 1

lemma isP_iff {x : ℕ} (hx : x < 2500) : isP x = true ↔ x.Prime := by
  unfold isP
  by_cases h1 : x ≤ 50
  · rw [if_pos h1]
    exact decide_eq_true_iff
  · rw [if_neg h1]
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hpos : 0 < x := by omega
      have hs := Nat.minFac_sq_le_self hpos hn
      have hprime : Nat.Prime x.minFac := Nat.minFac_prime (by omega : x ≠ 1)
      have hl : x.minFac ≤ 50 := by nlinarith
      have hdL : x.minFac ∣ L := by
        rw [L_eq]
        exact Nat.dvd_factorial (Nat.minFac_pos x) hl
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdL
      rw [hc] at hd
      exact hprime.ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact hpr.coprime_iff_not_dvd.mpr
        (fun hd => absurd (hpr.dvd_factorial.mp (by rwa [L_eq] at hd)) (by omega))

def isSafe (x : ℕ) : Bool :=
  decide (1200 < x ∧ x ≤ 2400) && isP x && isP ((x - 1) / 2) &&
    decide (x % 7 ≠ 1) && decide (x % 7 ≠ 2) && decide (x % 7 ≠ 4)

def okQ (x : ℕ) : Bool :=
  !(isSafe x) || decide (x ∈ [1307, 1319, 1487, 1823, 1907, 2063, 2099])

lemma list_check : (List.range 1201).all (fun i => okQ (1200 + i)) = true := by decide +kernel

lemma not_square_of_pow (q : ℕ) [Fact q.Prime] (x : ZMod q) (hq2 : 2 < q)
    (h : x ^ ((q - 1) / 2) = -1) : ¬ IsSquare x := by
  rintro ⟨y, rfl⟩
  have hqodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : Nat.Prime q) with h2 | h2
    · omega
    · exact h2
  have hodd : 2 * ((q - 1) / 2) = q - 1 := by omega
  have h1 : y ^ (q - 1) = -1 := by
    rw [← hodd, pow_mul]
    simpa [sq] using h
  have hy : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : q - 1 ≠ 0)] at h1
    have hcontra : ((1 : ℕ) : ZMod q) = 0 := by
      have := congrArg (fun z : ZMod q => z + 1) h1
      simpa using this
    have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hcontra
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hfer : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy
  rw [hfer] at h1
  have hcontra : ((2 : ℕ) : ZMod q) = 0 := by
    have h2 : (1 : ZMod q) + 1 = 0 := by
      have := congrArg (fun z : ZMod q => z + 1) h1
      simpa using this
    have h3 : ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by
      push_cast
      ring
    rw [h3]
    exact h2
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hcontra
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma key (q a : ℕ) [Fact q.Prime] (hq2 : 2 < q)
    (hmod : (a ^ ((q - 1) / 2)) % q = q - 1) : ¬ IsSquare ((a : ZMod q)) := by
  apply not_square_of_pow q _ hq2
  calc ((a : ℕ) : ZMod q) ^ ((q - 1) / 2)
      = (((a ^ ((q - 1) / 2) : ℕ)) : ZMod q) := by rw [Nat.cast_pow]
    _ = ((q - 1 : ℕ) : ZMod q) := by
          rw [← ZMod.natCast_mod (a ^ ((q - 1) / 2)) q, hmod]
    _ = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self]
          simp

end Aux

theorem OMA.solution :
    OMA.R_oeis_a236966_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r hlo hhi hqp hrp hqr hq7 h71 h72 h74
  have hsafe : Aux.isSafe q = true := by
    simp only [Aux.isSafe, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, h71⟩, h72⟩, h74⟩
    · omega
    · exact (Aux.isP_iff (by omega)).mpr hqp
    · exact (Aux.isP_iff (by omega)).mpr (by rw [show (q - 1) / 2 = r by omega]; exact hrp)
  have hi : q - 1200 < 1201 := by omega
  have hstep := List.all_eq_true.mp Aux.list_check (q - 1200) (List.mem_range.mpr hi)
  have h1200 : 1200 + (q - 1200) = q := by omega
  rw [h1200] at hstep
  simp only [Aux.okQ] at hstep
  have hfalse : (!(Aux.isSafe q)) = false := by rw [hsafe]; rfl
  rw [hfalse] at hstep
  simp only [Bool.false_or] at hstep
  have hmem : q ∈ [1307, 1319, 1487, 1823, 1907, 2063, 2099] := of_decide_eq_true hstep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · haveI : Fact (Nat.Prime 1307) := ⟨by norm_num⟩
    exact ⟨5, by norm_num, by norm_num, Aux.key 1307 31 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 1319) := ⟨by norm_num⟩
    exact ⟨7, by norm_num, by norm_num, Aux.key 1319 127 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 1487) := ⟨by norm_num⟩
    exact ⟨11, by norm_num, by norm_num, Aux.key 1487 2047 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 1823) := ⟨by norm_num⟩
    exact ⟨5, by norm_num, by norm_num, Aux.key 1823 31 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 1907) := ⟨by norm_num⟩
    exact ⟨5, by norm_num, by norm_num, Aux.key 1907 31 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 2063) := ⟨by norm_num⟩
    exact ⟨7, by norm_num, by norm_num, Aux.key 2063 127 (by norm_num) (by decide +kernel)⟩
  · haveI : Fact (Nat.Prime 2099) := ⟨by norm_num⟩
    exact ⟨13, by norm_num, by norm_num, Aux.key 2099 8191 (by norm_num) (by decide +kernel)⟩
