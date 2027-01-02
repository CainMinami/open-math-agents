import OMAReductions.R_oeis_a237453_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a237453.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237453.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou with OpenAI Codex
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → ∃ p : ℕ, p.Prime ∧     (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧       (p * n + Nat.primeCounting p).Prime

-- Source: https://oeis.org/A237453 (Zhi-Wei Sun)
-- Credit: @AmbiguousBazooka for the packed tables and factorial test on 301–600
-- Source: https://lefttosolve.com/r/178273#proofs/oeis-a237453.R1.H3.R1.H2.R1.H1.lean

namespace A237453Interval

-- π(m)を8ビットずつ、601+iに対する素数を9ビットずつ格納する。
private def piPacked : ℕ :=
  0x3d3c3c3b3b3b3b3a3a3a3a3a3a3939383838383838373737373737363636363636353535353535353535353434333333333333323232323131303030302f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2d2d2c2c2c2c2b2b2a2a2a2a2a2a2a2a2a2a29292828282828282727272727272626262625252525252524242424242423232222222222222222222221212020202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a0909090909090808080807070606060605050404040403030202010000

private def witsPacked : ℕ :=
  0x880816030101c040317808043d010d4760202894160d0280c04030580816020f9640402029ac04250580c0a130881c1613028080403368342e0301094040d058082247010340a030100c0402058ac0a030583416020280c16023f80804070580c0a470283404034e80c04250580912020280cc2b50281c2e4f0f87476020289476032180c0a25010340a350101cfe032180804030100c0a020100c220d0281c5265010080a2b088343e020b81c0a030100816020100c160d1d8ac043d088080a030880c040d0b9940a075f8092a351481c0402248ac3f070100c16020280c1602028080407010340a020883476020280c04031487492070280c22251780804253084d66030b80c04021d93c0a251480c0a070101c16020581c040d0580c0a030111e360d028080407010080a020281c040302874220305808c207028341603028082e03058082e030881c3e020280c0a070100c0a030280c04020280822830100c7603028f486130b80852030104c0a020281c04030b81c040d1480c5e020100c22250284c0425058340a020100c04130b80c220d218d476470b81c0402058080a07010740a03148f4da130b80c040d0880c0a020f91c04020580c0403010080a130100c04030581d4e0336808fe0202894da02028089207088081603010940459028080a0308a5c0a020291c160202b940a030f8082e4f0881c22020580c0403010081602010341603058080a8b08894ce020291c0402028080a07218080a030101c0402178082e030584c0a4f0100c1613218082e0d0880c16030289404030580c0407058080a1d0100cfe0d1d80c0a4f2984c86830280c1603028080a0d0100816030883476020580804030104c2e020100c3e020280804030580c2e030281c3e02178d42e030100c92130f81c04130280804470580876130100c04130280c5e07

private def piAt (m : ℕ) : ℕ := (piPacked >>> (8 * m)) &&& 255

private def witAt (i : ℕ) : ℕ := (witsPacked >>> (9 * i)) &&& 511

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

private def piStepCheck (m : ℕ) : Bool :=
  if m < 283 then
    decide (piAt (m + 1) = piAt m + if (m + 1).Prime then 1 else 0)
  else true

private theorem piStepCheck_ok : allRange piStepCheck 9 0 = true := by
  decide +kernel

private theorem primeCounting_eq_piAt :
    ∀ m : ℕ, m ≤ 283 → Nat.primeCounting m = piAt m := by
  intro m
  induction m with
  | zero =>
    intro _
    decide
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := allRange_spec piStepCheck 9 0 m (by omega) (by omega) piStepCheck_ok
    simp only [piStepCheck, show m < 283 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) = _
    rw [hprev, hstep]

private def fact517 : ℕ := Nat.factorial 517

private theorem prime_of_gcd_fact517 {v : ℕ} (hlo : 517 < v) (hhi : v ≤ 266647)
    (hg : Nat.gcd v fact517 = 1) : v.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
  intro d hd hs hv
  have hsq : v.sqrt < 518 := Nat.sqrt_lt.mpr (by omega)
  have hdiv := Nat.dvd_gcd hv (Nat.dvd_factorial (by omega) (by omega : d ≤ 517))
  rw [show Nat.factorial 517 = fact517 from rfl, hg, Nat.dvd_one] at hdiv
  omega

private def witCheck (F i : ℕ) : Bool :=
  if i < 600 then
    let n := 601 + i
    let p := witAt i
    let v := p * n + piAt p
    decide (p ≤ 283 ∧ p.Prime ∧ p ^ 2 < 98 * n ∧ 517 < v ∧ v ≤ 266647 ∧ Nat.gcd v F = 1)
  else true

private theorem witCheck_ok : allRange (witCheck fact517) 10 0 = true := by
  decide +kernel

-- 整数の範囲で判定した p² < 98n に 7 < log(5n) を組み合わせる。
private theorem witness_bound {n p : ℕ} (hn : 600 < n) (hp : p ^ 2 < 98 * n) :
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) := by
  have hlow : (601 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 601 ≤ n by omega)
  have hlog : (7 : ℝ) < Real.log (5 * (n : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 7 < (3 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hp' : (p : ℝ) ^ 2 < 98 * (n : ℝ) := by exact_mod_cast hp
  have hsq : (p : ℝ) / 7 < Real.sqrt (2 * (n : ℝ)) := by
    have h : ((p : ℝ) / 7) ^ 2 < 2 * (n : ℝ) := by linarith
    have hs := Real.sqrt_lt_sqrt (by positivity) h
    rwa [Real.sqrt_sq (by positivity)] at hs
  exact lt_trans (by linarith : (p : ℝ) < Real.sqrt (2 * (n : ℝ)) * 7)
    (mul_lt_mul_of_pos_left hlog (Real.sqrt_pos.2 (by linarith)))

end A237453Interval

open A237453Interval in
theorem OMA.solution : OMA.R_oeis_a237453_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hok := allRange_spec (witCheck fact517) 10 0 (n - 601) (by omega) (by omega) witCheck_ok
  simp only [witCheck, show n - 601 < 600 by omega, ↓reduceIte, decide_eq_true_eq] at hok
  rw [show 601 + (n - 601) = n by omega] at hok
  obtain ⟨hple, hpp, hbound, hvlo, hvhi, hgcd⟩ := hok
  refine ⟨witAt (n - 601), hpp, witness_bound hlo hbound, ?_⟩
  rw [primeCounting_eq_piAt _ hple]
  exact prime_of_gcd_fact517 hvlo hvhi hgcd
