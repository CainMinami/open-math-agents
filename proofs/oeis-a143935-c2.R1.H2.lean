import OMAReductions.R_oeis_a143935_c2_R1

/-! Consecutive prime witnesses for @thatoneguy006's formulation. -/
open Real Finset

theorem OMA.solution : OMA.R_oeis_a143935_c2_R1.H2 := by
  classical
  intro n k hn hk miss
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hex : ∃ q : ℕ, q.Prime ∧ ((n:ℝ)+1)^k < q := by
    obtain ⟨m, hm⟩ := exists_nat_gt (((n:ℝ)+1)^k)
    obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes m
    exact ⟨q,hp,hm.trans_le (by exact_mod_cast hq)⟩
  let q := Nat.find hex
  obtain ⟨hq,high⟩ := Nat.find_spec hex
  change ((n:ℝ)+1)^k < q at high
  have h2 : 2 < q := by
    have h := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ)+1) hk
    rw [rpow_one] at h
    exact_mod_cast (show (2:ℝ) < q by linarith)
  let S := (range q).filter Nat.Prime
  have hs : S.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr h2,Nat.prime_two⟩⟩
  let p := S.max' hs
  obtain ⟨hmem,hp⟩ := mem_filter.mp (S.max'_mem hs)
  have hpq : p < q := mem_range.mp hmem
  have small : (p:ℝ) ≤ ((n:ℝ)+1)^k :=
    le_of_not_gt fun h => Nat.find_min hex hpq ⟨hp,h⟩
  have low : (p:ℝ) < (n:ℝ)^k :=
    lt_of_not_ge fun h => miss ⟨p,hp,h,small⟩
  refine ⟨p,q,hp,hq,hpq,?_,high,?_⟩
  · intro r hr hr' hpr
    exact hr.not_ge (le_max' S r (mem_filter.mpr ⟨mem_range.mpr hr',hpr⟩))
  · have l := log_lt_log (by exact_mod_cast hp.pos) low
    have u := log_lt_log (by positivity) high
    rw [log_rpow (by positivity)] at l u
    have a := log_pos hn'
    have b := log_pos (by linarith : 1 < (n:ℝ)+1)
    have c := log_pos (by exact_mod_cast (show 1 < q by omega) : 1 < (q:ℝ))
    rw [div_lt_div_iff₀ c b]
    calc
      _ < k * log n * log ((n:ℝ)+1) := mul_lt_mul_of_pos_right l b
      _ = log n * (k * log ((n:ℝ)+1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left u a


