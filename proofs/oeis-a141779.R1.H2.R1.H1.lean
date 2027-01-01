import OMAReductions.R_oeis_a141779_R1_H2_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A141779
/-
A finite certificate for the distinct-witness bound. First recover the
first thousand primes by testing coprimality with 89! above 89. Then
scan once per relevant prime p, maintaining the sum and the number d
of witnesses in the current initial segment. The exact test for the
valuation bound is a single nonzero remainder modulo p^(d+1).
-/

namespace ShiftedPrimeScan

private def sieved (m : ℕ) : Bool :=
  if m < 90 then decide m.Prime else m.gcd (Nat.factorial 89) == 1

private def tab := (List.range' 0 7920).filter sieved

private def walk (p : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | q :: qs, i, s, c =>
    let j := i+1
    let x := s+1+q
    let d := c + if (1+q)%p == 0 then 1 else 0
    (j == 5 || j == 13 || decide (x-1 < p^3) || (x-1) % (p^(d+1)) != 0) &&
      walk p qs j x d

private theorem sieve_spec {m : ℕ} (hm : m < 7920) :
    sieved m = true ↔ m.Prime := by
  unfold sieved
  split
  · simp
  · rename_i h
    rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hc
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hn
      have hle : m.minFac ≤ 89 := by
        by_contra! hbig
        have hbad : 8100 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left hbig 2
        omega
      exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).one_lt
        (Nat.minFac_dvd m) (Nat.dvd_factorial (Nat.minFac_pos m) hle) hc
    · intro hp
      rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
      omega

private theorem sieve_list (m : ℕ) (hm : m ≤ 7920) :
    (List.range m).filter sieved =
      (List.range (Nat.count Nat.Prime m)).map (Nat.nth Nat.Prime) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih (by omega), Nat.count_succ]
    by_cases h : m.Prime
    · rw [if_pos h, List.range_succ, List.map_append]
      simp [(sieve_spec (by omega : m < 7920)).mpr h, Nat.nth_count h]
    · have h' : sieved m = false := by
        exact Bool.eq_false_iff.mpr (fun he => h ((sieve_spec (by omega)).mp he))
      simp [h,h']

private theorem walk_sound (p : ℕ) (l : List ℕ) (i s c n : ℕ)
    (h : walk p l i s c = true) (hn : 0 < n) (hl : n ≤ l.length)
    (h5 : i+n ≠ 5) (h13 : i+n ≠ 13) :
    let x := s + ((l.take n).map (fun q => 1+q)).sum - 1
    let d := c + ((l.take n).map (fun q => if p ∣ 1+q then 1 else 0)).sum
    p^3 ≤ x → x % (p^(d+1)) ≠ 0 := by
  induction l generalizing i s c n with
  | nil => simp at hl; omega
  | cons q qs ih =>
    rw [walk] at h
    obtain ⟨hok,ht⟩ := Bool.and_eq_true_iff.mp h
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hok
        simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        simpa [Nat.add_assoc, Nat.dvd_iff_mod_eq_zero] using
          (show p^3 ≤ s+1+q-1 →
            (s+1+q-1) % (p^((c + if (1+q)%p == 0 then 1 else 0)+1)) ≠ 0 from by
              intro hx
              rcases hok with ((h' | h') | h') | h'
              · exact (h5 h').elim
              · exact (h13 h').elim
              · exact (not_lt_of_ge hx h').elim
              · simpa only [beq_iff_eq] using h')
      | succ n =>
        simp only [List.length_cons] at hl
        have hrec := ih _ _ _ (n+1) ht (by omega) (by omega) (by omega) (by omega)
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
          Nat.dvd_iff_mod_eq_zero, beq_iff_eq] using hrec

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem certification :
    tab.length = 1000 ∧ (tab.map (fun q => 1+q)).sum = 3683913 ∧
    ((List.range 155).filter sieved).all (fun p => walk p tab 0 0 0) = true := by
  decide +kernel

private theorem tab_sum (n : ℕ) (hn : n < 1000) (f : ℕ → ℕ) :
    ((tab.take n).map f).sum = ∑ i : Fin n, f (Nat.nth Nat.Prime i.val) := by
  have ht : tab = (List.range (Nat.count Nat.Prime 7920)).map (Nat.nth Nat.Prime) := by
    unfold tab
    rw [← List.range_eq_range']
    exact sieve_list _ le_rfl
  have hc : Nat.count Nat.Prime 7920 = 1000 := by
    have hh := certification.1
    rw [ht, List.length_map, List.length_range] at hh
    exact hh
  rw [ht, hc, ← List.map_take, List.take_range, min_eq_left hn.le, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact (Fin.sum_univ_eq_sum_range (f ∘ Nat.nth Nat.Prime) n).symm

private theorem tab_bound (n : ℕ) :
    ((tab.take n).map (fun q => 1+q)).sum ≤ 3683913 := by
  have h := certification.2.1
  conv at h =>
    lhs
    arg 1
    arg 2
    rw [← List.take_append_drop n tab]
  rw [List.map_append, List.sum_append] at h
  exact Nat.le.intro h

end ShiftedPrimeScan

open ShiftedPrimeScan Finset

theorem OMA.solution : OMA.R_oeis_a141779_R1_H2_R1.H1 := by
  intro n hn hlt h5 h13
  dsimp only
  intro p hp hx
  have hs := tab_sum n hlt (fun q => 1+q)
  have hc := tab_sum n hlt (fun q => if p ∣ 1+q then 1 else 0)
  simp only [Finset.sum_boole, Nat.cast_id] at hc
  have hsmall : p < 155 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hb := tab_bound n
    rw [hs] at hb
    omega
  have hmem : p ∈ (List.range 155).filter sieved :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hsmall, (sieve_spec (by omega)).mpr hp⟩
  have hw := List.all_eq_true.mp certification.2.2 p hmem
  have htest := walk_sound p tab 0 0 0 n hw hn
    (by rw [certification.1]; omega) (by simpa) (by simpa)
  dsimp only at htest
  rw [Nat.zero_add, Nat.zero_add, hs, hc] at htest
  have hnz := (lt_of_lt_of_le (pow_pos hp.pos 3) hx).ne'
  by_contra! hbad
  exact htest hx (Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hnz).mpr hbad))
