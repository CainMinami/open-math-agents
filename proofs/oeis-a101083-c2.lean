import OMAStatements.S_oeis_a101083_c2
import Mathlib

namespace PfA101083
open OMA.S_oeis_a101083_c2

theorem prod_ne (n k : ℕ) (hn : 1 ≤ n) : ∏ i ∈ Finset.Icc 1 k, (n + i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by omega

theorem core (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hL : lcmTo (k - 1) ≤ n) : k ≤ omegaProd n k := by
  by_contra hlt
  push Not at hlt
  unfold omegaProd at hlt
  set P := (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors with hP
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, by simp [hk]⟩
  have hmax : ∀ p : ℕ, ∃ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, (n+j).factorization p ≤ (n+i).factorization p := fun p =>
    Finset.exists_max_image _ (fun i => (n+i).factorization p) hne
  choose f hf1 hf2 using hmax
  have hc : (P.image f).card < (Finset.Icc 1 k).card := by
    rw [Nat.card_Icc]; exact lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨i, hi, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hdvd : n + i ∣ lcmTo (k-1) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp he
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp
    have hpP : p ∈ P := by
      rw [hP, Nat.mem_primeFactors]
      exact ⟨hp, ((dvd_pow_self p h0.ne').trans he).trans (Finset.dvd_prod_of_mem _ hi), prod_ne n k hn⟩
    have hfi : f p ≠ i := fun h => hni (Finset.mem_image.2 ⟨p, hpP, h⟩)
    have h1 : e ≤ (n+i).factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).1 he
    have h2 : p^e ∣ n + f p := (hp.pow_dvd_iff_le_factorization (by omega)).2 (h1.trans (hf2 p i hi))
    have a1 := Finset.mem_Icc.1 hi
    have a2 := Finset.mem_Icc.1 (hf1 p)
    have key : ∀ d : ℕ, 1 ≤ d → d ≤ k-1 → p^e ∣ d → p^e ∣ lcmTo (k-1) := fun d h3 h4 h5 =>
      h5.trans (Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h3, h4⟩))
    rcases Nat.lt_or_gt_of_ne hfi with h | h
    · refine key (i - f p) (by omega) (by omega) ?_
      have := Nat.dvd_sub he h2
      rwa [show n + i - (n + f p) = i - f p by omega] at this
    · refine key (f p - i) (by omega) (by omega) ?_
      have := Nat.dvd_sub h2 he
      rwa [show n + f p - (n + i) = f p - i by omega] at this
  have hpos : 0 < lcmTo (k-1) := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero (k-1))
  have := Nat.le_of_dvd hpos hdvd
  have := (Finset.mem_Icc.1 hi).1
  omega

theorem lcm_mono {a b : ℕ} (h : a ≤ b) : lcmTo a ≤ lcmTo b := by
  have hpos : 0 < lcmTo b := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero b)
  exact Nat.le_of_dvd hpos (Finset.lcm_mono (Finset.Icc_subset_Icc_right h))

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

theorem PL_prime : ∀ p ∈ PL, p.Prime := by
  unfold PL
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  norm_num

theorem PL_nodup : PL.Nodup := by unfold PL; decide +kernel

def hit (n k p : ℕ) : Bool := (List.range k).any fun i => Nat.beq ((n+1+i) % p) 0

def cnt (L : List ℕ) (n k : ℕ) : ℕ := (L.filter (hit n k)).length

theorem hit_iff (n k p : ℕ) (hp : p.Prime) : hit n k p = true ↔ p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  unfold hit
  rw [List.any_eq_true, Prime.dvd_finset_prod_iff hp.prime]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi := List.mem_range.1 hi
    refine ⟨i+1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [show n + (i+1) = n+1+i by ring]
    exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
  · rintro ⟨i, hi, h⟩
    have hi := Finset.mem_Icc.1 hi
    refine ⟨i-1, List.mem_range.2 (by omega), ?_⟩
    rw [show n+1+(i-1) = n + i by omega, Nat.mod_eq_zero_of_dvd h]; rfl

theorem cnt_le (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) (hn : L.Nodup) (n k : ℕ) (h1 : 1 ≤ n) : cnt L n k ≤ omegaProd n k := by
  unfold cnt omegaProd
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_filter] at hp
  exact Nat.mem_primeFactors.2 ⟨hL p hp.1, (hit_iff n k p (hL p hp.1)).1 hp.2, prod_ne n k h1⟩

theorem le_cnt (L : List ℕ) (n k N : ℕ) (h1 : 1 ≤ n) (hN : n + k < N) (hL : ∀ p < N, p.Prime → p ∈ L) : omegaProd n k ≤ cnt L n k := by
  unfold cnt omegaProd
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro p hp
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hp
  rw [List.mem_toFinset, List.mem_filter]
  refine ⟨hL p ?_ hp, (hit_iff n k p hp).2 hd⟩
  obtain ⟨i, hi, hd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hd
  have := Nat.le_of_dvd (by omega) hd
  have := Finset.mem_Icc.1 hi
  omega

def okk (n k : ℕ) : Bool := (PL.any fun p => Nat.ble (n+1) p && Nat.ble p (n+k)) || Nat.ble k (cnt PL n k)

def okAll (N k : ℕ) : Bool := (List.range N).all fun n => okk (n+1) k

theorem ok_use (N k n : ℕ) (h : okAll N k = true) (h1 : 1 ≤ n) (h2 : n ≤ N) (hf : ∀ m ∈ Finset.Icc (n + 1) (n + k), ¬ m.Prime) :
    k ≤ omegaProd n k := by
  have := List.all_eq_true.1 h (n-1) (List.mem_range.2 (by omega))
  rw [show n - 1 + 1 = n by omega, okk, Bool.or_eq_true, List.any_eq_true] at this
  rcases this with ⟨p, hp, h3⟩ | h3
  · rw [Bool.and_eq_true] at h3
    exact absurd (PL_prime p hp) (hf p (Finset.mem_Icc.2 ⟨Nat.le_of_ble_eq_true h3.1, Nat.le_of_ble_eq_true h3.2⟩))
  · exact (Nat.le_of_ble_eq_true h3).trans (cnt_le PL PL_prime PL_nodup n k h1)

theorem c7 : ∀ k < 8, okAll 60 k = true := by decide +kernel
theorem c8 : okAll 420 8 = true := by decide +kernel
theorem c9 : okAll 840 9 = true := by decide +kernel

theorem p2 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 9) (h : ∀ m ∈ Finset.Icc (n + 1) (n + k), ¬ m.Prime) : k ≤ omegaProd n k := by
  have l6 : lcmTo 6 = 60 := by decide +kernel
  have l7 : lcmTo 7 = 420 := by decide +kernel
  have l8 : lcmTo 8 = 840 := by decide +kernel
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  rcases (by omega : k < 8 ∨ k = 8 ∨ k = 9) with hk | rfl | rfl
  · rcases Nat.le_total n 60 with h1 | h1
    · exact ok_use 60 k n (c7 k hk) hn h1 h
    · exact core n k hn h0 (((lcm_mono (by omega : k - 1 ≤ 6)).trans (le_of_eq l6)).trans h1)
  · rcases Nat.le_total n 420 with h1 | h1
    · exact ok_use 420 8 n c8 hn h1 h
    · exact core n 8 hn h0 ((le_of_eq l7).trans h1)
  · rcases Nat.le_total n 840 with h1 | h1
    · exact ok_use 840 9 n c9 hn h1 h
    · exact core n 9 hn h0 ((le_of_eq l8).trans h1)

theorem primes_le (N : ℕ) : ((Finset.range (N+1)).filter Nat.Prime).card ≤ N / 2 + 1 := by
  have hsub : (Finset.range (N+1)).filter Nat.Prime ⊆ insert 2 ((Finset.Icc 1 (N/2)).image fun t => 2*t+1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rcases hp.2.eq_two_or_odd with h | h
    · simp [h]
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p/2, Finset.mem_Icc.2 ⟨?_, by omega⟩, by omega⟩)
      have := hp.2.two_le; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ _ := by
      have := Finset.card_image_le (s := Finset.Icc 1 (N/2)) (f := fun t => 2*t+1)
      rw [Nat.card_Icc] at this; omega

theorem ub (n k : ℕ) (hn : 1 ≤ n) (h : k ≤ omegaProd n k) : k ≤ n + 2 := by
  have h1 : omegaProd n k ≤ ((Finset.range (n+k+1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hd
    have := Nat.le_of_dvd (by omega) hd
    have := Finset.mem_Icc.1 hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  have := primes_le (n+k)
  omega

theorem isv (n k : ℕ) (hn : 1 ≤ n) (h : k ≤ omegaProd n k) (h' : ∀ j ≤ n + 2, j ≤ omegaProd n j → j ≤ k) : IsValue n k :=
  ⟨h, fun j hj => h' j (ub n j hn hj) hj⟩

theorem ex (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, IsValue n k ∧ Real.log n ≤ (4 + Real.log 4) * k ∧ k ≤ n + 2 := by
  have hb : ∀ j ∈ {j : ℕ | j ≤ omegaProd n j}, j ≤ n + 2 := fun j hj => ub n j hn hj
  have hne : {j : ℕ | j ≤ omegaProd n j}.Nonempty := ⟨0, Nat.zero_le _⟩
  have hg : IsValue n (sSup {j : ℕ | j ≤ omegaProd n j}) :=
    ⟨Nat.sSup_mem hne ⟨n+2, hb⟩, fun j hj => le_csSup ⟨n+2, hb⟩ hj⟩
  refine ⟨_, hg, ?_, hb _ hg.1⟩
  have hc : 0 < 4 + Real.log 4 := by have := Real.log_pos (show (1:ℝ) < 4 by norm_num); linarith
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set t := ⌊Real.log n / (4 + Real.log 4)⌋₊ with ht
  have h1 : (t:ℝ) ≤ Real.log n / (4 + Real.log 4) := Nat.floor_le (by positivity)
  have h2 : Real.log n / (4 + Real.log 4) < t + 1 := Nat.lt_floor_add_one _
  have h3 : lcmTo t ≤ n := by
    have hpos : 0 < lcmTo t := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero t)
    have a : Real.log (lcmTo t) ≤ (Real.log 4 + 4) * t := by
      have := Chebyshev.psi_le_const_mul_self (x := (t:ℝ)) (by positivity)
      rwa [Chebyshev.psi_eq_log_lcmUpto] at this
    rw [le_div_iff₀ hc] at h1
    have b : Real.log (lcmTo t) ≤ Real.log n := by linarith
    have := (Real.log_le_log_iff (by exact_mod_cast hpos) (by exact_mod_cast hn)).1 b
    exact_mod_cast this
  have h4 : t + 1 ≤ sSup {j : ℕ | j ≤ omegaProd n j} := hg.2 (core n (t+1) hn (by omega) h3)
  have h5 : ((t:ℝ) + 1) ≤ (sSup {j : ℕ | j ≤ omegaProd n j} : ℕ) := by exact_mod_cast h4
  rw [div_lt_iff₀ hc] at h2
  nlinarith

def SL : List ℕ := [2,3,5,7,11,13,17,19,23]

theorem SL_all : ∀ p < 29, p.Prime → p ∈ SL := by
  intro p hp h
  unfold SL
  interval_cases p <;> first | decide | (exfalso; revert h; norm_num)

theorem SL_prime : ∀ p ∈ SL, p.Prime := by
  unfold SL
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  norm_num

theorem val (n k : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 10) (h : k ≤ cnt SL n k) (h' : ∀ j < n + 3, j ≤ cnt SL n j → j ≤ k) : IsValue n k :=
  isv n k hn (h.trans (cnt_le SL SL_prime (by decide) n k hn)) fun j hj hj' =>
    h' j (by omega) (hj'.trans (le_cnt SL n j 29 hn (by omega) SL_all))

theorem vals : IsValue 1 2 ∧ IsValue 2 3 ∧ IsValue 3 4 ∧ IsValue 4 4 ∧ IsValue 5 3 ∧ IsValue 6 5 ∧ IsValue 7 4 ∧
      IsValue 8 6 ∧ IsValue 9 6 ∧ IsValue 10 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · exact val _ _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end PfA101083

theorem OMA.solution : type_of% @OMA.S_oeis_a101083_c2.main :=
  ⟨PfA101083.core, PfA101083.p2, PfA101083.ex, PfA101083.vals⟩
