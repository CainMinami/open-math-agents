import OMAReductions.R_oeis_a092937_c2_R1_H3_R1_H3_R1
import Mathlib

/-!
# A harmonic bound for the most populated bin

The complete-gap estimate is reused from the proof of
oeis-a092937-c2.R1.H3.R1.H1. For a short gap d, at least (d+1)/4
observations accrue per occurrence. Summation gives the harmonic loss
in the lower bound needed here.
-/

namespace WideBins

open Filter Finset

def starts (n d : ℕ) : Finset ℕ :=
  (Icc 3 (10^n)).filter fun p : ℕ =>
    p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Ioo p (p+d), ¬ q.Prime

def W (n d : ℕ) : ℕ :=
  ∑ p ∈ starts n d, min (d / 2) ((10^n + 1 - p) / 2)

lemma exp_big {n : ℕ} (hn : 4 ≤ n) : 400 * n ≤ 10 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

lemma primes_many {n : ℕ} (hn : 4 ≤ n) :
    3*10^n + 200*n ≤ 100*n*Nat.primeCounting (10^n) := by
  have hbig : 400 * (n:ℝ) ≤ 10 ^ n := by exact_mod_cast exp_big hn
  have h1 : 1 < (10:ℝ)^n := by
    have : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have h := Chebyshev.pi_ge (10^n)
  push_cast at h
  have h' := (div_le_iff₀ (Real.log_pos h1)).mp h
  have hlog : Real.log ((10:ℝ)^n + 1) ≤ (n+1:ℝ)*9 := by
    calc
      _ ≤ Real.log (10^(n+1) : ℝ) :=
        Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = (n+1:ℝ)*Real.log 10 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]) (by positivity)
  rw [Real.log_pow] at h'
  have ht : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (10^n)))
  have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show (0:ℝ) ≤ 10^n by positivity)
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have res : 3*(10:ℝ)^n + 200*n ≤ 100*n*Nat.primeCounting (10^n) := by
    linarith
  exact_mod_cast res

noncomputable def gap (p : ℕ) := sInf {q : ℕ | p < q ∧ q.Prime} - p

lemma next_spec (p : ℕ) : 0 < gap p ∧ (p+gap p).Prime ∧
    ∀ q : ℕ, p < q → q.Prime → p+gap p ≤ q := by
  let S := {q : ℕ | p < q ∧ q.Prime}
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (p+1)
  have h : p < sInf S ∧ (sInf S).Prime := Nat.sInf_mem (show S.Nonempty from ⟨q,hq,hp⟩)
  have e : p+gap p = sInf S := Nat.add_sub_of_le h.1.le
  rw [e]
  exact ⟨by omega,h.2,fun a ha pa => Nat.sInf_le (show a ∈ S from ⟨ha,pa⟩)⟩

noncomputable def complete (n : ℕ) :=
  (Nat.primesLE (10^n)).filter fun p => 3 ≤ p ∧ p+gap p ≤ 10^n

lemma complete_many {n : ℕ} (hn : 4 ≤ n) : 3*10^n ≤ 100*n*(complete n).card := by
  let s := Nat.primesLE (10^n)
  have ne : s.Nonempty := ⟨2,Nat.mem_primesLE.mpr ⟨by have := exp_big hn; omega,Nat.prime_two⟩⟩
  have sub : s ⊆ insert 2 (insert (s.max' ne) (complete n)) := by
    intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    by_cases h2 : p = 2
    · exact mem_insert.mpr (.inl h2)
    by_cases he : p = s.max' ne
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl he)))
    have hl : p < s.max' ne := lt_of_le_of_ne (le_max' s p hp) he
    have hm := Nat.mem_primesLE.mp (max'_mem s ne)
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr
      ⟨hp,by have := hprime.two_le; omega,((next_spec p).2.2 _ hl hm.2).trans hm.1⟩))))
  have hcard : Nat.primeCounting (10^n) ≤ (complete n).card + 2 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) 1))
  have hi := Nat.mul_le_mul_left (100*n) hcard
  rw [mul_add] at hi
  have := primes_many hn
  omega


noncomputable def short (n : ℕ) := (complete n).filter fun p => gap p < 100*n

lemma short_many {n : ℕ} (hn : 4 ≤ n) : 10^n ≤ 100*n*(short n).card := by
  let long := (complete n).filter fun p => ¬ gap p < 100*n
  let I := fun p : ℕ => Ico p (p+100*n)
  have disj : (long : Set ℕ).PairwiseDisjoint I := by
    intro p hp q hq hne
    change p ∈ long at hp
    change q ∈ long at hq
    have ap := mem_filter.mp (mem_filter.mp hp).1
    have aq := mem_filter.mp (mem_filter.mp hq).1
    have bp := (mem_filter.mp hp).2
    have bq := (mem_filter.mp hq).2
    apply disjoint_left.mpr
    intro z hzp hzq
    have hzp' := mem_Ico.mp hzp
    have hzq' := mem_Ico.mp hzq
    rcases lt_or_gt_of_ne hne with h|h
    · have hbound := (next_spec p).2.2 q h (Nat.mem_primesLE.mp aq.1).2
      omega
    · have hbound := (next_spec q).2.2 p h (Nat.mem_primesLE.mp ap.1).2
      omega
  have sub : long.biUnion I ⊆ range (10^n) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    have h := (mem_filter.mp (mem_filter.mp hp).1).2.2
    have hl := (mem_filter.mp hp).2
    have he := (mem_Ico.mp hz).2
    exact mem_range.mpr (by omega)
  have bound := card_le_card sub
  rw [card_biUnion disj,card_range] at bound
  have le : 100*n*long.card ≤ 10^n := by
    simpa [I,Nat.card_Ico,mul_comm] using bound
  have hcard : (short n).card + long.card = (complete n).card :=
    card_filter_add_card_filter_not _
  have h := complete_many hn
  rw [← hcard, mul_add] at h
  omega

noncomputable def bin (n d : ℕ) := (short n).filter fun p => gap p = d

lemma bin_le (n d : ℕ) : (bin n d).card * max 1 (d/2) ≤ W n d := by
  have spec (p : ℕ) (hp : p ∈ bin n d) : p ∈ starts n d ∧
      max 1 (d/2) ≤ min (d/2) ((10^n+1-p)/2) := by
    obtain ⟨hs,rfl⟩ := mem_filter.mp hp
    obtain ⟨hm,h3,he⟩ := mem_filter.mp (mem_filter.mp hs).1
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hm
    obtain ⟨hpos,hq,hmin⟩ := next_spec p
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,hle⟩,hp,hq,?_⟩,by omega⟩
    intro q hq' pr
    have h := mem_Ioo.mp hq'
    exact h.2.not_ge (hmin _ h.1 pr)
  calc
    _ = ∑ _p ∈ bin n d, max 1 (d/2) := by simp
    _ ≤ ∑ p ∈ bin n d, min (d/2) ((10^n+1-p)/2) := sum_le_sum fun p hp => (spec p hp).2
    _ ≤ _ := sum_le_sum_of_subset (fun p hp => (spec p hp).1)

lemma harm_bound {n : ℕ} (hn : 4 ≤ n) :
    ∃ d, (10:ℚ)^n ≤ 400*(n:ℚ)*harmonic (100*n)*W n d := by
  have ne : (range (100*n)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨m,_,hm⟩ := exists_max_image _ (W n) ne
  have one (d) (hd : d ∈ range (100*n)) :
      ((bin n d).card:ℚ) ≤ 4*W n m * (((d+1:ℕ):ℚ)⁻¹) := by
    have le : (bin n d).card * (d+1) ≤ 4*W n m := by
      calc
        _ ≤ (bin n d).card * (4 * max 1 (d/2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4*((bin n d).card * max 1 (d/2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 4 ((bin_le n d).trans (hm d hd))
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast le
  have bound : ((short n).card:ℚ) ≤ 4*W n m * harmonic (100*n) := by
    have eq : (short n).card = ∑ d ∈ range (100*n), (bin n d).card :=
      card_eq_sum_card_fiberwise (f := gap) (fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
    rw [eq,Nat.cast_sum,harmonic,mul_sum]
    exact sum_le_sum one
  refine ⟨m,?_⟩
  calc
    _ ≤ 100*(n:ℚ)*(short n).card := by exact_mod_cast short_many hn
    _ ≤ 100*(n:ℚ)*(4*W n m * harmonic (100*n)) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

end WideBins

theorem OMA.solution : OMA.R_oeis_a092937_c2_R1_H3_R1_H3_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  exact WideBins.harm_bound hn

