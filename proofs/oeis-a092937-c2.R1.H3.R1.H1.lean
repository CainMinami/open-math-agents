import OMAReductions.R_oeis_a092937_c2_R1_H3_R1
import Mathlib

/-!
# A weighted prime-gap bin beats any constant times X / (log X)^2

Discard the final incomplete gap. Chebyshev supplies many complete
prime gaps, and disjointness puts most of them below 100 n when X = 10^n.
Cut the short gaps at a second, fixed threshold 2L. There are only
2L bins below that threshold. Above it, each occurrence contributes
at least L points to its bin. Taking n large compared with L^2 gives
a lower bound for the maximum bin with an arbitrarily large constant.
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

lemma small_sum {n L C : ℕ} (h : ∀ e, n^2*W n e ≤ C*10^n)
    (hl : 2*L^2 ≤ n) :
    n^2*L*(short n).card ≤ 101*n*(C*10^n) := by
  let X := C*10^n
  have one (d : ℕ) : n^2*L*(bin n d).card ≤ X + (if d < 2*L then L*X else 0) := by
    have hb := (Nat.mul_le_mul_left (n^2) (bin_le n d)).trans (h d)
    by_cases hd : d < 2*L
    · rw [if_pos hd]
      have h1 : n^2*(bin n d).card ≤ X := by
        refine le_trans (Nat.mul_le_mul_left _ ?_) hb
        exact Nat.le_mul_of_pos_right _ (by omega)
      calc
        _ = L*(n^2*(bin n d).card) := by ring
        _ ≤ L*X := Nat.mul_le_mul_left _ h1
        _ ≤ _ := Nat.le_add_left _ _
    · rw [if_neg hd,add_zero]
      rw [mul_assoc,mul_comm L]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) hb
  have eq : (short n).card = ∑ d ∈ range (100*n), (bin n d).card :=
    card_eq_sum_card_fiberwise (f := gap) (fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
  let s := (range (100*n)).filter fun d => d < 2*L
  have hs : s.card ≤ 2*L := by
    have hsub : s ⊆ range (2*L) := fun _ hd => mem_range.mpr (mem_filter.mp hd).2
    exact (card_le_card hsub).trans (card_range _).le
  rw [eq,mul_sum]
  calc
    _ ≤ ∑ d ∈ range (100*n), (X + (if d < 2*L then L*X else 0)) := sum_le_sum fun d _ => one d
    _ = 100*n*X + s.card*(L*X) := by
      rw [sum_add_distrib,← sum_filter]
      simp [s]
    _ ≤ 100*n*X + (2*L)*(L*X) := by gcongr
    _ = (100*n + 2*L^2)*X := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem many (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ e : ℕ, C*10^n < n^2*W n e := by
  let L := 10100*C + 1
  filter_upwards [eventually_ge_atTop (2*L^2),eventually_ge_atTop 4] with n hl hn
  by_contra! h
  have bad : L*(n*10^n) ≤ (10100*C)*(n*10^n) := by
    calc
      _ ≤ L*(n*(100*n*(short n).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (short_many hn))
      _ = 100*(n^2*L*(short n).card) := by ring
      _ ≤ 100*(101*n*(C*10^n)) := Nat.mul_le_mul_left _ (small_sum h hl)
      _ = _ := by ring
  have hnpos : 0 < n := by omega
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right bad (by positivity))

end WideBins

theorem OMA.solution : OMA.R_oeis_a092937_c2_R1_H3_R1.H1 := WideBins.many

