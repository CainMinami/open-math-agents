import OMAReductions.R_oeis_a097590_R1
import Mathlib
open OMA.S_oeis_a097590 Finset Filter Topology

theorem OMA.solution : OMA.R_oeis_a097590_R1.H2 := by
  intro A F G L hL hr hG
  let W := fun i : ℕ => ∑ j ∈ range i, G j
  have hs : Tendsto (fun n : ℕ => (primeSum n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    filter_upwards with n
    exact_mod_cast (show n ≤ primeSum n from by
      calc
        _ = ∑ _i ∈ range n, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => (Nat.prime_nth_prime i).pos))
  have hu : ∀ᶠ n : ℕ in atTop, W n < primeSum n := by
    filter_upwards [hG.eventually (gt_mem_nhds hL),hs.eventually (eventually_gt_atTop 0)] with n hn hp
    have h : (W n:ℝ) < primeSum n := by simpa only [mul_one,one_mul] using (div_lt_iff₀ hp).mp hn
    exact_mod_cast h
  have he : ∀ᶠ i : ℕ in atTop, A (i+1) = A i + (Nat.nth Nat.Prime i + G i) := by
    filter_upwards [hr,(tendsto_add_atTop_nat 1).eventually hu] with i hi hw
    obtain ⟨ha,hb⟩ := hi
    unfold W at hw
    rw [sum_range_succ] at hw
    omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let C := (A N:ℝ) - primeSum N - W N
  have hd (i : ℕ) (hi : N ≤ i) : (A i:ℝ) = primeSum i + (W i:ℝ) + C := by
    induction i,hi using Nat.le_induction with
    | base => unfold C;ring
    | succ i hi ih =>
      have hS : primeSum (i+1) = primeSum i + Nat.nth Nat.Prime i := sum_range_succ _ _
      have hW : W (i+1) = W i + G i := sum_range_succ _ _
      rw [hN i hi,hS,hW]
      push_cast
      rw [ih]
      ring
  have hc : Tendsto (fun i => C / primeSum i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).add hG).add hc
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop N,hs.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [hd i hi,add_div,add_div,div_self (ne_of_gt hp)]

