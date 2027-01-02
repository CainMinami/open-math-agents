import OMAReductions.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- The hitting-time proof is adapted from the prior verified checkpoint
of worker i on this leaf. -/

open OMA.S_oeis_a080735 Finset Filter Topology
namespace Hit80735

lemma someGap (m : ℕ) : ∃ d : ℕ, (m + d).Prime := by
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes m
    exact ⟨p-m, by rwa [Nat.add_sub_of_le hp]⟩

noncomputable def gap (m : ℕ) := Nat.find (someGap m)

lemma hits (m : ℕ) : (m + gap m).Prime := Nat.find_spec (someGap m)

lemma misses (m d : ℕ) (hd : d < gap m) : ¬(m + d).Prime := Nat.find_min (someGap m) hd

noncomputable def orbit (x : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => x * orbit x j + gap (x * orbit x j)

noncomputable def time (x : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => time x j + 1 + gap (x * orbit x j)

def count (x n : ℕ) := ((Ico 1 n).filter (fun k => (a x 1 k).Prime)).card

lemma orbit_prime (x j : ℕ) : (orbit x j).Prime := by
  cases j with
  | zero => exact Nat.prime_two
  | succ j => exact hits _

lemma time_lb (x j : ℕ) : j+2 ≤ time x j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [time]; omega

lemma count_step (x n : ℕ) (hn : 1 ≤ n) :
    count x (n+1) = count x n + if (a x 1 n).Prime then 1 else 0 := by
  have hr : Ico 1 (n+1) = insert n (Ico 1 n) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  unfold count
  rw [hr, filter_insert]
  split <;> simp_all

lemma segment (x j : ℕ)
    (ha : a x 1 (time x j) = orbit x j) (hc : count x (time x j) = j)
    (d : ℕ) (hd : d ≤ gap (x * orbit x j)) :
    a x 1 (time x j + 1 + d) = x * orbit x j + d ∧
    count x (time x j + 1 + d) = j+1 := by
  have ht := time_lb x j
  induction d with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, count_step x _ (by omega), ha, if_pos (orbit_prime x j), hc]
    have he : a x 1 (time x j+1) =
        if (a x 1 (time x j)).Prime then x*a x 1 (time x j) else a x 1 (time x j)+1 := by
      cases h : time x j with
      | zero => omega
      | succ n => rfl
    rw [he,ha,if_pos (orbit_prime x j)]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨ha',hc'⟩ := ih (by omega)
    have hn := misses _ d hd
    rw [← Nat.add_assoc, count_step x _ (by omega), ha', if_neg hn, hc']
    have he : a x 1 (time x j+1+d+1) =
        if (a x 1 (time x j+1+d)).Prime then x*a x 1 (time x j+1+d) else
          a x 1 (time x j+1+d)+1 := by
      cases h : time x j+1+d with
      | zero => omega
      | succ n => rfl
    rw [he,ha',if_neg hn]
    exact ⟨rfl,rfl⟩

lemma at_time (x j : ℕ) : a x 1 (time x j) = orbit x j ∧ count x (time x j) = j := by
  induction j with
  | zero => simp [time, orbit, count, a, Nat.not_prime_one, show Ico 1 2 = {1} by decide]
  | succ j ih =>
    rw [time,orbit]
    exact segment x j ih.1 ih.2 _ le_rfl

lemma monotone_count (x : ℕ) : Monotone (count x) := by
  intro n m h
  apply card_le_card
  exact filter_subset_filter _ (Ico_subset_Ico_right h)

lemma beyond (x j : ℕ) : count x (time x j + 1) = j+1 :=
  (segment x j (at_time x j).1 (at_time x j).2 0 (Nat.zero_le _)).2

lemma count_top (x : ℕ) : Tendsto (count x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro j
  refine ⟨time x j, fun n hn => ?_⟩
  exact (at_time x j).2.ge.trans (monotone_count x hn)

lemma bracket (x n : ℕ) (h : 1 ≤ count x n) :
    time x (count x n - 1) < n ∧ n ≤ time x (count x n) := by
  constructor
  · by_contra! hn
    have hc := monotone_count x hn
    rw [(at_time x _).2] at hc
    omega
  · by_contra! hn
    have hc := monotone_count x (Nat.succ_le_of_lt hn)
    rw [beyond] at hc
    omega

theorem limit_iff (x : ℕ) (L : ℝ) :
    Tendsto (fun n : ℕ => (count x n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 L) ↔
    Tendsto (fun j : ℕ => (j : ℝ) / Real.sqrt (time x j : ℝ)) atTop (𝓝 L) := by
  have ht : Tendsto (time x) atTop atTop :=
    tendsto_atTop_mono (fun j => (show j ≤ time x j from by have := time_lb x j; omega)) tendsto_id
  constructor
  · intro h
    simpa only [Function.comp_def, (at_time x _).2] using h.comp ht
  intro h
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hzero : Tendsto (fun j => (1:ℝ) / Real.sqrt (time x j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hplus : Tendsto (fun j : ℕ => ((j:ℝ)+1) / Real.sqrt (time x j : ℝ)) atTop (𝓝 L) := by
    simpa only [add_div, add_zero] using h.add hzero
  have hprev : Tendsto (fun n => count x n - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨m,hm⟩ := (tendsto_atTop_atTop.mp (count_top x)) (b+1)
    exact ⟨m, fun n hn => Nat.le_sub_one_of_lt (hm n hn)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp (count_top x)) (hplus.comp hprev) ?_ ?_
  · filter_upwards [(count_top x).eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with n hc hn
    simp only [Function.comp_apply]
    have := (bracket x n hc).2
    have hpos : 0 < n := hn
    gcongr
  · filter_upwards [(count_top x).eventually (eventually_ge_atTop 1)] with n hc
    simp only [Function.comp_apply, Nat.cast_sub hc, Nat.cast_one, sub_add_cancel]
    have hlt := (bracket x n hc).1.le
    have hpos : 0 < time x (count x n - 1) := by have := time_lb x (count x n - 1); omega
    gcongr

lemma elapsed (x j : ℕ) :
    time x j = 2 + j + ∑ i ∈ range j, gap (x * orbit x i) := by
  induction j with
  | zero => simp [time]
  | succ j ih => rw [time, ih, sum_range_succ]; omega

lemma square_ratio (x j : ℕ) :
    ((j:ℝ) / Real.sqrt (time x j : ℝ)) ^ 2 =
    (j:ℝ)^2 / ((2 + j + ∑ i ∈ range j, gap (x * orbit x i) : ℕ) : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by positivity), elapsed]

end Hit80735

open Hit80735 in
theorem OMA.solution : OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x
  refine ⟨orbit x,fun j => gap (x*orbit x j),rfl,fun _ => rfl,?_,?_⟩
  · intro j
    exact ⟨hits _,fun d hd => le_of_not_gt (fun h => misses _ _ h hd)⟩
  · intro M h
    refine (limit_iff x _).mpr (h.sqrt.congr' (Eventually.of_forall fun j => ?_))
    dsimp
    rw [← square_ratio,Real.sqrt_sq (by positivity)]

