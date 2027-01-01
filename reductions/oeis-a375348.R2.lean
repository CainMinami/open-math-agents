import OMAStatements.S_oeis_a375348
import Mathlib

open Finset Filter Topology OMA.S_oeis_a375348

/-!
# Digit symmetry from fixed-shift coincidences

Count an agreement as 9, a disagreement as -1 and a tie at either
endpoint as zero. The cyclic convention changes at most h terms for
shift h and makes the finite estimate exact. No independence or
distributional limit for the individual digit counts is required.
-/

namespace OMA.R_oeis_a375348_R2

/-- A one-sided coincidence estimate for each fixed nonzero shift. -/
def H1 : Prop :=
  let agree : ℤ → ℤ → ℝ := fun x y =>
    if x = -1 ∨ y = -1 then 0 else if x = y then 9 else -1
  let lag := fun N h : ℕ => ∑ n ∈ range N, agree (a n) (a ((n+h)%N))
  ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, lag N h ≤ ε*N

/-- A positive lower density of factorials having a unique mode. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*N ≤ (((range N).filter fun n => a n ≠ -1).card : ℝ)

/-- Finite inequality for the shifted digit indicators. -/
def H3 : Prop :=
  let agree : ℤ → ℤ → ℝ := fun x y =>
    if x = -1 ∨ y = -1 then 0 else if x = y then 9 else -1
  let lag := fun N h : ℕ => ∑ n ∈ range N, agree (a n) (a ((n+h)%N))
  let hits := fun N d : ℕ => (((range N).filter fun n => a n = (d:ℤ)).card : ℝ)
  let good := fun N : ℕ => (((range N).filter fun n => a n ≠ -1).card : ℝ)
  ∀ N H d : ℕ, d < 10 →
    ((H:ℝ)*(10*hits N d - good N))^2 ≤
      10*N*(∑ i ∈ range H, ∑ j ∈ range H, lag N (Nat.dist i j))

/-- Summing the correlation estimates with the diagonal retained. -/
def H4 : Prop :=
  ∀ L : ℕ → ℕ → ℝ, (∀ N, L N 0 ≤ 9*N) →
    (∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, L N h ≤ ε*N) →
    ∀ H : ℕ, 0 < H → ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range H, ∑ j ∈ range H, L N (Nat.dist i j)) ≤ 10*H*N

private theorem ratio_bound {x g c ε N T : ℝ}
    (hc : 0 < c) (he : 0 < ε) (hn : 0 < N) (hg : c*N ≤ g)
    (ht : 1/(ε*c)^2 < T)
    (upper : (T*(10*x-g))^2 ≤ 10*N*(10*T*N)) :
    dist (x/g) (1/10) < ε := by
  have tg : 0 < g := lt_of_lt_of_le (by positivity) hg
  have t : 0 < T := lt_trans (by positivity) ht
  have large : 1 < T * (ε*c)^2 := (div_lt_iff₀ (by positivity)).mp ht
  have less : (10*x-g)^2 < (ε*(g*10))^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg T)
    calc
      _ = (T*(10*x-g))^2 := (mul_pow ..).symm
      _ ≤ _ := upper
      _ < (10*N*(10*T*N)) * (T*(ε*c)^2) := lt_mul_of_one_lt_right (by positivity) large
      _ = T^2 * (ε*(c*N*10))^2 := by ring
      _ ≤ _ := by gcongr
  rw [Real.dist_eq, div_sub_div _ _ tg.ne' (by norm_num),mul_one,abs_div,abs_of_pos (by positivity : 0 < g*10)]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [mul_comm x]
  exact (sq_lt_sq.mp less).trans_eq (abs_of_pos (by positivity))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a375348.main := by
  let agree : ℤ → ℤ → ℝ := fun x y =>
    if x = -1 ∨ y = -1 then 0 else if x = y then 9 else -1
  let lag := fun N h : ℕ => ∑ n ∈ range N, agree (a n) (a ((n+h)%N))
  let hits := fun N d : ℕ => (((range N).filter fun n => a n = (d:ℤ)).card : ℝ)
  rintro pairs ⟨c,hc,density⟩ bound corr d hd
  have diag (N : ℕ) : lag N 0 ≤ 9*N := by
    dsimp only [lag]
    calc
      _ ≤ ∑ _n ∈ range N, (9:ℝ) := by
        apply sum_le_sum
        intro i hi
        dsimp only [agree]
        split_ifs <;> norm_num
      _ = _ := by simp [mul_comm]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨H,hH⟩ := exists_nat_gt (1/(ε*c)^2)
  have hh : 0 < H := by exact_mod_cast (lt_trans (by positivity) hH : (0:ℝ) < H)
  change ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, lag N h ≤ ε*N at pairs
  filter_upwards [density, corr lag diag pairs H hh, eventually_gt_atTop 0] with N hg hu hn
  unfold H3 at bound
  dsimp only at bound
  exact ratio_bound (x := hits N d) hc he (by exact_mod_cast hn : 0 < (N:ℝ)) hg hH
    ((bound N H d hd).trans (mul_le_mul_of_nonneg_left hu (by positivity)))

end OMA.R_oeis_a375348_R2
