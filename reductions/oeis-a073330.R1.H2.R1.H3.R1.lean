import OMAReductions.R_oeis_a073330_R1_H2_R1
import Mathlib

/-!
# A073330: the floor-rounding correction is controlled by termination and stopping times

Source: https://oeis.org/A073330. Reduction of the correction term `H3` of
`oeis-a073330.R1.H2.R1`.

The per-step rounding loss `loss x = log x - log (step x) - w x` satisfies
`0 ≤ loss x ≤ 8 / x` whenever `x ≥ 1` and `step x ≠ 0`, and `loss x ≥ -log π ≥ -3` in the
single terminal step. Along a terminating orbit the visited values are pairwise distinct
(a repeated value would force a cycle avoiding `0`), so the total loss is at most
`8 * (1 + 1/2 + ... + 1/T) ≤ 8 * (1 + log (a k))`. For a non-terminating start (`a k = 0`)
the correction is exactly `log k`. Hence `-3 ≤ R k ≤ 8 + 8 log (a k) + [a k = 0] log k`, and
the correction term is `o(N log N)` as soon as
* `H1`: non-terminating starts carry `o(N log N)` of the logarithmic mass, and
* `H2`: the stopping times satisfy `∑ log (a k) = o(N log N)` (i.e. `a k = k^{o(1)}` on average).
-/

namespace OMA.R_oeis_a073330_R1_H2_R1_H3_R1
open OMA.S_oeis_a073330 Filter Topology Finset

/-- Non-terminating starting values (`a k = 0`) carry a negligible share of `∑ log k`. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, if a k = 0 then Real.log k else 0) /
    ((N : ℝ) * Real.log N)) atTop (𝓝 0)

/-- Stopping times grow subpolynomially on average: `∑ log (a k) = o(N log N)`. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, Real.log (a k)) /
    ((N : ℝ) * Real.log N)) atTop (𝓝 0)

theorem step_even (c : ℕ) (h : Even c) : step c = ⌊(c : ℝ) / Real.pi⌋₊ := by
  simp [step, h]

theorem step_odd (c : ℕ) (h : ¬ Even c) : step c = ⌊Real.pi * (c : ℝ)⌋₊ := by
  simp [step, h]

theorem three_mul_le_step_odd (c : ℕ) (h : ¬ Even c) : 3 * c ≤ step c := by
  have hpi := Real.pi_gt_three
  rw [step_odd _ h]
  apply Nat.le_floor
  push_cast
  have c0 : (0 : ℝ) ≤ c := by positivity
  nlinarith

theorem a_le (n j : ℕ) (hj : 1 ≤ j) (hz : step^[j - 1] n = 0) : a n ≤ j :=
  Nat.sInf_le ⟨hj, hz⟩

theorem a_pos_spec (n : ℕ) (h : 1 ≤ a n) : step^[a n - 1] n = 0 := by
  have ne : {k : ℕ | 1 ≤ k ∧ step^[k - 1] n = 0}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    have h0 : a n = 0 := by
      show sInf {k : ℕ | 1 ≤ k ∧ step^[k - 1] n = 0} = 0
      rw [he, Nat.sInf_empty]
    omega
  exact (Nat.sInf_mem ne).2

theorem orbit_ne_zero (n : ℕ) (h : 1 ≤ a n) (j : ℕ) (hj : j < a n - 1) : step^[j] n ≠ 0 := by
  intro hz
  have := a_le n (j + 1) (by omega) (by simpa using hz)
  omega

/-- A terminating orbit never repeats a value before reaching `0`. -/
theorem orbit_no_repeat (k : ℕ) (hk : 1 ≤ a k) (i j : ℕ) (hij : i < j) (hj : j < a k - 1)
    (he : step^[i] k = step^[j] k) : False := by
  have hz := a_pos_spec k hk
  set p := j - i with hp
  have pp : 0 < p := by omega
  have per : Function.IsPeriodicPt step p (step^[i] k) := by
    show step^[p] (step^[i] k) = step^[i] k
    rw [← Function.iterate_add_apply, show p + i = j by omega]
    exact he.symm
  have m := per.iterate_mod_apply (a k - 1 - i)
  have e1 : step^[a k - 1 - i] (step^[i] k) = 0 := by
    rw [← Function.iterate_add_apply, show a k - 1 - i + i = a k - 1 by omega]
    exact hz
  have e2 : step^[(a k - 1 - i) % p] (step^[i] k) = step^[(a k - 1 - i) % p + i] k :=
    (Function.iterate_add_apply _ _ _ _).symm
  rw [e1, e2] at m
  have hlt := Nat.mod_lt (a k - 1 - i) pp
  set r := (a k - 1 - i) % p with hr
  have := a_le k (r + i + 1) (by omega) (by simpa using m)
  omega

theorem orbit_injOn (k : ℕ) (hk : 1 ≤ a k) :
    Set.InjOn (fun j => step^[j] k) (↑(range (a k - 1)) : Set ℕ) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact orbit_no_repeat k hk i j h hj hij
  · exact orbit_no_repeat k hk j i h hi hij.symm

/-- Reciprocal sum over a finite set of positive integers is at most the harmonic number. -/
theorem sum_inv_le_harmonic (S : Finset ℕ) :
    0 ∉ S → ∑ x ∈ S, (1 : ℝ) / x ≤ ∑ i ∈ range S.card, (1 : ℝ) / (i + 1) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert b s hlt ih =>
    intro h0
    have hb : b ∉ s := fun hm => lt_irrefl b (hlt b hm)
    have h0s : 0 ∉ s := fun hm => h0 (mem_insert_of_mem hm)
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h0 (mem_insert_self 0 s)
    have hc : (insert b s).card = s.card + 1 := by simp [hb]
    rw [sum_insert hb, hc, sum_range_succ]
    have hcard : s.card + 1 ≤ b := by
      have hsub : s ⊆ Icc 1 (b - 1) := by
        intro x hx
        have h1 := hlt x hx
        have h2 : x ≠ 0 := by
          rintro rfl
          exact h0s hx
        rw [mem_Icc]
        omega
      have := card_le_card hsub
      simp only [Nat.card_Icc] at this
      omega
    have key : (1 : ℝ) / b ≤ 1 / ((s.card : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast hcard
    linarith [ih h0s]

theorem harm_le (n : ℕ) : ∑ i ∈ range n, (1 : ℝ) / (i + 1) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      have hn1 : (0 : ℝ) < n + 1 := by linarith
      have b : Real.log n - Real.log (n + 1) ≤ n / (n + 1) - 1 := by
        rw [← Real.log_div hn.ne' hn1.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hn hn1)
      have e : (n : ℝ) / (n + 1) + 1 / (n + 1) = 1 := by
        rw [← add_div, div_self hn1.ne']
      push_cast
      linarith

theorem log_gap (q : ℝ) (y x : ℕ) (hq : 0 < q) (hy : 1 ≤ y) (hx : 1 ≤ x) (hqy : q < y + 1)
    (hxy : x ≤ 8 * y) : Real.log q - Real.log y ≤ 8 / x := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have b : Real.log q - Real.log y ≤ q / y - 1 := by
    rw [← Real.log_div hq.ne' hy0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hq hy0)
  have hxy' : (x : ℝ) ≤ 8 * y := by exact_mod_cast hxy
  have h8 : 1 ≤ 8 / (x : ℝ) * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx0]
    linarith
  have h2 : q / y ≤ 1 + 8 / x := by
    rw [div_le_iff₀ hy0]
    linarith
  linarith

theorem loss_upper (x : ℕ) (hx : 1 ≤ x) :
    Real.log x - Real.log (step x) -
      (if Even x then Real.log Real.pi else -Real.log Real.pi) ≤ 8 / x := by
  have pp := Real.pi_pos
  have p4 := Real.pi_le_four
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases he : Even x
  · rw [if_pos he, step_even x he]
    have hq1 := Nat.lt_floor_add_one ((x : ℝ) / Real.pi)
    rcases Nat.eq_zero_or_pos ⌊(x : ℝ) / Real.pi⌋₊ with y0 | y0
    · rw [y0, Nat.cast_zero, Real.log_zero]
      rw [y0, Nat.cast_zero, zero_add, div_lt_one pp] at hq1
      have := Real.log_lt_log hx0 hq1
      have : 0 < 8 / (x : ℝ) := by positivity
      linarith
    · have q0 : 0 < (x : ℝ) / Real.pi := by positivity
      have hxy : x ≤ 8 * ⌊(x : ℝ) / Real.pi⌋₊ := by
        have h1 : (x : ℝ) < (⌊(x : ℝ) / Real.pi⌋₊ + 1) * Real.pi := by
          rwa [div_lt_iff₀ pp] at hq1
        have h2 : (1 : ℝ) ≤ ⌊(x : ℝ) / Real.pi⌋₊ := by exact_mod_cast y0
        have h3 := mul_le_mul_of_nonneg_left p4
          (by positivity : (0 : ℝ) ≤ ⌊(x : ℝ) / Real.pi⌋₊ + 1)
        have : (x : ℝ) ≤ 8 * ⌊(x : ℝ) / Real.pi⌋₊ := by linarith
        exact_mod_cast this
      have g := log_gap ((x : ℝ) / Real.pi) _ x q0 y0 hx hq1 hxy
      rw [Real.log_div hx0.ne' pp.ne'] at g
      linarith
  · rw [if_neg he, step_odd x he]
    have h3 := three_mul_le_step_odd x he
    rw [step_odd x he] at h3
    have q0 : 0 < Real.pi * (x : ℝ) := by positivity
    have hq := Nat.lt_floor_add_one (Real.pi * (x : ℝ))
    have g := log_gap (Real.pi * x) _ x q0 (by omega) hx hq (by omega)
    rw [Real.log_mul pp.ne' hx0.ne'] at g
    linarith

theorem loss_nonneg (x : ℕ) (hx : 1 ≤ x) (hs : step x ≠ 0) :
    0 ≤ Real.log x - Real.log (step x) -
      (if Even x then Real.log Real.pi else -Real.log Real.pi) := by
  have pp := Real.pi_pos
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hs0 : (0 : ℝ) < step x := by exact_mod_cast Nat.pos_of_ne_zero hs
  by_cases he : Even x
  · rw [if_pos he]
    have hle : ((step x : ℕ) : ℝ) ≤ x / Real.pi := by
      rw [step_even x he]
      exact Nat.floor_le (by positivity)
    have := Real.log_le_log hs0 hle
    rw [Real.log_div hx0.ne' pp.ne'] at this
    linarith
  · rw [if_neg he]
    have hle : ((step x : ℕ) : ℝ) ≤ Real.pi * x := by
      rw [step_odd x he]
      exact Nat.floor_le (by positivity)
    have := Real.log_le_log hs0 hle
    rw [Real.log_mul pp.ne' hx0.ne'] at this
    linarith

theorem loss_lower (x : ℕ) (hx : 1 ≤ x) :
    -3 ≤ Real.log x - Real.log (step x) -
      (if Even x then Real.log Real.pi else -Real.log Real.pi) := by
  have lp : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_le_four]
  have lp0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  by_cases hs : step x = 0
  · have lx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    rw [hs, Nat.cast_zero, Real.log_zero]
    split_ifs <;> linarith
  · have := loss_nonneg x hx hs
    linarith

/-- Per-start bounds on the correction `R k` for any loss function obeying the step bounds. -/
theorem R_bounds (k : ℕ) (hk : 1 ≤ k) (loss : ℕ → ℝ)
    (hup : ∀ x, 1 ≤ x → loss x ≤ 8 / x) (hlo : ∀ x, 1 ≤ x → -3 ≤ loss x)
    (hnn : ∀ x, 1 ≤ x → step x ≠ 0 → 0 ≤ loss x) :
    -3 ≤ Real.log (step^[a k - 1] k) + ∑ j ∈ range (a k - 1), loss (step^[j] k) ∧
      Real.log (step^[a k - 1] k) + ∑ j ∈ range (a k - 1), loss (step^[j] k) ≤
        8 + 8 * Real.log (a k) + (if a k = 0 then Real.log k else 0) := by
  have lk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  rcases Nat.eq_zero_or_pos (a k) with h0 | hpos
  · have e1 : a k - 1 = 0 := by omega
    have eR : Real.log (step^[a k - 1] k) + ∑ j ∈ range (a k - 1), loss (step^[j] k) =
        Real.log k := by
      rw [e1]
      simp
    have eI : (if a k = 0 then Real.log k else 0) = Real.log k := if_pos h0
    have eL : Real.log (a k) = 0 := by
      rw [h0]
      simp
    rw [eR, eI, eL]
    constructor <;> linarith
  · have hz := a_pos_spec k hpos
    have T1 : 1 ≤ a k - 1 := by
      rcases Nat.eq_zero_or_pos (a k - 1) with h | h
      · rw [h] at hz
        simp at hz
        omega
      · exact h
    have hlog0 : Real.log ((step^[a k - 1] k : ℕ) : ℝ) = 0 := by
      rw [hz]
      simp
    rw [hlog0, zero_add]
    have xpos : ∀ j, j < a k - 1 → 1 ≤ step^[j] k := fun j hj =>
      Nat.one_le_iff_ne_zero.mpr (orbit_ne_zero k hpos j hj)
    constructor
    · obtain ⟨U, hU⟩ : ∃ U, a k - 1 = U + 1 := ⟨a k - 1 - 1, by omega⟩
      rw [hU, sum_range_succ]
      have hrest : 0 ≤ ∑ j ∈ range U, loss (step^[j] k) := by
        apply sum_nonneg
        intro j hj
        rw [mem_range] at hj
        apply hnn _ (xpos j (by omega))
        have hne := orbit_ne_zero k hpos (j + 1) (by omega)
        rwa [Function.iterate_succ_apply'] at hne
      have hlast := hlo _ (xpos U (by omega))
      linarith
    · have hinj := orbit_injOn k hpos
      have h1 : ∑ j ∈ range (a k - 1), loss (step^[j] k) ≤
          8 * ∑ j ∈ range (a k - 1), (1 : ℝ) / ((step^[j] k : ℕ) : ℝ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [mul_one_div]
        exact hup _ (xpos j hj)
      have h2 : ∑ j ∈ range (a k - 1), (1 : ℝ) / ((step^[j] k : ℕ) : ℝ) ≤
          ∑ i ∈ range (a k - 1), (1 : ℝ) / (i + 1) := by
        have e : ∑ x ∈ (range (a k - 1)).image (fun j => step^[j] k), (1 : ℝ) / (x : ℝ) =
            ∑ j ∈ range (a k - 1), (1 : ℝ) / ((step^[j] k : ℕ) : ℝ) := sum_image hinj
        have c := card_image_of_injOn hinj
        have z : 0 ∉ (range (a k - 1)).image (fun j => step^[j] k) := by
          rw [mem_image]
          rintro ⟨j, hj, hj0⟩
          rw [mem_range] at hj
          exact orbit_ne_zero k hpos j hj hj0
        have d := sum_inv_le_harmonic _ z
        rw [c, card_range, e] at d
        exact d
      have h3 := harm_le (a k - 1)
      have h4 : Real.log ((a k - 1 : ℕ) : ℝ) ≤ Real.log (a k) :=
        Real.log_le_log (by exact_mod_cast T1) (by exact_mod_cast (by omega : a k - 1 ≤ a k))
      have h5 : (if a k = 0 then Real.log k else 0) = 0 := if_neg (by omega)
      rw [h5]
      linarith

theorem main : H1 → H2 → OMA.R_oeis_a073330_R1_H2_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a073330_R1_H2_R1.H3
  intro w loss R
  have hb : ∀ k, 1 ≤ k → -3 ≤ R k ∧
      R k ≤ 8 + 8 * Real.log (a k) + (if a k = 0 then Real.log k else 0) :=
    fun k hk => R_bounds k hk loss (fun x hx => loss_upper x hx) (fun x hx => loss_lower x hx)
      (fun x hx hs => loss_nonneg x hx hs)
  have inv : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lo := inv.const_mul (-3)
  rw [mul_zero] at lo
  have hi := ((inv.const_mul 8).add (h2.const_mul 8)).add h1
  rw [mul_zero, add_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have n1 : (1 : ℝ) < N := by exact_mod_cast hN
    have lg := Real.log_pos n1
    have np : (0 : ℝ) < N * Real.log N := by positivity
    have s : -3 * (N : ℝ) ≤ ∑ k ∈ Icc 1 N, R k := by
      calc -3 * (N : ℝ) = ∑ _k ∈ Icc 1 N, (-3 : ℝ) := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
        _ ≤ _ := sum_le_sum fun k hk => (hb k (mem_Icc.mp hk).1).1
    show -3 * (1 / Real.log N) ≤ (∑ k ∈ Icc 1 N, R k) / (N * Real.log N)
    rw [le_div_iff₀ np]
    have e : -3 * (1 / Real.log N) * (N * Real.log N) = -3 * (N : ℝ) := by
      field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have n1 : (1 : ℝ) < N := by exact_mod_cast hN
    have lg := Real.log_pos n1
    have np : (0 : ℝ) < N * Real.log N := by positivity
    have s : ∑ k ∈ Icc 1 N, R k ≤ 8 * (N : ℝ) + 8 * (∑ k ∈ Icc 1 N, Real.log (a k)) +
        ∑ k ∈ Icc 1 N, (if a k = 0 then Real.log k else 0) := by
      calc _ ≤ ∑ k ∈ Icc 1 N,
            (8 + 8 * Real.log (a k) + (if a k = 0 then Real.log k else 0)) :=
            sum_le_sum fun k hk => (hb k (mem_Icc.mp hk).1).2
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, ← mul_sum]
            ring
    show (∑ k ∈ Icc 1 N, R k) / (N * Real.log N) ≤
      8 * (1 / Real.log N) + 8 * ((∑ k ∈ Icc 1 N, Real.log (a k)) / (N * Real.log N)) +
        (∑ k ∈ Icc 1 N, if a k = 0 then Real.log k else 0) / (N * Real.log N)
    rw [div_le_iff₀ np]
    have e : (8 * (1 / Real.log N) +
        8 * ((∑ k ∈ Icc 1 N, Real.log (a k)) / (N * Real.log N)) +
        (∑ k ∈ Icc 1 N, if a k = 0 then Real.log k else 0) / (N * Real.log N)) *
        (N * Real.log N) = 8 * (N : ℝ) + 8 * (∑ k ∈ Icc 1 N, Real.log (a k)) +
        ∑ k ∈ Icc 1 N, (if a k = 0 then Real.log k else 0) := by
      field_simp
    linarith

end OMA.R_oeis_a073330_R1_H2_R1_H3_R1
