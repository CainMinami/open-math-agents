import OMAStatements.S_mo_201419_c2

namespace OMA.S_mo_201419_c2

open Polynomial Finset Filter

variable {S : Set ℤ}

/- 逐次加入一个新点 a，并对 f 除以 X - a。用所有旧点与 a 的差的
乘积清除分母，得到只依赖于所选点的非零公倍数。 -/
private theorem finite_bound (hS : S.Infinite) (n : ℕ) :
    ∃ T : Finset ℤ, (↑T : Set ℤ) ⊆ S ∧ ∃ B : ℤ, B ≠ 0 ∧
      ∀ f : ℤ[X], f.Monic → f.natDegree = n → ∀ d c : ℤ,
        (∀ x ∈ T, d ∣ c * f.eval x) → d ∣ c * B := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hS.nonempty
    refine ⟨{a}, by simpa using ha, 1, one_ne_zero, ?_⟩
    intro f hf hn d c hd
    rw [hf.natDegree_eq_zero.mp hn] at hd
    simpa using hd a (mem_singleton_self a)
  | succ n ih =>
    obtain ⟨T, hT, B, hB, ih⟩ := ih
    obtain ⟨a, ha, hat⟩ := hS.exists_notMem_finset T
    let P := ∏ x ∈ T, (x - a)
    have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun x hx =>
      sub_ne_zero.mpr (fun h => hat (h ▸ hx))
    refine ⟨insert a T, ?_, P * B, mul_ne_zero hP hB, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact ha
      · exact hT h
    intro f hf hn d c hd
    let g := f /ₘ (X - C a)
    have hg : g.Monic := by
      have hdeg : f.degree ≠ 0 := by
        rw [degree_eq_natDegree hf.ne_zero, hn]
        exact_mod_cast Nat.succ_ne_zero n
      exact (leadingCoeff_divByMonic_X_sub_C f hdeg a).trans hf
    have hgn : g.natDegree = n := by
      unfold g
      rw [natDegree_divByMonic f (monic_X_sub_C a),
        natDegree_X_sub_C, hn, Nat.add_sub_cancel]
    rw [← mul_assoc]
    apply ih g hg hgn d (c * P)
    intro x hx
    have he : f.eval a + (x - a) * g.eval x = f.eval x := by
      have he := f.modByMonic_add_div (X - C a)
      rw [modByMonic_X_sub_C_eq_C_eval] at he
      simpa only [eval_add, eval_C, eval_mul, eval_sub, eval_X, g] using
        congrArg (eval x) he
    have hv := dvd_sub (hd x (mem_insert_of_mem hx)) (hd a (mem_insert_self a T))
    obtain ⟨r, hr⟩ := dvd_prod_of_mem (fun y => y - a) hx
    change P = (x - a) * r at hr
    rw [hr, show c * ((x - a) * r) * g.eval x =
      (c * f.eval x - c * f.eval a) * r by rw [← he]; ring]
    exact dvd_mul_of_dvd_left hv _

private theorem spec (hS : S.Infinite) (n : ℕ) :
    bhargava S n ∈ commonMultiples S n := by
  obtain ⟨T, hT, B, hB, hb⟩ := finite_bound hS n
  apply Nat.sInf_mem
  refine ⟨B.natAbs, Int.natAbs_pos.mpr hB, ?_⟩
  intro f hf hn d hd
  apply Int.natCast_dvd.mp
  simpa using hb f hf hn d 1 (fun x hx => by simpa using hd x (hT hx))

private theorem pos (hS : S.Infinite) (n : ℕ) : 0 < bhargava S n :=
  (spec hS n).1

private theorem least_dvd (hS : S.Infinite) {n b : ℕ}
    (hb : ∀ f : ℤ[X], f.Monic → f.natDegree = n →
      ∀ d : ℕ, (∀ x ∈ S, (d : ℤ) ∣ f.eval x) → d ∣ b) : bhargava S n ∣ b := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have hm : b % bhargava S n ∈ commonMultiples S n := by
    refine ⟨Nat.pos_of_ne_zero h, fun f hf hn d hd => ?_⟩
    exact (Nat.dvd_mod_iff ((spec hS n).2 f hf hn d hd)).mpr (hb f hf hn d hd)
  exact (Nat.mod_lt b (pos hS n)).not_ge (Nat.sInf_le hm)

private theorem poch_dvd (k : ℕ) (x : ℤ) :
    (k.factorial : ℤ) ∣ (descPochhammer ℤ k).eval x := by
  rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  exact dvd_mul_right _ _

private theorem factorial_dvd (hS : S.Infinite) (k : ℕ) :
    k.factorial ∣ bhargava S k :=
  (spec hS k).2 _ (monic_descPochhammer ℤ k) (descPochhammer_natDegree ℤ k)
    _ (fun x _ => poch_dvd k x)

/- 乘以普通下降阶乘多项式，同时控制相邻项的整除性和任意长度的尾和。 -/
private theorem shift_dvd (hS : S.Infinite) (k n : ℕ) :
    k.factorial * bhargava S n ∣ bhargava S (k + n) := by
  have hd := dvd_trans (Nat.factorial_dvd_factorial (Nat.le_add_right k n))
    (factorial_dvd hS (k + n))
  apply (Nat.dvd_div_iff_mul_dvd hd).mp
  apply least_dvd hS
  intro f hf hn d h
  apply (Nat.dvd_div_iff_mul_dvd hd).mpr
  apply (spec hS (k + n)).2 _ ((monic_descPochhammer ℤ k).mul hf)
  · rw [natDegree_mul (monic_descPochhammer ℤ k).ne_zero hf.ne_zero,
      descPochhammer_natDegree, hn]
  · intro x hx
    rw [Nat.cast_mul, eval_mul]
    exact mul_dvd_mul (poch_dvd k x) (h x hx)

private theorem chain_dvd (hS : S.Infinite) {i n : ℕ} (hi : i ≤ n) :
    bhargava S i ∣ bhargava S n := by
  have h := (dvd_mul_left (bhargava S i) (n - i).factorial).trans (shift_dvd hS (n - i) i)
  rwa [Nat.sub_add_cancel hi] at h

private theorem abs_sum (hS : S.Infinite) (z : ℂ) :
    Summable (fun n : ℕ => ‖z ^ n / (bhargava S n : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (Real.summable_pow_div_factorial ‖z‖)
  intro n
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.le_of_dvd (pos hS n) (factorial_dvd hS n))

private theorem real_sum (hS : S.Infinite) :
    Summable (fun n : ℕ => (1 : ℝ) / bhargava S n) := by
  simpa only [one_pow, norm_div, norm_one, Complex.norm_natCast] using abs_sum hS 1

/- 若所有相邻比值都有同一个上界，广义阶乘就至多按几何级数增长，
这与它至少为普通阶乘矛盾。 -/
private theorem large_jump (hS : S.Infinite) (A : ℝ) (hA : 0 ≤ A) :
    ∃ n : ℕ, A * (bhargava S n : ℝ) < (bhargava S (n + 1) : ℝ) := by
  by_contra! h
  have bound (n : ℕ) : (bhargava S n : ℝ) ≤ A ^ n * bhargava S 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (h n).trans (mul_le_mul_of_nonneg_left ih hA)
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop A).mul_const
    (bhargava S 0 : ℝ)
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  change A ^ n / (n.factorial : ℝ) * bhargava S 0 < 1 at hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul] at hn
  have hle : (n.factorial : ℝ) ≤ bhargava S n := by
    exact_mod_cast Nat.le_of_dvd (pos hS n) (factorial_dvd hS n)
  exact hn.not_ge (hle.trans (bound n))

private noncomputable def tail (S : Set ℤ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / bhargava S (k + m)

private noncomputable def E : ℝ := ∑' k : ℕ, (1 : ℝ) / k.factorial

private theorem tail_bounds (hS : S.Infinite) (m : ℕ) :
    0 < tail S m ∧ (bhargava S m : ℝ) * tail S m ≤ E := by
  have hs := (summable_nat_add_iff m).mpr (real_sum hS)
  have he : Summable (fun k : ℕ => (1 : ℝ) / k.factorial) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  constructor
  · exact hs.tsum_pos (fun k => by positivity) 0 (by
      have hp := pos hS (0 + m)
      positivity)
  · unfold tail E
    rw [← tsum_mul_left]
    refine (hs.mul_left _).tsum_le_tsum ?_ he
    intro k
    have hp : (0 : ℝ) < bhargava S (k + m) := by exact_mod_cast pos hS _
    have hd : (k.factorial : ℝ) * bhargava S m ≤ bhargava S (k + m) := by
      exact_mod_cast Nat.le_of_dvd (pos hS _) (shift_dvd hS k m)
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
    exact hd

/- 假设总和等于有理数 q。乘以 q 的分母和 n!_S 后，总和与截至 n
的部分和都是整数，故余项也是整数。 -/
private theorem integral_tail (hS : S.Infinite) (q : ℚ)
    (hq : (q : ℝ) = ∑' k : ℕ, (1 : ℝ) / bhargava S k) (n : ℕ) :
    ∃ a : ℤ, (a : ℝ) = (q.den : ℝ) * bhargava S n * tail S (n + 1) := by
  let B : ℝ := (q.den : ℝ) * bhargava S n
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have htot : B * (q : ℝ) = ((q.num * (bhargava S n : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    unfold B
    field_simp
  let u (i : ℕ) : ℕ := q.den * (bhargava S n / bhargava S i)
  have hsum : B * (∑ i ∈ range (n + 1), (1 : ℝ) / bhargava S i) =
      ((∑ i ∈ range (n + 1), u i : ℕ) : ℝ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have hd := chain_dvd hS (Nat.le_of_lt_succ (mem_range.mp hi))
    have hp : (bhargava S i : ℝ) ≠ 0 := by exact_mod_cast (pos hS i).ne'
    unfold B u
    rw [Nat.cast_mul, Nat.cast_div hd hp]
    ring
  have hsplit : (∑ i ∈ range (n + 1), (1 : ℝ) / bhargava S i) + tail S (n + 1) =
      (q : ℝ) := ((real_sum hS).sum_add_tsum_nat_add (n + 1)).trans hq.symm
  refine ⟨q.num * (bhargava S n : ℤ) - ((∑ i ∈ range (n + 1), u i : ℕ) : ℤ), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, ← htot, ← hsum, ← mul_sub,
    sub_eq_of_eq_add' hsplit.symm]

private theorem irrational_sum (hS : S.Infinite) :
    Irrational (∑' n : ℕ, (1 : ℝ) / bhargava S n) := by
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : 0 ≤ E := tsum_nonneg fun _ => by positivity
  obtain ⟨n, hn⟩ := large_jump hS (q.den * E) (by positivity)
  obtain ⟨a, ha⟩ := integral_tail hS q hq n
  obtain ⟨ht, hu⟩ := tail_bounds hS (n + 1)
  have hp : (0 : ℝ) < bhargava S n := by exact_mod_cast pos hS n
  have hp' : (0 : ℝ) < bhargava S (n + 1) := by exact_mod_cast pos hS _
  have ha0 : (0 : ℝ) < a := by rw [ha]; positivity
  have ha1 : (a : ℝ) < 1 := by
    rw [ha]
    apply lt_of_mul_lt_mul_left _ hp'.le
    calc
      _ = ((q.den : ℝ) * bhargava S n) * (bhargava S (n + 1) * tail S (n + 1)) := by ring
      _ ≤ ((q.den : ℝ) * bhargava S n) * E := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = ((q.den : ℝ) * E) * bhargava S n := by ring
      _ < _ := by simpa using hn
  have h0 : 0 < a := by exact_mod_cast ha0
  have h1 : a < 1 := by exact_mod_cast ha1
  omega

end OMA.S_mo_201419_c2

open OMA.S_mo_201419_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201419_c2.main := by
  intro S hS
  exact ⟨abs_sum hS, irrational_sum hS⟩
