import OMAStatements.S_mo_382643_c2

open Filter Topology
namespace ZetaFamily

noncomputable def remSeq (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => remSeq a x n - (⌊remSeq a x n / a n⌋₊ : ℝ) * a n

lemma expand {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable a)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ d : ℕ → ℕ, HasSum (fun n => (d n : ℝ) * a n) x := by
  let r := remSeq a x
  let d := fun n => ⌊r n / a n⌋₊
  have step (n : ℕ) : r (n+1) = r n - (d n : ℝ) * a n := by
    simp only [r, d, remSeq]
  have nn (n : ℕ) : 0 ≤ r n := by
    induction n with
    | zero => simpa [r, remSeq] using hx
    | succ n ih =>
      rw [step, sub_nonneg]
      exact (le_div_iff₀ (ha n)).mp (Nat.floor_le (div_nonneg ih (ha n).le))
  have small (n : ℕ) : r (n+1) ≤ a n := by
    have h : r n < ((d n : ℝ) + 1) * a n :=
      (div_lt_iff₀ (ha n)).mp (Nat.lt_floor_add_one _)
    rw [step]
    linarith
  have lim : Tendsto r atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hs.tendsto_atTop_zero (fun n => nn (n+1)) small
  refine ⟨d, (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg (d n)) (ha n).le) x).mpr ?_⟩
  have tel (n : ℕ) : ∑ i ∈ Finset.range n, (d i : ℝ) * a i = x - r n := by
    induction n with
    | zero => simp [r, remSeq]
    | succ n ih => rw [Finset.sum_range_succ, ih, step]; ring
  simp_rw [tel]
  simpa using (tendsto_const_nhds (x := x)).sub lim

noncomputable def term (s : ℝ) (m : ℕ) := 1 / ((m : ℝ) + 2) ^ s
noncomputable def z (s : ℝ) := ∑' m, term s m

lemma sm {s : ℝ} (h : 1 < s) : Summable (term s) := by
  unfold term
  simpa [term] using (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_rpow.mpr h)

lemma zp {s : ℝ} (h : 1 < s) : 0 < z s := by
  exact (sm h).tsum_pos (fun m => by unfold term; positivity) 0 (by unfold term; positivity)

lemma zeta {s : ℝ} (h : 1 < s) : riemannZeta (s : ℂ) - 1 = ↑(z s) := by
  have hs : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr h)
  have eq : riemannZeta (s : ℂ) = ↑(∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using h), Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    simp
  rw [eq, hs.tsum_eq_zero_add]
  simp [z, term, add_assoc, one_add_one_eq_two]

lemma anti {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : z t ≤ z s := by
  apply (sm (hs.trans_le hst)).tsum_le_tsum _ (sm hs)
  intro m
  unfold term
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hst)

lemma half {s : ℝ} (hs : 1 < s) : z (s+1) ≤ 1/2 * z s := by
  unfold z
  rw [← tsum_mul_left]
  apply (sm (show 1 < s+1 by linarith)).tsum_le_tsum _ ((sm hs).mul_left _)
  intro m
  unfold term
  rw [Real.rpow_add_one (by positivity : (m : ℝ) + 2 ≠ 0), mul_comm (1 / 2 : ℝ),
    ← div_div, mul_one_div]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma base {p : ℕ} (hp : 0 < p) :
    Summable (fun n : ℕ => z ((n : ℝ) + 2) ^ p) := by
  have hq : (1/2 : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hp.ne'
  refine Summable.of_nonneg_of_le
    (fun n => pow_nonneg (zp (by linarith [Nat.cast_nonneg (α := ℝ) n])).le p) ?_
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left (z 2 ^ p))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 2 = n + 2 + 1 by ring, pow_succ, ← mul_assoc]
    have hn : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ (1/2 * z ((n : ℝ) + 2)) ^ p :=
        pow_le_pow_left₀ (zp (by linarith)).le (half hn) _
      _ = z ((n : ℝ) + 2) ^ p * (1/2) ^ p := by rw [mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

end ZetaFamily

open ZetaFamily

theorem OMA.solution : type_of% @OMA.S_mo_382643_c2.main := by
  intro p hp
  let b := fun n : ℕ => z ((n : ℝ) + 2) ^ p
  have hb : Summable b := base hp
  refine ⟨↑(∑' n, b n), ?_, ?_⟩
  · have eq (n : ℕ) : riemannZeta ((n : ℂ) + 2) - 1 = ↑(z ((n : ℝ) + 2)) := by
      simpa using zeta (s := (n : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp_rw [eq]
    simpa only [b, Complex.ofReal_pow] using Complex.hasSum_ofReal.mpr hb.hasSum
  intro v hv
  let a := fun n : ℕ => z ((n : ℝ) + v + 2) ^ p
  have hvn (n : ℕ) : 1 < (n : ℝ) + v + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha (n : ℕ) : 0 < a n := pow_pos (zp (hvn n)) p
  have le (n : ℕ) : a n ≤ b n :=
    pow_le_pow_left₀ (zp (hvn n)).le
      (anti (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)) p
  have sa := Summable.of_nonneg_of_le (fun n => (ha n).le) le hb
  obtain ⟨d, hd⟩ := expand ha sa (sub_nonneg.mpr (sa.tsum_le_tsum le hb))
  refine ⟨fun n => d n + 1, fun n => Nat.succ_pos _, ?_⟩
  have sum : HasSum (fun n => ((d n : ℝ) + 1) * a n) (∑' n, b n) := by
    simpa only [add_mul, one_mul, sub_add_cancel] using hd.add sa.hasSum
  have eq (n : ℕ) : riemannZeta ((n : ℂ) + v + 2) - 1 =
      ↑(z ((n : ℝ) + v + 2)) := by simpa using zeta (hvn n)
  simp_rw [eq]
  simpa only [a, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_pow, Nat.cast_add, Nat.cast_one] using
    Complex.hasSum_ofReal.mpr sum
