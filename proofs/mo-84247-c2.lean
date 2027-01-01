import OMAStatements.S_mo_84247_c2

open Polynomial (X C eval_add eval_monomial)
open Filter OMA.S_mo_84247_c2
open scoped Topology

noncomputable section
namespace DyadicPowerSum

private def A (f : ℕ → ℝ) (r : ℝ) := ∑' n, f n * (-r) ^ n

private def Regular (f : ℕ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => f n * (-r) ^ n)) ∧
  ∃ l, Tendsto (A f) (𝓝[<] 1) (𝓝 l)

private lemma inside : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    self_mem_nhdsWithin

private lemma near : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma regAdd {f g : ℕ → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun n => f n + g n) := by
  obtain ⟨sf, a, ha⟩ := hf
  obtain ⟨sg, b, hb⟩ := hg
  constructor
  · intro r hr h
    simp only [add_mul]
    exact (sf r hr h).add (sg r hr h)
  · refine ⟨a + b, (ha.add hb).congr' ?_⟩
    filter_upwards [inside] with r hr
    simp only [A, add_mul, (sf r hr.1 hr.2).tsum_add (sg r hr.1 hr.2)]

private lemma regMul {f : ℕ → ℝ} (hf : Regular f) (c : ℝ) :
    Regular (fun n => c * f n) := by
  obtain ⟨sf, a, ha⟩ := hf
  constructor
  · intro r hr h
    simp only [mul_assoc]
    exact (sf r hr h).mul_left c
  · refine ⟨c * a, (ha.const_mul c).congr' ?_⟩
    filter_upwards with r
    simp only [A, mul_assoc, tsum_mul_left]

private lemma regSum (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ s, Regular (f i)) : Regular (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by simp, 0, by unfold A; simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact regAdd (hf i (by simp)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma shift (f : ℕ → ℝ) (r : ℝ)
    (h : Summable (fun n => f n * (-r) ^ n)) :
    A f r = f 0 + (-r) * A (fun n => f (n+1)) r := by
  unfold A
  rw [h.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

/- 对次数归纳。前向差分降低次数，移位恒等式的分母 1+r 在极限处非零。 -/
private lemma regPow (k : ℕ) : Regular (fun n => (n : ℝ) ^ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let f := fun n : ℕ => (n : ℝ) ^ k
    let d := fun n => f (n+1) - f n
    have hd : Regular d := by
      have he : d = fun n : ℕ => ∑ i ∈ Finset.range k, (k.choose i : ℝ) * (n : ℝ) ^ i := by
        funext n
        simp [d, f, add_pow, Finset.sum_range_succ, mul_comm]
      rw [he]
      exact regSum _ (fun i n => (k.choose i : ℝ) * (n : ℝ) ^ i)
        fun i hi => regMul (ih i (Finset.mem_range.mp hi)) _
    have sf : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => f n * (-r) ^ n) := by
      intro r hr h
      exact summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs, abs_of_pos hr])
    refine ⟨sf, ?_⟩
    obtain ⟨sd, l, hl⟩ := hd
    refine ⟨_, ((tendsto_const_nhds (x := f 0) |>.sub (near.mul hl)).div
      (near.const_add 1) (by norm_num)).congr' ?_⟩
    filter_upwards [inside] with r hr
    have hs : A (fun n => f (n+1)) r = A d r + A f r := by
      unfold A
      rw [← (sd r hr.1 hr.2).tsum_add (sf r hr.1 hr.2)]
      apply tsum_congr
      intro n
      dsimp [d]
      ring
    have he := shift f r (sf r hr.1 hr.2)
    rw [hs] at he
    apply (div_eq_iff (by linarith [hr.1] : (1 : ℝ) + r ≠ 0)).2
    change f 0 - r * A d r = A f r * _
    linarith

private lemma regPoly (p : Polynomial ℝ) : Regular (fun n => p.eval (n : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact regAdd hp hq
  | monomial n a =>
    simp only [eval_monomial]
    exact regMul (regPow n) a

private lemma bstep (k : ℕ) (x : ℝ) :
    bernoulliFun (k+1) (1+x) = bernoulliFun (k+1) x + (k+1 : ℝ) * x ^ k := by
  have h := congrArg (fun p : Polynomial ℚ => (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X (k+1))
  simpa [bernoulliFun, Polynomial.map_comp, Polynomial.eval_comp, nsmul_eq_mul] using h

/- 相邻两个半格点的 Bernoulli 多项式之差给出交错求和所需的离散原函数。 -/
private def E (k : ℕ) (n : ℕ) :=
  (bernoulliFun (k+1) (((n : ℝ)+2)/2) - bernoulliFun (k+1) (((n : ℝ)+1)/2)) /
    (k+1 : ℝ)

private lemma regE (k : ℕ) : Regular (E k) := by
  let b := (Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℝ)
  let p := (b.comp ((X + C 2) * C (2 : ℝ)⁻¹) -
    b.comp ((X + C 1) * C (2 : ℝ)⁻¹)) * C ((k:ℝ)+1)⁻¹
  have he : E k = fun n : ℕ => p.eval (n : ℝ) := by
    funext n
    simp [E, p, b, bernoulliFun, Polynomial.eval_comp, div_eq_mul_inv]
  rw [he]
  exact regPoly p

private lemma estep (k n : ℕ) :
    E k n + E k (n+1) = (((n : ℝ)+1)/2) ^ k := by
  unfold E
  push_cast
  rw [show ((n:ℝ)+1+2)/2 = 1 + ((n:ℝ)+1)/2 by ring,
      show ((n:ℝ)+1+1)/2 = ((n:ℝ)+2)/2 by ring, bstep]
  field_simp
  ring

private lemma value (k : ℕ) :
    ((-E k 0 : ℝ) : ℂ) = (2 - ((2 : ℂ) ^ k)⁻¹) * riemannZeta (-(k : ℂ)) := by
  rw [riemannZeta_neg_nat_eq_bernoulli']
  unfold E
  rw [Nat.cast_zero, zero_add, zero_add, div_self (by norm_num : (2:ℝ) ≠ 0),
    one_div, bernoulliFun_eval_half]
  have hb : bernoulliFun (k+1) 1 = (bernoulli' (k+1) : ℝ) := by
    rw [bernoulliFun, Polynomial.eval_one_map, Polynomial.bernoulli_eval_one]
    simp
  rw [hb]
  cases k with
  | zero => norm_num [bernoulli_one, bernoulli'_one]
  | succ k =>
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1+1 ≠ 1)]
    push_cast
    rw [pow_succ (2 : ℂ) (k+1)]
    field_simp
    ring

/- 移位后只剩边界项和 (1-r) 乘以一个有有限极限的函数。 -/
private lemma altLimit (k : ℕ) :
    Tendsto (fun r : ℝ => -r * A (fun n => (((n:ℝ)+1)/2)^k) r)
      (𝓝[<] 1) (𝓝 (-E k 0)) := by
  obtain ⟨s, l, hl⟩ := regE k
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub near).mul hl
  have hu := ht.sub (tendsto_const_nhds (x := E k 0))
  rw [sub_self, zero_mul, zero_sub] at hu
  refine hu.congr' ?_
  filter_upwards [inside] with r hr
  have hs := s r hr.1 hr.2
  have hs' : Summable (fun n => E k (n+1) * (-r)^n) := by
    have h := ((summable_nat_add_iff 1).mpr hs).mul_right (-r)⁻¹
    simpa [pow_succ, mul_assoc, hr.1.ne'] using h
  have hadd : A (fun n => (((n:ℝ)+1)/2)^k) r =
      A (E k) r + A (fun n => E k (n+1)) r := by
    unfold A
    rw [← hs.tsum_add hs']
    apply tsum_congr
    intro n
    simp only [← estep, add_mul]
  rw [hadd]
  linarith [shift (E k) r hs]

private lemma sdamped (k : ℕ) {r : ℝ} (hr : 0 < r) (h : r < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * r^(n+1)) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr])
  simpa using (summable_nat_add_iff 1).mpr hs

/- 把细网格拆成奇偶两部分，偶数项恰为粗网格项。 -/
private lemma splitSum (k : ℕ) {r : ℝ} (hr : 0 < r) (h : r < 1) :
    -r * A (fun n => (((n:ℝ)+1)/2)^k) r =
      2 * damped k (r^2) - ((2:ℝ)^k)⁻¹ * damped k r := by
  let f := fun n : ℕ => ((n:ℝ)+1)^k * r^(n+1)
  have sf : Summable f := sdamped k hr h
  have so : Summable (fun n => f (2*n+1)) :=
    sf.comp_injective (i := fun n => 2*n+1) (by intro a b hab; dsimp at hab; omega)
  have se : Summable (fun n => f (2*n)) :=
    sf.comp_injective (i := fun n => 2*n) (by intro a b hab; dsimp at hab; omega)
  have ho : (∑' n, f (2*n+1)) = (2:ℝ)^k * damped k (r^2) := by
    unfold damped
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring, mul_pow, ← pow_mul,
      show 2*n+1+1 = 2*(n+1) by omega]
    ring
  have ha : -r * A (fun n => (((n:ℝ)+1)/2)^k) r =
      ((2:ℝ)^k)⁻¹ * (∑' n, (-1:ℝ)^(n+1) * f n) := by
    unfold A
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f]
    rw [div_pow, ← mul_assoc, mul_comm (-r), mul_assoc, ← pow_succ', neg_eq_neg_one_mul r,
      mul_pow]
    ring
  have heq : (∑' n, (-1:ℝ)^(n+1) * f n) =
      -(∑' n, f (2*n)) + ∑' n, f (2*n+1) := by
    let g := fun n : ℕ => (-1:ℝ)^(n+1) * f n
    have ge : (fun n => g (2*n)) = fun n => -f (2*n) := by
      funext n
      simp [g, pow_succ, pow_mul]
    have go : (fun n => g (2*n+1)) = fun n => f (2*n+1) := by
      funext n
      simp [g, pow_succ, pow_mul]
    have sge : Summable (fun n => g (2*n)) := ge.symm ▸ se.neg
    have sgo : Summable (fun n => g (2*n+1)) := go.symm ▸ so
    change (∑' n, g n) = _
    rw [← tsum_even_add_odd (f := g) sge sgo, ge, go, tsum_neg]
  have hd : damped k r = (∑' n, f (2*n)) + ∑' n, f (2*n+1) :=
    (tsum_even_add_odd (f := f) se so).symm
  rw [ha, heq, hd, ho]
  field_simp
  ring

/- 原阻尼和至少与几何级数一样快地发散，故减项系数唯一。 -/
private lemma noFinite (k : ℕ) (l : ℝ) (hl : Tendsto (damped k) (𝓝[<] 1) (𝓝 l)) :
    False := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub near).mul (hl.const_add 1)
  rw [sub_self, zero_mul] at h
  have hh : (1:ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [inside] with r hr
    have hs := summable_geometric_of_lt_one hr.1.le hr.2
    have ht : (1-r)⁻¹ ≤ 1 + damped k r := by
      rw [← tsum_geometric_of_lt_one hr.1.le hr.2, hs.tsum_eq_zero_add, pow_zero]
      apply add_le_add_right
      refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 1).mpr hs) (sdamped k hr.1 hr.2)
      intro n
      exact le_mul_of_one_le_left (pow_nonneg hr.1.le _)
        (one_le_pow₀ (by simp))
    change 1 ≤ (1-r) * (1 + damped k r)
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (sub_pos.mpr hr.2)).mp ht
  exact one_ne_zero (le_antisymm hh zero_le_one)

end DyadicPowerSum

open DyadicPowerSum

theorem OMA.solution : type_of% @OMA.S_mo_84247_c2.main := by
  intro k c L
  have ht : Tendsto (fun r : ℝ => 2 * damped k (r^2) - ((2:ℝ)^k)⁻¹ * damped k r)
      (𝓝[<] 1) (𝓝 (-E k 0)) := by
    refine (altLimit k).congr' ?_
    filter_upwards [inside] with r hr
    exact splitSum k hr.1 hr.2
  constructor
  · intro h
    have hc : c = ((2:ℝ)^k)⁻¹ := by
      by_contra hn
      have hd := (ht.sub h).div_const (c - ((2:ℝ)^k)⁻¹)
      refine noFinite k _ (hd.congr' ?_)
      filter_upwards with r
      apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
      ring
    subst c
    exact ⟨rfl, by rw [tendsto_nhds_unique h ht, value]⟩
  · rintro ⟨rfl, h⟩
    have he : L = -E k 0 := Complex.ofReal_injective (h.trans (value k).symm)
    rwa [he]

end
