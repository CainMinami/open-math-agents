import OMAReductions.R_oeis_a171749_R2

/-!
Separate the distribution of polynomial values within each interval from
the two sums over moduli. H1 is a weighted discrepancy estimate for
a periodic function of mean zero. H2 and H3 concern only the densities
of roots in a single period, and contain no long sum over the block.
-/

namespace OMA.R_oeis_a171749_R2_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ f w : ℕ → ℝ,
    (∀ k, f (k+d) = f k) → (∑ k ∈ range d, f k) = 0 →
    (∀ k, |f k| ≤ 1) → Monotone w → (∀ k, 0 ≤ w k) →
    ∀ n : ℕ, |∑ k ∈ range n, f k * w k| ≤ 2 * d * w n

def H2 : Prop :=
  let g := fun k : ℕ => 16*k^2+30*k+13
  let density := fun d : ℕ => (∑ k ∈ range d, if d ∣ g k then (1 : ℝ) else 0) / d
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    -(1/2 : ℝ) ≤ Real.log (g (2*N^3)) *
      ∑ d ∈ Icc 1 N, (μ d : ℝ) * density d

def H3 : Prop :=
  let g := fun k : ℕ => 16*k^2+30*k+13
  let density := fun d : ℕ => (∑ k ∈ range d, if d ∣ g k then (1 : ℝ) else 0) / d
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (4 : ℝ) ≤ -(∑ d ∈ Icc 1 N, (μ d : ℝ) * density d * Real.log d)

lemma sum_shift (d : ℕ) (f : ℕ → ℝ) (hp : ∀ k, f (k+d) = f k) (a : ℕ) :
    (∑ k ∈ range d, f (a+k)) = ∑ k ∈ range d, f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have eq := sum_range_succ' (fun k => f (a+k)) d
    rw [sum_range_succ, hp] at eq
    have h : (∑ k ∈ range d, f (a+(k+1))) = ∑ k ∈ range d, f (a+k) := by
      simp only [Nat.add_zero] at eq
      linarith
    rw [← ih, ← h]
    exact sum_congr rfl fun k _ => by rw [show a+1+k = a+(k+1) by omega]

lemma centered (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) (hb : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (hp : ∀ k, f (k+d) = f k) (a : ℕ) :
    let r := (∑ k ∈ range d, f k) / d
    (∑ k ∈ range d, (f (a+k) - r)) = 0 ∧ ∀ k, |f (a+k)-r| ≤ 1 := by
  intro r
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn : 0 ≤ r := div_nonneg (sum_nonneg fun k _ => (hb k).1) hd'.le
  have hu : r ≤ 1 := by
    apply (div_le_iff₀ hd').mpr
    calc
      _ ≤ ∑ _k ∈ range d, (1 : ℝ) := sum_le_sum fun k _ => (hb k).2
      _ = _ := by simp
  constructor
  · rw [sum_sub_distrib, sum_shift d f hp, sum_const, card_range, nsmul_eq_mul]
    unfold r
    rw [mul_div_cancel₀ _ hd'.ne', sub_self]
  · intro k
    rw [abs_le]
    have h := hb (a+k)
    constructor <;> linarith

lemma poly_period (d k : ℕ) :
    d ∣ 16*(k+d)^2+30*(k+d)+13 ↔ d ∣ 16*k^2+30*k+13 := by
  rw [show 16*(k+d)^2+30*(k+d)+13 = 16*k^2+30*k+13 + d*(32*k+16*d+30) by ring]
  exact Nat.dvd_add_left (Nat.dvd_mul_right d (32*k+16*d+30))

lemma poly_mono : Monotone (fun k : ℕ => 16*k^2+30*k+13) := by
  intro a b hab
  dsimp
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2))
    (Nat.mul_le_mul_left _ hab)) _

lemma log_bound (N : ℕ) (hN : 1000000 ≤ N) :
    Real.log (↑(16*(2*N^3)^2+30*(2*N^3)+13 : ℕ)) ≤ (N : ℝ) / 4 := by
  have h : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have a : (1 : ℝ) ≤ (N : ℝ)^3 := one_le_pow₀ (by linarith)
  have b : (N : ℝ)^3 ≤ (N : ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hpoly : (↑(16*(2*N^3)^2+30*(2*N^3)+13 : ℕ) : ℝ) ≤ 200 * (N : ℝ)^6 := by
    push_cast
    linarith
  calc
    _ ≤ Real.log (200 * (N : ℝ)^6) := Real.log_le_log (by positivity) hpoly
    _ = Real.log 200 + 6 * (Real.log 100 + Real.log ((N : ℝ)/100)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_div hpos.ne' (by norm_num)]
      norm_num
    _ ≤ _ := by
      linarith only [h, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 200 by norm_num),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 100 by positivity)]

lemma small_factors (m N : ℕ) (hm : m ≠ 0) :
    (∑ x ∈ m.divisorsAntidiagonal with x.1 ≤ N, (μ x.1 : ℝ) * Real.log x.2) =
      ∑ d ∈ Icc 1 N, (μ d : ℝ) *
        ((if d ∣ m then (1 : ℝ) else 0) * (Real.log m - Real.log d)) := by
  calc
    _ = ∑ d ∈ Icc 1 N with d ∣ m, (μ d : ℝ) * (Real.log m - Real.log d) := by
      apply sum_bij (fun x _ => x.1)
      · intro x hx
        obtain ⟨h, hb⟩ := mem_filter.mp hx
        have hp := (Nat.mem_divisorsAntidiagonal.mp h).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal h), hb⟩, ⟨x.2, hp.symm⟩⟩
      · intro x hx y hy hxy
        have ex := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hx).1).1
        have ey := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hy).1).1
        have hp := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal
          (mem_filter.mp hx).1)
        apply Prod.ext hxy
        apply Nat.eq_of_mul_eq_mul_left hp
        rw [ex, hxy, ey]
      · intro d hd
        obtain ⟨h, hdiv⟩ := mem_filter.mp hd
        exact ⟨(d,m/d), mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_div_cancel' hdiv, hm⟩, (mem_Icc.mp h).2⟩, rfl⟩
      · intro x hx
        have h := (mem_filter.mp hx).1
        have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal h
        have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal h
        have hl : Real.log m = Real.log x.1 + Real.log x.2 := by
          rw [← (Nat.mem_divisorsAntidiagonal.mp h).1, Nat.cast_mul,
            Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
        rw [hl, add_sub_cancel_left]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ m <;> simp [h]

lemma error_one (h : H1) (N d : ℕ) (hN : 1000000 ≤ N) (hd : d ∈ Icc 1 N) :
    let g := fun k : ℕ => 16*k^2+30*k+13
    let f := fun k : ℕ => if d ∣ g k then (1 : ℝ) else 0
    let r := (∑ k ∈ range d, f k) / d
    let w := fun k : ℕ => Real.log (g k) - Real.log d
    (∑ k ∈ Ico (N^3) (2*N^3), (μ d : ℝ) * r * w k) - (N : ℝ)^2 / 2 ≤
      ∑ k ∈ Ico (N^3) (2*N^3), (μ d : ℝ) * (f k * w k) := by
  intro g f r w
  obtain ⟨hd, hdN⟩ := mem_Icc.mp hd
  have hp : ∀ k, f (k+d) = f k := by
    intro k
    simp only [f, g, poly_period]
  have hb : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := by
    intro k
    unfold f
    split <;> norm_num
  obtain ⟨hz, hu⟩ := centered d hd f hb hp (N^3)
  have ht : ∀ k, f (N^3+(k+d)) - r = f (N^3+k) - r := by
    intro k
    rw [← add_assoc, hp]
  have hw : Monotone (fun k => w (N^3+k)) := by
    intro i j hij
    refine sub_le_sub ?_ le_rfl
    exact Real.log_le_log (by unfold g; positivity)
      (by exact_mod_cast poly_mono (Nat.add_le_add_left hij (N^3)))
  have hw0 : ∀ k, 0 ≤ w (N^3+k) := by
    intro k
    apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast (show 0 < d from hd))
    have hn := Nat.le_self_pow (by decide : 3 ≠ 0) N
    exact_mod_cast (show d ≤ g (N^3+k) by unfold g; omega)
  have hs := h d hd (fun k => f (N^3+k)-r) (fun k => w (N^3+k)) ht hz hu hw hw0 (N^3)
  have hwN : w (N^3+N^3) ≤ (N : ℝ) / 4 := by
    rw [← two_mul]
    exact (sub_le_self _ (Real.log_nonneg (by exact_mod_cast hd))).trans (log_bound N hN)
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  have he : |(μ d : ℝ) * (∑ k ∈ Ico (N^3) (2*N^3), (f k-r) * w k)| ≤
      (N : ℝ)^2 / 2 := by
    rw [sum_Ico_eq_sum_range, show 2*N^3-N^3 = N^3 by omega, abs_mul]
    calc
      _ ≤ 1 * (2 * (d : ℝ) * w (N^3+N^3)) :=
        mul_le_mul hm hs (abs_nonneg _) zero_le_one
      _ ≤ 1 * (2 * (N : ℝ) * ((N : ℝ) / 4)) := by
        have hr : (d : ℝ) ≤ N := by exact_mod_cast hdN
        exact mul_le_mul_of_nonneg_left (mul_le_mul (by gcongr) hwN (hw0 (N^3))
          (by positivity)) zero_le_one
      _ = _ := by ring
  have hl := (abs_le.mp he).1
  rw [mul_sum] at hl
  simp only [sub_mul, mul_sub, ← mul_assoc, sum_sub_distrib] at hl
  simp only [← mul_assoc]
  linarith only [hl]

lemma expected (h₂ : H2) (h₃ : H3) :
    let g := fun k : ℕ => 16*k^2+30*k+13
    let r := fun d : ℕ => (∑ k ∈ range d, if d ∣ g k then (1 : ℝ) else 0) / d
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∀ k : ℕ, k ≤ 2*N^3 →
      (7/2 : ℝ) ≤ ∑ d ∈ Icc 1 N,
        (μ d : ℝ) * r d * (Real.log (g k) - Real.log d) := by
  intro g r
  obtain ⟨A, ha⟩ := h₂
  obtain ⟨B, hb⟩ := h₃
  refine ⟨A+B, ?_⟩
  intro N hN k hk
  let S := ∑ d ∈ Icc 1 N, (μ d : ℝ) * r d
  have hlo : -(1/2 : ℝ) ≤ Real.log (g (2*N^3)) * S := ha N (by omega)
  have hlog : -(1/2 : ℝ) ≤ Real.log (g k) * S := by
    rcases le_total 0 S with hs | hs
    · exact le_trans (by norm_num : -(1/2 : ℝ) ≤ 0)
        (mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ g k by unfold g; omega))) hs)
    · exact hlo.trans (mul_le_mul_of_nonpos_right
        (Real.log_le_log (by unfold g; positivity) (by exact_mod_cast poly_mono hk)) hs)
  have hc : (4 : ℝ) ≤ -(∑ d ∈ Icc 1 N, (μ d : ℝ) * r d * Real.log d) :=
    hb N (by omega)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold S at hlog
  linarith only [hlog, hc]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a171749_R2.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨B, hb⟩ := expected h₂ h₃
  refine ⟨B+1000000, ?_⟩
  intro N hN
  let g := fun k : ℕ => 16*k^2+30*k+13
  let f := fun d k : ℕ => if d ∣ g k then (1 : ℝ) else 0
  let r := fun d : ℕ => (∑ k ∈ range d, f d k) / d
  let w := fun d k : ℕ => Real.log (g k) - Real.log d
  let I := Ico (N^3) (2*N^3)
  let D := Icc 1 N
  have hc : I.card = N^3 := by
    unfold I
    rw [Nat.card_Ico]
    omega
  have hd : D.card = N := by
    unfold D
    rw [Nat.card_Icc]
    omega
  have he : ∑ k ∈ I, (7/2 : ℝ) ≤
      ∑ k ∈ I, ∑ d ∈ D, (μ d : ℝ) * r d * w d k :=
    sum_le_sum fun k hk => hb N (by omega) k (mem_Ico.mp hk).2.le
  have herr : ∑ d ∈ D, ((∑ k ∈ I, (μ d : ℝ) * r d * w d k) - (N : ℝ)^2 / 2) ≤
      ∑ d ∈ D, ∑ k ∈ I, (μ d : ℝ) * (f d k * w d k) :=
    sum_le_sum fun d h => error_one h₁ N d (by omega) h
  rw [sum_const, hc, nsmul_eq_mul, Nat.cast_pow, sum_comm] at he
  rw [sum_sub_distrib, sum_const, hd, nsmul_eq_mul] at herr
  calc
    _ ≤ ∑ d ∈ D, ∑ k ∈ I, (μ d : ℝ) * (f d k * w d k) := by
      linarith only [he, herr]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => (small_factors (g k) N (by unfold g; omega)).symm

end OMA.R_oeis_a171749_R2_H1_R1
