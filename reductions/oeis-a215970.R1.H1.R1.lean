import OMAReductions.R_oeis_a215970_R1

/-!
Linearize the logarithm of each local factor at zero. The first-order
terms form a signed sum of reciprocal primes in arithmetic progressions.
The series of higher-order terms is absolutely convergent by a quadratic
bound, so the numerical question can be posed in terms of additive
constants, without estimating a conditionally convergent product.
-/

namespace OMA.R_oeis_a215970_R1_H1_R1

open Finset Filter Topology

def H1 : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → |Real.log (1-x) + x| ≤ 2*x^2

def H2 : Prop :=
  ∀ f : ℕ → ℝ, ∀ C : ℝ, 0 ≤ C →
    (∀ p : ℕ, p.Prime → |f p| ≤ C / (p : ℝ)^2) →
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, f p) atTop
      (𝓝 (∑' p : ℕ, if p.Prime then f p else 0))

def H3 : Prop :=
  ∃ m : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N,
    if p = 2 then 0 else (1 - (if 131072 ∣ p-1 then 65536 else 0 : ℝ)) / p)
    atTop (𝓝 m)

def H4 : Prop :=
  let u := fun p : ℕ => (if 131072 ∣ p-1 then 65536 else 0 : ℝ) / p
  let r := fun x : ℝ => Real.log (1-x) + x
  let t := ∑' p : ℕ, if p.Prime then
    (if p = 2 then 0 else r (u p) - r (1 / p)) else 0
  ∀ m : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N,
    if p = 2 then 0 else (1 - (if 131072 ∣ p-1 then 65536 else 0 : ℝ)) / p)
    atTop (𝓝 m) →
    |Real.exp (m + t) / 65536 - 0.000170833| ≤ 1 / 10^9

lemma local_bounds {p : ℕ} (hp : p.Prime) :
    let u := (if 131072 ∣ p-1 then 65536 else 0 : ℝ) / p
    (0 ≤ u ∧ u ≤ 1/2) ∧ u ≤ 65536/p ∧ (1 : ℝ)/p ≤ 1/2 := by
  intro u
  have hr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) := by linarith
  refine ⟨⟨by unfold u; split <;> positivity, ?_⟩, ?_, ?_⟩
  · unfold u
    split
    next hd =>
      have hn : 131072 ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) hd
      have hle : (131072 : ℝ) ≤ p := by exact_mod_cast (show 131072 ≤ p by omega)
      exact (div_le_iff₀ hpos).mpr (by linarith)
    next => norm_num
  · unfold u
    exact div_le_div_of_nonneg_right (by split <;> norm_num) hpos.le
  · exact (div_le_iff₀ hpos).mpr (by linarith)

lemma correction_bound (h : H1) {p : ℕ} (hp : p.Prime) :
    let u := (if 131072 ∣ p-1 then 65536 else 0 : ℝ) / p
    let r := fun x : ℝ => Real.log (1-x) + x
    |(if p = 2 then 0 else r u - r (1 / p))| ≤
      (2 * 65536^2 + 2) / (p : ℝ)^2 := by
  intro u r
  obtain ⟨⟨hl, hu⟩, hv, hw⟩ := local_bounds hp
  split
  · rw [abs_zero]
    positivity
  calc
    _ ≤ |r u| + |r (1 / p)| := abs_sub _ _
    _ ≤ 2 * u^2 + 2 * (1 / (p : ℝ))^2 := add_le_add (h u hl hu) (h _ (by positivity) hw)
    _ ≤ 2 * (65536 / (p : ℝ))^2 + 2 * (1 / (p : ℝ))^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hv 2) (by norm_num)) le_rfl
    _ = _ := by rw [div_pow, div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc, mul_one,
                    ← add_div]

lemma exp_local {p : ℕ} (hp : p.Prime) :
    let a : ℝ := if 131072 ∣ p-1 then 65536 else 0
    let r := fun x : ℝ => Real.log (1-x) + x
    Real.exp ((if p = 2 then 0 else (1-a) / p) +
      (if p = 2 then 0 else r (a / p) - r (1 / p))) =
      if p = 2 then 1 else (1 - a / p) / (1 - 1 / p) := by
  intro a r
  by_cases he : p = 2
  · simp [he]
  simp only [if_neg he]
  obtain ⟨⟨_, hu⟩, _, hw⟩ := local_bounds hp
  have hpos : 0 < 1 - a / p := by change a / p ≤ 1/2 at hu; linarith
  have hpos' : 0 < (1 : ℝ) - 1 / p := by linarith
  rw [show (1-a) / p + (r (a / p) - r (1 / p)) =
      Real.log (1 - a / p) - Real.log (1 - 1 / (p : ℝ)) by unfold r; ring,
    Real.exp_sub, Real.exp_log hpos, Real.exp_log hpos']

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215970_R1.H1 := by
  rintro h₁ h₂ ⟨m, hm⟩ h₄
  let a := fun p : ℕ => (if 131072 ∣ p-1 then 65536 else 0 : ℝ)
  let r := fun x : ℝ => Real.log (1-x) + x
  let L := fun p : ℕ => if p = 2 then 0 else (1-a p) / p
  let R := fun p : ℕ => if p = 2 then 0 else r (a p / p) - r (1 / p)
  let t := ∑' p : ℕ, if p.Prime then R p else 0
  have hL : Tendsto (fun N => ∑ p ∈ Nat.primesBelow N, L p) atTop (𝓝 m) := hm
  have hR : Tendsto (fun N => ∑ p ∈ Nat.primesBelow N, R p) atTop (𝓝 t) :=
    h₂ R (2 * 65536^2 + 2) (by positivity) (fun _ hp => correction_bound h₁ hp)
  refine ⟨Real.exp (m + t) / 65536, h₄ m hm, ?_⟩
  apply (((hL.add hR).rexp).div_const 65536).congr'
  filter_upwards with N
  refine congrArg (fun x : ℝ => x / 65536) ?_
  rw [← sum_add_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  exact exp_local (Nat.prime_of_mem_primesBelow hp)

end OMA.R_oeis_a215970_R1_H1_R1
