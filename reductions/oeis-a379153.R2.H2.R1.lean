import OMAReductions.R_oeis_a379153_R2

namespace OMA.R_oeis_a379153_R2_H2_R1

open Filter Topology Finset
open OMA.S_oeis_a379153

/-- The signed digits, with one extra zero to give a nonempty cyclic index set. -/
def H1 : Prop :=
  let D := fun n : ℕ => Nat.digits 2 (apery n)
  let w := fun (n : ℕ) (j : Fin ((D n).length + 1)) =>
    if h : j.val < (D n).length then 2 * ((D n).get ⟨j.val, h⟩ : ℝ) - 1 else 0
  ∀ n : ℕ, 1 ≤ n → ((D n).length : ℝ) + 1 ≤ 10 * n ∧
    (∀ j, (w n j)^2 ≤ 1) ∧
    ∑ j, w n j = 2 * (a n : ℝ) - (D n).length

/-- A van der Corput estimate for an array with linearly growing row lengths. -/
def H2 : Prop :=
  ∀ (N : ℕ → ℕ) (w : ∀ n, Fin (N n + 1) → ℝ),
    (∀ n : ℕ, 1 ≤ n → (N n : ℝ) + 1 ≤ 10 * n) →
    (∀ n : ℕ, 1 ≤ n → ∀ j, (w n j)^2 ≤ 1) →
    (∀ i k : ℕ, i ≠ k →
    Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m, ∑ j : Fin (N n + 1),
      w n (j + Fin.ofNat (N n + 1) i) * w n (j + Fin.ofNat (N n + 1) k)) / (m : ℝ)^2)
      atTop (𝓝 0)) →
    Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m, (∑ j, w n j)^2) / (m : ℝ)^3)
      atTop (𝓝 0)

/-- Only the correlation of two fixed, distinct shifts is required. -/
def H3 : Prop :=
  let D := fun n : ℕ => Nat.digits 2 (apery n)
  let w := fun (n : ℕ) (j : Fin ((D n).length + 1)) =>
    if h : j.val < (D n).length then 2 * ((D n).get ⟨j.val, h⟩ : ℝ) - 1 else 0
  ∀ i k : ℕ, i ≠ k →
    Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m, ∑ j : Fin ((D n).length + 1),
      w n (j + Fin.ofNat ((D n).length + 1) i) * w n (j + Fin.ofNat ((D n).length + 1) k)) / (m : ℝ)^2)
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379153_R2.H2 := by
  intro digits estimate corr
  let D := fun n : ℕ => Nat.digits 2 (apery n)
  let w := fun (n : ℕ) (j : Fin ((D n).length + 1)) =>
    if h : j.val < (D n).length then 2 * ((D n).get ⟨j.val, h⟩ : ℝ) - 1 else 0
  have lim := estimate (fun n => (D n).length) w (fun n hn => (digits n hn).1)
    (fun n hn => (digits n hn).2.1) corr
  apply lim.congr'
  filter_upwards with m
  apply congrArg (fun x : ℝ => x / (m : ℝ)^3)
  apply sum_congr rfl
  intro n hn
  exact congrArg (fun x : ℝ => x^2) (digits n (mem_Icc.mp hn).1).2.2

end OMA.R_oeis_a379153_R2_H2_R1
