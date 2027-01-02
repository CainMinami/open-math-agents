-- corrects: mo-304295
import Mathlib

/-!
# 将整数区间无序划分为等差数列

原题 https://mathoverflow.net/questions/304295

将区间整体平移到从零开始。每个块都可以独立选取正公差。
指定一个元素后，它所在的块唯一，因此第一项给出了任意剩余集合上的精确递推。
后三个计数界对 n 和 t 一致成立，两种下界分别来自网格构造和区间分割。

固定 t 时，计数的对数与 n log n 同阶。对所有满足 3 ≤ t = O(log n)
的阈值，计数的双对数都渐近等价于 log n。当 t 与 log n 同阶时，
显式界还给出单对数的下界和上界，分别为 n log log n / log n 和 n 的常数倍。
-/

namespace OMA.S_mo_304295_c2

open Finset Filter Asymptotics
open scoped Topology

def progression (a d l : ℕ) : Finset ℕ :=
  (range l).image fun i => a + i * d

def IsBlock (t : ℕ) (B : Finset ℕ) : Prop :=
  t ≤ B.card ∧ ∃ a d : ℕ, 0 < d ∧ B = progression a d B.card

open Classical in
noncomputable def parts (t : ℕ) (U : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  U.powerset.powerset.filter fun P =>
    (∀ B ∈ P, IsBlock t B) ∧ ∀ x ∈ U, ∃! B, B ∈ P ∧ x ∈ B

noncomputable def count (t : ℕ) (U : Finset ℕ) : ℕ := (parts t U).card

open Classical in
noncomputable def choices (t : ℕ) (U : Finset ℕ) (x : ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter fun B => IsBlock t B ∧ x ∈ B

noncomputable def A (n t : ℕ) : ℕ := count t (range n)

theorem main :
    (∀ t : ℕ, 3 ≤ t → count t ∅ = 1 ∧
      ∀ (U : Finset ℕ) (x : ℕ), x ∈ U →
        count t U = ∑ B ∈ choices t U x, count t (U \ B)) ∧
    (∀ n t : ℕ, 3 ≤ t → A n t ≤ ((n + 1)^2)^(n / t)) ∧
    (∀ n t k : ℕ, 3 ≤ t → t + 4 * t^4 * k ≤ n → k^k ≤ A n t) ∧
    (∀ n t r : ℕ, 3 ≤ t → t + 3 * t * r ≤ n → t^r ≤ A n t) ∧
    (∀ t : ℕ, 3 ≤ t →
      (fun n : ℕ => Real.log (A n t)) =Θ[atTop] (fun n : ℕ => (n : ℝ) * Real.log n)) ∧
    (∀ T : ℕ → ℕ, (∀ᶠ n in atTop, 3 ≤ T n) →
      (fun n => (T n : ℝ)) =O[atTop] (fun n : ℕ => Real.log n) →
      Tendsto (fun n : ℕ => Real.log (Real.log (A n (T n))) / Real.log n) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_304295_c2
