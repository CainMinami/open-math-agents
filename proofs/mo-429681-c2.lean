import OMAStatements.S_mo_429681_c2
import Mathlib

namespace Theta429681

open OMA.S_mo_429681_c2

/-- Split the Cauchy square at index `n + 1` into its two end terms and the middle. -/
lemma conv_split (g : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), g i * g (n + 1 - i)
      = 2 * g 0 * g (n + 1) + ∑ i ∈ Finset.range n, g (i + 1) * g (n - i) := by
  have : ∀ i ∈ Finset.range n, g (i + 1) * g (n + 1 - (i + 1)) = g (i + 1) * g (n - i) := by
    intro i _
    congr 2
    omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl this]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

/-- The square-root recursion. -/
noncomputable def sq (a : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((a (n + 1) : ℚ) - ∑ i : Fin n, sq a (i.val + 1) * sq a (n - i.val)) / 2
decreasing_by
  all_goals (have := i.isLt; omega)

lemma sq_succ (a : ℕ → ℤ) (n : ℕ) :
    sq a (n + 1) = ((a (n + 1) : ℚ) - ∑ i ∈ Finset.range n, sq a (i + 1) * sq a (n - i)) / 2 := by
  rw [sq, Finset.sum_range (fun i => sq a (i + 1) * sq a (n - i))]

lemma sq_isSqrt (a : ℕ → ℤ) (ha : a 0 = 1) : IsSqrt a (sq a) := by
  refine ⟨by rw [sq], fun n => ?_⟩
  cases n with
  | zero => simp [sq, ha]
  | succ n =>
    rw [conv_split, sq_succ]
    have h0 : sq a 0 = 1 := by rw [sq]
    rw [h0]
    ring

lemma integral (a : ℕ → ℤ) (hev : ∀ n, 0 < n → Even (a n)) (g : ℕ → ℚ) (hg : IsSqrt a g) :
    ∀ n, ∃ k : ℤ, (2 : ℚ) ^ n * g (n + 1) = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨h0, hc⟩ := hg
    have hrec := hc (n + 1)
    rw [conv_split, h0] at hrec
    obtain ⟨m, hm⟩ := hev (n + 1) (Nat.succ_pos n)
    choose! K hK using ih
    -- each middle term is `2 · (2^i g(i+1)) · (2^(n-i-1) g(n-i))`, twice an integer product
    have hmid : ∀ i ∈ Finset.range n,
        (2 : ℚ) ^ n * (g (i + 1) * g (n - i)) = 2 * ((K i : ℚ) * (K (n - i - 1) : ℚ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e1 := hK i hi'
      have e2 := hK (n - i - 1) (by omega)
      rw [← e1, ← e2]
      have hn : n - i - 1 + 1 = n - i := by omega
      rw [hn]
      have hp : (2 : ℚ) ^ n = 2 * (2 ^ i * 2 ^ (n - i - 1)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      rw [hp]
      ring
    refine ⟨2 ^ n * m - ∑ i ∈ Finset.range n, K i * K (n - i - 1), ?_⟩
    have hsum : (2 : ℚ) ^ n * ∑ i ∈ Finset.range n, g (i + 1) * g (n - i) =
        2 * ∑ i ∈ Finset.range n, ((K i : ℚ) * (K (n - i - 1) : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hmid
    have ham : ((a (n + 1) : ℤ) : ℚ) = 2 * (m : ℚ) := by rw [hm]; push_cast; ring
    push_cast
    have key : (2 : ℚ) ^ n * (2 * g (n + 1)) =
        (2 : ℚ) ^ n * (a (n + 1) : ℚ) - (2 : ℚ) ^ n * ∑ i ∈ Finset.range n, g (i + 1) * g (n - i) := by
      rw [← hrec]; ring
    rw [hsum, ham] at key
    linarith

end Theta429681

open OMA.S_mo_429681_c2 Theta429681 in
theorem OMA.solution : type_of% @OMA.S_mo_429681_c2.main := by
  intro a ha hev
  refine ⟨⟨sq a, sq_isSqrt a ha⟩, fun g hg n hn => ?_⟩
  obtain ⟨k, hk⟩ := integral a hev g hg (n - 1)
  refine ⟨k, ?_⟩
  have : n - 1 + 1 = n := by omega
  rw [this] at hk
  exact hk
