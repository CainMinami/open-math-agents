import OMAReductions.R_oeis_a341685_R1
import Mathlib

open Finset Filter Topology

/-!
# Ternary factorial windows from one upper bound for each length

Use one finite integer per window, cut at the precision of its last
digit. H1 only counts coincidences between integers and does not
single out any word. H2 bounds discrepancies by excess coincidences
and removes the incomplete windows on the right. H3 reconciles all the
separate factorial cutoffs with that single integer.
-/

namespace OMA.R_oeis_a341685_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    let f := fun i : ℕ => (∑ m ∈ range (3*(i+k)), m.factorial) / 3^i % 3^k
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, (((range n).filter fun j => f j = f i).card : ℝ)) ≤
        (1/(3:ℝ)^k + ε)*(n:ℝ)^2

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ f : ℕ → ℕ, (∀ i, f i < b) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, (((range n).filter fun j => f j = f i).card : ℝ)) ≤
        (1/(b:ℝ) + ε)*(n:ℝ)^2) →
    ∀ a : ℕ, a < b → ∀ k : ℕ, Tendsto (fun n : ℕ =>
      (((range n).filter fun i => i+k ≤ n ∧ f i = a).card : ℝ) / n)
      atTop (𝓝 (1/(b:ℝ)))

def H3 : Prop :=
  ∀ s : List ℕ, (∀ d ∈ s, d < 3) → ∀ i : ℕ,
    (∑ m ∈ range (3*(i+s.length)), m.factorial) / 3^i % 3^s.length = Nat.ofDigits 3 s ↔
       ∀ j ∈ range s.length,
         ((∑ m ∈ range (3*(i+j+1)), m.factorial) / 3^(i+j)) % 3 = s.getD j 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a341685_R1.H2 := by
  intro pair freq word s ne hs
  let f := fun i : ℕ => (∑ m ∈ range (3*(i+s.length)), m.factorial) / 3^i % 3^s.length
  have h := freq (3^s.length) (by positivity) f (fun _ => Nat.mod_lt _ (by positivity))
    (by push_cast; exact pair _ (List.length_pos_iff.mpr ne))
    _ (Nat.ofDigits_lt_base_pow_length (by decide) hs) s.length
  push_cast at h
  apply h.congr'
  filter_upwards with n
  have he := fun i => word s hs i
  simp only [f,he]

end OMA.R_oeis_a341685_R1_H2_R1
