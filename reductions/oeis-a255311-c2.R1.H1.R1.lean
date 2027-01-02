import OMAReductions.R_oeis_a255311_c2_R1
import Mathlib

/-!
For the even lengths in #427967 by @adavidzh, replace individual
word estimates by the mass and the probability of a collision
between two independent choices of starting position.
Source https://oeis.org/A255311. Corrected statement by @eltociear.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a255311_c2_R1_H1_R1

open OMA.S_oeis_a255311_c2 Filter Finset
open scoped Topology

/-- Total mass of all length-k words, with the original overlapping counts. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 0 → 0 < k →
    Tendsto (fun N : ℕ => ∑ w : Fin k → Fin 10, (occurrences w N : ℝ) / N)
      atTop (𝓝 1)

/-- The collision probability tends to its uniform value. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 0 → 0 < k →
    Tendsto (fun N : ℕ => ∑ w : Fin k → Fin 10, ((occurrences w N : ℝ) / N)^2)
      atTop (𝓝 ((1 : ℝ) / 10^k))

theorem main : H1 → H2 → OMA.R_oeis_a255311_c2_R1.H1 := by
  intro hm hc k he hk w
  let c : ℝ := 1 / 10^k
  let f := fun (N : ℕ) (u : Fin k → Fin 10) => (occurrences u N : ℝ) / N
  have mass : Tendsto (fun N => ∑ u, f N u) atTop (𝓝 1) := hm k he hk
  have coll : Tendsto (fun N => ∑ u, (f N u)^2) atTop (𝓝 c) := hc k he hk
  have const : (∑ _u : Fin k → Fin 10, c^2) = c := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    unfold c
    push_cast
    field_simp
  have variance (N : ℕ) :
      (∑ u, (f N u - c)^2) = (∑ u, (f N u)^2) - 2*c*(∑ u, f N u) + c := by
    calc
      _ = ∑ u, ((f N u)^2 - 2*c*f N u + c^2) := by
        apply sum_congr rfl
        intro u _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, const]
  have z : Tendsto (fun N => ∑ u, (f N u - c)^2) atTop (𝓝 0) := by
    simp_rw [variance]
    have h := (coll.sub (mass.const_mul (2*c))).add_const c
    rw [show c - 2*c*1 + c = 0 by ring] at h
    exact h
  change Tendsto (fun N => f N w) atTop (𝓝 c)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [z.eventually_lt_const (show 0 < ε^2 by positivity)] with N hN
  have bound : (f N w - c)^2 ≤ ∑ u, (f N u - c)^2 :=
    single_le_sum (f := fun u => (f N u - c)^2) (fun u _ => sq_nonneg _) (mem_univ w)
  rw [Real.dist_eq]
  by_contra! hge
  have hsq := pow_le_pow_left₀ hε.le hge 2
  rw [sq_abs] at hsq
  exact (not_lt_of_ge hsq) (bound.trans_lt hN)

end OMA.R_oeis_a255311_c2_R1_H1_R1
