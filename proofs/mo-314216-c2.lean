import OMAStatements.S_mo_314216_c2
import Mathlib

/-!
Euler's formula for ζ(2k) (Mathlib's hasSum_zeta_nat). For the alternating sum split into even and odd n: the even
terms sum to -V / 2^s, the odd terms to V - V / 2^s.
-/

namespace WittenSU2

open OMA.S_mo_314216_c2

lemma alt (s : ℕ) (hs : s ≠ 0) (V : ℝ) (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ s) V) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ s) ((1 - 2 / (2 : ℝ) ^ s) * V) := by
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have he : HasSum (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ s) (V / 2 ^ s) := by
    have := h.mul_left (1 / 2 ^ s)
    have e1 : (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ s) = fun i : ℕ => 1 / 2 ^ s * (1 / (i : ℝ) ^ s) := by
      funext m; rw [Nat.cast_mul, Nat.cast_two, mul_pow, one_div_mul_one_div]
    rw [e1, show V / 2 ^ s = 1 / 2 ^ s * V by ring]; exact this
  have ho : Summable (fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ s) :=
    (h.summable.comp_injective (i := fun m : ℕ => 2 * m + 1)
      (fun a b hab => by simp only at hab; omega) :)
  have hsplit := HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ s) he ho.hasSum
  have hb : ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ s = V - V / 2 ^ s := by
    have := hsplit.unique h
    linarith
  have he' : HasSum (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) / ((2 * m : ℕ) : ℝ) ^ s) (-(V / 2 ^ s)) := by
    have e2 : (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) / ((2 * m : ℕ) : ℝ) ^ s)
        = fun m : ℕ => -(1 / ((2 * m : ℕ) : ℝ) ^ s) := by
      funext m; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
    rw [e2]; exact he.neg
  have ho' : HasSum (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) ^ s) (V - V / 2 ^ s) := by
    rw [← hb]
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) ^ s)
        = fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ s := by
      funext m; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [e3]; exact ho.hasSum
  have := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ s) he' ho'
  rw [show (1 - 2 / (2 : ℝ) ^ s) * V = -(V / 2 ^ s) + (V - V / 2 ^ s) by ring]
  exact this

end WittenSU2

open WittenSU2 OMA.S_mo_314216_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_314216_c2.main := by
  have Z : ∀ g : ℕ, 2 ≤ g → HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * g - 2)) (zetaEven (g - 1)) := by
    intro g hg
    have := hasSum_zeta_nat (k := g - 1) (by omega)
    rw [show 2 * (g - 1) = 2 * g - 2 by omega] at this
    unfold zetaEven
    rw [show 2 * (g - 1) = 2 * g - 2 by omega]
    exact this
  have A : ∀ g : ℕ, 2 ≤ g → HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ (2 * g - 2))
      ((1 - 2 / (2 : ℝ) ^ (2 * g - 2)) * zetaEven (g - 1)) :=
    fun g hg => alt _ (by omega) _ (Z g hg)
  have z2 : zetaEven 1 = Real.pi ^ 2 / 6 := by
    unfold zetaEven; norm_num [bernoulli_two, Nat.factorial]; ring
  refine ⟨fun g hg => ⟨Z g hg, A g hg⟩, ?_, ?_, ?_⟩
  · have := Z 2 le_rfl; rw [z2] at this; simpa using this
  · have := A 2 le_rfl; rw [z2] at this
    convert this using 1; norm_num; ring
  · intro g hs
    simp only [one_pow, div_one] at hs
    have := hs.tendsto_cofinite_zero
    have h1 : Filter.Tendsto (fun _ : ℤ => (1 : ℝ)) Filter.cofinite (nhds 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 this)
