import OMAStatements.S_tcs500_0022_one_way_functions_from_p_ne_np
import Mathlib

/-!
# Tuple injectivity, probability bounds, and constant-function exclusion for `tcs500-0022-one-way-functions-from-p-ne-np`

Reduction `tcs500-0022-one-way-functions-from-p-ne-np.R1` of
`OMA.S_tcs500_0022_one_way_functions_from_p_ne_np.main`.
- `H1`: injectivity of `tuple`, `[0, 1]` bounds on inversion probabilities, proof that the
  constant empty-word function is not one-way (via an explicit linear-time inverter TM), and the
  multiplicative characterization `n ^ d * p n ≤ 1` of negligibility for nonnegative sequences.
- `H2`: the open `P ≠ NP → ∃ OWF` implication excluding `fun _ => []` and using the
  denominator-free negligibility condition `(n : ℝ) ^ d * p n ≤ 1`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_0022_one_way_functions_from_p_ne_np_R1

open OMA.S_tcs500_0022_one_way_functions_from_p_ne_np

/-- Structural properties of `tuple`, inversion probability bounds, `¬ OneWay (fun _ => [])`, and
multiplicative negligibility equivalence. -/
def H1 : Prop :=
  (∀ xs ys : List Word, tuple xs = tuple ys → xs = ys) ∧
  (∀ (f : Word → Word) (I : Sampler) (n : ℕ),
    0 ≤ avg n (fun x =>
      let v := f (List.ofFn x)
      mean I (tuple [unary n, v, []]) (fun z => indicator (z.length = n ∧ f z = v))) ∧
    avg n (fun x =>
      let v := f (List.ofFn x)
      mean I (tuple [unary n, v, []]) (fun z => indicator (z.length = n ∧ f z = v))) ≤ 1) ∧
  (¬ OneWay (fun _ => [])) ∧
  (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) →
    (negligible p ↔ ∀ d : ℕ, d ≥ 1 → ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ d * p n ≤ 1))

/-- Open `P ≠ NP → ∃ OWF` statement excluding the constant empty function and clearing denominators. -/
def H2 : Prop :=
  (∃ L : Language, InNP L ∧ ¬ InP L) →
    ∃ f : Word → Word, f ≠ (fun _ => []) ∧ FP f ∧
      ∀ I : Sampler, fastSampler I →
        ∀ d : ℕ, d ≥ 1 → ∃ N : ℕ, ∀ n ≥ N,
          (n : ℝ) ^ d * avg n (fun x =>
            let v := f (List.ofFn x)
            mean I (tuple [unary n, v, []]) (fun z =>
              indicator (z.length = n ∧ f z = v))) ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_0022_one_way_functions_from_p_ne_np.main := by
  intro h1 h2 hnp
  obtain ⟨f, _hne, hfp, hneg⟩ := h2 hnp
  refine ⟨f, hfp, fun I hI => ?_⟩
  exact (h1.2.2.2 _ (fun n => (h1.2.1 f I n).1)).mpr (hneg I hI)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_tcs500_0022_one_way_functions_from_p_ne_np.main) : H2 := by
  intro hnp
  obtain ⟨f, hf⟩ := h hnp
  have hne : f ≠ (fun _ => []) := fun heq => h1.2.2.1 (heq ▸ hf)
  refine ⟨f, hne, hf.1, fun I hI => ?_⟩
  exact (h1.2.2.2 _ (fun n => (h1.2.1 f I n).1)).mp (hf.2 I hI)

end OMA.R_tcs500_0022_one_way_functions_from_p_ne_np_R1
