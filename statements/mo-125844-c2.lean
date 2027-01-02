-- corrects: mo-125844
import Mathlib

/-!
Conjugacy classes of elements in free groups. One-variable equations., https://mathoverflow.net/questions/125844
Credit: @pankajarm
In a free group of finite rank let `W X = a_1 X⁻¹ u^(k_1) X a_2 ⋯ a_n X⁻¹ u^(k_n) X a_(n+1)` with `u ≠ 1`, integers `k_i` and
any `n`. Proved: (1) the exponent is the same for all solutions: if `W V = u^l` and `W T = u^m` then `l = m`, so
`W X ∈ ⟨u⟩` amounts to one equation `W X = u^l`; (2) for `n = 1` and `k_1 ≠ 0` any two solutions `V, T` give the same
conjugate `V⁻¹ u V = T⁻¹ u T`, which is the asker's case; (3) the guess "at most `n` conjugates" fails if `k_1 = 0` is
allowed: in rank 2 with `n = 1` there are nontrivial `a_1, a_2, u` for which every `X` is a solution and the conjugates
`X⁻¹ u X` form an infinite set. The proof of (1) extends the asker's lower central series argument.
This is a partial answer: for `n ≥ 2` and nonzero `k_i` no bound on the number of conjugates is proved.
-/

namespace OMA.S_mo_125844_c2

/-- The word `a_1 X⁻¹ u^(k_1) X a_2 ⋯ a_n X⁻¹ u^(k_n) X a_(n+1)`, indices shifted to start at 0. -/
def W {r n : ℕ} (a : Fin (n + 1) → FreeGroup (Fin r)) (k : Fin n → ℤ) (u X : FreeGroup (Fin r)) :
    FreeGroup (Fin r) :=
  (List.ofFn fun i : Fin n => a i.castSucc * (X⁻¹ * u ^ k i * X)).prod * a (Fin.last n)

theorem main :
    (∀ (r n : ℕ) (a : Fin (n + 1) → FreeGroup (Fin r)) (k : Fin n → ℤ) (u : FreeGroup (Fin r)), u ≠ 1 →
      ∀ (V T : FreeGroup (Fin r)) (l m : ℤ), W a k u V = u ^ l → W a k u T = u ^ m → l = m) ∧
    (∀ (r : ℕ) (a : Fin 2 → FreeGroup (Fin r)) (k : Fin 1 → ℤ) (u : FreeGroup (Fin r)), u ≠ 1 → k 0 ≠ 0 →
      ∀ V T : FreeGroup (Fin r), (∃ l : ℤ, W a k u V = u ^ l) → (∃ m : ℤ, W a k u T = u ^ m) →
        V⁻¹ * u * V = T⁻¹ * u * T) ∧
    (∃ (a : Fin 2 → FreeGroup (Fin 2)) (k : Fin 1 → ℤ) (u : FreeGroup (Fin 2)),
      (∀ i, a i ≠ 1) ∧ u ≠ 1 ∧ k 0 = 0 ∧ (∀ X, ∃ l : ℤ, W a k u X = u ^ l) ∧
      (Set.range fun X : FreeGroup (Fin 2) => X⁻¹ * u * X).Infinite) := by sorry

end OMA.S_mo_125844_c2
