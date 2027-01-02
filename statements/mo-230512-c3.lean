-- corrects: mo-230512-c2
import Mathlib

/-!
Set of Special Unitary Matrices that are dense in SU(4) and obey certain relations
Source: https://mathoverflow.net/questions/230512

The source asks for a finite set of 4x4 special unitary matrices `U_1, ..., U_N` whose generated
submonoid (and subgroup) is dense in `SU(4)` and which satisfy the cyclic (affine) braid relations:
1. `U_i` and `U_j` commute whenever `i` and `j` are not adjacent modulo `N`;
2. `U_i * U_{i+1} * U_i = U_{i+1} * U_i * U_{i+1}` for all `i` modulo `N`
   (covering both `1 ≤ i < N` and the wrap-around relation `U_N U_1 U_N = U_1 U_N U_1`);
3. `U_i` and `U_{i+1}` do not commute (in particular `U_1 * U_N ≠ U_N * U_1`).

The previous edition `mo-230512-c2` verified the cyclic braid relations on four scaled permutation
matrices in `SU(4)`, which generate a finite group and therefore omitted the density requirement
in `SU(4)`. This edition restores the full question, including density of both the generated
submonoid (repeated multiplication) and the generated subgroup in `SU(4)`, with `4 ≤ N` so that
the non-adjacent commutation condition is non-vacuous and all `N` generators are distinct.
-/

namespace OMA.S_mo_230512_c3

/-- Cyclic successor on `Fin N` for `0 < N`, wrapping `N - 1` to `0`. -/
def cyclicNext {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩

/-- There exists a finite family of `N ≥ 4` distinct matrices `U : Fin N → SU(4)` satisfying
the cyclic braid relations (non-adjacent pairs commute, adjacent pairs braid and do not commute)
such that both the submonoid and the subgroup they generate are dense in `SU(4)`. -/
theorem main :
    ∃ (N : ℕ) (hN : 4 ≤ N) (U : Fin N → Matrix.specialUnitaryGroup (Fin 4) ℂ),
      Function.Injective U ∧
      (∀ i j : Fin N, i ≠ j →
        j ≠ cyclicNext (by omega) i → i ≠ cyclicNext (by omega) j →
        U i * U j = U j * U i) ∧
      (∀ i : Fin N,
        U i * U (cyclicNext (by omega) i) * U i =
        U (cyclicNext (by omega) i) * U i * U (cyclicNext (by omega) i)) ∧
      (∀ i : Fin N,
        U i * U (cyclicNext (by omega) i) ≠ U (cyclicNext (by omega) i) * U i) ∧
      Dense (Submonoid.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)) ∧
      Dense (Subgroup.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)) := by
  sorry

end OMA.S_mo_230512_c3
