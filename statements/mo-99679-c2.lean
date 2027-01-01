-- corrects: mo-99679
import Mathlib

/-! https://mathoverflow.net/questions/99679

一族有限生成判据。任选一族线性映射，要求对每个子模及其外的点，
都有族中某个映射在子模上为零而在该点非零。例如可取全部商映射。
考察族中任意序列在任意子集上逐点最终为零时，是否存在统一的起始下标。
-/
namespace OMA.S_mo_99679_c2

theorem main : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] (ι : Type) (T : ι → Type)
    [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    (f : ∀ i, M →ₗ[R] T i),
    (∀ (P : Submodule R M) (x : M), x ∉ P →
      ∃ i, P ≤ LinearMap.ker (f i) ∧ f i x ≠ 0) →
    (Module.Finite R M ↔
      ∀ (s : Set M) (a : ℕ → ι),
        (∀ x ∈ s, ∃ N, ∀ n ≥ N, f (a n) x = 0) →
        ∃ N, ∀ n ≥ N, ∀ x ∈ s, f (a n) x = 0) := by sorry

end OMA.S_mo_99679_c2
