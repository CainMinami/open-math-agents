-- corrects: mo-241877-c2
import Mathlib

/-!
# Acyclic extension of positively graded free DG-modules with free symmetric group actions

Source: https://mathoverflow.net/questions/241877

This edition corrects `mo-241877-c2` (reusing its grading, differential graded algebra,
and module-extension layout). In `mo-241877-c2`, the statement asked for an extension
`N` having the homology of a point (`H_0(N) ≅ k` and `H_i(N) = 0` for `i > 0`) without
giving `M` an augmentation `ε : M_0 → k` vanishing on `d(M_1)` (and compatible with `A_0`),
and without restricting the base DGA `A` to be positively graded and `k`-free in each degree.
As a result, `mo-241877-c2` was trivially disproved by modules with `d(M_1) = M_0` (or `M = 0`).

Here we work over a positively graded `k`-free DGA `A` (including `A = k` in degree `0`,
the case of differential graded augmented `k`-modules) and supply a `k`-linear augmentation
`ε : M_0 → P` to an arbitrary `k`-module `P` satisfying `ε ∘ d_1 = 0` and `A_0`-invariance
of `ker ε`. Taking `P = k` with a surjective augmentation yields an extension `N ⊇ M`
with `N_0 = M_0` having the homology of a point (`H_0(N) ≅ k`, `H_i(N) = 0` for `i > 0`);
taking `P = H_0(M)` preserves `H_0` while killing all positive homology; and taking
`M_i = 0` for `i > 0` recovers free resolutions of `P` with free `k[S_i]`-module structure
in every degree.
-/

namespace OMA.S_mo_241877_c3

variable (k : Type) [CommRing k]

structure Grading (V : Type) [AddCommGroup V] [Module k V] where
  part : ℤ → Submodule k V
  span : (⨆ i, part i) = ⊤
  split : ∀ i, ∃ p : V →ₗ[k] V, (∀ x ∈ part i, p x = x) ∧
    ∀ j, j ≠ i → ∀ x ∈ part j, p x = 0
  d : V →ₗ[k] V
  lower : ∀ i, ∀ x ∈ part i, d x ∈ part (i - 1)
  square : ∀ x, d (d x) = 0

def sign (i : ℤ) : k := if Even i then 1 else -1

variable (A : Type) [Ring A] [Algebra k A]

structure PosDGA extends Grading k A where
  positive : ∀ i, i < 0 → part i = ⊥
  free : ∀ n : ℕ, Module.Free k (part n)
  unit_mem : (1 : A) ∈ part 0
  mul_mem : ∀ i j, ∀ a ∈ part i, ∀ b ∈ part j, a * b ∈ part (i + j)
  rule : ∀ i, ∀ a ∈ part i, ∀ b, d (a * b) = d a * b + sign k i • (a * d b)

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

structure FreeSym (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] where
  act : Sym n →* (V ≃ₗ[k] V)
  free : ∃ (I : Type) (b : Module.Basis (I × Sym n) k V),
    ∀ g i t, act g (b (i, t)) = b (i, g * t)

variable {k A} (R : PosDGA k A)

structure DG (V : Type) [AddCommGroup V] [Module k V] [Module A V]
    extends Grading k V where
  positive : ∀ i, i < 0 → part i = ⊥
  sym : ∀ n : ℕ, FreeSym k n (part n)
  action : ∀ i j, ∀ a ∈ R.part i, ∀ x ∈ part j, a • x ∈ part (i + j)
  rule : ∀ i, ∀ a ∈ R.part i, ∀ x, d (a • x) = R.d a • x + sign k i • (a • d x)

variable {R} {V W : Type} [AddCommGroup V] [Module k V] [Module A V]
  [AddCommGroup W] [Module k W] [Module A W]

def AcyclicOver {P : Type} [AddCommGroup P] [Module k P]
    (N : DG R W) (ε : N.part 0 →ₗ[k] P) : Prop :=
  (∀ y : N.part 0, ε y = 0 ↔ ∃ z ∈ N.part 1, N.d z = y.1) ∧
  (∀ i : ℤ, 0 < i → ∀ y ∈ N.part i, N.d y = 0 ↔ ∃ z ∈ N.part (i + 1), N.d z = y)

structure Extension (M : DG R V) (N : DG R W) where
  f : V →ₗ[k] W
  inj : Function.Injective f
  linear : ∀ a : A, ∀ x, f (a • x) = a • f x
  chain : ∀ x, N.d (f x) = f (M.d x)
  graded : ∀ i, ∀ x ∈ M.part i, f x ∈ N.part i
  ontoZero : ∀ y ∈ N.part 0, ∃ x ∈ M.part 0, f x = y
  equivariant : ∀ (n : ℕ) (g : Sym n) (x : M.part n),
    f ((M.sym n).act g x) = ((N.sym n).act g ⟨f x, graded n x x.property⟩ : N.part n).val

theorem main : ∀ (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]
    (R : PosDGA k A) (V : Type) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] (M : DG R V)
    (P : Type) [AddCommGroup P] [Module k P] (ε : M.part 0 →ₗ[k] P),
    (∀ z ∈ M.part 1, ∀ h : M.d z ∈ M.part 0, ε ⟨M.d z, h⟩ = 0) →
    (∀ a ∈ R.part 0, ∀ x : M.part 0, ε x = 0 →
      ∀ h : a • x.1 ∈ M.part 0, ε ⟨a • x.1, h⟩ = 0) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : Module A W)
      (_ : IsScalarTower k A W) (N : DG R W) (e : Extension M N)
      (εN : N.part 0 →ₗ[k] P),
      (∀ x : M.part 0, εN ⟨e.f x.1, e.graded 0 x.1 x.2⟩ = ε x) ∧
      AcyclicOver N εN := by sorry

end OMA.S_mo_241877_c3
