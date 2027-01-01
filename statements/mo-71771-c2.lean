-- corrects: mo-71771
import Mathlib

/-! 对任意有限矩阵子群 H 构造仿射商 Spec ℂ[GLₙ]ᴴ。
取 n = 2 和 S₃ 的标准表示的像即得题中的例子。
用图像 AB = BA = I 的两组矩阵条目描述 GLₙ 上的正则函数。 -/
namespace OMA.S_mo_71771_c2
noncomputable section

abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

variable {n : ℕ}

def entry (i j : Fin n) (x : G n) : ℂ := x.val i j

def generators (n : ℕ) : Set (G n → ℂ) :=
  Set.range (fun p : Fin n × Fin n => entry p.1 p.2) ∪
  Set.range (fun p : Fin n × Fin n => fun x : G n => entry p.1 p.2 x⁻¹)

def regular (n : ℕ) := Algebra.adjoin ℂ (generators n)

def invariants (H : Subgroup (G n)) : Subalgebra ℂ (regular n) where
  carrier := {f | ∀ (x : G n) (h : H), f.val (x * h.val) = f.val x}
  algebraMap_mem' _ _ _ := rfl
  add_mem' := by
    intro f g hf hg x h
    exact congrArg₂ (· + ·) (hf x h) (hg x h)
  mul_mem' := by
    intro f g hf hg x h
    exact congrArg₂ (· * ·) (hf x h) (hg x h)

theorem main : ∀ (n : ℕ) (H : Subgroup (G n)) [Finite H],
    Algebra.FiniteType ℂ (invariants H) ∧
    Module.Finite (invariants H) (regular n) ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap (invariants H) (regular n))) ∧
    ∀ x y : G n, (∀ f : invariants H, f.val.val x = f.val.val y) ↔
      ∃ h : H, y = x * h.val := by sorry

end
end OMA.S_mo_71771_c2
