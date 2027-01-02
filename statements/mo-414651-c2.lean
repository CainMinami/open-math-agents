-- corrects: mo-414651
import Mathlib

/-! # Weyl 群与光滑三次曲面的 Galois 作用
https://mathoverflow.net/questions/414651

采用原题给定的爆破标记。Pic 的基是平面直线的拉回和六条例外曲线，
交数为 diag(1,-1,…,-1)。几何直线对应自交数与典范次数均为 -1 的类。
Weyl 群只在 K 的正交补上定义，由全部平方为 -2 的根的反射生成。

给定曲面、27 条几何直线的编号与标记，以及原题已知的 Galois 到 Weyl 群的
同态。用直线类之差表达这个同态在根格上的含义。要求从 Weyl 群本身构造
整格表示，且每个 Galois 元素在直线上的几何作用唯一确定的线性变换恰为
该提升。有限域部分给出算术 Frobenius 及其各次幂在直线和整格上的作用。
-/

namespace OMA.S_mo_414651_c2

abbrev Pic := ℤ × (Fin 6 → ℤ)
def K : Pic := (-3, fun _ => 1)
def pair (x y : Pic) : ℤ := x.1 * y.1 - ∑ i, x.2 i * y.2 i
abbrev E6 := {x : Pic // pair x K = 0}
abbrev Root := {r : E6 // pair r.val r.val = -2}
abbrev LineClass := {x : Pic // pair x K = -1 ∧ pair x x = -1}

def reflect (r : Root) (x : Pic) : Pic :=
  x + pair x r.val.val • r.val.val

def Weyl : Subgroup (Equiv.Perm E6) :=
  Subgroup.closure {s | ∃ r : Root, ∀ x : E6, (s x).val = reflect r x.val}

abbrev AutPic := Pic ≃ₗ[ℤ] Pic

def Extends (s : Equiv.Perm E6) (F : AutPic) : Prop :=
  F K = K ∧ (∀ x y, pair (F x) (F y) = pair x y) ∧
    ∀ x : E6, F x.val = (s x).val

abbrev Cubic (k : Type) [Field k] := MvPolynomial (Fin 4) k
abbrev Vec (k : Type) [Field k] := Fin 4 → SeparableClosure k
abbrev Gal (k : Type) [Field k] := SeparableClosure k ≃ₐ[k] SeparableClosure k

def SmoothCubic {k : Type} [Field k] (f : Cubic k) : Prop :=
  f.IsHomogeneous 3 ∧
  ∀ x : Fin 4 → AlgebraicClosure k, x ≠ 0 → MvPolynomial.aeval x f = 0 →
    ∃ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) ≠ 0

abbrev Lines {k : Type} [Field k] (f : Cubic k) :=
  {L : Submodule (SeparableClosure k) (Vec k) //
    Module.finrank (SeparableClosure k) L = 2 ∧ ∀ x ∈ L, MvPolynomial.aeval x f = 0}

def GeometricAction {k : Type} [Field k] {f : Cubic k} (L : Fin 27 ≃ Lines f)
    (ρ : Gal k →* Equiv.Perm (Fin 27)) : Prop :=
  ∀ σ i (x : Vec k), x ∈ (L i).val ↔ (fun j => σ (x j)) ∈ (L (ρ σ i)).val

def OnDifferences {k : Type} [Field k] (ρ : Gal k →* Equiv.Perm (Fin 27))
    (m : Fin 27 ≃ LineClass) (φ : Gal k →* Weyl) : Prop :=
  ∀ σ i j (x : E6), x.val = (m i).val - (m j).val →
    ((φ σ).val x).val = (m (ρ σ i)).val - (m (ρ σ j)).val

def FrobeniusRecovery (lift : Weyl →* AutPic) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ Fr : Gal (ZMod p),
    (∀ z, Fr z = z ^ p) ∧
    ∀ (f : Cubic (ZMod p)), SmoothCubic f →
    ∀ (L : Fin 27 ≃ Lines f) (ρ : Gal (ZMod p) →* Equiv.Perm (Fin 27)),
    GeometricAction L ρ →
    ∀ (m : Fin 27 ≃ LineClass) (φ : Gal (ZMod p) →* Weyl), OnDifferences ρ m φ →
    ∀ n : ℕ,
      (∀ F : AutPic, F = (lift (φ Fr)) ^ n ↔
        ∀ i j, F (m i).val = (m j).val ↔
          ∀ x : Vec (ZMod p), x ∈ (L i).val ↔ (fun a => x a ^ (p ^ n)) ∈ (L j).val) ∧
      ((φ Fr) ^ n = 1 ↔ ∀ i (x : Vec (ZMod p)),
        x ∈ (L i).val ↔ (fun a => x a ^ (p ^ n)) ∈ (L i).val)

theorem main :
    (∀ r : Root, ∃ w : Weyl, ∀ x : E6, (w.val x).val = reflect r x.val) ∧
    ∃ lift : Weyl →* AutPic,
      Function.Injective lift ∧
      (∀ w : Weyl, ∀ F : AutPic, Extends w.val F ↔ F = lift w) ∧
      (∀ w : Weyl, ∀ l : LineClass, ∃ t : LineClass, lift w l.val = t.val) ∧
      (∀ w : Weyl, ∀ x : Pic, ∃ v : E6, v.val = (3 : ℤ) • x - pair x K • K ∧
        ∀ y : Pic, lift w x = y ↔ (3 : ℤ) • y = (w.val v).val + pair x K • K) ∧
      FrobeniusRecovery lift ∧
      ∀ (k : Type) [Field k] (f : Cubic k), SmoothCubic f →
      ∀ (L : Fin 27 ≃ Lines f) (ρ : Gal k →* Equiv.Perm (Fin 27)),
      GeometricAction L ρ →
      ∀ (m : Fin 27 ≃ LineClass) (φ : Gal k →* Weyl), OnDifferences ρ m φ →
      ∀ σ : Gal k,
        (∀ F : AutPic, (∀ i, F (m i).val = (m (ρ σ i)).val) ↔ F = lift (φ σ)) ∧
        (∀ i j, lift (φ σ) (m i).val = (m j).val ↔
          ∀ x : Vec k, x ∈ (L i).val ↔ (fun a => σ (x a)) ∈ (L j).val) ∧
        (φ σ = 1 ↔ ρ σ = 1) := by sorry

end OMA.S_mo_414651_c2
