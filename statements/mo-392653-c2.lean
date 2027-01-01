-- corrects: mo-392653
import Mathlib

/-!
# 椭圆曲线有理点的迹映射
https://mathoverflow.net/questions/392653

给定 Mordell–Weil 坐标 E(K) ≃ ℤʳ × T 及 E(L) 的任意有限生成元组。
r > 0 表示正秩。对生成元的共轭和，自由坐标模扩张次数，挠坐标完整保留。
满射性等价于下述有限列生成检验。满射还迫使某个 L 点有互异的全部共轭。
-/
namespace OMA.S_mo_392653_c2
open WeierstrassCurve.Affine
noncomputable section

abbrev Residues (n r : ℕ) (T : Type) := (Fin r → ZMod n) × T

def reduce (n r : ℕ) {T : Type} [AddCommGroup T] :
    ((Fin r → ℤ) × T) →+ Residues n r T where
  toFun x := (fun i => (x.1 i : ZMod n), x.2)
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

def columnTest {B : Type} [AddCommGroup B] {m : ℕ} (v : Fin m → B) : Prop :=
  ∀ b : B, ∃ c : Fin m → ZMod (Nat.card B), ∑ j, (c j).val • v j = b

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [DecidableEq K] [DecidableEq L]

abbrev Points (E : WeierstrassCurve K) (F : Type) [Field F] [Algebra K F] :=
  (E.baseChange F).toAffine.Point

def inc (E : WeierstrassCurve K) : Points E K →+ Points E L :=
  Point.map (W' := E) (Algebra.ofId K L)

def conjPt (E : WeierstrassCurve K) (s : L ≃ₐ[K] L) : Points E L →+ Points E L :=
  Point.map (W' := E) s.toAlgHom

theorem main : ∀ (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ tr : Points E L →+ Points E K,
      (∀ Q, inc E (tr Q) = ∑ s : L ≃ₐ[K] L, conjPt E s Q) ∧
      ∀ (r : ℕ), 0 < r → ∀ (T : Type) [AddCommGroup T] [Finite T]
        (coord : Points E K ≃+ ((Fin r → ℤ) × T)),
        (Function.Surjective tr →
          ∃ Q : Points E L, Function.Injective (fun s : L ≃ₐ[K] L => conjPt E s Q)) ∧
        ∀ (m : ℕ) (gen : Fin m → Points E L),
          (∀ Q, ∃ a : Fin m → ℤ, ∑ j, a j • gen j = Q) →
          (Function.Surjective tr ↔
            columnTest (fun j => reduce (Fintype.card (L ≃ₐ[K] L)) r (coord (tr (gen j))))) := by sorry

end
end OMA.S_mo_392653_c2
