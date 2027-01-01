-- corrects: mo-304405
import Mathlib

/-!
对 MathOverflow 304405 的拓扑版本，取紧开拓扑下参数化嵌入空间的基本群胚。
选取其中可由环境运动实现的路径类，证明它们形成宽子群胚，并识别其同构类。
路径之间的同伦在嵌入空间中固定端点。无需假设任意嵌入路径都能延拓。
取 X 为圆周、Y 为三维球面即得纽结的情形。
-/
namespace OMA.S_mo_304405_c2
open CategoryTheory
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Emb (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  {e : C(X, Y) // Topology.IsEmbedding e}

def Motion (H : unitInterval → Y ≃ₜ Y) : Prop :=
  H 0 = Homeomorph.refl Y ∧ Continuous (fun z : unitInterval × Y => H z.1 z.2) ∧
    Continuous (fun z : unitInterval × Y => (H z.1).symm z.2)

def Realized (a b : FundamentalGroupoid (Emb X Y)) (u : a ⟶ b) : Prop :=
  ∃ p : Path a.as b.as, Path.Homotopic.Quotient.mk p = u ∧
    ∃ H : unitInterval → Y ≃ₜ Y, Motion H ∧
      ∀ t x, (p t).val x = H t (a.as.val x)

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    ∃ S : Subgroupoid (FundamentalGroupoid (Emb X Y)),
      (∀ a b u, u ∈ S.arrows a b ↔ Realized a b u) ∧
      ∃ w : ∀ a, a ∈ S.objs, ∀ a b,
        Nonempty ((⟨a, w a⟩ : S.objs) ≅ ⟨b, w b⟩) ↔
          ∃ H : unitInterval → Y ≃ₜ Y, Motion H ∧
            ∀ x, H 1 (a.as.val x) = b.as.val x := by sorry

end OMA.S_mo_304405_c2
