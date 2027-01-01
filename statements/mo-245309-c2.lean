-- corrects: mo-245309
import Mathlib

/-!
# 旗簇上相对 O(1) 的行列式扭转

原题 https://mathoverflow.net/questions/245309 及回答 https://mathoverflow.net/a/245313 。
沿用原形式化的适配标架下降描述。标架的前两列和前三列给出 U₂ ⊂ U₃，
q 和 p 分别保留 U₂ 和 U₃。取直线约定，超平面的零化子为 (U₃/U₂)ᵛ，
故相对 O(1) 为 U₃/U₂。外积把 det U₂ ⊗ (U₃/U₂) 送到 det U₃。
因此应有 O(1) ≃ q*O(1) ⊗ p*O(-1)，其中最后一项是 det U₃。

在 GL 标架覆盖上，源基变换为第三个对角元，目标基变换为
twist / det₂。等式交叉相乘以免使用环上的除法。所有仿射 k-代数上的
自然单位系数即标架空间上的正则可逆函数，变换律使它下降为线丛同构。
取 twist = det₃ 给出修正公式，取常数 1 则检验遗漏扭转的原公式。
-/

namespace OMA.S_mo_245309_c2
open Matrix

def PreservesStandardFlag {n : ℕ} {R : Type} [CommRing R]
    (B : GL (Fin (n + 1)) R) : Prop :=
  (∀ i j : Fin (n + 1), 2 ≤ i.val → j.val < 2 → B i j = 0) ∧
  (∀ i j : Fin (n + 1), 3 ≤ i.val → j.val < 3 → B i j = 0)

def minor {n : ℕ} (r : ℕ) (h : r ≤ n + 1) {R : Type} [CommRing R]
    (B : GL (Fin (n + 1)) R) : R :=
  Matrix.det (fun i j : Fin r => B (Fin.castLE h i) (Fin.castLE h j))

def RelativeIso (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n)
    (twist : ∀ {R : Type} [CommRing R], GL (Fin (n + 1)) R → R) : Prop :=
  ∃ c : ∀ (R : Type) [CommRing R] [Algebra k R], GL (Fin (n + 1)) R → Rˣ,
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
        (f : R →ₐ[k] S) (A : GL (Fin (n + 1)) R),
      c S (GeneralLinearGroup.map f.toRingHom A) =
        Units.map f.toRingHom.toMonoidHom (c R A)) ∧
    (∀ (R : Type) [CommRing R] [Algebra k R] (A B : GL (Fin (n + 1)) R),
      PreservesStandardFlag B →
      let t : Fin (n + 1) := ⟨2, by omega⟩
      (c R (A * B) : R) * twist B =
        B t t * minor 2 (by omega) B * (c R A : R))

theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n),
      RelativeIso k n hn (fun B => minor 3 (by omega) B) ∧
      (RelativeIso k n hn (fun _ => 1) ↔ n = 2) := by sorry

end OMA.S_mo_245309_c2
