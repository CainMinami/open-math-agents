-- corrects: mo-291466
import Mathlib

/-!
https://mathoverflow.net/questions/291466/derivative-with-multiple-summation-operators

式 (3) 固定请求者 i 和内容 k。正长度表示可检索路径，零长度自环不参与检索。
若所有长度均正，即使用原式的全部节点对。式 (4)、(5) 用 Bool 编码。
偏导针对式 (7) 的实变量延拓。二元问题则逐行求解检索，再选择缓存。
-/
namespace OMA.S_mo_291466_c2
variable {V O : Type} [Fintype V] [Fintype O]
abbrev X (V O : Type) := V → O → Bool
abbrev Y (V O : Type) := V → V → O → Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def localX (p : X V O) (i : V) (k : O) := bit (p i k)
def remoteY (q : Y V O) (i j : V) (k : O) := bit (q i j k)
variable (w : V → O → ℝ) (l : V → V → ℝ) (u C : V → ℝ)
noncomputable def rate (i j : V) (k : O) : ℝ :=
  if 0 < l i j then w i k / l i j else 0
noncomputable def gain (x : V → O → ℝ) (y : V → V → O → ℝ) (i : V) :=
  (∑ k, w i k * x i k) + (∑ k, ∑ j, rate w l i j k * y i j k) - u i
noncomputable def utility (x : V → O → ℝ) (y : V → V → O → ℝ) :=
  ∑ i, -Real.log (gain w l u x y i)
noncomputable def lag (x : V → O → ℝ) (y z : V → V → O → ℝ) :=
  utility w l u x y + ∑ i, ∑ j, ∑ k, z i j k * (y i j k - x j k)
def relaxed (p : X V O) (q : Y V O) : Prop :=
  (∀ i, (∑ k, localX p i k) ≤ C i) ∧
  (∀ i k, (∑ j, remoteY q i j k) ≤ 1) ∧
  (∀ i j k, q i j k = true → 0 < l i j) ∧
  (∀ i, 0 < gain w l u (localX p) (remoteY q) i)
def feasible (p : X V O) (q : Y V O) : Prop :=
  relaxed w l u C p q ∧ ∀ i j k, remoteY q i j k ≤ localX p j k
def rowOK (p : X V O) (i : V) (k : O) (r : V → Bool) : Prop :=
  (∑ j, bit (r j)) ≤ 1 ∧ ∀ j, r j = true → 0 < l i j ∧ p j k = true
noncomputable def value (i : V) (k : O) (r : V → Bool) :=
  ∑ j, rate w l i j k * bit (r j)
noncomputable def cost (p : X V O) (q : Y V O) :=
  utility w l u (localX p) (remoteY q)
noncomputable def L (z : V → V → O → ℝ) (p : X V O) (q : Y V O) :=
  lag w l u (localX p) (remoteY q) z

variable [DecidableEq V] [DecidableEq O]
theorem main :
  (∀ (x : V → O → ℝ) (y z : V → V → O → ℝ) (a b : V) (c : O),
    (∀ i, 0 < gain w l u x y i) →
    HasDerivAt (fun t => lag w l u
      (fun i k => x i k + if i = a ∧ k = c then t else 0) y z)
      (-(w a c / gain w l u x y a) - ∑ i, z i a c) 0 ∧
    (0 < l a b → HasDerivAt (fun t => lag w l u x
      (fun i j k => y i j k + if i = a ∧ j = b ∧ k = c then t else 0) z)
      (-((w a c / l a b) / gain w l u x y a) + z a b c) 0)) ∧
  (∃ R : X V O → Y V O,
    (∀ p i k, rowOK l p i k (fun j => R p i j k) ∧
      ∀ r, rowOK l p i k r → value w l i k r ≤ value w l i k (fun j => R p i j k)) ∧
    (∀ p q, feasible w l u C p q →
      feasible w l u C p (R p) ∧ cost w l u p (R p) ≤ cost w l u p q) ∧
    ((∃ p q, feasible w l u C p q) →
      ∃ p, feasible w l u C p (R p) ∧
        ∀ s t, feasible w l u C s t → cost w l u p (R p) ≤ cost w l u s t)) ∧
  ((∃ p q, feasible w l u C p q) →
    ∀ z : V → V → O → ℝ, (∀ i j k, 0 ≤ z i j k) →
    ∃ p q, relaxed w l u C p q ∧
      (∀ s t, relaxed w l u C s t → L w l u z p q ≤ L w l u z s t) ∧
      (∀ s t, feasible w l u C s t → L w l u z p q ≤ cost w l u s t) ∧
      (∀ μ : V → V → O → ℝ, ∃ s t, relaxed w l u C s t ∧
        (∀ a b, relaxed w l u C a b → L w l u μ s t ≤ L w l u μ a b) ∧
        L w l u μ s t ≤ L w l u z p q +
          ∑ i, ∑ j, ∑ k, (μ i j k - z i j k) * (remoteY q i j k - localX p j k))) := by sorry
end OMA.S_mo_291466_c2
