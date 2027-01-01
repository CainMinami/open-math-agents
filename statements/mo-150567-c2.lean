-- corrects: mo-150567
import Mathlib

/-!
MathOverflow 150567  https://mathoverflow.net/questions/150567

采用有限连通简单图作为离散模型。按 Baker 在
Specialization of linear systems from curves to graphs, §4
中基于 Baker–Norine 除子秩的定义，若 g[v] 的秩至少为一，则 v 是
Weierstrass 点。这里直接展开秩条件，即减去任意一点后可通过整数
chip-firing 得到有效除子。

若删去 v 后图仍连通，则使 n[v] 的秩至少为一所需的筹码数至少为
v 的度数。完全图上这个界恰好达到，从而得到 Weierstrass 点的完整分类。
-/
namespace OMA.S_mo_150567_c2


open Classical in
noncomputable def valency {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℤ :=
  ∑ y, if G.Adj v y then (1 : ℤ) else 0

noncomputable def genus {V : Type} [Fintype V] (G : SimpleGraph V) : ℤ :=
  (∑ x, valency G x) / 2 - Fintype.card V + 1

open Classical in
noncomputable def lap {V : Type} [Fintype V] (G : SimpleGraph V)
    (f : V → ℤ) (x : V) : ℤ :=
  ∑ y, if G.Adj x y then f x - f y else 0

open Classical in
def rankAtLeastOne {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (n : ℤ) : Prop :=
  ∀ w : V, ∃ f : V → ℤ, ∀ x : V,
    (if x = w then (1 : ℤ) else 0) ≤ (if x = v then n else 0) + lap G f x

def Weierstrass {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  rankAtLeastOne G v (genus G)

theorem main : ∀ {V : Type} [Fintype V] (v : V),
    (∀ (G : SimpleGraph V), G.Connected → (G.induce {v}ᶜ).Connected →
      ∀ n : ℤ, rankAtLeastOne G v n → 1 ≤ valency G v ∧ valency G v ≤ n) ∧
    ((∀ n : ℤ, rankAtLeastOne (⊤ : SimpleGraph V) v n ↔
        (Fintype.card V : ℤ) - 1 ≤ n ∧ 1 ≤ n) ∧
      (Weierstrass (⊤ : SimpleGraph V) v ↔ 4 ≤ Fintype.card V)) := by
  sorry

end OMA.S_mo_150567_c2
