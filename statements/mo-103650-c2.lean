-- corrects: mo-103650
import Mathlib

/-!
# 一个自由色的着色函子与删边、收缩、抽取正合列

https://mathoverflow.net/questions/103650

按原帖给出的正合列标准，形式化范畴化的数学存在性。Yoshinaga 的
Chromatic functors of graphs (arXiv:1507.06587) 讨论普通着色函子，
Liu 的 On chromatic functors and stable partitions of graphs (arXiv:1603.08310)
研究其 FI 线性化。这里证明一个自由色的情形可由所有诱导子图的普通着色函子
取不交并得到，再取有理线性化的对偶。未假定文献已给出以下四项正合列。

Fin m 是普通颜色集，另有一个自由色 none。A(G) 是有限颜色集及单射范畴上的
反变函子，其维数在总颜色数 m + 1 处给出所问的着色多项式。每条边都给出
  0 → A(G) → A(G ∖ e) → A(G / e) → A(G † e) → 0。
三条线性映射对所有颜色单射自然。逐点正合使交错维数和为零，恢复原递推。
-/

namespace OMA.S_mo_103650_c2

open SimpleGraph
noncomputable section

def Valid {V : Type} (G : SimpleGraph V) {m : ℕ} (c : V → Option (Fin m)) : Prop :=
  ∀ x y, G.Adj x y → c x = c y → c x = none

abbrev Coloring {V : Type} (G : SimpleGraph V) (m : ℕ) :=
  {c : V → Option (Fin m) // Valid G c}

abbrev A {V : Type} (G : SimpleGraph V) (m : ℕ) := Coloring G m → ℚ

/-- 每个分量是诱导子图 G[S] 的普通着色集。 -/
abbrev Parts {V : Type} (G : SimpleGraph V) (m : ℕ) :=
  Σ S : Set V, {f : S → Fin m // ∀ x y, (G.induce S).Adj x y → f x ≠ f y}

def mapParts {V : Type} {G : SimpleGraph V} {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : Parts G m) : Parts G n :=
  ⟨p.1, fun x => e (p.2.val x), fun x y a h => p.2.property x y a (e.injective h)⟩

def recolor {V : Type} {G : SimpleGraph V} {m n : ℕ} (e : Fin m ↪ Fin n)
    (c : Coloring G m) : Coloring G n :=
  ⟨fun x => (c.val x).map e, by
    intro x y hxy he
    have h : c.val x = c.val y := Option.map_injective e.injective he
    change (c.val x).map e = none
    rw [c.property x y hxy h]
    rfl⟩

def pull {V : Type} (G : SimpleGraph V) {m n : ℕ} (e : Fin m ↪ Fin n) :
    A G n →ₗ[ℚ] A G m where
  toFun f c := f (recolor e c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 反变函子间的自然变换，逐个颜色集写出线性映射。 -/
structure Arrow {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  app : ∀ m, A G m →ₗ[ℚ] A H m
  natural : ∀ {m n} (e : Fin m ↪ Fin n) (f : A G n),
    pull H e (app n f) = app m (pull G e f)

def collapse {V : Type} {u v : V} (h : u ≠ v) (x : V) : {w : V // w ≠ v} := by
  classical
  exact if hx : x = v then ⟨u, h⟩ else ⟨x, hx⟩

def contract {V : Type} (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ ∃ x y, G.Adj x y ∧ collapse h x = a ∧ collapse h y = b
  symm := ⟨fun _ _ ⟨hne, x, y, hxy, hx, hy⟩ => ⟨hne.symm, y, x, hxy.symm, hy, hx⟩⟩
  loopless := ⟨fun _ hloop => hloop.1 rfl⟩

abbrev extract {V : Type} (G : SimpleGraph V) (u v : V) :=
  G.induce {w | w ≠ u ∧ w ≠ v}

theorem main :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      (∃ b : ∀ m, Parts G m ≃ Coloring G m,
        ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (p : Parts G m),
          b n (mapParts e p) = recolor e (b m p)) ∧
      (∀ m, pull G (Function.Embedding.refl (Fin m)) = LinearMap.id) ∧
      (∀ {l m n : ℕ} (e : Fin l ↪ Fin m) (d : Fin m ↪ Fin n),
        pull G (e.trans d) = (pull G e).comp (pull G d)) ∧
      ∃ p : Polynomial ℤ, ∀ m : ℕ,
        Module.finrank ℚ (A G m) = Nat.card (Coloring G m) ∧
        p.eval ((m : ℤ) + 1) = (Module.finrank ℚ (A G m) : ℤ)) ∧
    (∀ (V : Type) [Finite V] (G : SimpleGraph V) (u v : V) (h : G.Adj u v),
      ∃ (i : Arrow G (G.deleteEdges {s(u,v)}))
        (j : Arrow (G.deleteEdges {s(u,v)}) (contract G h.ne))
        (k : Arrow (contract G h.ne) (extract G u v)),
      ∀ m, Function.Injective (i.app m) ∧
        LinearMap.range (i.app m) = LinearMap.ker (j.app m) ∧
        LinearMap.range (j.app m) = LinearMap.ker (k.app m) ∧
        Function.Surjective (k.app m)) := by sorry

end
end OMA.S_mo_103650_c2
