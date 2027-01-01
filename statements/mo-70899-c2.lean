-- corrects: mo-70899
import Mathlib

/-!
MathOverflow 70899  https://mathoverflow.net/questions/70899

原帖询问这两种闭类格有哪些系统研究和结构结果。相关文献包括

* V. Giakoumakis, On the closure of graphs under substitution, Discrete Mathematics
  177 (1997), 83–97, Theorems 3.1–3.3. 其中 3.3 用极小禁诱导子图刻画代换封闭性。
* D. V. Andrade, E. Boros, V. Gurvich, On graphs whose maximal cliques and stable
  sets intersect, RRR 17-2006, §1.8, Propositions 14–15 及其后的讨论。
  该节研究素图生成、遗传性和取补封闭性。
* On prime inductive classes of graphs, European Journal of Combinatorics 32
  (2011), 1317–1328, doi 10.1016/j.ejc.2011.05.001，也系统研究了此类图类的生成。

下面证明极小禁图判据，并把素图刻画写成两种完整包含格的显式序同构。
全部闭类对应于素图按诱导嵌入的下集。再要求取补封闭时，恰好对应取补不变的下集。
故两种格中的任意上确界和下确界在素图坐标中分别由并和交给出。

为兼顾原帖中单点图类封闭的约定和允许零顶点图的约定，对两者分别量化。
代换的顶点属于外图，与原帖的操作描述一致。
-/

namespace OMA.S_mo_70899_c2

open SimpleGraph

structure FG where
  V : Type
  fin : Finite V
  g : SimpleGraph V

def allowed (zero : Bool) (G : FG) : Prop := zero = true ∨ Nonempty G.V

def complement (G : FG) : FG := ⟨G.V, G.fin, G.gᶜ⟩

/-- 将外图的 v 换成内图 H，保留 v 与外部的邻接关系。 -/
def substitute (G : FG) (v : G.V) (H : FG) : FG where
  V := {x : G.V // x ≠ v} ⊕ H.V
  fin := by
    let := G.fin
    let := H.fin
    infer_instance
  g := {
    Adj := fun x y => match x, y with
      | .inl a, .inl b => G.g.Adj a.val b.val
      | .inl a, .inr _ => G.g.Adj a.val v
      | .inr _, .inl b => G.g.Adj v b.val
      | .inr a, .inr b => H.g.Adj a b
    symm := ⟨by
      intro x y h
      cases x <;> cases y
      · exact G.g.adj_symm h
      · exact G.g.adj_symm h
      · exact G.g.adj_symm h
      · exact H.g.adj_symm h⟩
    loopless := ⟨by
      intro x h
      cases x with
      | inl a => exact G.g.irrefl h
      | inr a => exact H.g.irrefl h⟩ }

/-- 模中的点对每个外点都有相同的邻接关系。 -/
def IsModule (G : FG) (M : Set G.V) : Prop :=
  ∀ z ∉ M, ∀ x ∈ M, ∀ y ∈ M, G.g.Adj z x ↔ G.g.Adj z y

/-- 无非平凡模。按此约定，至多两个顶点的图也算素图。 -/
def PrimeGraph (G : FG) : Prop :=
  ∀ M : Set G.V, IsModule G M → (∀ x, x ∈ M) ∨ M.Subsingleton

/-- 诱导嵌入包含同构，故同时要求了同构封闭性。 -/
def Hereditary (zero : Bool) (C : Set FG) : Prop :=
  (∀ G ∈ C, allowed zero G) ∧
  ∀ G H : FG, allowed zero G → (G.g ↪g H.g) → H ∈ C → G ∈ C

def SubstitutionClosed (C : Set FG) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, ∀ v : G.V, substitute G v H ∈ C

def ComplementCondition (c : Bool) (C : Set FG) : Prop :=
  c = true → ∀ G ∈ C, complement G ∈ C

def ClosedClass (zero c : Bool) (C : Set FG) : Prop :=
  Hereditary zero C ∧ SubstitutionClosed C ∧ ComplementCondition c C

def MinimalForbidden (zero : Bool) (C : Set FG) (G : FG) : Prop :=
  allowed zero G ∧ G ∉ C ∧
  ∀ H : FG, allowed zero H → (H.g ↪g G.g) → Nat.card H.V < Nat.card G.V → H ∈ C

def PrimeDownset (zero c : Bool) (D : Set FG) : Prop :=
  (∀ G ∈ D, allowed zero G ∧ PrimeGraph G) ∧
  (∀ G H : FG, allowed zero G → PrimeGraph G → (G.g ↪g H.g) → H ∈ D → G ∈ D) ∧
  ComplementCondition c D

def primePart (C : Set FG) : Set FG := {G | G ∈ C ∧ PrimeGraph G}

def reconstruct (zero : Bool) (D : Set FG) : Set FG :=
  {G | allowed zero G ∧
    ∀ P : FG, allowed zero P → PrimeGraph P → (P.g ↪g G.g) → P ∈ D}

theorem main :
    ∀ zero : Bool,
      (∀ C : Set FG, Hereditary zero C →
        (SubstitutionClosed C ↔ ∀ G, MinimalForbidden zero C G → PrimeGraph G)) ∧
      ∀ c : Bool,
        ∃ e : {C : Set FG // ClosedClass zero c C} ≃o {D : Set FG // PrimeDownset zero c D},
          (∀ C, (e C).val = primePart C.val) ∧
          (∀ D, (e.symm D).val = reconstruct zero D.val) := by
  sorry

end OMA.S_mo_70899_c2
