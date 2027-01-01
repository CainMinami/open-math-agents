-- corrects: mo-209709
import Mathlib

/-!
MathOverflow 209709, kakia, https://mathoverflow.net/questions/209709
强猜想中的 achieved 取精确达到之义。固定人数时，最坏界 r 要求每个实例
都有某个纯 Nash 均衡，其社会成本至多为最优成本的 r 倍。若某个实例的
唯一均衡恰好给出该比值，则 r 自动是最小上界。这里不讨论仅以极限逼近的版本。

无向边用编号和两个端点表示。简单路径按边集刻画为与每个分离源和汇的割
相交的极小边集。有限图中，若不能连通，源可达的顶点就给出一个未相交的割。
若能连通，则包含简单路径，极小性保证没有多余边。
-/

namespace OMA.S_mo_209709_c2

structure Network (n : ℕ) where
  v : ℕ
  m : ℕ
  left : Fin m → Fin v
  right : Fin m → Fin v
  source : Fin n → Fin v
  sink : Fin v
  k : Fin n → ℕ
  route : (i : Fin n) → Fin (k i) → Finset (Fin m)

variable {n : ℕ} (G : Network n)

def connects (i : Fin n) (S : Finset (Fin G.m)) : Prop :=
  ∀ C : Fin G.v → Bool, C (G.source i) ≠ C G.sink →
    ∃ e ∈ S, C (G.left e) ≠ C (G.right e)

def AllPaths : Prop :=
  ∀ i, Function.Injective (G.route i) ∧
    ∀ S, (∃ b, G.route i b = S) ↔
      connects G i S ∧ ∀ e ∈ S, ¬ connects G i (S.erase e)

abbrev Profile := (i : Fin n) → Fin (G.k i)

def used (p : Profile G) := Finset.univ.biUnion (fun i ↦ G.route i (p i))

def users (p : Profile G) (e : Fin G.m) :=
  Finset.univ.filter (fun i ↦ e ∈ G.route i (p i))

variable (w : Fin G.m → ℝ)

noncomputable def social (p : Profile G) := ∑ e ∈ used G p, w e

noncomputable def bill (p : Profile G) (i : Fin n) :=
  ∑ e ∈ G.route i (p i), w e / (users G p e).card

def Nash (p : Profile G) : Prop :=
  ∀ i b, bill G w p i ≤ bill G w (Function.update p i b) i

def Valid : Prop :=
  AllPaths G ∧ (∀ e, 0 ≤ w e) ∧ Nonempty (Profile G) ∧ ∀ p, 0 < social G w p

def WorstBound (n : ℕ) (r : ℝ) : Prop :=
  ∀ (H : Network n) (c : Fin H.m → ℝ), Valid H c →
    ∃ p, Nash H c p ∧ ∀ q, social H c p ≤ r * social H c q

theorem main :
    ∀ n : ℕ, 0 < n → ∃ (r : ℝ) (H : Network n) (c : Fin H.m → ℝ),
      Valid H c ∧ WorstBound n r ∧
      ∃ p o, Nash H c p ∧ (∀ q, Nash H c q → q = p) ∧
        (∀ q, social H c o ≤ social H c q) ∧ social H c p = r * social H c o := by
  sorry

end OMA.S_mo_209709_c2
