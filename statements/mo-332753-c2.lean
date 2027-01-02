-- corrects: mo-332753
import Mathlib

/-!
MathOverflow 332753, https://mathoverflow.net/questions/332753

对任意顶点数计算两类精确计数。d = false 表示无向简单图，d = true
表示无环有向图，允许双向弧。取全部保邻接关系的置换。
以子群在非对角点对上的轨道数作降序递推，整个公式无需枚举图。
每个子群各用一张图，要求顶点数是同一正整数。c = false 比较抽象群，
c = true 还要求图中有一个不变的 n 点子集，诱导作用等同给定的置换作用。
固定阶时给出同构类型数的稳定范围。有向和无向情形的实现规模相差至多六倍。
-/
namespace OMA.S_mo_332753_c2
noncomputable section

abbrev Sub (n : ℕ) := Subgroup (Equiv.Perm (Fin n))

def Valid {V : Type} (d : Bool) (R : V → V → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ (d = false → ∀ x y, R x y → R y x)

def aut {V : Type} (R : V → V → Prop) : Subgroup (Equiv.Perm V) where
  carrier := {p | ∀ x y, R (p x) (p y) ↔ R x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {p q} hp hq x y => (hp (q x) (q y)).trans (hq x y)
  inv_mem' := fun {p} hp x y => by simpa using (hp (p⁻¹ x) (p⁻¹ y)).symm

def occurs (d : Bool) (n : ℕ) : Set (Sub n) :=
  {H | ∃ R : Fin n → Fin n → Prop, Valid d R ∧ aut R = H}

/- 用完整的抽象同构类作为键，两个子群有相同的键当且仅当它们同构。 -/
def types {n : ℕ} (m : ℕ) (S : Set (Sub n)) : Set (Set (Sub n)) :=
  (fun H : Sub n => {K : Sub n | Nonempty (H ≃* K)}) '' {H | H ∈ S ∧ Nat.card H = m}

abbrev Arc (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

def step {n : ℕ} (d : Bool) (H : Sub n) (a b : Arc n) : Prop :=
  (∃ p ∈ H, p a.val.1 = b.val.1 ∧ p a.val.2 = b.val.2) ∨
  (d = false ∧ a.val.1 = b.val.2 ∧ a.val.2 = b.val.1)

open Classical in
def above {n : ℕ} (H : Sub n) : Finset (Sub n) :=
  {K : Sub n | H < K}.toFinset

/- 固定 H 的图数为 2 的轨道数次幂，减去完整自同构群严格大于 H 的各项。
递归深度超过严格上群数时即得到精确值。 -/
def frequency {n : ℕ} (d : Bool) : ℕ → Sub n → ℕ
  | 0, _ => 0
  | t+1, H => 2 ^ Nat.card (Quot (step d H)) - ∑ K ∈ above H, frequency d t K

def spectrum (d : Bool) (n : ℕ) : Set (Sub n) :=
  {H | 0 < frequency d (Nat.card (Sub n) + 1) H}

def covers (c : Bool) (n k : ℕ) (S : Set (Sub k)) : Prop :=
  ∀ H : Sub n, ∃ K ∈ S, ∃ e : H ≃* K,
    c = true → ∃ i : Fin n ↪ Fin k, ∀ (g : H) x, (e g).val (i x) = i (g.val x)

/- 路径与叶子、值顶点、位置和值组成的顶点、排列顶点。 -/
def bound (n : ℕ) := 2 * (n + 5) + n + n * n + n.factorial

def minimumSize (d c : Bool) (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ≤ bound n ∧ covers c n k (spectrum d k)}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
    (∀ d : Bool,
      (∀ H : Sub n, Nat.card {R : Fin n → Fin n → Prop // Valid d R ∧ aut R = H} =
        frequency d (Nat.card (Sub n) + 1) H) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        (types m (occurs d n)).ncard = (types m (spectrum d n)).ncard ∧
        (bound m ≤ n → (types m (occurs d n)).ncard =
          (types m (Set.univ : Set (Sub m))).ncard)) ∧
      (occurs d n).ncard = (spectrum d n).ncard ∧
      (∀ c : Bool, (∀ k, bound n ≤ k → covers c n k (occurs d k)) ∧
        IsLeast {k : ℕ | 0 < k ∧ covers c n k (occurs d k)} (minimumSize d c n))) ∧
    occurs false n ⊆ occurs true n ∧
    (∀ m : ℕ, types m (occurs false n) ⊆ types m (occurs true n)) ∧
    (∀ r : ℕ, (occurs false (r+3)).ncard + (occurs true r).ncard ≤ (occurs true (r+3)).ncard) ∧
    (occurs true n).ncard ≤ (occurs false (6*n)).ncard ∧
    (∀ c : Bool, minimumSize true c n ≤ minimumSize false c n ∧
      minimumSize false c n ≤ 6 * minimumSize true c n) := by sorry

end
end OMA.S_mo_332753_c2
