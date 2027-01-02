-- corrects: mo-462618
import Mathlib

namespace OMA.S_mo_462618_c2

/-!
MathOverflow 462618。生成元采用 MSE 4848434 的定义。所有拼块彼此可区分。
在无向 Cayley 图中，单行向任一方向转一格都算一步。翻转交换南北对称的行，
若有单独的赤道行则保持该行不动。

对每个非赤道行的前 B 个位置，依次构造 2B 种像并固定先前的位置。
由此得到可达状态数下界，再与球内的规范词数比较，得到直径下界。

第二问考虑任意结合环上的矩形 Manin 矩阵，另允许不受约束的字母。
计数时排除行号严格下降且列号不增加的相邻对。单列时，规范词对应
Cartier–Foata 迹，交换字母的连续段由自由字母隔开。多列时，关系可将一项
改写成若干项的线性组合，因此估计加法生成集的大小，再应用到整群环。
-/

abbrev Letter (m n f : ℕ) := (Fin m × Fin n) ⊕ Fin f

def value {α M : Type} [Monoid M] (g : α → M) (w : List α) : M :=
  (w.map g).prod

def ball {α G : Type} [Monoid G] (g : α → G) (d : ℕ) : Set G :=
  {x | ∃ w : List α, w.length ≤ d ∧ value g w = x}

def Manin {m n f : ℕ} {R : Type} [Ring R] (x : Letter m n f → R) : Prop :=
  (∀ i k j, Commute (x (.inl (i,j))) (x (.inl (k,j)))) ∧
  ∀ i k j l, x (.inl (i,j)) * x (.inl (k,l)) - x (.inl (k,l)) * x (.inl (i,j)) =
    x (.inl (k,j)) * x (.inl (i,l)) - x (.inl (i,l)) * x (.inl (k,j))

def allowed {m n f : ℕ} : Option (Letter m n f) → Letter m n f → Bool
  | some (.inl (i,j)), .inl (k,l) => decide (i ≤ k ∨ j < l)
  | _, _ => true

def count (m n f : ℕ) : ℕ → Option (Letter m n f) → ℕ
  | 0, _ => 1
  | d+1, p => 1 + ∑ a : Letter m n f, if allowed p a then count m n f d (some a) else 0

/-- 群元素在整群环中对应的基向量。 -/
noncomputable def delta {G : Type} [Group G] (g : G) : MonoidAlgebra ℤ G :=
  MonoidAlgebra.single g 1

abbrev Tile (A B : ℕ) := Fin (A+1) × Fin (2*B)
abbrev Move (A B : ℕ) := Letter ((A+1)*2) 1 (2*B)

variable {A B : ℕ} [NeZero B]

def rotate (i : Fin (A+1)) (t : Fin (2*B)) : Equiv.Perm (Tile A B) where
  toFun p := if p.1 = i then (p.1, p.2 + t) else p
  invFun p := if p.1 = i then (p.1, p.2 - t) else p
  left_inv p := by by_cases h : p.1 = i <;> simp [h]; exact Prod.ext h.symm rfl
  right_inv p := by by_cases h : p.1 = i <;> simp [h]; exact Prod.ext h.symm rfl

def reflectCol (t : Fin (2*B)) : Fin (2*B) :=
  ⟨B-1-t.val, by have := NeZero.pos B; omega⟩

def turn (s : Fin (2*B)) (p : Tile A B) : Tile A B :=
  if p.1.rev ≠ p.1 ∧ (p.2 - s).val < B then
    (p.1.rev, reflectCol (p.2-s) + s)
  else p

def flip (s : Fin (2*B)) : Equiv.Perm (Tile A B) :=
  let inv : Function.Involutive (turn (A := A) s) := by
    rintro ⟨i,j⟩
    have hb := NeZero.pos B
    conv => lhs; arg 2; unfold turn
    dsimp only
    split
    · rename_i h
      have hn : i.rev.rev ≠ i.rev := by rw [Fin.rev_rev]; exact Ne.symm h.1
      rw [turn]
      dsimp only
      rw [add_sub_cancel_right, if_pos ⟨hn, by simp only [reflectCol]; omega⟩, Fin.rev_rev]
      congr 1
      apply (eq_sub_iff_add_eq).mp
      apply Fin.ext
      simp only [reflectCol]
      omega
    · rename_i h
      exact if_neg h
  ⟨turn s, turn s, inv, inv⟩

def gen : Move A B → Equiv.Perm (Tile A B)
  | .inl (r,_) =>
    let u : Fin (A+1) × Fin 2 := finProdFinEquiv.symm r
    rotate u.1 (if u.2 = 0 then 1 else -1)
  | .inr s => flip s

/-- 半径为 d 的球覆盖整个生成群。每个生成元的逆也是一步操作。 -/
def covers (A B : ℕ) [NeZero B] (d : ℕ) : Prop :=
  ∀ w : List (Move A B), value gen w ∈ ball gen d

/-- 连续旋转的编号按非降序排列。翻转后允许的最小编号重置为零。 -/
def globeCount (A B : ℕ) : ℕ → Fin ((A+1)*2) → ℕ
  | 0, _ => 1
  | d+1, i => 1 + ((∑ j, if i ≤ j then globeCount A B d j else 0) +
      2*B * globeCount A B d 0)

/-- 长度至多为二的迹数。减去的项计数方向已指定且编号严格下降的旋转对。 -/
def pairBase (A B : ℕ) : ℕ :=
  let r := (A+1)*2
  1 + (r+2*B) + (r+2*B)^2 - r*(r-1)/2

theorem main :
    (∀ (A B : ℕ) [NeZero B], 0 < A →
      ∃ D : ℕ, IsLeast {d | covers A B d} D ∧
        Nat.clog (pairBase A B) ((2*B) ^ (B * (2*((A+1)/2)))) ≤ (D+1)/2 ∧
        ∀ d : ℕ, globeCount A B d 0 < (2*B) ^ (B * (2*((A+1)/2))) → d < D) ∧
    (∀ (m n f d : ℕ) (R : Type) [Ring R] (x : Letter m n f → R), Manin x →
      ∃ S : Finset (List (Letter m n f)), S.card ≤ count m n f d none ∧
        (∀ w ∈ S, w.length ≤ d) ∧
        ball x d ⊆ AddSubgroup.closure (value x '' (S : Set (List (Letter m n f))))) ∧
    (∀ (m n f d : ℕ) (G : Type) [Group G] (g : Letter m n f → G),
      Manin (delta ∘ g) → (ball g d).Finite ∧ (ball g d).ncard ≤ count m n f d none) := by sorry

end OMA.S_mo_462618_c2
