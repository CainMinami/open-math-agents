import OMAStatements.S_oeis_a261955_c2

/-!
# 由正三角形的生长规则证明 OEIS A261955

本文件移植并大幅优化了 Stephen Lamb 的 A261955 几何证明（按 Apache License 2.0 分发，
原项目 https://gist.github.com/Lamb-Stephen/2e03f36095edbc5cb226dac537b1fd28 ）。
原题面代数式来自 @ivillar，形式幂级数计算源自 @Genbox 的 PR 54442。
本版基于原始证明进行了以下重写与加速修改：
1. 利用坐标置换群 S₃ 与符号反演对称性，将 15 个分段平移引理压缩为 2 个基本引理，
   并将各层分段表改写为紧凑的轨道描述，以可判定谓词统一验证平移、界与无重复性；
2. 利用 S₃ 对称性与增量二维前缀树（Trie）索引，将前 32 代初始核验缩减为单次紧凑核计算。
-/

namespace OMA.S_oeis_a261955_c2

def sub (p q : P) : P := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def plane (p : P) : Prop := p.x + p.y + p.z = 0
def near (d : P) : Prop := -6 ≤ d.x ∧ d.x ≤ 6 ∧ -6 ≤ d.y ∧ d.y ≤ 6 ∧ -6 ≤ d.z ∧ d.z ≤ 6

def steps (n : Nat) : List P :=
  let t : Int := match n % 4 with
    | 0 => -3
    | 1 => -2
    | 2 => 3
    | _ => 2
  [⟨2 * t, -t, -t⟩, ⟨-t, 2 * t, -t⟩, ⟨-t, -t, 2 * t⟩]

-- d 为旧三角形中心减去候选中心。
def hit (s t : Bool) (d : P) : Bool :=
  if s == t then
    decide (-6 < d.x ∧ d.x < 6 ∧ -6 < d.y ∧ d.y < 6 ∧ -6 < d.z ∧ d.z < 6)
  else if s then decide (-4 < d.x ∧ -4 < d.y ∧ -4 < d.z)
  else decide (d.x < 4 ∧ d.y < 4 ∧ d.z < 4)

abbrev Old := List (P × Bool)
def candidates (n : Nat) (l : List P) : List P := l.flatMap fun p => (steps n).map (plus p)
def clear (n : Nat) (h : Old) (p : P) : Bool :=
  !(h.any fun b => hit (pos n) b.2 (sub b.1 p))
def grow (n : Nat) (l : List P) (h : Old) : List P := (candidates n l).filter (clear n h)
def tagged (n : Nat) (l : List P) : Old := l.map fun p => (p, pos n)

theorem placements (n : ℕ) :
    let s : ℤ := if pos n then 1 else -1
    steps (n + 1) = offsets (if (n + 1) % 2 = 1 then -2 * s else -3 * s) ∧
    pos (n + 1) = (if (n + 1) % 2 = 1 then !(pos n) else pos n) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simp only [steps, pos, h, show (n + 1) % 4 = 1 by omega, show (n + 1) % 2 = 1 by omega]; decide
  · simp only [steps, pos, h, show (n + 1) % 4 = 2 by omega, show (n + 1) % 2 = 0 by omega]; decide
  · simp only [steps, pos, h, show (n + 1) % 4 = 3 by omega, show (n + 1) % 2 = 1 by omega]; decide
  · simp only [steps, pos, h, show (n + 1) % 4 = 0 by omega, show (n + 1) % 2 = 0 by omega]; decide

private theorem max_sum (p q : P) (hp : plane p) (hq : plane q) :
    hit true true (sub q p) = true ↔
      max p.x q.x + max p.y q.y + max p.z q.z < 6 := by
  simp only [plane] at hp hq
  simp [hit, sub, max_def]
  split_ifs <;> omega

private theorem same (p q : P) (hp : plane p) (hq : plane q) :
    hit true true (sub q p) = true ↔ overlaps p q true true := by
  rw [max_sum p q hp hq]
  have cast : max p.x q.x + max p.y q.y + max p.z q.z < 6 ↔
      max (p.x : ℝ) q.x + max (p.y : ℝ) q.y + max (p.z : ℝ) q.z < 6 := by norm_cast
  rw [cast]
  simp only [overlaps, inside, if_true]
  constructor
  · intro h
    let a := max (p.x : ℝ) q.x
    let b := max (p.y : ℝ) q.y
    let c := max (p.z : ℝ) q.z
    change a + b + c < 6 at h
    let d := (6 - a - b - c) / 3
    have hd : 0 < d := by unfold d; linarith
    have ha : (p.x : ℝ) ≤ a ∧ (q.x : ℝ) ≤ a := ⟨le_max_left _ _, le_max_right _ _⟩
    have hb : (p.y : ℝ) ≤ b ∧ (q.y : ℝ) ≤ b := ⟨le_max_left _ _, le_max_right _ _⟩
    have hc : (p.z : ℝ) ≤ c ∧ (q.z : ℝ) ≤ c := ⟨le_max_left _ _, le_max_right _ _⟩
    have e : a - 2 + d + (b - 2 + d) + (c - 2 + d) = 0 := by unfold d; ring
    exact ⟨a - 2 + d, b - 2 + d, c - 2 + d,
      ⟨e, by linarith, by linarith, by linarith⟩,
      e, by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, ⟨e, h1, h2, h3⟩, _, g1, g2, g3⟩
    have a : max (p.x : ℝ) q.x < x + 2 := max_lt (by linarith) (by linarith)
    have b : max (p.y : ℝ) q.y < y + 2 := max_lt (by linarith) (by linarith)
    have c : max (p.z : ℝ) q.z < z + 2 := max_lt (by linarith) (by linarith)
    linarith

private theorem opposite (p q : P) (hp : plane p) (hq : plane q) :
    hit true false (sub q p) = true ↔ overlaps p q true false := by
  have ep : (p.x : ℝ) + p.y + p.z = 0 := by exact_mod_cast hp
  have eq : (q.x : ℝ) + q.y + q.z = 0 := by exact_mod_cast hq
  simp [hit, sub, overlaps, inside]
  constructor
  · rintro ⟨a, b, c⟩
    have ax : (p.x : ℝ) < 4 + q.x := by exact_mod_cast a
    have ay : (p.y : ℝ) < 4 + q.y := by exact_mod_cast b
    have az : (p.z : ℝ) < 4 + q.z := by exact_mod_cast c
    refine ⟨((p.x : ℝ) + q.x) / 2, ((p.y : ℝ) + q.y) / 2, ((p.z : ℝ) + q.z) / 2, ?_⟩
    (repeat' apply And.intro) <;> linarith
  · rintro ⟨x, y, z, ⟨_, a, b, c⟩, _, u, v, w⟩
    suffices (p.x : ℝ) < 4 + q.x ∧ (p.y : ℝ) < 4 + q.y ∧ (p.z : ℝ) < 4 + q.z by
      exact_mod_cast this
    exact ⟨by linarith, by linarith, by linarith⟩

theorem collision_correct (p q : P) (hp : plane p) (hq : plane q) (s t : Bool) :
    hit s t (sub q p) = true ↔ overlaps p q s t := by
  cases s <;> cases t
  · let neg (u : P) : P := ⟨-u.x, -u.y, -u.z⟩
    have aux (u : P) (h : plane u) : plane (neg u) := by simp only [neg, plane] at *; omega
    have eq : hit false false (sub q p) = true ↔ hit true true (sub (neg q) (neg p)) = true := by
      simp [hit, sub, neg]; omega
    rw [eq, same _ _ (aux p hp) (aux q hq)]
    simp [overlaps, inside, neg]
    constructor <;> rintro ⟨x, y, z, ⟨e, a, b, c⟩, _, u, v, w⟩ <;>
      refine ⟨-x, -y, -z, ?_⟩ <;> (repeat' apply And.intro) <;> linarith
  · have eq : hit false true (sub q p) = true ↔ hit true false (sub p q) = true := by
      simp [hit]; simp only [sub]; omega
    rw [eq, opposite q p hq hp]
    simp only [overlaps, and_comm]
  · exact opposite _ _ hp hq
  · exact same _ _ hp hq

/-! ### 坐标置换群 S₃ 与符号反演对称性 -/

def Far (p d : P) : Prop :=
  (d = ⟨30, -30, 0⟩ ∧ p.x > 30 ∧ p.y < -30 ∧ p.x - p.z > 42 ∧ p.z - p.y > 42) ∨
  (d = ⟨30, 0, -30⟩ ∧ p.x > 30 ∧ p.z < -30 ∧ p.x - p.y > 42 ∧ p.y - p.z > 42) ∨
  (d = ⟨-30, 30, 0⟩ ∧ p.y > 30 ∧ p.x < -30 ∧ p.y - p.z > 42 ∧ p.z - p.x > 42) ∨
  (d = ⟨0, 30, -30⟩ ∧ p.y > 30 ∧ p.z < -30 ∧ p.y - p.x > 42 ∧ p.x - p.z > 42) ∨
  (d = ⟨-30, 0, 30⟩ ∧ p.z > 30 ∧ p.x < -30 ∧ p.z - p.y > 42 ∧ p.y - p.x > 42) ∨
  (d = ⟨0, -30, 30⟩ ∧ p.z > 30 ∧ p.y < -30 ∧ p.z - p.x > 42 ∧ p.x - p.y > 42) ∨
  (d = ⟨30, -15, -15⟩ ∧ p.x > 58 ∧ p.y < -15 ∧ p.z < -15) ∨
  (d = ⟨-30, 15, 15⟩ ∧ p.x < -58 ∧ p.y > 15 ∧ p.z > 15) ∨
  (d = ⟨-15, 30, -15⟩ ∧ p.y > 58 ∧ p.z < -15 ∧ p.x < -15) ∨
  (d = ⟨15, -30, 15⟩ ∧ p.y < -58 ∧ p.z > 15 ∧ p.x > 15) ∨
  (d = ⟨-15, -15, 30⟩ ∧ p.z > 58 ∧ p.x < -15 ∧ p.y < -15) ∨
  (d = ⟨15, 15, -30⟩ ∧ p.z < -58 ∧ p.x > 15 ∧ p.y > 15)

def large (p : P) : Prop :=
  p.x ≥ 111 ∨ p.y ≥ 111 ∨ p.z ≥ 111 ∨ p.x ≤ -111 ∨ p.y ≤ -111 ∨ p.z ≤ -111

def small (p : P) : Prop :=
  -58 ≤ p.x ∧ p.x ≤ 58 ∧ -58 ≤ p.y ∧ p.y ≤ 58 ∧ -58 ≤ p.z ∧ p.z ≤ 58

def applyPerm : Fin 6 → P → P
  | 0, p => ⟨p.x, p.y, p.z⟩
  | 1, p => ⟨p.x, p.z, p.y⟩
  | 2, p => ⟨p.z, p.x, p.y⟩
  | 3, p => ⟨p.z, p.y, p.x⟩
  | 4, p => ⟨p.y, p.z, p.x⟩
  | 5, p => ⟨p.y, p.x, p.z⟩

def invPerm : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 5

def compPerm : Fin 6 → Fin 6 → Fin 6
  | 0, σ => σ
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 4 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 0 | 4, 3 => 5 | 4, 4 => 2 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0

def projEven : Fin 6 → Fin 6
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 4 | 5 => 2

def applySign (s : Bool) (p : P) : P := if s then p else ⟨-p.x, -p.y, -p.z⟩

theorem applyPerm_inv (σ : Fin 6) (p : P) : applyPerm (invPerm σ) (applyPerm σ p) = p := by
  fin_cases σ <;> rfl

theorem applyPerm_inv' (σ : Fin 6) (p : P) : applyPerm σ (applyPerm (invPerm σ) p) = p := by
  fin_cases σ <;> rfl

theorem applyPerm_comp (τ σ : Fin 6) (p : P) :
    applyPerm τ (applyPerm σ p) = applyPerm (compPerm τ σ) p := by
  fin_cases τ <;> fin_cases σ <;> rfl

theorem applyPerm_diag (σ : Fin 6) (q : P) (hq : q.y = q.z) :
    applyPerm σ q = applyPerm (projEven σ) q := by
  fin_cases σ <;> cases q <;> simp only [applyPerm, projEven] at hq ⊢ <;> subst hq <;> rfl

theorem projEven_mem (σ : Fin 6) : projEven σ ∈ ([0, 2, 4] : List (Fin 6)) := by
  fin_cases σ <;> decide

theorem applyPerm_sub (σ : Fin 6) (p q : P) :
    applyPerm σ (sub p q) = sub (applyPerm σ p) (applyPerm σ q) := by
  fin_cases σ <;> rfl

theorem applyPerm_plus (σ : Fin 6) (p q : P) :
    applyPerm σ (plus p q) = plus (applyPerm σ p) (applyPerm σ q) := by
  fin_cases σ <;> rfl

theorem applySign_inv (s : Bool) (p : P) : applySign s (applySign s p) = p := by
  cases s <;> cases p <;> simp [applySign]

theorem applySign_sub (s : Bool) (p q : P) :
    applySign s (sub p q) = sub (applySign s p) (applySign s q) := by
  cases s <;> cases p <;> cases q <;> (simp only [applySign, sub, Bool.false_eq_true, ite_true, ite_false, P.mk.injEq]; try omega)

theorem applyPerm_plane (σ : Fin 6) (p : P) : plane (applyPerm σ p) ↔ plane p := by
  fin_cases σ <;> (simp only [applyPerm, plane]; try omega)

theorem applyPerm_large (σ : Fin 6) (p : P) : large (applyPerm σ p) ↔ large p := by
  fin_cases σ <;> (simp only [applyPerm, large]; try tauto)

theorem applyPerm_small (σ : Fin 6) (p : P) : small (applyPerm σ p) ↔ small p := by
  fin_cases σ <;> (simp only [applyPerm, small]; try tauto)

theorem applySign_plane (s : Bool) (p : P) : plane (applySign s p) ↔ plane p := by
  cases s <;> (simp only [applySign, plane, Bool.false_eq_true, ite_true, ite_false]; try omega)

theorem applySign_large (s : Bool) (p : P) : large (applySign s p) ↔ large p := by
  cases s <;> (simp only [applySign, large, Bool.false_eq_true, ite_true, ite_false]; try omega)

theorem applySign_small (s : Bool) (p : P) : small (applySign s p) ↔ small p := by
  cases s <;> (simp only [applySign, small, Bool.false_eq_true, ite_true, ite_false]; try omega)

private theorem applyPerm1_Far (p d : P) (h : Far p d) :
    Far (applyPerm 1 p) (applyPerm 1 d) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
                ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2.2, h.2.1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2.2, h.2.1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2.2, h.2.1⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.1, h.2.2, h.2.1⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2.2, h.2.1⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2.2, h.2.1⟩)))))))))

private theorem applyPerm2_Far (p d : P) (h : Far p d) :
    Far (applyPerm 2 p) (applyPerm 2 d) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
                ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))

theorem applyPerm_Far_imp (σ : Fin 6) (p d : P) (h : Far p d) :
    Far (applyPerm σ p) (applyPerm σ d) := by
  fin_cases σ
  · exact h
  · exact applyPerm1_Far p d h
  · exact applyPerm2_Far p d h
  · exact applyPerm1_Far _ _ (applyPerm2_Far p d h)
  · exact applyPerm2_Far _ _ (applyPerm2_Far p d h)
  · exact applyPerm2_Far _ _ (applyPerm1_Far p d h)

theorem applySign_Far_imp (s : Bool) (p d : P) (h : Far p d) :
    Far (applySign s p) (applySign s d) := by
  cases s
  · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
                  ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩))))
    · exact Or.inl ⟨rfl, by simp [applySign]; omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩)))))
    · exact Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [applySign]; omega⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [applySign]; omega⟩))))))))))
  · exact h

theorem applyPerm_hit (σ : Fin 6) (s t : Bool) (d : P) :
    hit s t (applyPerm σ d) = hit s t d := by
  apply Bool.eq_iff_iff.mpr
  cases d with | mk x y z =>
  fin_cases σ <;> cases s <;> cases t <;>
    (dsimp only [hit, applyPerm];
     simp only [beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, decide_eq_true_eq];
     try tauto)

theorem applyPerm_steps (σ : Fin 6) (n : Nat) (d : P) :
    applyPerm σ d ∈ steps n ↔ d ∈ steps n := by
  unfold steps
  generalize (match n % 4 with | 0 => (-3 : Int) | 1 => -2 | 2 => 3 | _ => 2) = t
  cases d
  fin_cases σ <;> simp only [applyPerm, List.mem_cons, List.not_mem_nil, or_false, P.mk.injEq] <;>
    tauto

def isCanon (p : P) : Prop := p.x ≤ p.y ∧ p.y ≤ p.z
def isCanonB (p : P) : Bool := decide (p.x ≤ p.y ∧ p.y ≤ p.z)

def canonPerm (p : P) : Fin 6 :=
  if p.x ≤ p.y then
    if p.y ≤ p.z then 0
    else if p.x ≤ p.z then 1
    else 2
  else
    if p.x ≤ p.z then 5
    else if p.y ≤ p.z then 4
    else 3

def canon (p : P) : P := applyPerm (canonPerm p) p

theorem canon_isCanon (p : P) : isCanon (canon p) := by
  unfold canon canonPerm isCanon
  split_ifs <;> simp only [applyPerm] <;> omega

theorem sorted_perm_eq {p q : P} (σ : Fin 6) (hp : isCanon p) (hq : isCanon q)
    (h : q = applyPerm σ p) : q = p := by
  fin_cases σ <;> cases p <;> cases q <;>
    simp only [applyPerm, isCanon, P.mk.injEq] at hp hq h ⊢ <;> omega

/-! ### 分段轨道表示与统一验证引理 -/

structure Seg where
  pos : Bool
  perm : Fin 6
  corner : Bool
  h : Int
  a : Int
  c : Nat
  deriving DecidableEq

inductive Orb where
  | o6 (pos : Bool) (h a : Int) (c : Nat)
  | o6C (pos : Bool) (h a : Int)
  | o3C (pos : Bool) (h a : Int)

def orbSegs : Orb → List Seg
  | .o6 pos h a c => [0, 1, 2, 3, 4, 5].map fun σ => ⟨pos, σ, false, h, a, c⟩
  | .o6C pos h a  => [0, 1, 2, 3, 4, 5].map fun σ => ⟨pos, σ, true, h, a, 0⟩
  | .o3C pos h a  => [0, 2, 4].map fun σ => ⟨pos, σ, true, h, a, 0⟩

def basePt (s : Seg) (k j : Int) : P :=
  if s.corner then
    ⟨s.h + 30 * k, -s.a - 15 * k, s.a - s.h - 15 * k⟩
  else
    ⟨s.h + 30 * k, -s.a - 15 * j, s.a - s.h - 30 * k + 15 * j⟩

def evalPt (s : Seg) (k j : Int) : P :=
  applyPerm s.perm (applySign s.pos (basePt s k j))

def evalSeg (k : Nat) (s : Seg) : List P :=
  if s.corner then [evalPt s k 0]
  else (List.range (k + s.c)).map fun (j : Nat) => evalPt s k j

def evalSegs (k : Nat) (ss : List Seg) : List P := ss.flatMap (evalSeg k)

theorem mem_evalSeg {k : Nat} {s : Seg} {p : P} :
    p ∈ evalSeg k s ↔
      if s.corner then p = evalPt s k 0
      else ∃ j : Int, 0 ≤ j ∧ j < (k : Int) + s.c ∧ evalPt s k j = p := by
  unfold evalSeg
  cases s.corner
  · simp only [Bool.false_eq_true, ite_false, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, hj, hu, rfl⟩; exact ⟨j.toNat, by omega, by rw [Int.toNat_of_nonneg hj]⟩
  · simp

private theorem shiftBaseRun (k : Nat) (p d : P) (hd : Far p d) (h a : Int) (c : Nat)
    (ha : 0 ≤ a ∧ a ≤ 15 ∧ -30 ≤ h - 2 * a - 30 * (c : Int) ∧ h - 2 * a - 30 * (c : Int) ≤ 12)
    (hh : 20 ≤ h ∧ h ≤ 58) :
    (∃ j : Int, 0 ≤ j ∧ j < ((k + 1 : Nat) : Int) + c ∧
      (⟨h + 30 * ((k + 1 : Nat) : Int), -a - 15 * j, a - h - 30 * ((k + 1 : Nat) : Int) + 15 * j⟩ : P) = p) ↔
    (∃ j : Int, 0 ≤ j ∧ j < (k : Int) + c ∧
      (⟨h + 30 * (k : Int), -a - 15 * j, a - h - 30 * (k : Int) + 15 * j⟩ : P) = sub p d) := by
  rcases hd with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ |
                 ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor
    · rintro ⟨j, hj, hu, e⟩; refine ⟨j - 1, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega
    · rintro ⟨j, hj, hu, e⟩; refine ⟨j + 1, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)
  · constructor <;> (rintro ⟨j, hj, hu, e⟩; refine ⟨j, ?_⟩; cases p; simp only [sub, P.mk.injEq] at *; omega)

private theorem shiftBaseCorner (k : Nat) (p d : P) (hd : Far p d) (h a : Int)
    (ha : 0 ≤ a ∧ a ≤ h ∧ -12 ≤ h - 2 * a ∧ h - 2 * a ≤ 12) (hh : 20 ≤ h ∧ h ≤ 58) :
    p = ⟨h + 30 * ((k + 1 : Nat) : Int), -a - 15 * ((k + 1 : Nat) : Int), a - h - 15 * ((k + 1 : Nat) : Int)⟩ ↔
    sub p d = ⟨h + 30 * (k : Int), -a - 15 * (k : Int), a - h - 15 * (k : Int)⟩ := by
  rcases hd with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ |
                 ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;>
    (cases p; simp only [sub, P.mk.injEq] at *; constructor <;> intro e <;> omega)

def validShift (s : Seg) : Bool :=
  decide (20 ≤ s.h ∧ s.h ≤ 58) &&
  if s.corner then
    decide (0 ≤ s.a ∧ s.a ≤ s.h ∧ -12 ≤ s.h - 2 * s.a ∧ s.h - 2 * s.a ≤ 12)
  else
    decide (0 ≤ s.a ∧ s.a ≤ 15 ∧ -30 ≤ s.h - 2 * s.a - 30 * (s.c : Int) ∧
      s.h - 2 * s.a - 30 * (s.c : Int) ≤ 12)

theorem shiftSeg (s : Seg) (hs : validShift s = true) (k : Nat) (p d : P) (hd : Far p d) :
    p ∈ evalSeg (k + 1) s ↔ sub p d ∈ evalSeg k s := by
  let p' := applySign s.pos (applyPerm (invPerm s.perm) p)
  let d' := applySign s.pos (applyPerm (invPerm s.perm) d)
  have hd' : Far p' d' := applySign_Far_imp s.pos _ _ (applyPerm_Far_imp (invPerm s.perm) p d hd)
  have hsub : applySign s.pos (applyPerm (invPerm s.perm) (sub p d)) = sub p' d' := by
    rw [applyPerm_sub, applySign_sub]
  have heq : ∀ (m j : Int) (q : P), evalPt s m j = q ↔ basePt s m j = applySign s.pos (applyPerm (invPerm s.perm) q) := by
    intro m j q
    unfold evalPt
    constructor
    · rintro rfl; rw [applyPerm_inv, applySign_inv]
    · intro h; rw [h, applySign_inv, applyPerm_inv']
  simp only [validShift, Bool.and_eq_true, decide_eq_true_eq] at hs
  rw [mem_evalSeg, mem_evalSeg]
  cases hc : s.corner
  · simp only [hc, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hs ⊢
    simp only [heq, hsub, basePt, hc, Bool.false_eq_true, ite_false]
    exact shiftBaseRun k p' d' hd' s.h s.a s.c hs.2 hs.1
  · simp only [hc, ite_true, decide_eq_true_eq] at hs ⊢
    rw [eq_comm, heq, eq_comm (a := sub p d), heq, hsub]
    simp only [basePt, hc, ite_true]
    simpa only [eq_comm] using shiftBaseCorner k p' d' hd' s.h s.a hs.2 hs.1

theorem trans_evalSegs (ss : List Seg) (h : ss.all validShift = true) (k : Nat) (p d : P)
    (hd : Far p d) : p ∈ evalSegs (k + 1) ss ↔ sub p d ∈ evalSegs k ss := by
  simp only [evalSegs, List.mem_flatMap]
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  exact shiftSeg s (List.all_eq_true.mp h s hs) k p d hd

def validBound (s : Seg) : Bool :=
  decide (21 ≤ s.h ∧ s.h ≤ 58) &&
  if s.corner then
    decide (0 ≤ s.a ∧ s.a ≤ s.h)
  else
    decide (s.c = 0 ∨ (0 ≤ s.a ∧ s.a + 15 * ((s.c : Int) - 1) ≤ 58 ∧
      s.h - s.a ≤ 58 ∧ s.a - s.h + 15 * ((s.c : Int) - 1) ≤ 58))

theorem bounds_evalSegs (ss : List Seg) (h : ss.all validBound = true) (k : Nat) (p : P)
    (hp : p ∈ evalSegs k ss) : plane p ∧ (3 ≤ k → large p) ∧ (k = 0 → small p) := by
  simp only [evalSegs, List.mem_flatMap] at hp
  obtain ⟨s, hs, hp⟩ := hp
  have hb := List.all_eq_true.mp h s hs
  simp only [validBound, Bool.and_eq_true, decide_eq_true_eq] at hb
  rw [mem_evalSeg] at hp
  cases hc : s.corner
  · simp only [hc, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hb hp
    obtain ⟨j, hj, hu, rfl⟩ := hp
    simp only [evalPt, applyPerm_plane, applyPerm_large, applyPerm_small,
      applySign_plane, applySign_large, applySign_small]
    simp only [basePt, hc, Bool.false_eq_true, ite_false, plane, large, small]
    refine ⟨by omega, fun hk => by omega, fun hk => ?_⟩
    rcases hb.2 with hc0 | hcpos <;> omega
  · simp only [hc, ite_true, decide_eq_true_eq] at hb hp
    subst hp
    simp only [evalPt, applyPerm_plane, applyPerm_large, applyPerm_small,
      applySign_plane, applySign_large, applySign_small]
    simp only [basePt, hc, ite_true, plane, large, small]
    exact ⟨by omega, fun hk => by omega, fun hk => by omega⟩

def segLenK (ss : List Seg) : Nat := (ss.filter fun s => !s.corner).length
def segLenC (ss : List Seg) : Nat :=
  ss.foldl (fun acc s => acc + if s.corner then 1 else s.c) 0

private theorem foldl_add_shift (ss : List Seg) (acc : Nat) :
    ss.foldl (fun a s => a + if s.corner then 1 else s.c) acc =
      acc + ss.foldl (fun a s => a + if s.corner then 1 else s.c) 0 := by
  induction ss generalizing acc with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih (if s.corner then 1 else s.c)]
    omega

theorem length_evalSegs (k : Nat) (ss : List Seg) :
    (evalSegs k ss).length = segLenK ss * k + segLenC ss := by
  induction ss with
  | nil => simp [evalSegs, segLenK, segLenC]
  | cons s ss ih =>
    simp only [evalSegs, List.flatMap_cons, List.length_append, segLenK, segLenC,
      List.filter_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift]
    change (evalSeg k s).length + (evalSegs k ss).length = _
    rw [ih]
    unfold evalSeg segLenK segLenC
    cases s.corner <;> simp [Nat.add_mul] <;> omega

/-! ### 可判定的分段互斥检验与无重复性 -/

private def pCoord : Fin 3 → P → Int
  | 0, p => p.x
  | 1, p => p.y
  | 2, p => p.z

private def sel3 (x y z : α) : Fin 3 → α
  | 0 => x
  | 1 => y
  | 2 => z

private def permTriple (σ : Fin 6) (x y z : α) (d : Fin 3) : α :=
  match σ with
  | 0 => sel3 x y z d
  | 1 => sel3 x z y d
  | 2 => sel3 z x y d
  | 3 => sel3 z y x d
  | 4 => sel3 y z x d
  | 5 => sel3 y x z d

private def segForm (s : Seg) (d : Fin 3) : Int × Int × Int :=
  let sgn : Int := if s.pos then 1 else -1
  let fx : Int × Int × Int := (sgn * 30, 0, sgn * s.h)
  let fy : Int × Int × Int :=
    if s.corner then (sgn * (-15), 0, sgn * (-s.a)) else (0, sgn * (-15), sgn * (-s.a))
  let fz : Int × Int × Int :=
    if s.corner then (sgn * (-15), 0, sgn * (s.a - s.h))
    else (sgn * (-30), sgn * 15, sgn * (s.a - s.h))
  permTriple s.perm fx fy fz d

private theorem evalPt_coord (s : Seg) (k j : Int) (d : Fin 3) :
    let (ak, aj, b) := segForm s d
    pCoord d (evalPt s k j) = ak * k + aj * j + b ∧ ak % 15 = 0 ∧ aj % 15 = 0 := by
  cases s with
  | mk pos perm corner h a c =>
    cases pos <;> cases corner <;> fin_cases perm <;> fin_cases d <;>
    (simp only [segForm, permTriple, sel3, evalPt, applyPerm, applySign, basePt, pCoord,
      Bool.false_eq_true, ite_true, ite_false];
     exact ⟨by ring, by omega, by omega⟩)

private def coordBounds (ak aj b : Int) (ic : Bool) (c : Nat) : (Int × Int) × (Int × Int) :=
  if ic then ((ak, b), (ak, b))
  else if 0 ≤ aj then ((ak, b), (ak + aj, b + aj * ((c : Int) - 1)))
  else ((ak + aj, b + aj * ((c : Int) - 1)), (ak, b))

private theorem coordBounds_spec (ak aj b : Int) (ic : Bool) (c : Nat) (k j : Int)
    (hj : if ic then j = 0 else 0 ≤ j ∧ j ≤ k + (c : Int) - 1) :
    let ((lk, lb), (uk, ub)) := coordBounds ak aj b ic c
    lk * k + lb ≤ ak * k + aj * j + b ∧ ak * k + aj * j + b ≤ uk * k + ub := by
  unfold coordBounds
  cases ic
  · simp only [Bool.false_eq_true, ite_false] at hj ⊢
    split_ifs with h
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · simp only [ite_true] at hj ⊢
    subst hj
    constructor <;> omega

def segsDisjointAt (s1 s2 : Seg) (d : Fin 3) : Bool :=
  let (ak1, aj1, b1) := segForm s1 d
  let (ak2, aj2, b2) := segForm s2 d
  let kmin : Int := if (!s1.corner && s1.c == 0) || (!s2.corner && s2.c == 0) then 1 else 0
  let ((l1k, l1b), (u1k, u1b)) := coordBounds ak1 aj1 b1 s1.corner s1.c
  let ((l2k, l2b), (u2k, u2b)) := coordBounds ak2 aj2 b2 s2.corner s2.c
  decide (b1 % 15 ≠ b2 % 15) ||
  decide (u1k ≤ l2k ∧ u1k * kmin + u1b < l2k * kmin + l2b) ||
  decide (u2k ≤ l1k ∧ u2k * kmin + u2b < l1k * kmin + l1b)

def segsDisjoint (s1 s2 : Seg) : Bool :=
  segsDisjointAt s1 s2 0 || segsDisjointAt s1 s2 1 || segsDisjointAt s1 s2 2

private theorem segsDisjointAt_sound (s1 s2 : Seg) (d : Fin 3)
    (h : segsDisjointAt s1 s2 d = true) (k : Nat) (p : P)
    (h1 : p ∈ evalSeg k s1) (h2 : p ∈ evalSeg k s2) : False := by
  rw [mem_evalSeg] at h1 h2
  have ⟨j1, hj1, he1⟩ : ∃ j1 : Int, (if s1.corner then j1 = 0 else 0 ≤ j1 ∧ j1 ≤ (k : Int) + s1.c - 1) ∧ evalPt s1 k j1 = p := by
    cases hc1 : s1.corner
    · simp only [hc1, Bool.false_eq_true, ite_false] at h1 ⊢
      obtain ⟨j, a, b, rfl⟩ := h1; exact ⟨j, ⟨a, by omega⟩, rfl⟩
    · simp only [hc1, ite_true] at h1 ⊢; exact ⟨0, rfl, h1.symm⟩
  have ⟨j2, hj2, he2⟩ : ∃ j2 : Int, (if s2.corner then j2 = 0 else 0 ≤ j2 ∧ j2 ≤ (k : Int) + s2.c - 1) ∧ evalPt s2 k j2 = p := by
    cases hc2 : s2.corner
    · simp only [hc2, Bool.false_eq_true, ite_false] at h2 ⊢
      obtain ⟨j, a, b, rfl⟩ := h2; exact ⟨j, ⟨a, by omega⟩, rfl⟩
    · simp only [hc2, ite_true] at h2 ⊢; exact ⟨0, rfl, h2.symm⟩
  have hkmin : (if (!s1.corner && s1.c == 0) || (!s2.corner && s2.c == 0) then (1 : Int) else 0) ≤ (k : Int) := by
    split_ifs with hm
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      rcases hm with ⟨hc1, h0⟩ | ⟨hc2, h0⟩
      · simp only [hc1, Bool.false_eq_true, ite_false, h0] at hj1; omega
      · simp only [hc2, Bool.false_eq_true, ite_false, h0] at hj2; omega
    · omega
  have hf1 := evalPt_coord s1 k j1 d
  have hf2 := evalPt_coord s2 k j2 d
  rcases hsf1 : segForm s1 d with ⟨ak1, aj1, b1⟩
  rcases hsf2 : segForm s2 d with ⟨ak2, aj2, b2⟩
  rw [hsf1, he1] at hf1
  rw [hsf2, he2] at hf2
  dsimp only at hf1 hf2
  have hb1 := coordBounds_spec ak1 aj1 b1 s1.corner s1.c k j1 hj1
  have hb2 := coordBounds_spec ak2 aj2 b2 s2.corner s2.c k j2 hj2
  rcases hcb1 : coordBounds ak1 aj1 b1 s1.corner s1.c with ⟨⟨l1k, l1b⟩, ⟨u1k, u1b⟩⟩
  rcases hcb2 : coordBounds ak2 aj2 b2 s2.corner s2.c with ⟨⟨l2k, l2b⟩, ⟨u2k, u2b⟩⟩
  rw [hcb1] at hb1
  rw [hcb2] at hb2
  dsimp only at hb1 hb2
  simp only [segsDisjointAt, hsf1, hsf2, hcb1, hcb2, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hmod | ⟨hsl, hlt⟩) | ⟨hsl, hlt⟩
  · have hm1 : (ak1 * (k : Int) + aj1 * j1 + b1) % 15 = b1 % 15 := by
      rw [Int.add_emod (ak1 * (k : Int) + aj1 * j1), Int.add_emod (ak1 * (k : Int)),
          Int.mul_emod ak1, hf1.2.1, Int.mul_emod aj1, hf1.2.2]; simp
    have hm2 : (ak2 * (k : Int) + aj2 * j2 + b2) % 15 = b2 % 15 := by
      rw [Int.add_emod (ak2 * (k : Int) + aj2 * j2), Int.add_emod (ak2 * (k : Int)),
          Int.mul_emod ak2, hf2.2.1, Int.mul_emod aj2, hf2.2.2]; simp
    have heq : ak1 * (k : Int) + aj1 * j1 + b1 = ak2 * (k : Int) + aj2 * j2 + b2 := by
      rw [← hf1.1, ← hf2.1]
    rw [heq] at hm1
    exact hmod (hm1.symm.trans hm2)
  · simp only [Bool.or_eq_true] at hkmin
    have hlt' : u1k * (k : Int) + u1b < l2k * (k : Int) + l2b := by nlinarith
    linarith [hlt', hf1.1, hf2.1, hb1.2, hb2.1]
  · simp only [Bool.or_eq_true] at hkmin
    have hlt' : u2k * (k : Int) + u2b < l1k * (k : Int) + l1b := by nlinarith
    linarith [hlt', hf1.1, hf2.1, hb2.2, hb1.1]

theorem segsDisjoint_sound (s1 s2 : Seg) (h : segsDisjoint s1 s2 = true) (k : Nat) (p : P)
    (h1 : p ∈ evalSeg k s1) (h2 : p ∈ evalSeg k s2) : False := by
  simp only [segsDisjoint, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact segsDisjointAt_sound s1 s2 0 h k p h1 h2
  · exact segsDisjointAt_sound s1 s2 1 h k p h1 h2
  · exact segsDisjointAt_sound s1 s2 2 h k p h1 h2

private theorem evalSeg_nodup (k : Nat) (s : Seg) : (evalSeg k s).Nodup := by
  unfold evalSeg
  cases hc : s.corner
  · simp only [Bool.false_eq_true, ite_false]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro a b hab e
    apply hab
    have h1 : applySign s.pos (basePt s k a) = applySign s.pos (basePt s k b) := by
      have := congrArg (applyPerm (invPerm s.perm)) e
      simpa [evalPt, applyPerm_inv] using this
    have h2 : basePt s k a = basePt s k b := by
      have := congrArg (applySign s.pos) h1
      simpa [applySign_inv] using this
    simp only [basePt, hc, Bool.false_eq_true, ite_false, P.mk.injEq] at h2
    omega
  · simp

def allDisjoint : List Seg → Bool
  | [] => true
  | s :: ss => ss.all (segsDisjoint s) && allDisjoint ss

theorem nodup_evalSegs (ss : List Seg) (h : allDisjoint ss = true) (k : Nat) :
    (evalSegs k ss).Nodup := by
  induction ss with
  | nil => simp [evalSegs]
  | cons s ss ih =>
    simp only [allDisjoint, Bool.and_eq_true] at h
    simp only [evalSegs, List.flatMap_cons, List.nodup_append]
    refine ⟨evalSeg_nodup k s, ih h.2, ?_⟩
    intro p hp q hq heq
    subst heq
    simp only [List.mem_flatMap] at hq
    obtain ⟨s', hs', hp'⟩ := hq
    exact segsDisjoint_sound s s' (List.all_eq_true.mp h.1 s' hs') k p hp hp'

def validOrb : Orb → Bool
  | .o6 _ _ _ _ => true
  | .o6C _ _ _ => true
  | .o3C _ h a => decide (2 * a = h)

private theorem mem_fin6 (ρ : Fin 6) : ρ ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
  fin_cases ρ <;> decide

theorem orb_perm (o : Orb) (ho : validOrb o = true) (k : Nat) (τ : Fin 6) (p : P)
    (hp : p ∈ evalSegs k (orbSegs o)) : applyPerm τ p ∈ evalSegs k (orbSegs o) := by
  cases o with
  | o6 pos h a c =>
    simp only [orbSegs, evalSegs, List.mem_flatMap, List.mem_map] at hp ⊢
    obtain ⟨s, ⟨σ, _, rfl⟩, hp⟩ := hp
    refine ⟨⟨pos, compPerm τ σ, false, h, a, c⟩, ⟨compPerm τ σ, mem_fin6 _, rfl⟩, ?_⟩
    rw [mem_evalSeg] at hp ⊢
    simp only [Bool.false_eq_true, ite_false] at hp ⊢
    obtain ⟨j, hj, hu, rfl⟩ := hp
    exact ⟨j, hj, hu, by simp only [evalPt, basePt, applyPerm_comp]⟩
  | o6C pos h a =>
    simp only [orbSegs, evalSegs, List.mem_flatMap, List.mem_map] at hp ⊢
    obtain ⟨s, ⟨σ, _, rfl⟩, hp⟩ := hp
    refine ⟨⟨pos, compPerm τ σ, true, h, a, 0⟩, ⟨compPerm τ σ, mem_fin6 _, rfl⟩, ?_⟩
    rw [mem_evalSeg] at hp ⊢
    simp only [ite_true] at hp ⊢
    subst hp; simp only [evalPt, basePt, applyPerm_comp]
  | o3C pos h a =>
    simp only [validOrb, decide_eq_true_eq] at ho
    simp only [orbSegs, evalSegs, List.mem_flatMap, List.mem_map] at hp ⊢
    obtain ⟨s, ⟨σ, _, rfl⟩, hp⟩ := hp
    refine ⟨⟨pos, projEven (compPerm τ σ), true, h, a, 0⟩, ⟨projEven (compPerm τ σ), projEven_mem _, rfl⟩, ?_⟩
    rw [mem_evalSeg] at hp ⊢
    simp only [ite_true] at hp ⊢
    subst hp
    simp only [evalPt, basePt, ite_true, applyPerm_comp]
    apply applyPerm_diag
    cases pos <;> simp only [applySign, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem orbs_perm (os : List Orb) (hos : os.all validOrb = true) (k : Nat) (τ : Fin 6) (p : P)
    (hp : p ∈ evalSegs k (os.flatMap orbSegs)) : applyPerm τ p ∈ evalSegs k (os.flatMap orbSegs) := by
  simp only [evalSegs, List.mem_flatMap] at hp ⊢
  obtain ⟨s, ⟨o, ho, hs⟩, hp⟩ := hp
  have h1 : p ∈ evalSegs k (orbSegs o) := List.mem_flatMap.mpr ⟨s, hs, hp⟩
  have h2 := orb_perm o (List.all_eq_true.mp hos o ho) k τ p h1
  obtain ⟨s', hs', hp'⟩ := List.mem_flatMap.mp h2
  exact ⟨s', ⟨o, ho, hs'⟩, hp'⟩

/-! ### 八个同余类的轨道表 -/

def orbs0 : List Orb :=
  [.o6 false 21 6 1, .o6 false 30 6 1, .o6 false 30 15 0, .o6 true 30 0 1, .o3C true 30 15]
def orbs1 : List Orb :=
  [.o6 false 25 8 1, .o6 false 28 2 1, .o6 false 28 8 1, .o6 false 28 11 0,
   .o6 false 34 2 1, .o6 false 34 8 1, .o6 true 26 13 0, .o3C true 26 13,
   .o6 true 32 4 1, .o6 true 32 13 1]
def orbs2 : List Orb :=
  [.o6 false 37 14 1, .o6 true 29 7 1, .o6 true 38 1 2, .o6 true 38 7 1,
   .o3C false 28 14, .o6C false 31 14]
def orbs3 : List Orb :=
  [.o6 false 33 12 1, .o6 false 39 3 2, .o6 false 39 12 1, .o6 true 33 9 1,
   .o6 true 36 3 1, .o3C true 36 18, .o6 true 36 9 1, .o6 true 36 12 1,
   .o6 true 42 3 2, .o6 true 42 9 1, .o3C false 24 12]
def orbs4 : List Orb :=
  [.o6 false 36 6 1, .o6 false 45 6 2, .o6 false 45 15 1, .o6 true 45 0 2]
def orbs5 : List Orb :=
  [.o6 false 40 8 1, .o6 false 43 2 2, .o6 false 43 8 1, .o6 false 43 11 1,
   .o6 false 49 2 2, .o6 false 49 8 2, .o6 true 41 13 1, .o6 true 47 4 2, .o6 true 47 13 1]
def orbs6 : List Orb :=
  [.o6 false 52 14 1, .o6 true 44 7 1, .o3C true 44 22, .o6 true 53 1 2, .o6 true 53 7 2]
def orbs7 : List Orb :=
  [.o6 false 48 12 1, .o6 false 54 3 2, .o6 false 54 12 1, .o6 true 48 9 1,
   .o3C true 48 24, .o6 true 51 3 2, .o6 true 51 9 2, .o6 true 51 12 1,
   .o6 true 57 3 2, .o6 true 57 9 2]

def orbsAt : Nat → List Orb
  | 0 => orbs0 | 1 => orbs1 | 2 => orbs2 | 3 => orbs3
  | 4 => orbs4 | 5 => orbs5 | 6 => orbs6 | _ => orbs7

def segsAt (r : Nat) : List Seg := (orbsAt r).flatMap orbSegs

def layer (n : Nat) : List P :=
  match n with
  | 0 => [⟨0, 0, 0⟩]
  | 1 => [⟨-4, 2, 2⟩, ⟨2, -4, 2⟩, ⟨2, 2, -4⟩]
  | 2 => [⟨-7, -1, 8⟩, ⟨-7, 8, -1⟩, ⟨-1, -7, 8⟩, ⟨-1, 8, -7⟩, ⟨8, -7, -1⟩, ⟨8, -1, -7⟩]
  | 3 => [⟨-9, -3, 12⟩, ⟨-9, 3, 6⟩, ⟨-9, 6, 3⟩, ⟨-9, 12, -3⟩, ⟨-3, -9, 12⟩, ⟨-3, -3, 6⟩, ⟨-3, 6, -3⟩, ⟨-3, 12, -9⟩, ⟨3, -9, 6⟩, ⟨3, 6, -9⟩, ⟨6, -9, 3⟩, ⟨6, -3, -3⟩, ⟨6, 3, -9⟩, ⟨12, -9, -3⟩, ⟨12, -3, -9⟩]
  | 4 => [⟨-15, 0, 15⟩, ⟨-15, 6, 9⟩, ⟨-15, 9, 6⟩, ⟨-15, 15, 0⟩, ⟨0, -15, 15⟩, ⟨0, 15, -15⟩, ⟨6, -15, 9⟩, ⟨6, 9, -15⟩, ⟨9, -15, 6⟩, ⟨9, 6, -15⟩, ⟨15, -15, 0⟩, ⟨15, 0, -15⟩]
  | 5 => [⟨-19, 2, 17⟩, ⟨-19, 8, 11⟩, ⟨-19, 11, 8⟩, ⟨-19, 17, 2⟩, ⟨-13, -4, 17⟩, ⟨-13, 2, 11⟩, ⟨-13, 11, 2⟩, ⟨-13, 17, -4⟩, ⟨-4, -13, 17⟩, ⟨-4, 17, -13⟩, ⟨2, -19, 17⟩, ⟨2, -13, 11⟩, ⟨2, 11, -13⟩, ⟨2, 17, -19⟩, ⟨8, -19, 11⟩, ⟨8, 11, -19⟩, ⟨11, -19, 8⟩, ⟨11, -13, 2⟩, ⟨11, 2, -13⟩, ⟨11, 8, -19⟩, ⟨17, -19, 2⟩, ⟨17, -13, -4⟩, ⟨17, -4, -13⟩, ⟨17, 2, -19⟩]
  | 6 => [⟨-22, -1, 23⟩, ⟨-22, 23, -1⟩, ⟨-16, -7, 23⟩, ⟨-16, 23, -7⟩, ⟨-7, -16, 23⟩, ⟨-7, -7, 14⟩, ⟨-7, 14, -7⟩, ⟨-7, 23, -16⟩, ⟨-1, -22, 23⟩, ⟨-1, 23, -22⟩, ⟨14, -7, -7⟩, ⟨23, -22, -1⟩, ⟨23, -16, -7⟩, ⟨23, -7, -16⟩, ⟨23, -1, -22⟩]
  | 7 => [⟨-24, -3, 27⟩, ⟨-24, 3, 21⟩, ⟨-24, 21, 3⟩, ⟨-24, 27, -3⟩, ⟨-18, -9, 27⟩, ⟨-18, -3, 21⟩, ⟨-18, 21, -3⟩, ⟨-18, 27, -9⟩, ⟨-12, -9, 21⟩, ⟨-12, 21, -9⟩, ⟨-9, -18, 27⟩, ⟨-9, -12, 21⟩, ⟨-9, -9, 18⟩, ⟨-9, 18, -9⟩, ⟨-9, 21, -12⟩, ⟨-9, 27, -18⟩, ⟨-3, -24, 27⟩, ⟨-3, -18, 21⟩, ⟨-3, 21, -18⟩, ⟨-3, 27, -24⟩, ⟨3, -24, 21⟩, ⟨3, 21, -24⟩, ⟨18, -9, -9⟩, ⟨21, -24, 3⟩, ⟨21, -18, -3⟩, ⟨21, -12, -9⟩, ⟨21, -9, -12⟩, ⟨21, -3, -18⟩, ⟨21, 3, -24⟩, ⟨27, -24, -3⟩, ⟨27, -18, -9⟩, ⟨27, -9, -18⟩, ⟨27, -3, -24⟩]
  | m + 8 => evalSegs (m / 8) (segsAt (m % 8))

def past : Nat → Old
  | 0 => []
  | n + 1 => tagged n (layer n) ++ past n

def actual (n : Nat) : List P := grow (n + 1) (layer n) (past (n + 1))
def Valid (n : Nat) : Prop := ∀ p, p ∈ actual n ↔ p ∈ layer (n + 1)
def Safe (p d : P) : Prop := Far p d ∧ ¬small p ∧ ¬small (sub p d)

private theorem all_validShift : (List.range 8).all (fun r => (segsAt r).all validShift) = true := by
  decide +kernel
private theorem all_validBound : (List.range 8).all (fun r => (segsAt r).all validBound) = true := by
  decide +kernel
private theorem all_disjoint : (List.range 8).all (fun r => allDisjoint (segsAt r)) = true := by
  decide +kernel
private theorem all_validOrb : (List.range 8).all (fun r => (orbsAt r).all validOrb) = true := by
  decide +kernel

private theorem base_bounds_check :
    (List.range 8).all (fun n => (layer n).all fun p =>
      decide (p.x + p.y + p.z = 0 ∧ -58 ≤ p.x ∧ p.x ≤ 58 ∧ -58 ≤ p.y ∧ p.y ≤ 58 ∧ -58 ≤ p.z ∧ p.z ≤ 58)) = true := by
  decide +kernel

private theorem base_perm_check :
    (List.range 8).all (fun n => (layer n).all fun p =>
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun σ => (layer n).contains (applyPerm σ p)) = true := by
  decide +kernel

theorem bounds (n : Nat) (p : P) (hp : p ∈ layer n) :
    plane p ∧ (32 ≤ n → large p) ∧ (n < 16 → small p) := by
  by_cases hn : n < 8
  · have h1 := List.all_eq_true.mp base_bounds_check n (List.mem_range.mpr hn)
    have h2 := List.all_eq_true.mp h1 p hp
    simp only [decide_eq_true_eq] at h2
    exact ⟨h2.1, fun h32 => by omega, fun _ => h2.2⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr : m % 8 < 8 := Nat.mod_lt m (by omega)
    have h := bounds_evalSegs (segsAt (m % 8))
      (List.all_eq_true.mp all_validBound (m % 8) (List.mem_range.mpr hr)) (m / 8) p hp
    exact ⟨h.1, fun h32 => h.2.1 (by omega), fun h16 => h.2.2 (by omega)⟩

theorem layer_perm (n : Nat) (σ : Fin 6) (p : P) (hp : p ∈ layer n) :
    applyPerm σ p ∈ layer n := by
  by_cases hn : n < 8
  · have h1 := List.all_eq_true.mp base_perm_check n (List.mem_range.mpr hn)
    have h2 := List.all_eq_true.mp h1 p hp
    have hσ : σ ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases σ <;> decide
    have h3 := List.all_eq_true.mp h2 σ hσ
    simpa using h3
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr : m % 8 < 8 := Nat.mod_lt m (by omega)
    exact orbs_perm (orbsAt (m % 8))
      (List.all_eq_true.mp all_validOrb (m % 8) (List.mem_range.mpr hr)) (m / 8) σ p hp

theorem trans (n : Nat) (p d : P) (hd : Safe p d) :
    p ∈ layer (n + 8) ↔ sub p d ∈ layer n := by
  by_cases h : n < 8
  · exact iff_of_false (fun hp => hd.2.1 ((bounds _ _ hp).2.2 (by omega)))
      (fun hp => hd.2.2 ((bounds _ _ hp).2.2 (by omega)))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hr : m % 8 < 8 := Nat.mod_lt m (by omega)
  simp only [layer, show (m + 8) % 8 = m % 8 by omega, show (m + 8) / 8 = m / 8 + 1 by omega]
  exact trans_evalSegs (segsAt (m % 8))
    (List.all_eq_true.mp all_validShift (m % 8) (List.mem_range.mpr hr)) (m / 8) p d hd.1

theorem step_bound (n : Nat) (d : P) (h : d ∈ steps n) : near d ∧ plane d := by
  unfold steps at h
  split at h <;> simp at h <;> rcases h with rfl | rfl | rfl <;> unfold near plane <;> decide

theorem periodic (n : Nat) : steps (n + 8) = steps n ∧ pos (n + 8) = pos n := by
  simp only [steps, pos, show (n + 8) % 4 = n % 4 by omega, and_self]

theorem hit_near (s t : Bool) (d : P) (h : hit s t d = true) (e : plane d) : near d := by
  unfold plane at e
  cases s <;> cases t <;> simp [hit] at h <;> unfold near <;> omega

theorem choose_shift (p : P) (e : plane p) (h : ∃ q, large q ∧ near (sub p q)) :
    ∃ d, ∀ u, near (sub u p) → Safe u d := by
  obtain ⟨q, hq, hn⟩ := h
  simp only [large, near, sub] at hq hn
  unfold plane at e
  have big : p.x ≥ 105 ∨ p.y ≥ 105 ∨ p.z ≥ 105 ∨ p.x ≤ -105 ∨ p.y ≤ -105 ∨ p.z ≤ -105 := by omega
  clear hq hn
  have hh : (p.x ≥ 36 ∧ p.y ≤ -36 ∧ p.x - p.z ≥ 55 ∧ p.z - p.y ≥ 55) ∨
      (p.x ≥ 36 ∧ p.z ≤ -36 ∧ p.x - p.y ≥ 55 ∧ p.y - p.z ≥ 55) ∨
      (p.y ≥ 36 ∧ p.x ≤ -36 ∧ p.y - p.z ≥ 55 ∧ p.z - p.x ≥ 55) ∨
      (p.y ≥ 36 ∧ p.z ≤ -36 ∧ p.y - p.x ≥ 55 ∧ p.x - p.z ≥ 55) ∨
      (p.z ≥ 36 ∧ p.x ≤ -36 ∧ p.z - p.y ≥ 55 ∧ p.y - p.x ≥ 55) ∨
      (p.z ≥ 36 ∧ p.y ≤ -36 ∧ p.z - p.x ≥ 55 ∧ p.x - p.y ≥ 55) ∨
      (p.x ≥ 65 ∧ p.y ≤ -22 ∧ p.z ≤ -22) ∨
      (p.x ≤ -65 ∧ p.y ≥ 22 ∧ p.z ≥ 22) ∨
      (p.y ≥ 65 ∧ p.z ≤ -22 ∧ p.x ≤ -22) ∨
      (p.y ≤ -65 ∧ p.z ≥ 22 ∧ p.x ≥ 22) ∨
      (p.z ≥ 65 ∧ p.x ≤ -22 ∧ p.y ≤ -22) ∨
      (p.z ≤ -65 ∧ p.x ≥ 22 ∧ p.y ≥ 22) := by
    rcases big with h | h | h | h | h | h
    · by_cases a : p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))); omega
      by_cases c : p.y ≥ -21
      · refine Or.inr (Or.inl ?_); omega
      by_cases f : p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases g : p.z ≥ -21
      · refine Or.inl ?_; omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
    · by_cases a : p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases c : p.z ≥ -21
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      by_cases f : p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))); omega
      by_cases g : p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
    · by_cases a : p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
      by_cases c : p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      by_cases f : p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
      by_cases g : p.y ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
    · by_cases a : -p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases c : -p.y ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); omega
      by_cases f : -p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases g : -p.z ≥ -21
      · refine Or.inr (Or.inr (Or.inl ?_)); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); omega
    · by_cases a : -p.z ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases c : -p.z ≥ -21
      · refine Or.inl ?_; omega
      by_cases f : -p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))); omega
      by_cases g : -p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))); omega
    · by_cases a : -p.x ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))); omega
      by_cases c : -p.x ≥ -21
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); omega
      by_cases f : -p.y ≥ 22
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); omega
      by_cases g : -p.y ≥ -21
      · refine Or.inr (Or.inl ?_); omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))); omega
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · refine ⟨⟨30, -30, 0⟩, fun u hu => ⟨Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨30, 0, -30⟩, fun u hu => ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨-30, 30, 0⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨0, 30, -30⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨-30, 0, 30⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨0, -30, 30⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨30, -15, -15⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨-30, 15, 15⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨-15, 30, -15⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨15, -30, 15⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨-15, -15, 30⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega
  · refine ⟨⟨15, 15, -30⟩, fun u hu => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))))))))), ?_, ?_⟩⟩ <;> simp only [near, sub, small] at * <;> omega

theorem past_mem (n : Nat) (q : P) (s : Bool) :
    (q, s) ∈ past n ↔ ∃ m, m < n ∧ q ∈ layer m ∧ pos m = s := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    simp only [past, List.mem_append, tagged, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨p, h, rfl, rfl⟩ | ⟨m, h, u, v⟩)
      · exact ⟨n, by omega, h, rfl⟩
      · exact ⟨m, by omega, u, v⟩
    · rintro ⟨m, h, u, v⟩
      by_cases e : m = n
      · subst m; exact .inl ⟨q, u, rfl, v⟩
      · exact .inr ⟨m, by omega, u, v⟩

def blocked (n : Nat) (p : P) : Prop :=
  ∃ m, m < n ∧ ∃ q ∈ layer m, hit (pos n) (pos m) (sub q p) = true

theorem clear_iff (n : Nat) (p : P) :
    clear n (past n) p = true ↔ ¬blocked n p := by
  have eq : (past n).any (fun b => hit (pos n) b.2 (sub b.1 p)) = true ↔ blocked n p := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨q, s⟩, h, g⟩
      obtain ⟨m, u, v, rfl⟩ := (past_mem _ _ _).mp h
      exact ⟨m, u, q, v, g⟩
    · rintro ⟨m, u, q, v, g⟩
      exact ⟨(q, pos m), (past_mem _ _ _).mpr ⟨m, u, v, rfl⟩, g⟩
  rw [← eq]; simp [clear]

theorem moved (p d : P) : ∀ q, sub (sub q d) (sub p d) = sub q p := by
  intro q; simp only [sub, P.mk.injEq]; omega

theorem blockers (n : Nat) (p d : P) (e : plane p)
    (hd : ∀ q, near (sub q p) → Safe q d) :
    blocked (n + 8) p ↔ blocked n (sub p d) := by
  constructor
  · rintro ⟨m, h, q, hq, b⟩
    have hpl := (bounds _ _ hq).1
    have f := hd q (hit_near _ _ _ b (by simp only [plane, sub] at *; omega))
    have hm : 8 ≤ m := by
      apply Classical.byContradiction; intro ht
      have sm := (bounds _ _ hq).2.2 (by omega)
      exact f.2.1 sm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 8 := ⟨m - 8, by omega⟩
    refine ⟨j, by omega, sub q d, (trans j q d f).mp hq, ?_⟩
    rw [moved]
    rwa [(periodic n).2, (periodic j).2] at b
  · rintro ⟨m, h, q, hq, b⟩
    have hpl := (bounds _ _ hq).1
    have fd := hd p (by simp [near, sub])
    have ed : plane d := by
      rcases fd.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> unfold plane <;> decide
    have hn := hit_near _ _ _ b (by simp only [plane, sub] at *; omega)
    have he : sub (plus q d) p = sub q (sub p d) := by simp only [sub, plus, P.mk.injEq]; omega
    have f := hd (plus q d) (he.symm ▸ hn)
    refine ⟨m + 8, by omega, plus q d, (trans m _ _ f).mpr ?_, ?_⟩
    · have : sub (plus q d) d = q := by cases q; simp [sub, plus]
      rwa [this]
    · rwa [he, (periodic n).2, (periodic m).2]

theorem cand (n : Nat) (p : P) :
    p ∈ candidates (n + 1) (layer n) ↔ ∃ u ∈ steps (n + 1), sub p u ∈ layer n := by
  simp only [candidates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, h, u, g, rfl⟩
    refine ⟨u, g, ?_⟩
    have : sub (plus q u) u = q := by cases q; simp [sub, plus]
    rwa [this]
  · rintro ⟨u, g, h⟩
    refine ⟨_, h, u, g, ?_⟩
    cases p; simp [plus, sub]

theorem local_step (n : Nat) (p d : P) (e : plane p)
    (hd : ∀ q, near (sub q p) → Safe q d) :
    p ∈ actual (n + 8) ↔ sub p d ∈ actual n := by
  simp only [actual, grow, List.mem_filter, clear_iff, cand,
    show n + 8 + 1 = n + 1 + 8 by omega, (periodic (n + 1)).1, blockers (n + 1) p d e hd]
  apply and_congr_left
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro g
  have hn := (step_bound _ _ g).1
  have f := hd (sub p u) (by simp only [near, sub] at *; omega)
  rw [trans n _ _ f]
  have eq : sub (sub p u) d = sub (sub p d) u := by simp only [sub, P.mk.injEq]; omega
  rw [eq]

theorem blocked_perm (n : Nat) (σ : Fin 6) (p : P) :
    blocked n (applyPerm σ p) ↔ blocked n p := by
  constructor
  · rintro ⟨m, hm, q, hq, hh⟩
    refine ⟨m, hm, applyPerm (invPerm σ) q, layer_perm m (invPerm σ) q hq, ?_⟩
    rw [← applyPerm_hit (invPerm σ), applyPerm_sub, applyPerm_inv] at hh
    exact hh
  · rintro ⟨m, hm, q, hq, hh⟩
    refine ⟨m, hm, applyPerm σ q, layer_perm m σ q hq, ?_⟩
    rw [← applyPerm_sub, applyPerm_hit]
    exact hh

theorem actual_perm (n : Nat) (σ : Fin 6) (p : P) :
    applyPerm σ p ∈ actual n ↔ p ∈ actual n := by
  simp only [actual, grow, List.mem_filter, clear_iff, cand, blocked_perm]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨applyPerm (invPerm σ) u, (applyPerm_steps _ _ _).mpr hu, ?_⟩
    have := layer_perm n (invPerm σ) _ h
    rwa [applyPerm_sub, applyPerm_inv] at this
  · rintro ⟨u, hu, h⟩
    refine ⟨applyPerm σ u, (applyPerm_steps _ _ _).mpr hu, ?_⟩
    have := layer_perm n σ _ h
    rwa [applyPerm_sub] at this

/-! ### 增量二维前缀树（Trie）加速前 32 代初始核验 -/

inductive Trie (β : Type) : Nat → Type
  | empty {d} : Trie β d
  | leaf : List β → Trie β 0
  | node {d} : Trie β d → Trie β d → Trie β (d + 1)

def Trie.get : {d : Nat} → Nat → Trie β d → List β
  | _, _, .empty => []
  | 0, _, .leaf xs => xs
  | _ + 1, k, .node l r => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

def Trie.insert : {d : Nat} → Nat → β → Trie β d → Trie β d
  | 0, _, x, .empty => .leaf [x]
  | 0, _, x, .leaf xs => .leaf (x :: xs)
  | _ + 1, k, x, .empty =>
    if k % 2 == 0 then .node (Trie.insert (k / 2) x .empty) .empty
    else .node .empty (Trie.insert (k / 2) x .empty)
  | _ + 1, k, x, .node l r =>
    if k % 2 == 0 then .node (Trie.insert (k / 2) x l) r
    else .node l (Trie.insert (k / 2) x r)

theorem Trie.mem_get_empty {d : Nat} (k : Nat) (y : β) : y ∉ (Trie.empty : Trie β d).get k := by
  simp [Trie.get]

private theorem mod_two_mul (a m : Nat) : a % (2 * m) = a % 2 + 2 * ((a / 2) % m) := by
  by_cases hm : m = 0
  · subst hm; simp; omega
  · have h1 := Nat.div_add_mod a 2
    have h2 := Nat.div_add_mod (a / 2) m
    have h3 : a = (2 * m) * ((a / 2) / m) + (a % 2 + 2 * ((a / 2) % m)) := by linarith [h1, h2]
    have hlt : a % 2 + 2 * ((a / 2) % m) < 2 * m := by
      have := Nat.mod_lt (a / 2) (Nat.pos_of_ne_zero hm); omega
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem mod_pow_succ_iff (a b d : Nat) :
    a % 2 ^ (d + 1) = b % 2 ^ (d + 1) ↔ a % 2 = b % 2 ∧ (a / 2) % 2 ^ d = (b / 2) % 2 ^ d := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, mod_two_mul, mod_two_mul]
  omega

theorem Trie.mem_get_insert {d : Nat} (k k' : Nat) (x y : β) (t : Trie β d) :
    y ∈ (t.insert k x).get k' ↔ (k' % 2 ^ d = k % 2 ^ d ∧ y = x) ∨ y ∈ t.get k' := by
  induction t generalizing k k' with
  | empty =>
    rename_i d
    induction d generalizing k k' with
    | zero => simp [Trie.insert, Trie.get, Nat.mod_one]
    | succ d ih =>
      simp only [Trie.insert]
      split_ifs with h1
      · simp only [Trie.get]
        split_ifs with h2
        · rw [ih]; simp only [Trie.get, List.not_mem_nil, or_false, mod_pow_succ_iff]
          simp only [beq_iff_eq] at h1 h2; rw [h1, h2]; simp
        · simp only [List.not_mem_nil, or_false, false_iff, not_and, mod_pow_succ_iff]
          intro hm; simp only [beq_iff_eq] at h1 h2; omega
      · simp only [Trie.get]
        split_ifs with h2
        · simp only [List.not_mem_nil, or_false, false_iff, not_and, mod_pow_succ_iff]
          intro hm; simp only [beq_iff_eq] at h1 h2; omega
        · rw [ih]; simp only [Trie.get, List.not_mem_nil, or_false, mod_pow_succ_iff]
          simp only [beq_iff_eq] at h1 h2; have : k' % 2 = k % 2 := by omega
          rw [this]; simp
  | leaf xs =>
    simp [Trie.insert, Trie.get, Nat.mod_one]
  | node l r ihl ihr =>
    rename_i d
    simp only [Trie.insert]
    split_ifs with h1
    · simp only [Trie.get]
      split_ifs with h2
      · rw [ihl]; simp only [mod_pow_succ_iff]
        simp only [beq_iff_eq] at h1 h2; rw [h1, h2]; simp
      · simp only [iff_or_self, and_imp, mod_pow_succ_iff]
        intro hm; simp only [beq_iff_eq] at h1 h2; omega
    · simp only [Trie.get]
      split_ifs with h2
      · simp only [iff_or_self, and_imp, mod_pow_succ_iff]
        intro hm; simp only [beq_iff_eq] at h1 h2; omega
      · rw [ihr]; simp only [mod_pow_succ_iff]
        simp only [beq_iff_eq] at h1 h2; have : k' % 2 = k % 2 := by omega
        rw [this]; simp

structure Entry where
  x : Nat
  y : Nat
  z : Nat
  s : Bool

def inBox (p : P) : Prop :=
  -136 ≤ p.x ∧ p.x ≤ 136 ∧ -136 ≤ p.y ∧ p.y ≤ 136 ∧ -136 ≤ p.z ∧ p.z ≤ 136
def inBoxB (p : P) : Bool :=
  decide (-136 ≤ p.x ∧ p.x ≤ 136 ∧ -136 ≤ p.y ∧ p.y ≤ 136 ∧ -136 ≤ p.z ∧ p.z ≤ 136)

def inWedge (p : P) : Prop := p.x ≤ p.y + 12 ∧ p.y ≤ p.z + 12
def inWedgeB (p : P) : Bool := decide (p.x ≤ p.y + 12 ∧ p.y ≤ p.z + 12)

def enc (p : P) (s : Bool) : Entry :=
  ⟨(p.x + 144).toNat, (p.y + 144).toNat, (p.z + 144).toNat, s⟩

def gridKey (p : P) : Nat :=
  ((p.x + 144).toNat / 16) * 32 + ((p.y + 144).toNat / 16)

def hitNat (s : Bool) (q : Entry) (px py pz : Nat) : Bool :=
  if s == q.s then
    Nat.blt px (q.x + 6) && Nat.blt q.x (px + 6) &&
    Nat.blt py (q.y + 6) && Nat.blt q.y (py + 6) &&
    Nat.blt pz (q.z + 6) && Nat.blt q.z (pz + 6)
  else if s then
    Nat.blt px (q.x + 4) && Nat.blt py (q.y + 4) && Nat.blt pz (q.z + 4)
  else
    Nat.blt q.x (px + 4) && Nat.blt q.y (py + 4) && Nat.blt q.z (pz + 4)

theorem hitNat_iff (s t : Bool) (q p : P) (hq : inBox q) (hp : inBox p) :
    hitNat s (enc q t) (p.x + 144).toNat (p.y + 144).toNat (p.z + 144).toNat = true ↔
      hit s t (sub q p) = true := by
  simp only [inBox] at hq hp
  have hqx : ((q.x + 144).toNat : Int) = q.x + 144 := by omega
  have hqy : ((q.y + 144).toNat : Int) = q.y + 144 := by omega
  have hqz : ((q.z + 144).toNat : Int) = q.z + 144 := by omega
  have hpx : ((p.x + 144).toNat : Int) = p.x + 144 := by omega
  have hpy : ((p.y + 144).toNat : Int) = p.y + 144 := by omega
  have hpz : ((p.z + 144).toNat : Int) = p.z + 144 := by omega
  cases s <;> cases t
  · change (Nat.blt (p.x + 144).toNat ((q.x + 144).toNat + 6) && Nat.blt (q.x + 144).toNat ((p.x + 144).toNat + 6) &&
      Nat.blt (p.y + 144).toNat ((q.y + 144).toNat + 6) && Nat.blt (q.y + 144).toNat ((p.y + 144).toNat + 6) &&
      Nat.blt (p.z + 144).toNat ((q.z + 144).toNat + 6) && Nat.blt (q.z + 144).toNat ((p.z + 144).toNat + 6)) = true ↔
      decide (-6 < q.x - p.x ∧ q.x - p.x < 6 ∧ -6 < q.y - p.y ∧ q.y - p.y < 6 ∧ -6 < q.z - p.z ∧ q.z - p.z < 6) = true
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq]
    constructor <;> intro h <;> (repeat' apply And.intro) <;> omega
  · change (Nat.blt (q.x + 144).toNat ((p.x + 144).toNat + 4) && Nat.blt (q.y + 144).toNat ((p.y + 144).toNat + 4) &&
      Nat.blt (q.z + 144).toNat ((p.z + 144).toNat + 4)) = true ↔
      decide (q.x - p.x < 4 ∧ q.y - p.y < 4 ∧ q.z - p.z < 4) = true
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq]
    constructor <;> intro h <;> (repeat' apply And.intro) <;> omega
  · change (Nat.blt (p.x + 144).toNat ((q.x + 144).toNat + 4) && Nat.blt (p.y + 144).toNat ((q.y + 144).toNat + 4) &&
      Nat.blt (p.z + 144).toNat ((q.z + 144).toNat + 4)) = true ↔
      decide (-4 < q.x - p.x ∧ -4 < q.y - p.y ∧ -4 < q.z - p.z) = true
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq]
    constructor <;> intro h <;> (repeat' apply And.intro) <;> omega
  · change (Nat.blt (p.x + 144).toNat ((q.x + 144).toNat + 6) && Nat.blt (q.x + 144).toNat ((p.x + 144).toNat + 6) &&
      Nat.blt (p.y + 144).toNat ((q.y + 144).toNat + 6) && Nat.blt (q.y + 144).toNat ((p.y + 144).toNat + 6) &&
      Nat.blt (p.z + 144).toNat ((q.z + 144).toNat + 6) && Nat.blt (q.z + 144).toNat ((p.z + 144).toNat + 6)) = true ↔
      decide (-6 < q.x - p.x ∧ q.x - p.x < 6 ∧ -6 < q.y - p.y ∧ q.y - p.y < 6 ∧ -6 < q.z - p.z ∧ q.z - p.z < 6) = true
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq]
    constructor <;> intro h <;> (repeat' apply And.intro) <;> omega

def blockedIn (t : Trie Entry 10) (s : Bool) (p : P) : Bool :=
  let px := (p.x + 144).toNat
  let py := (p.y + 144).toNat
  let pz := (p.z + 144).toNat
  let bx0 := (px - 6) / 16
  let bx1 := (px + 6) / 16
  let by0 := (py - 6) / 16
  let by1 := (py + 6) / 16
  let chk (bx by_ : Nat) : Bool :=
    (t.get (bx * 32 + by_)).any fun q => hitNat s q px py pz
  chk bx0 by0 ||
  (if by1 != by0 then chk bx0 by1 else false) ||
  (if bx1 != bx0 then chk bx1 by0 || (if by1 != by0 then chk bx1 by1 else false) else false)

def TrieInv (n : Nat) (t : Trie Entry 10) : Prop :=
  (∀ k e, e ∈ t.get k → ∃ m < n, ∃ q ∈ layer m, inBox q ∧ e = enc q (pos m)) ∧
  (∀ m < n, ∀ q ∈ layer m, inWedge q → inBox q ∧ enc q (pos m) ∈ t.get (gridKey q))

theorem trieInv_empty : TrieInv 0 .empty := by
  refine ⟨fun k e h => (Trie.mem_get_empty k e h).elim, fun m hm => by omega⟩

def insertLayerAux (s : Bool) : List P → Trie Entry 10 → Bool × Trie Entry 10
  | [], t => (true, t)
  | q :: qs, t =>
    if inBoxB q then
      let t1 := if inWedgeB q then t.insert (gridKey q) (enc q s) else t
      insertLayerAux s qs t1
    else (false, t)

private theorem insertLayerAux_spec (n : Nat) (qs : List P) (t : Trie Entry 10)
    (h1 : ∀ k e, e ∈ t.get k → ∃ m < n + 1, ∃ q ∈ layer m, inBox q ∧ e = enc q (pos m))
    (hqs : ∀ q ∈ qs, q ∈ layer n)
    (hok : (insertLayerAux (pos n) qs t).1 = true) :
    (∀ k e, e ∈ (insertLayerAux (pos n) qs t).2.get k →
      ∃ m < n + 1, ∃ q ∈ layer m, inBox q ∧ e = enc q (pos m)) ∧
    (∀ k e, e ∈ t.get k → e ∈ (insertLayerAux (pos n) qs t).2.get k) ∧
    (∀ q ∈ qs, inWedge q → inBox q ∧ enc q (pos n) ∈ (insertLayerAux (pos n) qs t).2.get (gridKey q)) := by
  induction qs generalizing t with
  | nil => exact ⟨h1, fun _ _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
  | cons q qs ih =>
    simp only [insertLayerAux] at hok ⊢
    by_cases hbox : inBoxB q = true
    · rw [if_pos hbox] at hok ⊢
      have hqbox : inBox q := by simpa [inBoxB, inBox] using hbox
      have hqmem : q ∈ layer n := hqs q List.mem_cons_self
      let t1 := if inWedgeB q then t.insert (gridKey q) (enc q (pos n)) else t
      have h1' : ∀ k e, e ∈ t1.get k → ∃ m < n + 1, ∃ q' ∈ layer m, inBox q' ∧ e = enc q' (pos m) := by
        intro k e he
        dsimp only [t1] at he
        by_cases hw : inWedgeB q = true
        · rw [if_pos hw, Trie.mem_get_insert] at he
          rcases he with ⟨_, rfl⟩ | he
          · exact ⟨n, by omega, q, hqmem, hqbox, rfl⟩
          · exact h1 k e he
        · rw [if_neg hw] at he
          exact h1 k e he
      have hsub1 : ∀ k e, e ∈ t.get k → e ∈ t1.get k := by
        intro k e he
        dsimp only [t1]
        by_cases hw : inWedgeB q = true
        · rw [if_pos hw]; exact (Trie.mem_get_insert _ _ _ _ _).mpr (.inr he)
        · rw [if_neg hw]; exact he
      have hrec := ih t1 h1' (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')) hok
      refine ⟨hrec.1, fun k e he => hrec.2.1 k e (hsub1 k e he), ?_⟩
      intro q' hq' hw'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · refine ⟨hqbox, hrec.2.1 _ _ ?_⟩
        have hwb : inWedgeB q' = true := by simpa [inWedgeB, inWedge] using hw'
        dsimp only [t1]; rw [if_pos hwb]
        exact (Trie.mem_get_insert _ _ _ _ _).mpr (.inl ⟨rfl, rfl⟩)
      · exact hrec.2.2 q' hq' hw'
    · rw [if_neg hbox] at hok; simp at hok

theorem insertLayer_inv (n : Nat) (t : Trie Entry 10) (ht : TrieInv n t)
    (hok : (insertLayerAux (pos n) (layer n) t).1 = true) :
    TrieInv (n + 1) (insertLayerAux (pos n) (layer n) t).2 := by
  have h1 : ∀ k e, e ∈ t.get k → ∃ m < n + 1, ∃ q ∈ layer m, inBox q ∧ e = enc q (pos m) := by
    intro k e he
    obtain ⟨m, hm, q, hq, hbox, rfl⟩ := ht.1 k e he
    exact ⟨m, by omega, q, hq, hbox, rfl⟩
  have hrec := insertLayerAux_spec n (layer n) t h1 (fun _ h => h) hok
  refine ⟨hrec.1, ?_⟩
  intro m hm q hq hw
  by_cases he : m = n
  · subst he; exact hrec.2.2 q hq hw
  · have ⟨hbox, hmem⟩ := ht.2 m (by omega) q hq hw
    exact ⟨hbox, hrec.2.1 _ _ hmem⟩

theorem blockedIn_iff (n : Nat) (t : Trie Entry 10) (ht : TrieInv n t)
    (p : P) (hcan : isCanon p) (hp : inBox p) (hpl : plane p) :
    blockedIn t (pos n) p = true ↔ blocked n p := by
  constructor
  · intro h
    simp only [blockedIn, Bool.or_eq_true] at h
    have fromChk : ∀ bx by_, ((t.get (bx * 32 + by_)).any fun q =>
        hitNat (pos n) q (p.x + 144).toNat (p.y + 144).toNat (p.z + 144).toNat) = true →
        blocked n p := by
      intro bx by_ hc
      obtain ⟨e, he, hh⟩ := List.any_eq_true.mp hc
      obtain ⟨m, hm, q, hq, hqb, rfl⟩ := ht.1 _ e he
      exact ⟨m, hm, q, hq, (hitNat_iff (pos n) (pos m) q p hqb hp).mp hh⟩
    rcases h with (h | h) | h
    · exact fromChk _ _ h
    · split_ifs at h
      exact fromChk _ _ h
    · split_ifs at h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact fromChk _ _ h
        · exact fromChk _ _ h
      · simp only [Bool.or_false] at h
        exact fromChk _ _ h
  · rintro ⟨m, hm, q, hq, hh⟩
    have hql := (bounds m q hq).1
    have hnear := hit_near _ _ _ hh (by simp only [plane, sub] at *; omega)
    have hwedge : inWedge q := by
      simp only [isCanon, near, sub, inWedge] at hcan hnear ⊢; omega
    obtain ⟨hqb, hmem⟩ := ht.2 m hm q hq hwedge
    have hnat := (hitNat_iff (pos n) (pos m) q p hqb hp).mpr hh
    have hbx : (q.x + 144).toNat / 16 = ((p.x + 144).toNat - 6) / 16 ∨
               (q.x + 144).toNat / 16 = ((p.x + 144).toNat + 6) / 16 := by
      simp only [inBox, near, sub] at hp hqb hnear; omega
    have hby : (q.y + 144).toNat / 16 = ((p.y + 144).toNat - 6) / 16 ∨
               (q.y + 144).toNat / 16 = ((p.y + 144).toNat + 6) / 16 := by
      simp only [inBox, near, sub] at hp hqb hnear; omega
    have hany : ((t.get (gridKey q)).any fun e =>
        hitNat (pos n) e (p.x + 144).toNat (p.y + 144).toNat (p.z + 144).toNat) = true :=
      List.any_eq_true.mpr ⟨enc q (pos m), hmem, hnat⟩
    unfold gridKey at hany
    unfold blockedIn
    simp only [Bool.or_eq_true]
    rcases hbx with hx | hx <;> rcases hby with hy | hy
    · rw [hx, hy] at hany; exact .inl (.inl hany)
    · rw [hx, hy] at hany
      by_cases e : ((p.y + 144).toNat + 6) / 16 == ((p.y + 144).toNat - 6) / 16
      · simp only [beq_iff_eq] at e; rw [e] at hany; exact .inl (.inl hany)
      · exact .inl (.inr (by simp [bne, e, hany]))
    · rw [hx, hy] at hany
      by_cases ex : ((p.x + 144).toNat + 6) / 16 == ((p.x + 144).toNat - 6) / 16
      · simp only [beq_iff_eq] at ex; rw [ex] at hany; exact .inl (.inl hany)
      · exact .inr (by simp [bne, ex, hany])
    · rw [hx, hy] at hany
      by_cases ex : ((p.x + 144).toNat + 6) / 16 == ((p.x + 144).toNat - 6) / 16
      · simp only [beq_iff_eq] at ex
        by_cases ey : ((p.y + 144).toNat + 6) / 16 == ((p.y + 144).toNat - 6) / 16
        · simp only [beq_iff_eq] at ey; rw [ex, ey] at hany; exact .inl (.inl hany)
        · rw [ex] at hany; exact .inl (.inr (by simp [bne, ey, hany]))
      · by_cases ey : ((p.y + 144).toNat + 6) / 16 == ((p.y + 144).toNat - 6) / 16
        · simp only [beq_iff_eq] at ey; rw [ey] at hany; exact .inr (by simp [bne, ex, hany])
        · exact .inr (by simp [bne, ex, ey, hany])

def checkStep (n : Nat) (l lNext : List P) (t : Trie Entry 10) : Bool :=
  let lC := l.filter isCanonB
  let vC := lNext.filter isCanonB
  let cC := lC.flatMap fun q => (steps (n + 1)).map fun d => canon (plus q d)
  let s := pos (n + 1)
  (cC.all fun p => inBoxB p && (vC.contains p || blockedIn t s p)) &&
  (vC.all fun p => inBoxB p && cC.contains p && !(blockedIn t s p))

theorem checkStep_sound (n : Nat) (t : Trie Entry 10) (ht : TrieInv (n + 1) t)
    (h : checkStep n (layer n) (layer (n + 1)) t = true) : Valid n := by
  simp only [checkStep, Bool.and_eq_true] at h
  obtain ⟨hcands, hlayer⟩ := h
  intro p
  rw [← actual_perm n (canonPerm p) p]
  change canon p ∈ actual n ↔ p ∈ layer (n + 1)
  have hlp : p ∈ layer (n + 1) ↔ canon p ∈ layer (n + 1) := by
    constructor
    · exact layer_perm (n + 1) (canonPerm p) p
    · intro hm
      have := layer_perm (n + 1) (invPerm (canonPerm p)) (canon p) hm
      rwa [canon, applyPerm_inv] at this
  rw [hlp]
  set p' := canon p
  have hp'can : isCanon p' := canon_isCanon p
  have hp'canB : isCanonB p' = true := by simpa [isCanonB, isCanon] using hp'can
  let lC := (layer n).filter isCanonB
  let vC := (layer (n + 1)).filter isCanonB
  let cC := lC.flatMap fun q => (steps (n + 1)).map fun d => canon (plus q d)
  constructor
  · intro hact
    simp only [actual, grow, List.mem_filter, clear_iff] at hact
    obtain ⟨hcmem, hnb⟩ := hact
    simp only [candidates, List.mem_flatMap, List.mem_map] at hcmem
    obtain ⟨q, hq, d, hd, hqd⟩ := hcmem
    have hpl : plane p' := by
      have eq := (bounds n q hq).1
      have ed := (step_bound (n + 1) d hd).2
      rw [← hqd]; simp only [plane, plus] at *; omega
    have hinC : p' ∈ cC := by
      simp only [cC, lC, List.mem_flatMap, List.mem_map, List.mem_filter]
      refine ⟨canon q, ⟨layer_perm n (canonPerm q) q hq, by simpa [isCanonB, isCanon] using canon_isCanon q⟩,
        applyPerm (canonPerm q) d, (applyPerm_steps _ _ _).mpr hd, ?_⟩
      have hplus : plus (canon q) (applyPerm (canonPerm q) d) = applyPerm (canonPerm q) p' := by
        rw [canon, ← applyPerm_plus, hqd]
      rw [hplus]
      exact sorted_perm_eq (compPerm (canonPerm (applyPerm (canonPerm q) p')) (canonPerm q))
        hp'can (canon_isCanon _) (by rw [← applyPerm_comp]; rfl)
    have hok := List.all_eq_true.mp hcands p' hinC
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
    have hp'box : inBox p' := by simpa [inBoxB, inBox] using hok.1
    rcases hok.2 with hv | hblk
    · exact (List.mem_filter.mp hv).1
    · exact (hnb ((blockedIn_iff (n + 1) t ht p' hp'can hp'box hpl).mp hblk)).elim
  · intro hv
    have hvC : p' ∈ vC := List.mem_filter.mpr ⟨hv, hp'canB⟩
    have hok := List.all_eq_true.mp hlayer p' hvC
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hok
    have hp'box : inBox p' := by simpa [inBoxB, inBox] using hok.1.1
    have hpl : plane p' := (bounds (n + 1) p' hv).1
    have hcmem : p' ∈ candidates (n + 1) (layer n) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hok
      obtain ⟨q, ⟨hq, _⟩, d, hd, heq⟩ := hok.1.2
      simp only [candidates, List.mem_flatMap, List.mem_map]
      refine ⟨applyPerm (canonPerm (plus q d)) q, layer_perm n _ q hq,
        applyPerm (canonPerm (plus q d)) d, (applyPerm_steps _ _ _).mpr hd, ?_⟩
      rw [← applyPerm_plus]; exact heq
    have hnb : ¬blocked (n + 1) p' := by
      intro hb
      have := (blockedIn_iff (n + 1) t ht p' hp'can hp'box hpl).mpr hb
      rw [hok.2] at this; exact Bool.false_ne_true this
    simp only [actual, grow, List.mem_filter, clear_iff]
    exact ⟨hcmem, hnb⟩

def checkSteps : Nat → Nat → List P → Trie Entry 10 → Bool
  | 0, _, _, _ => true
  | rem + 1, n, l, t =>
    let res := insertLayerAux (pos n) l t
    let lNext := layer (n + 1)
    res.1 && checkStep n l lNext res.2 && checkSteps rem (n + 1) lNext res.2

theorem checkSteps_sound (rem n : Nat) (t : Trie Entry 10) (ht : TrieInv n t)
    (h : checkSteps rem n (layer n) t = true) :
    ∀ m, n ≤ m → m < n + rem → Valid m := by
  induction rem generalizing n t with
  | zero => intro m h1 h2; omega
  | succ rem ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hokBox, hstep⟩, hrest⟩ := h
    have ht' := insertLayer_inv n t ht hokBox
    have hvn := checkStep_sound n _ ht' hstep
    intro m hm1 hm2
    by_cases he : m = n
    · subst he; exact hvn
    · exact ih (n + 1) _ ht' hrest m (by omega) (by omega)

private theorem initial_check : checkSteps 32 0 (layer 0) .empty = true := by decide +kernel

theorem initial (n : Nat) (h : n < 32) : Valid n :=
  checkSteps_sound 32 0 .empty trieInv_empty initial_check n (Nat.zero_le n) h

/-! ### 强归纳与最终结论 -/

theorem validity (init : ∀ n, n < 32 → Valid n) (n : Nat) : Valid n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 32
    · exact init _ h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    intro p
    have reduce (t : p ∈ candidates (k + 8 + 1) (layer (k + 8)) ∨ p ∈ layer (k + 8 + 1)) :
        p ∈ actual (k + 8) ↔ p ∈ layer (k + 8 + 1) := by
      have he : plane p ∧ ∃ q, large q ∧ near (sub p q) := by
        rcases t with u | u
        · obtain ⟨v, g, hv⟩ := (cand _ _).mp u
          obtain ⟨u1, u2, _⟩ := bounds _ _ hv
          obtain ⟨w1, w2⟩ := step_bound _ _ g
          refine ⟨?_, _, u2 (by omega), ?_⟩ <;> simp only [near, sub, plane] at * <;> omega
        · obtain ⟨u1, u2, _⟩ := bounds _ _ u
          exact ⟨u1, _, u2 (by omega), by simp [near, sub]⟩
      obtain ⟨d, hd⟩ := choose_shift _ he.1 he.2
      rw [local_step k p d he.1 hd, ih k (by omega) (sub p d)]
      exact (trans (k + 1) p d (hd p (by simp [near, sub]))).symm
    constructor
    · intro g; exact (reduce (.inl (List.mem_filter.mp g).1)).mp g
    · intro g; exact (reduce (.inr g)).mpr g

theorem distinct (n : ℕ) : (layer n).Nodup := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  | m + 8 =>
    have hr : m % 8 < 8 := Nat.mod_lt m (by omega)
    exact nodup_evalSegs (segsAt (m % 8))
      (List.all_eq_true.mp all_disjoint (m % 8) (List.mem_range.mpr hr)) (m / 8)

namespace Barker
open PowerSeries

theorem series_eq (a : ℕ → ℤ)
    (recurrent : ∀ n : ℕ, 13 < n → a n = a (n - 2) + a (n - 8) - a (n - 10))
    (h0 : a 0 = 1) (h1 : a 1 = 3) (h2 : a 2 = 6) (h3 : a 3 = 15)
    (h4 : a 4 = 12) (h5 : a 5 = 24) (h6 : a 6 = 15) (h7 : a 7 = 33)
    (h8 : a 8 = 21) (h9 : a 9 = 45) (h10 : a 10 = 39) (h11 : a 11 = 72)
    (h12 : a 12 = 36) (h13 : a 13 = 78) :
    PowerSeries.mk a *
      ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
    -(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 -
        3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by
  have den : ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 8 + X ^ 10 := by ring
  have num : (-(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 -
        9 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) : PowerSeries ℤ) =
    C (1 : ℤ) * (X : PowerSeries ℤ) ^ 0 + C (3 : ℤ) * (X : PowerSeries ℤ) ^ 1 +
    C (5 : ℤ) * (X : PowerSeries ℤ) ^ 2 + C (12 : ℤ) * (X : PowerSeries ℤ) ^ 3 +
    C (6 : ℤ) * (X : PowerSeries ℤ) ^ 4 + C (9 : ℤ) * (X : PowerSeries ℤ) ^ 5 +
    C (3 : ℤ) * (X : PowerSeries ℤ) ^ 6 + C (9 : ℤ) * (X : PowerSeries ℤ) ^ 7 +
    C (5 : ℤ) * (X : PowerSeries ℤ) ^ 8 + C (9 : ℤ) * (X : PowerSeries ℤ) ^ 9 +
    C (13 : ℤ) * (X : PowerSeries ℤ) ^ 10 + C (15 : ℤ) * (X : PowerSeries ℤ) ^ 11 +
    C (-9 : ℤ) * (X : PowerSeries ℤ) ^ 12 + C (-3 : ℤ) * (X : PowerSeries ℤ) ^ 13 := by
    simp; ring
  rw [den, num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases h : n ≤ 13
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · have hr := recurrent n (by omega)
    have h2 : 2 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [if_pos h2, if_pos h8, if_pos h10]
    have hb : ∀ k ≤ 13, n - k ≠ 0 := by omega
    simp (disch := omega) only [hb, if_false, add_zero, if_pos]
    omega

end Barker

def family (n : ℕ) : Finset P := (layer n).toFinset

theorem realizes (init : ∀ n, n < 32 → Valid n) : Rules family := by
  constructor
  · intro p; simp [family, layer, zero]
  intro n p
  have mv : moves n = steps (n + 1) := (placements n).1.symm
  simp only [family, List.mem_toFinset, mv]
  rw [← validity init n p]
  simp only [actual, grow, List.mem_filter, candidates, List.mem_flatMap, List.mem_map, clear_iff]
  apply and_congr_right
  rintro ⟨q, hq, d, hd, rfl⟩
  have eq := (bounds _ _ hq).1
  have ed := (step_bound _ _ hd).2
  have ep : plane (plus q d) := by simp only [plane, plus] at *; omega
  apply not_congr
  unfold blocked
  apply exists_congr
  intro m
  rw [Nat.lt_succ_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  exact collision_correct _ _ ep (bounds m b hb).1 _ _

theorem determined {f g : ℕ → Finset P} (hf : Rules f) (hg : Rules g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    ext p
    cases n with
    | zero => exact (hf.1 p).trans (hg.1 p).symm
    | succ n =>
      rw [hf.2, hg.2, ih n (by omega)]
      apply and_congr_right
      intro _
      apply not_congr
      apply exists_congr
      intro m
      apply and_congr_right
      intro hm
      rw [ih m (by omega)]

theorem count (n : ℕ) : a family n = ((layer n).length : ℤ) := by
  unfold a family
  rw [List.toFinset_card_of_nodup (distinct n)]

private theorem segLenK_even_odd :
    (List.range 8).all (fun r => segLenK (segsAt r) == if r % 2 == 0 then 24 else 54) = true := by
  decide +kernel

theorem eight (n : ℕ) (hn : 4 ≤ n) :
    a family (n + 8) = a family n + if n % 2 = 0 then 24 else 54 := by
  rw [count, count]
  by_cases h : n < 8
  · interval_cases n <;> decide +kernel
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hr : m % 8 < 8 := Nat.mod_lt m (by omega)
  have hk := List.all_eq_true.mp segLenK_even_odd (m % 8) (List.mem_range.mpr hr)
  simp only [beq_iff_eq] at hk
  simp only [layer, show (m + 8) % 8 = m % 8 by omega, show (m + 8) / 8 = m / 8 + 1 by omega,
    length_evalSegs, hk]
  have hp : (m % 8) % 2 = (m + 8) % 2 := by omega
  rw [hp]
  split_ifs <;> omega

theorem recurrent (n : ℕ) (hn : 13 < n) :
    a family n = a family (n - 2) + a family (n - 8) - a family (n - 10) := by
  have u := eight (n - 8) (by omega)
  have v := eight (n - 10) (by omega)
  rw [show n - 8 + 8 = n by omega, show (n - 8) % 2 = (n - 10) % 2 by omega] at u
  rw [show n - 10 + 8 = n - 2 by omega] at v
  omega

theorem conclusions (init : ∀ n, n < 32 → Valid n) :
    type_of% @OMA.S_oeis_a261955_c2.main := by
  have h := realizes init
  refine ⟨⟨family, h, fun _ h' => determined h' h⟩, ?_⟩
  intro f hf
  rw [determined hf h]
  refine ⟨recurrent, ?_⟩
  apply Barker.series_eq (a family) recurrent <;> rw [count] <;> decide +kernel

end OMA.S_oeis_a261955_c2

open OMA.S_oeis_a261955_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a261955_c2.main :=
  conclusions initial

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
