import OMAStatements.S_mo_380253_c2

/-!
参考 Gessel–Xin, The Generating Function of Ternary Trees and Continued
Fractions, §6 (https://arxiv.org/abs/math/0505217)，以及 Mills–Robbins–Rumsey,
Enumeration of a symmetry class of plane partitions, §§2–3。

countK 用 Pascal 递推和行列式多线性计数非相交路径族。
hankel 用滑动恒等式证明 Hankel 矩阵等于 L D Lᵀ，其中 L 为单位下三角矩阵，
D 为单条路径的计数矩阵。pathEquiv 通过基本域和对角线长度构造从
立方体中的平面分拆到上述路径族的双射。
-/

open OMA.S_mo_380253_c2 Finset Matrix
namespace TernaryPaths

/-- 离对角线的距离从 s+1 减至 s 时，第 i 条路径若尚未出发则只能记 0。 -/
abbrev Step (n s : ℕ) := (i : Fin n) → Fin (if s < i.val then 2 else 1)

/-- 两端分别向对角线读。左半记录横坐标增量，右半反向记录纵坐标增量。 -/
abbrev Half (n t : ℕ) := (s : Fin t) → Step n s.val

def advance {n s : ℕ} (x : Fin n → ℕ) (b : Step n s) : Fin n → ℕ :=
  fun i => x i + (b i).val

/-- 每条平行于对角线的截线上，路径严格有序，最终到达对角线坐标 z。 -/
def endsAt {n : ℕ} : (t : ℕ) → (Fin n → ℕ) → Half n t → (Fin n → ℕ) → Prop
  | 0, x, _, z => x = z
  | t + 1, x, p, z =>
    let q := (Fin.snocEquiv (fun s : Fin (t+1) => Step n s.val)).symm p
    StrictMono (advance x q.1) ∧ endsAt t (advance x q.1) q.2 z

/-- 边长 2n 的循环对称转置互补平面分拆，以基本域各行的边界路径表示。 -/
def Paths (n : ℕ) :=
  {p : Half n n × Half n n // ∃ z, endsAt n Fin.val p.1 z ∧ endsAt n Fin.val p.2 z}

def B (n : ℕ) (k : ℤ) : ℚ := if k < 0 then 0 else (n.choose k.toNat : ℚ)

lemma negB (n : ℕ) {k : ℤ} (h : k < 0) : B n k = 0 := if_pos h

lemma bigB {n : ℕ} {k : ℤ} (h : (n : ℤ) < k) : B n k = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt (show n < k.toNat by omega)]

lemma symB (n : ℕ) (k l : ℤ) (h : k + l = n) : B n k = B n l := by
  by_cases hk : k < 0
  · rw [negB n hk, bigB (by omega)]
  by_cases hl : l < 0
  · rw [negB n hl, bigB (by omega)]
  simp only [B, if_neg hk, if_neg hl]
  rw [Nat.choose_symm_of_eq_add (show n = k.toNat + l.toNat by omega)]

lemma pas (n : ℕ) (k : ℤ) : B (n+1) k = B n k + B n (k-1) := by
  rcases lt_trichotomy k 0 with h|h|h
  · rw [negB _ h, negB _ h, negB _ (by omega), add_zero]
  · subst k
    norm_num [B]
  have : k.toNat = (k-1).toNat + 1 := by omega
  simp only [B, if_neg (show ¬k < 0 by omega), if_neg (show ¬k-1 < 0 by omega),
    this, Nat.choose_succ_succ', Nat.cast_add, add_comm]

lemma zeroB (k : ℤ) : B 0 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with h|h|h
  · rw [negB _ h, if_neg h.ne]
  · subst k; simp [B]
  · rw [bigB (by omega), if_neg h.ne']

section Families
variable {n : ℕ}

/-- 截线距离为 t, u 时，连接各条尚未完成的路径所需的步数和横步数。 -/
def K (t u : ℕ) (x y : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => B (min t i.val + min u j.val)
    ((y j : ℤ) + (min u j.val : ℕ) - x i)

lemma flipK (t u : ℕ) (x y : Fin n → ℕ) :
    (K t u x y).det = (K u t y x).det := by
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [K, transpose_apply, of_apply]
  rw [Nat.add_comm]
  apply symB
  omega

lemma expandK (t u : ℕ) (x y : Fin n → ℕ) :
    (K (t+1) u x y).det = ∑ b : Step n t, (K t u (advance x b) y).det := by
  let g := fun (i : Fin n) (a : Fin (if t < i.val then 2 else 1)) (j : Fin n) =>
    B (min t i.val + min u j.val) ((y j : ℤ) + (min u j.val : ℕ) - (x i + a.val : ℕ))
  have row : (K (t+1) u x y) = Matrix.of (fun i => ∑ a, g i a) := by
    ext i j
    simp only [K, of_apply, Finset.sum_apply, g]
    rw [Fin.sum_univ_eq_sum_range (fun a => B (min t i.val + min u j.val)
      ((y j : ℤ) + (min u j.val : ℕ) - (x i + a : ℕ)))]
    by_cases h : t < i.val
    · rw [min_eq_left h, min_eq_left h.le, Nat.succ_add, pas]
      simp [h, sum_range_succ, sub_add_eq_sub_sub]
    · have hi := le_of_not_gt h
      rw [min_eq_right (by omega : i.val ≤ t+1), min_eq_right hi]
      simp [h]
  rw [row]
  exact (Matrix.detRowAlternating (n := Fin n) (R := ℚ)).toMultilinearMap.map_sum g

lemma collision (t u : ℕ) (x y : Fin n → ℕ) (hx : StrictMono x)
    (b : Step n t) (h : ¬ StrictMono (advance x b)) :
    (K t u (advance x b) y).det = 0 := by
  unfold StrictMono at h
  push Not at h
  obtain ⟨i,j,hij,hs⟩ := h
  have hlt := hx hij
  have hi := (b i).isLt
  have hj := (b j).isLt
  unfold advance at hs
  have ht : t < i.val := by
    by_contra hn
    have hi' : (b i).val < 1 := lt_of_lt_of_eq hi (if_neg hn)
    omega
  have hi' : (b i).val < 2 := lt_of_lt_of_eq hi (if_pos ht)
  have he : advance x b i = advance x b j := by unfold advance; omega
  apply Matrix.det_zero_of_row_eq hij.ne
  funext k
  simp only [K, of_apply, min_eq_left ht.le, min_eq_left (show t ≤ j.val by omega), he]

lemma finishK (x y : Fin n → ℕ) (hx : StrictMono x) (hy : StrictMono y) :
    (K 0 0 x y).det = if x = y then 1 else 0 := by
  have entry (i j : Fin n) : K 0 0 x y i j = if x i = y j then 1 else 0 := by
    simp [K, zeroB, sub_eq_zero, eq_comm]
  split
  next h =>
    have he : K 0 0 x y = 1 := by
      ext i j
      rw [entry]
      simp only [h, hy.injective.eq_iff, Matrix.one_apply]
    rw [he, Matrix.det_one]
  next h =>
    by_contra hd
    apply h
    apply (hx.range_inj hy).mp
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      by_contra hn
      apply hd
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      exact (entry i j).trans (if_neg (fun e => hn ⟨j,e.symm⟩))
    · rintro ⟨j,rfl⟩
      by_contra hn
      apply hd
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      exact (entry i j).trans (if_neg (fun e => hn ⟨i,e⟩))

open scoped Classical

lemma extendK {α : Type} [Fintype α] (u : ℕ) (y : Fin n → ℕ)
    (R : α → (Fin n → ℕ) → Prop)
    (base : ∀ z, StrictMono z → (K 0 u z y).det = ∑ q, if R q z then (1 : ℚ) else 0)
    (t : ℕ) (x : Fin n → ℕ) (hx : StrictMono x) :
    (K t u x y).det = ∑ p : Half n t, ∑ q : α,
      if ∃ z, endsAt t x p z ∧ R q z then (1 : ℚ) else 0 := by
  induction t generalizing x with
  | zero => simp [base x hx, endsAt]
  | succ t ih =>
    let e : Step n t × Half n t ≃ Half n (t+1) :=
      Fin.snocEquiv (fun s : Fin (t+1) => Step n s.val)
    rw [expandK, ← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    have step (p : Half n t) (z : Fin n → ℕ) :
        endsAt (t+1) x (e (b,p)) z ↔
          StrictMono (advance x b) ∧ endsAt t (advance x b) p z := by
      simp only [endsAt, e, Equiv.symm_apply_apply]
    by_cases h : StrictMono (advance x b)
    · rw [ih _ h]
      simp only [step, h, true_and]
    · rw [collision _ _ _ _ hx b h]
      simp [step, h]

lemma countK (n : ℕ) : (K n n (Fin.val : Fin n → ℕ) Fin.val).det =
    (Nat.card (Paths n) : ℚ) := by
  have base (z : Fin n → ℕ) (hz : StrictMono z) :
      (K 0 n z Fin.val).det = ∑ q : Half n n, if endsAt n Fin.val q z then (1 : ℚ) else 0 := by
    rw [flipK]
    have h0 (w : Fin n → ℕ) (hw : StrictMono w) :
        (K 0 0 w z).det = ∑ _ : Unit, @ite ℚ (w = z) (Classical.propDecidable _) 1 0 := by
      rw [finishK _ _ hw hz, Fintype.sum_unique]
      split_ifs <;> rfl
    rw [extendK 0 z (fun (_ : Unit) w => w = z) h0 n Fin.val Fin.val_strictMono]
    simp
  rw [extendK n Fin.val (fun q z => endsAt n Fin.val q z) base n Fin.val Fin.val_strictMono]
  unfold Paths
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
    Fintype.sum_prod_type]

end Families

/-- 从 (i,2i) 到 (2j,j) 的路径数。 -/
def D (i j : ℕ) : ℚ := B (i+j) (2*(j : ℤ) - i)

lemma symD (i j : ℕ) : D i j = D j i := by
  unfold D
  rw [Nat.add_comm]
  apply symB
  omega

lemma Dzero (j : ℕ) : D 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [D, B]
  | succ j => rw [if_neg (by omega), D, bigB (by omega)]

def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

/-- 跨过三步的转移，前两行有边界修正。 -/
def G (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  f (i+1) + 3*f i + 3*prev f i + prev (prev f) i -
    (if i = 0 then 2*f 0 else 0) - (if i = 1 then f 0 else 0)

def block (m : ℕ) (k : ℤ) : ℚ :=
  B (m+3) (k-1) + 3*B (m+2) k + 3*B (m+1) (k+1) + B m (k+2)

lemma symBlock (m : ℕ) (k l : ℤ) (h : k + l = (m : ℤ) + 2) :
    block m k = block m l := by
  unfold block
  rw [symB (m+3) (l-1) (k+2) (by omega), symB (m+2) l k (by omega),
    symB (m+1) (l+1) (k-2) (by omega), symB m (l+2) (k-4) (by omega)]
  simp only [show m+3 = m+2+1 from rfl, show m+2 = m+1+1 from rfl, pas]
  ring_nf

lemma toBlock (i j m : ℕ) (h : i+j = m+2) :
    G (fun a => D a j) i = block m (2*(j : ℤ) - i) := by
  have h1 : D (i+1) j = B (m+3) (2*(j : ℤ)-i-1) := by
    unfold D
    congr 1 <;> omega
  have h2 : D i j = B (m+2) (2*(j : ℤ)-i) := by rw [D, h]
  have h3 : prev (fun a => D a j) i = B (m+1) (2*(j : ℤ)-i+1) := by
    cases i with
    | zero => rw [prev, bigB (by omega)]
    | succ i => rw [prev, D]; congr 1 <;> omega
  have h4 : prev (prev (fun a => D a j)) i = B m (2*(j : ℤ)-i+2) := by
    match i with
    | 0 => rw [prev, bigB (by omega)]
    | 1 => rw [prev, prev, bigB (by omega)]
    | i+2 => rw [prev, prev, D]; congr 1 <;> omega
  simp only [G, block]
  rw [h1, h2, h3, h4, Dzero]
  split_ifs <;> first | omega | ring

lemma slide (i j : ℕ) :
    G (fun a => D a j) i = G (fun b => D i b) j := by
  rw [show (fun b => D i b) = (fun b => D b i) from funext (symD i)]
  by_cases h : 2 ≤ i+j
  · rw [toBlock i j (i+j-2) (by omega), toBlock j i (i+j-2) (by omega)]
    apply symBlock
    omega
  have hi : i ≤ 1 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> simp only [G, prev, Dzero] <;>
    norm_num [D, B, Nat.choose]

lemma ratioB (n : ℕ) (k : ℤ) (hk : k ≤ n) :
    B n (k+1) * ((k : ℚ)+1) = B n k * ((n : ℚ)-k) := by
  by_cases h : k < 0
  · rw [negB n h]
    by_cases h' : k = -1
    · subst k; norm_num
    rw [negB _ (by omega)]
    ring
  lift k to ℕ using le_of_not_gt h
  have hkn : k ≤ n := by omega
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one] at e
  rw [show (k : ℤ) + 1 = ((k+1 : ℕ) : ℤ) by omega]
  rw [B, if_neg (by omega), B, if_neg (by omega)]
  simpa using e

/-- 扩展三叉树数的三角数组。 -/
def W (m : ℕ) (k : ℤ) : ℚ := B (3*m) k - 2*B (3*m) (k-1)
def L (m i : ℕ) : ℚ := W m ((m : ℤ) - i)

lemma Lzero (m : ℕ) : L m 0 = T m := by
  have e := ratioB (3*m) ((m : ℤ)-1) (by omega)
  rw [sub_add_cancel] at e
  push_cast at e
  simp only [L, W, Nat.cast_zero, sub_zero, T]
  apply (eq_div_iff (by positivity : (2*(m : ℚ)+1) ≠ 0)).2
  have h : B (3*m) m = ((3*m).choose m : ℚ) := by simp [B]
  rw [← h]
  linear_combination 2 * e

lemma boundary (m : ℕ) : W m (m+1) = -2*L m 0 - L m 1 := by
  have e₁ := ratioB (3*m) m (by omega)
  have e₂ := ratioB (3*m) ((m : ℤ)-1) (by omega)
  have e₃ := ratioB (3*m) ((m : ℤ)-1-1) (by omega)
  rw [sub_add_cancel] at e₂ e₃
  push_cast at e₁ e₂ e₃
  simp only [L, W, Nat.cast_zero, Nat.cast_one, sub_zero, add_sub_cancel_right]
  apply mul_right_cancel₀ (show (m : ℚ)+1 ≠ 0 by positivity)
  linear_combination e₁ + 2 * e₂ + e₃

lemma Ldiag (m : ℕ) : L m m = 1 := by simp [L, W, B]

lemma Ltri {m i : ℕ} (h : m < i) : L m i = 0 := by
  rw [L, W, negB _ (by omega), negB _ (by omega)]
  ring

lemma wstep (m : ℕ) (k : ℤ) : W (m+1) (k+1) =
    W m (k+1) + 3*W m k + 3*W m (k-1) + W m (k-1-1) := by
  simp only [W, Nat.mul_add, Nat.mul_one, show 3*m+3 = 3*m+1+1+1 from rfl, pas,
    add_sub_cancel_right]
  ring

lemma Lstep (m i : ℕ) : L (m+1) i = prev (L m) i + 3*L m i +
    3*L m (i+1) + L m (i+2) - (if i = 0 then 2*L m 0 + L m 1 else 0) := by
  have h : L (m+1) i = W (m+1) ((m : ℤ)-i+1) := by unfold L; congr 1; omega
  rw [h, wstep]
  cases i with
  | zero =>
    rw [Nat.cast_zero, sub_zero, boundary]
    simp only [L, Nat.cast_zero, Nat.cast_one, sub_zero, prev, ↓reduceIte, Nat.cast_add,
      Nat.cast_ofNat]
    ring_nf
  | succ i =>
    simp only [prev, Nat.succ_ne_zero, ↓reduceIte, L, Nat.cast_succ]
    ring_nf

def F (m : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range (m+1), L m i * f i

lemma Fsum {m r : ℕ} (h : m < r) (f : ℕ → ℚ) :
    F m f = ∑ i ∈ range r, L m i * f i := by
  apply sum_subset (range_mono h)
  intro i _ hi
  rw [Ltri (by simp at hi; omega), zero_mul]

lemma Fstep (m : ℕ) (f : ℕ → ℚ) : F (m+1) f = F m (G f) := by
  have a : (∑ i ∈ range (m+2), prev (L m) i * f i) =
      ∑ i ∈ range (m+3), L m i * f (i+1) := by
    rw [sum_range_succ', ← Fsum (by omega : m < m+3) (fun i => f (i+1))]
    simp [prev, F]
  have b : (∑ i ∈ range (m+3), L m i * prev f i) =
      ∑ i ∈ range (m+2), L m (i+1) * f i := by
    rw [sum_range_succ']
    simp [prev]
  have c : (∑ i ∈ range (m+3), L m i * prev (prev f) i) =
      ∑ i ∈ range (m+2), L m (i+2) * f i := by
    rw [sum_range_succ', sum_range_succ' (fun i => L m (i+1) * prev (prev f) (i+1)),
      sum_range_succ (fun i => L m (i+2) * f i)]
    simp [prev, Ltri (show m < m+1+2 by omega)]
  rw [Fsum (by omega : m+1 < m+2), Fsum (by omega : m < m+3)]
  simp only [Lstep, G, sub_mul, add_mul, mul_sub, mul_add, mul_ite, ite_mul,
    mul_zero, zero_mul, sum_sub_distrib, sum_add_distrib,
    mul_assoc, mul_left_comm (L m _) (3 : ℚ), ← Finset.mul_sum, sum_ite_eq',
    mem_range, if_pos (by omega : 0 < m+2), if_pos (by omega : 0 < m+3),
    if_pos (by omega : 1 < m+3)]
  rw [a, b, c, ← Fsum (by omega : m < m+2), ← Fsum (by omega : m < m+3) f]
  ring

lemma GF (m : ℕ) (f : ℕ → ℕ → ℚ) (i : ℕ) :
    G (fun k => F m (f k)) i = F m (fun j => G (fun k => f k j) i) := by
  match i with
  | 0 | 1 | _+2 =>
    simp only [G, prev, Nat.succ_ne_zero, Nat.zero_ne_one, Nat.succ.injEq,
      ↓reduceIte, F, mul_add, mul_sub, mul_zero, sum_add_distrib,
      sum_sub_distrib, mul_left_comm (L m _) (3 : ℚ), mul_left_comm (L m _) (2 : ℚ),
      ← Finset.mul_sum, sum_const_zero]

lemma factor (m r : ℕ) : F m (fun i => F r (D i)) = T (m+r) := by
  induction m generalizing r with
  | zero =>
    have h (f : ℕ → ℚ) : F 0 f = f 0 := by simp [F, Ldiag]
    rw [h, Nat.zero_add, ← Lzero]
    simp [F, Dzero]
  | succ m ih =>
    rw [Fstep, show m.succ + r = m + (r+1) by omega, ← ih (r+1)]
    congr 1
    funext i
    rw [GF, Fstep]
    congr 1
    funext j
    exact slide i j

lemma Ffin {m n : ℕ} (h : m < n) (f : ℕ → ℚ) :
    F m f = ∑ i : Fin n, L m i.val * f i.val := by
  rw [Fsum h, Fin.sum_univ_eq_sum_range (fun i => L m i * f i)]

lemma hankel (n : ℕ) :
    (Matrix.of fun i j : Fin n => T (i.val+j.val)).det =
      (K n n (Fin.val : Fin n → ℕ) Fin.val).det := by
  let A := Matrix.of fun i j : Fin n => L i.val j.val
  have ha : A.det = 1 := by
    have hl : A.IsLowerTriangular := by
      intro i j hij
      exact Ltri hij
    rw [Matrix.det_of_isLowerTriangular A hl]
    simp [A, Ldiag]
  have hk (i j : Fin n) : K n n Fin.val Fin.val i j = D i.val j.val := by
    simp only [K, of_apply, min_eq_right i.isLt.le, min_eq_right j.isLt.le, D]
    congr 1
    omega
  have hf : (Matrix.of fun i j : Fin n => T (i.val+j.val)) =
      A * (K n n Fin.val Fin.val * Aᵀ) := by
    ext i j
    rw [of_apply, ← factor, Ffin i.isLt, Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [Ffin j.isLt, Matrix.mul_apply]
    congr 1
    apply sum_congr rfl
    intro l _
    rw [hk, transpose_apply, mul_comm]
    rfl
  rw [hf, det_mul, det_mul, det_transpose, ha, one_mul, mul_one]

/- Mills–Robbins–Rumsey 基本域。只记录一个低坐标、两个高坐标的格子。
   其余格子由循环对称和转置互补唯一确定。 -/

open Sum
variable {n : ℕ}

structure Core (n : ℕ) where
  cell : Fin n → ℕ → ℕ → Prop
  bound : ∀ {i a b}, cell i a b → a < i.val ∧ b < i.val
  down : ∀ {i j a b c d}, i ≤ j → c ≤ a → d ≤ b → cell i a b → cell j c d

lemma Core.ext {a b : Core n} (h : a.cell = b.cell) : a = b := by
  cases a
  cases b
  cases h
  rfl

def fill (C : Core n) : Axis n → Axis n → Axis n → Prop
  | inl _, inl _, inl _ => True
  | inr _, inr _, inr _ => False
  | inl i, inr a, inr b => C.cell i a b
  | inr a, inr b, inl i => C.cell i a b
  | inr b, inl i, inr a => C.cell i a b
  | inl i, inr a, inl b => ¬ C.cell a i b
  | inr a, inl b, inl i => ¬ C.cell a i b
  | inl b, inl i, inr a => ¬ C.cell a i b

lemma incompatible (C : Core n) {i j k l : Fin n}
    (h : C.cell i j k) (g : C.cell j i l) : False := by
  exact (Nat.lt_asymm (C.bound h).1 (C.bound g).1)

def restore (C : Core n) : CSTCPP n := by
  refine ⟨fill C, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j) (k|k) <;> rfl
  · rintro (i|i) (j|j) (k|k) <;> simp [fill]
  · rintro (i|i) (j|j) (k|k) (l|l) h p <;> simp only [pos, fill] at * <;>
      first | trivial | contradiction | omega
            | exact C.down (by omega) (by omega) (by omega) p
            | exact fun g => p (C.down (by omega) (by omega) (by omega) g)
            | exact fun g => incompatible C p g
            | exact fun g => Nat.lt_asymm (C.bound p).2 (C.bound g).2

section Extract
variable (P : CSTCPP n)
lemma dn₁ {x y z w : Axis n} (h : pos w ≤ pos x) (a : P.val x y z) : P.val w y z :=
  (P.property.1 _ _ _).mpr (P.property.2.2 _ _ _ _ h ((P.property.1 _ _ _).mp a))

lemma dn₂ {x y z w : Axis n} (h : pos w ≤ pos y) (a : P.val x y z) : P.val x w z :=
  (P.property.1 _ _ _).mpr (dn₁ P h ((P.property.1 _ _ _).mp a))

lemma noDiag (i k : Fin n) : ¬ P.val (inl i) (inr i) (inr k) := by
  intro a
  apply (P.property.2.1 _ _ _).mp a
  exact P.property.2.2 _ _ _ _ (by simp [pos]; omega) a

lemma inSquare (i a b : Fin n) (h : P.val (inl i) (inr a) (inr b)) :
    a.val < i.val ∧ b.val < i.val := by
  constructor
  · by_contra hn
    exact noDiag P i b (dn₂ P (by simp [pos]; omega) h)
  · by_contra hn
    have g := (P.property.1 _ _ _).mpr h
    have q : P.val (inr i) (inl i) (inr a) := dn₁ P (by simp [pos]; omega) g
    exact (P.property.2.1 _ _ _).mp q (P.property.2.2 _ _ _ _ (by simp [pos]; omega) q)

def extract : Core n where
  cell i a b := ∃ u v : Fin n, u.val = a ∧ v.val = b ∧ P.val (inl i) (inr u) (inr v)
  bound := by
    rintro i _ _ ⟨u,v,rfl,rfl,h⟩
    exact inSquare P i u v h
  down := by
    rintro i j _ _ c d hij hc hd ⟨u,v,rfl,rfl,h⟩
    refine ⟨⟨c,by omega⟩,⟨d,by omega⟩,rfl,rfl,?_⟩
    apply dn₁ P (x := inl i) (by simp [pos]; omega)
    apply dn₂ P (y := inr u) (by simp [pos]; omega)
    exact P.property.2.2 _ _ _ _ (by simp [pos]; omega) h

lemma extract_iff (i a b : Fin n) :
    (extract P).cell i a b ↔ P.val (inl i) (inr a) (inr b) := by
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    rwa [Fin.ext hu, Fin.ext hv] at h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

lemma allLow (i j k : Fin n) : P.val (inl i) (inl j) (inl k) := by
  apply dn₂ P (y := inr i) (by simp [pos]; omega)
  exact (P.property.2.1 _ _ _).mpr (noDiag P i k)

lemma mixed (i j k : Fin n) :
    ¬(extract P).cell j i k ↔ P.val (inl i) (inr j) (inl k) := by
  rw [extract_iff]
  exact (P.property.2.1 (inl i) (inr j) (inl k)).symm

lemma recover : restore (extract P) = P := by
  apply Subtype.ext
  funext x y z
  apply propext
  change fill (extract P) x y z ↔ _
  rcases x with i|i <;> rcases y with j|j <;> rcases z with k|k
  · exact iff_of_true trivial (allLow P i j k)
  · exact (mixed P j k i).trans (P.property.1 _ _ _).symm
  · exact mixed P i j k
  · exact extract_iff P i j k
  · exact (mixed P k i j).trans (P.property.1 _ _ _)
  · exact (extract_iff P j k i).trans (P.property.1 _ _ _).symm
  · exact (extract_iff P k i j).trans (P.property.1 _ _ _)
  · exact iff_of_false id (fun h => (P.property.2.1 _ _ _).mp h (allLow P j i k))
end Extract

def cubeEquiv (n : ℕ) : CSTCPP n ≃ Core n where
  toFun := extract
  invFun := restore
  left_inv := recover
  right_inv C := by
    apply Core.ext
    funext i a b
    apply propext
    constructor
    · rintro ⟨u,v,rfl,rfl,h⟩
      exact h
    · intro h
      obtain ⟨ha,hb⟩ := C.bound h
      exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,rfl,rfl,h⟩

/- 以基本域中每个正方形截面的对角线长度记录边界。 -/
structure Profile (n : ℕ) where
  ht : ℕ → Fin n → ℕ
  stop : ∀ s i, i.val ≤ s → ht s i = 0
  mono : ∀ s, Monotone (ht s)
  step : ∀ s i, ht (s+1) i ≤ ht s i ∧ ht s i ≤ ht (s+1) i + 1

lemma Profile.ext {a b : Profile n} (h : a.ht = b.ht) : a = b := by
  cases a
  cases b
  cases h
  rfl

def reflect (C : Core n) : Core n where
  cell i a b := C.cell i b a
  bound h := (C.bound h).symm
  down hij hc hd h := C.down hij hd hc h

open scoped Classical in
noncomputable def diagLen (C : Core n) (s : ℕ) (i : Fin n) : ℕ :=
  Nat.find (show ∃ a, ¬C.cell i a (a+s) from
    ⟨i.val, fun h => (lt_irrefl _) (C.bound h).1⟩)

lemma diag_iff (C : Core n) (s a : ℕ) (i : Fin n) :
    a < diagLen C s i ↔ C.cell i a (a+s) := by
  classical
  unfold diagLen
  constructor
  · exact fun h => not_not.mp (Nat.find_min _ h)
  · intro h
    by_contra! hn
    exact Nat.find_spec (show ∃ a, ¬C.cell i a (a+s) from
      ⟨i.val, fun g => (lt_irrefl _) (C.bound g).1⟩)
      (C.down le_rfl hn (Nat.add_le_add_right hn s) h)

noncomputable def diagProf (C : Core n) : Profile n where
  ht := diagLen C
  stop s i hi := by
    by_contra! h
    have := (C.bound ((diag_iff C s 0 i).mp (by omega))).2
    omega
  mono s i j hij := by
    by_contra! hn
    have h := (diag_iff C s _ i).mp hn
    exact (lt_irrefl _) ((diag_iff C s _ j).mpr (C.down hij le_rfl le_rfl h))
  step s i := by
    constructor
    · by_contra! hn
      have h := (diag_iff C (s+1) _ i).mp hn
      exact (lt_irrefl _) ((diag_iff C s (diagLen C s i) i).mpr
        (C.down le_rfl le_rfl (by omega) h))
    · by_contra! hn
      have h := (diag_iff C s _ i).mp hn
      exact (lt_irrefl _) ((diag_iff C (s+1) (diagLen C (s+1) i) i).mpr
        (C.down le_rfl (by omega) (by omega) h))

abbrev Pair (n : ℕ) := {p : Profile n × Profile n // p.1.ht 0 = p.2.ht 0}

lemma eqByCuts {x y : ℕ} (h : ∀ a, a < x ↔ a < y) : x = y := by
  have := h x
  have := h y
  omega

noncomputable def measureCore (C : Core n) : Pair n :=
  ⟨(diagProf C, diagProf (reflect C)), by
    funext i
    apply eqByCuts
    intro a
    change a < diagLen C 0 i ↔ a < diagLen (reflect C) 0 i
    rw [diag_iff, diag_iff]
    simp [reflect]⟩

lemma slope (p : Profile n) (s t : ℕ) (i j : Fin n) (h : i ≤ j) :
    p.ht s i ≤ p.ht t j + (t-s) := by
  have h₁ : Antitone (fun r => p.ht r j) :=
    antitone_nat_of_succ_le (fun r => (p.step r j).1)
  have h₂ : Monotone (fun r => p.ht r j + r) := by
    apply monotone_nat_of_le_succ
    intro r
    have := (p.step r j).2
    omega
  have := p.mono s h
  rcases le_total s t with hst|hst
  · have e : p.ht s j + s ≤ p.ht t j + t := h₂ hst
    omega
  · have e : p.ht s j ≤ p.ht t j := h₁ hst
    omega

def unmeasure (p : Pair n) : Core n where
  cell i a b := if a ≤ b then a < p.val.1.ht (b-a) i else b < p.val.2.ht (a-b) i
  bound := by
    intro i a b h
    have h₁ := slope p.val.1 (b-a) i.val i i le_rfl
    have h₂ := slope p.val.2 (a-b) i.val i i le_rfl
    rw [p.val.1.stop _ _ le_rfl] at h₁
    rw [p.val.2.stop _ _ le_rfl] at h₂
    split at h <;> constructor <;> omega
  down := by
    intro i j a b c d hij hc hd h
    have e := congrFun p.property i
    have h₁ := slope p.val.1 (b-a) (d-c) i j hij
    have h₂ := slope p.val.2 (a-b) (c-d) i j hij
    have h₃ := slope p.val.1 (b-a) 0 i i le_rfl
    have h₄ := slope p.val.2 (a-b) 0 i i le_rfl
    have h₅ := slope p.val.1 0 (d-c) i j hij
    have h₆ := slope p.val.2 0 (c-d) i j hij
    split at h <;> split <;> omega

noncomputable def coreEquiv (n : ℕ) : Core n ≃ Pair n where
  toFun := measureCore
  invFun := unmeasure
  left_inv C := by
    apply Core.ext
    funext i a b
    apply propext
    simp only [unmeasure, measureCore, diagProf, diag_iff, reflect]
    split
    · rw [Nat.add_sub_of_le (by omega : a ≤ b)]
    · rw [Nat.add_sub_of_le (by omega : b ≤ a)]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Profile.ext <;> funext s i <;>
      apply eqByCuts <;> intro a
    · change a < diagLen (unmeasure p) s i ↔ a < p.val.1.ht s i
      rw [diag_iff]
      simp [unmeasure]
    · change a < diagLen (reflect (unmeasure p)) s i ↔ a < p.val.2.ht s i
      rw [diag_iff]
      simp only [reflect, unmeasure, Nat.add_sub_cancel_left]
      split
      · have hs : s = 0 := by omega
        simp [hs, p.property]
      · rfl

/- 每一条路径的左右两半分别编码两侧的截面。高度差为 0 或 1，
   偏移 i 后弱单调性等价于路径互不相交。 -/
def offset (h : Fin n → ℕ) (i : Fin n) := i.val + h i

lemma strict_offset (h : Fin n → ℕ) : StrictMono (offset h) ↔ Monotone h := by
  cases n with
  | zero => constructor <;> intro _ i <;> exact Fin.elim0 i
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ, Fin.monotone_iff_le_succ]
    apply forall_congr'
    intro i
    simp only [offset, Fin.val_castSucc, Fin.val_succ]
    omega

lemma readSteps (h : ℕ → Fin n → ℕ) (t : ℕ) (p : Half n t) (z : Fin n → ℕ)
    (e : ∀ (s : Fin t) i, h s.val i = h (s.val+1) i + (p s i).val) :
    endsAt t (offset (h t)) p z ↔ (∀ s < t, Monotone (h s)) ∧ offset (h 0) = z := by
  induction t with
  | zero => simp [endsAt]
  | succ t ih =>
    let q : Half n t := fun s => p s.castSucc
    have hq : ∀ (s : Fin t) i, h s.val i = h (s.val+1) i + (q s i).val :=
      fun s i => e s.castSucc i
    have a : advance (offset (h (t+1))) (p (Fin.last t)) = offset (h t) := by
      funext i
      have he : h t i = h (t+1) i + (p (Fin.last t) i).val := e (Fin.last t) i
      simp only [advance, offset, he, add_assoc]
    change StrictMono (advance (offset (h (t+1))) (p (Fin.last t))) ∧
      endsAt t (advance (offset (h (t+1))) (p (Fin.last t))) q z ↔ _
    rw [a, strict_offset, ih q hq]
    constructor
    · rintro ⟨hm,hm',hz⟩
      refine ⟨fun s hs => ?_, hz⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl|hlt
      · exact hm
      · exact hm' s hlt
    · rintro ⟨hm,hz⟩
      exact ⟨hm t (by omega), fun s hs => hm s (by omega), hz⟩

def heights (p : Half n n) (s : ℕ) (i : Fin n) :=
  ∑ r : Fin n, if s ≤ r.val then (p r i).val else 0

lemma heights_step (p : Half n n) (s : Fin n) (i : Fin n) :
    heights p s.val i = heights p (s.val+1) i + (p s i).val := by
  have eq (r : Fin n) : (if s.val ≤ r.val then (p r i).val else 0) =
      (if s.val+1 ≤ r.val then (p r i).val else 0) +
        (if r = s then (p s i).val else 0) := by
    by_cases h : r = s
    · subst r; simp
    · by_cases hs : s.val ≤ r.val
      · rw [if_neg h, if_pos hs, if_pos (by omega : s.val + 1 ≤ r.val), add_zero]
      · rw [if_neg h, if_neg hs, if_neg (by omega : ¬s.val + 1 ≤ r.val), add_zero]
  simp only [heights, eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

lemma heights_stop (p : Half n n) (s : ℕ) (i : Fin n) (h : i.val ≤ s) :
    heights p s i = 0 := by
  apply sum_eq_zero
  intro r _
  split
  next hr =>
    have : (p r i).val < 1 := lt_of_lt_of_eq (p r i).isLt (if_neg (by omega))
    omega
  next => rfl

lemma readAll (p : Half n n) (z : Fin n → ℕ) :
    endsAt n Fin.val p z ↔ (∀ s, Monotone (heights p s)) ∧ offset (heights p 0) = z := by
  have h : offset (heights p n) = Fin.val := by
    funext i
    simp [offset, heights_stop p n i i.isLt.le]
  have e := readSteps (heights p) n p z (heights_step p)
  rw [h] at e
  rw [e]
  refine and_congr_left' ?_
  constructor
  · intro g s
    by_cases hs : s < n
    · exact g s hs
    intro i j _
    rw [heights_stop _ _ _ (by omega : i.val ≤ s)]
    exact Nat.zero_le _
  · exact fun g s _ => g s

def makeHalf (h : Profile n) : Half n n := fun s i =>
  ⟨h.ht s i - h.ht (s.val+1) i, by
    have := h.step s i
    split
    · omega
    next hn =>
      rw [h.stop _ _ (by omega : i.val ≤ s.val)]
      omega⟩

lemma make_heights (h : Profile n) : heights (makeHalf h) = h.ht := by
  funext s i
  by_cases hs : n ≤ s
  · rw [h.stop s i (by omega), heights_stop _ _ _ (by omega)]
  have hdesc (r : ℕ) (hr : r ≤ n) :
      heights (makeHalf h) r i = h.ht r i := by
    induction hr using Nat.decreasingInduction with
    | self => rw [h.stop _ _ (by omega), heights_stop _ _ _ (by omega)]
    | of_succ r hr ih =>
      have e := heights_step (makeHalf h) ⟨r,hr⟩ i
      simp only [makeHalf] at e
      have := h.step r i
      omega
  exact hdesc s (by omega)

def decode (p : Half n n) (hm : ∀ s, Monotone (heights p s)) : Profile n where
  ht := heights p
  stop := heights_stop p
  mono := hm
  step s i := by
    by_cases h : s < n
    · have e : heights p s i = heights p (s+1) i + (p ⟨s,h⟩ i).val :=
        heights_step p ⟨s,h⟩ i
      have hlt := (p ⟨s,h⟩ i).isLt
      have hb : (p ⟨s,h⟩ i).val < 2 :=
        lt_of_lt_of_le hlt (by split <;> omega)
      omega
    · rw [heights_stop p s i (by omega), heights_stop p (s+1) i (by omega)]
      omega

lemma heights_inj {p q : Half n n} (h : heights p = heights q) : p = q := by
  funext s i
  apply Fin.ext
  have e := heights_step p s i
  rw [h] at e
  have := heights_step q s i
  omega

def encode (p : Pair n) : Paths n := by
  refine ⟨(makeHalf p.val.1, makeHalf p.val.2), offset (p.val.1.ht 0), ?_, ?_⟩
  · rw [readAll, make_heights]
    exact ⟨p.val.1.mono, rfl⟩
  · rw [readAll, make_heights, p.property]
    exact ⟨p.val.2.mono, rfl⟩

lemma encode_bij (n : ℕ) : Function.Bijective (encode (n := n)) := by
  constructor
  · intro p q h
    have e : (makeHalf p.val.1, makeHalf p.val.2) =
        (makeHalf q.val.1, makeHalf q.val.2) := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · apply Profile.ext
      rw [← make_heights p.val.1, ← make_heights q.val.1, (Prod.mk.inj e).1]
    · apply Profile.ext
      rw [← make_heights p.val.2, ← make_heights q.val.2, (Prod.mk.inj e).2]
  · intro p
    obtain ⟨z, h, g⟩ := p.property
    rw [readAll] at h g
    have eq : heights p.val.1 0 = heights p.val.2 0 := by
      funext i
      exact Nat.add_left_cancel (congrFun (h.2.trans g.2.symm) i)
    refine ⟨⟨(decode p.val.1 h.1, decode p.val.2 g.1), eq⟩, ?_⟩
    apply Subtype.ext
    change (makeHalf (decode p.val.1 h.1), makeHalf (decode p.val.2 g.1)) = p.val
    apply Prod.ext <;> apply heights_inj
    · exact make_heights (decode p.val.1 h.1)
    · exact make_heights (decode p.val.2 g.1)

noncomputable def pathEquiv (n : ℕ) : CSTCPP n ≃ Paths n :=
  (cubeEquiv n).trans ((coreEquiv n).trans (Equiv.ofBijective encode (encode_bij n)))

end TernaryPaths

theorem OMA.solution : type_of% @OMA.S_mo_380253_c2.main := by
  intro n
  rw [TernaryPaths.hankel, TernaryPaths.countK, Nat.card_congr (TernaryPaths.pathEquiv n)]
