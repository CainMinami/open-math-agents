import OMAStatements.S_oeis_a182372_c2

open Finset Polynomial OMA.S_oeis_a182372_c2

namespace Arndt
noncomputable section

/- 对长度为 k 的最小分拆赋权 f k。每步可以跳过一个取值
（全部 k 项加一），也可以取当前最小值（长度增加一）。
这个变换相当于用 Gaussian 二项式作系数求和。 -/
def step (f : ℕ → ℕ[X]) (k : ℕ) : ℕ[X] := X ^ k * f k + f (k+1)

def scan : ℕ → (ℕ → ℕ[X]) → ℕ[X]
  | 0, f => f 0
  | m+1, f => scan m (step f)

theorem scan_add (m : ℕ) (f g : ℕ → ℕ[X]) :
    scan m (fun k => f k + g k) = scan m f + scan m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [scan, ← ih]
    congr 1
    funext k
    simp only [step]
    ring

theorem scan_mul (m : ℕ) (a : ℕ[X]) (f : ℕ → ℕ[X]) :
    scan m (fun k => a * f k) = a * scan m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [scan, scan, ← ih]
    congr 1
    funext k
    simp only [step]
    ring

/-- 从另一端分解得到第二种 Pascal 递推。 -/
theorem scan_next (m : ℕ) (f g : ℕ → ℕ[X]) (h : ∀ k, f (k+1) = X^k * g k) :
    scan (m+1) f = scan m f + X^m * scan m g := by
  induction m generalizing f g with
  | zero => simp [scan, step, h 0]
  | succ m ih =>
    have hs : ∀ k, step f (k+1) = X^k * (X * step g k) := by
      intro k
      unfold step
      rw [h (k+1), h k, pow_succ]
      ring
    change scan (m+1) (step f) = scan m (step f) + X^(m+1) * scan m (step g)
    rw [ih _ (fun k => X * step g k) hs, scan_mul, pow_succ, mul_assoc]

/-- 长度固定时，以每一步恰好取下界的分拆之和为指数。 -/
def weight (t : Bool) (b : ℕ) : ℕ → ℕ[X]
  | 0 => 1
  | k+1 => X^b * weight (!t) (if t then b+1 else b) k

theorem raise_bound (t : Bool) (b k : ℕ) :
    weight t (b+1) k = X^k * weight t b k := by
  induction k generalizing t b with
  | zero => simp [weight]
  | succ k ih =>
    cases t <;> simp only [weight, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pow_succ]
    · rw [ih true b]
      ring
    · rw [ih false (b+1)]
      ring

def A (k : ℕ) := weight false 1 k + weight true 1 k
def B (k : ℕ) := weight true 0 k + weight false 1 k
def Caux (k : ℕ) := weight false 0 k + X * weight true 0 k

theorem nextA (m : ℕ) :
    scan (m+1) A = scan m A + X^(m+1) * scan m B := by
  have h : ∀ k, A (k+1) = X^k * (X * B k) := by
    intro k
    simp only [A, B, weight, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [raise_bound true 0 k, raise_bound false 1 k]
    ring
  rw [scan_next m A (fun k => X * B k) h, scan_mul, pow_succ, mul_assoc]

theorem nextB (m : ℕ) :
    scan (m+1) B = scan m B + X^m * scan m Caux := by
  apply scan_next
  intro k
  simp only [B, Caux, weight, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [raise_bound false 0 k, raise_bound true 0 k]
  ring

theorem nextC (m : ℕ) :
    scan (m+1) Caux = scan m B + X * scan m A := by
  rw [scan, ← scan_mul, ← scan_add]
  congr 1
  funext k
  simp only [step, Caux, A, B, weight, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [raise_bound false 0 k, raise_bound true 0 k]
  ring

/- S m 枚举 [0,m) 的子集。U m 也枚举这些子集，但计算贡献时
把 m 视为已选的右邻居，暂不计 m 本身。 -/
def exposed (m : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, if 0 < i ∧ i - 1 ∈ s ∧ i + 1 ∈ insert m s then 0 else i

def S (m : ℕ) : ℕ[X] := ∑ s ∈ (range m).powerset, X ^ perimeter s
def U (m : ℕ) : ℕ[X] := ∑ s ∈ (range m).powerset, X ^ exposed m s

theorem below {m : ℕ} {s : Finset ℕ} (hs : s ∈ (range m).powerset)
    {i : ℕ} (hi : i ∈ s) : i < m :=
  mem_range.mp (mem_powerset.mp hs hi)

theorem gap {m : ℕ} {s : Finset ℕ} (hs : s ∈ (range m).powerset) :
    exposed (m+1) s = perimeter s := by
  unfold exposed perimeter
  refine sum_congr rfl fun i hi => ?_
  have h := below hs hi
  simp [ne_of_lt h]

theorem include_top {m : ℕ} {s : Finset ℕ} (hs : s ∈ (range m).powerset) :
    perimeter (insert m s) = m + exposed m s := by
  have h₁ : m ∉ s := fun h => lt_irrefl _ (below hs h)
  have h₂ : m+1 ∉ s := fun h => by have := below hs h; omega
  unfold perimeter exposed
  rw [sum_insert h₁]
  congr 1
  · simp [h₂]
  · refine sum_congr rfl fun i hi => ?_
    have h := below hs hi
    simp [show i-1 ≠ m by omega]

theorem include_adjacent {m : ℕ} {s : Finset ℕ} (hs : s ∈ (range m).powerset) :
    exposed (m+1) (insert m s) =
      (if 0 < m ∧ m-1 ∈ s then 0 else m) + exposed m s := by
  have h₁ : m ∉ s := fun h => lt_irrefl _ (below hs h)
  unfold exposed
  rw [sum_insert h₁]
  congr 1
  · cases m with
    | zero => simp
    | succ m => simp
  · refine sum_congr rfl fun i hi => ?_
    have h := below hs hi
    simp [show i-1 ≠ m by omega, ne_of_lt h]

theorem nextS (m : ℕ) : S (m+1) = S m + X^m * U m := by
  unfold S U
  rw [range_add_one, sum_powerset_insert (notMem_range_self), mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [include_top hs, pow_add]

theorem splitU (m : ℕ) : U (m+1) = S m +
    ∑ s ∈ (range m).powerset, (X : ℕ[X]) ^ exposed (m+1) (insert m s) := by
  unfold U S
  rw [range_add_one, sum_powerset_insert (notMem_range_self)]
  congr 1
  exact sum_congr rfl fun s hs => by rw [gap hs]

/-- 对最后两个位置分类。相邻时，新加入的中间点不再贡献周长。 -/
theorem nextU (m : ℕ) :
    U (m+2) = U (m+1) + X^m * (U m + X * S m) := by
  let R := ∑ s ∈ (range m).powerset, (X : ℕ[X]) ^ exposed (m+1) (insert m s)
  have h : U (m+2) = S (m+1) + (X^(m+1) * S m + R) := by
    rw [splitU (m+1)]
    congr 1
    rw [range_add_one, sum_powerset_insert (notMem_range_self)]
    unfold R S
    rw [mul_sum]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hs' : s ∈ (range (m+1)).powerset :=
        mem_powerset.mpr ((mem_powerset.mp hs).trans (range_mono (Nat.le_succ m)))
      have hm : m ∉ s := fun h => lt_irrefl _ (below hs h)
      rw [include_adjacent hs', gap hs]
      simp [hm, pow_add]
    · refine sum_congr rfl fun s hs => ?_
      have hs' : insert m s ∈ (range (m+1)).powerset := by
        rw [mem_powerset, range_add_one]
        exact insert_subset_insert m (mem_powerset.mp hs)
      rw [include_adjacent hs']
      simp
  rw [h, nextS, splitU m, pow_succ]
  unfold R
  ring

theorem simultaneous (m : ℕ) :
    scan m A = S (m+1) ∧ scan m B = U (m+1) ∧ scan m Caux = U m + X * S m := by
  induction m with
  | zero =>
    rw [nextS, splitU]
    simp [scan, A, B, Caux, weight, U, S, exposed, perimeter]
  | succ m ih =>
    rw [nextA, nextB, nextC, ih.1, ih.2.1, ih.2.2, nextS (m+1), nextU]
    exact ⟨rfl, rfl, rfl⟩

/- 每一步或者跳过下界 b，或者取出一个 b。递归深度 m 足以覆盖
所有和小于 m+b 的合法分拆，并且两支的首项不同。 -/
def lists : ℕ → Bool → ℕ → Finset (List ℕ)
  | 0, _, _ => {[]}
  | m+1, t, b => lists m t (b+1) ∪
      (lists m (!t) (if t then b+1 else b)).image (List.cons b)

theorem sound (m : ℕ) (t : Bool) (b : ℕ) (xs : List ℕ)
    (h : xs ∈ lists m t b) : alternating t b xs := by
  induction m generalizing t b xs with
  | zero =>
    simp only [lists, mem_singleton] at h
    subst xs
    simp [alternating]
  | succ m ih =>
    rw [lists, mem_union, mem_image] at h
    rcases h with h | ⟨ys, hy, rfl⟩
    · have hh := ih _ _ _ h
      cases xs with
      | nil => simp [alternating]
      | cons x xs =>
        rw [alternating] at hh ⊢
        exact ⟨Nat.le_of_succ_le hh.1, hh.2⟩
    · rw [alternating]
      exact ⟨le_rfl, ih _ _ _ hy⟩

theorem complete (m : ℕ) (t : Bool) (b : ℕ) (xs : List ℕ)
    (hb : 0 < b) (ha : alternating t b xs) (hs : xs.sum < m + b) :
    xs ∈ lists m t b := by
  induction m generalizing t b xs with
  | zero =>
    cases xs with
    | nil => simp [lists]
    | cons x xs =>
      rw [alternating] at ha
      rw [List.sum_cons] at hs
      omega
  | succ m ih =>
    rw [lists, mem_union]
    cases xs with
    | nil =>
      left
      exact ih _ _ _ (by omega) (by simp [alternating]) (by simp)
    | cons x xs =>
      rw [alternating] at ha
      rw [List.sum_cons] at hs
      by_cases hx : b = x
      · subst x
        right
        apply mem_image_of_mem
        exact ih _ _ _ (by split <;> omega) ha.2 (by split <;> omega)
      · left
        apply ih _ _ _ (by omega)
        · rw [alternating]
          exact ⟨by omega, ha.2⟩
        · rw [List.sum_cons]
          omega

theorem list_poly (m : ℕ) (t : Bool) (b : ℕ) :
    ∑ xs ∈ lists m t b, (X : ℕ[X]) ^ xs.sum = scan m (weight t b) := by
  induction m generalizing t b with
  | zero => simp [lists, scan, weight]
  | succ m ih =>
    have hd : Disjoint (lists m t (b+1))
        ((lists m (!t) (if t then b+1 else b)).image (List.cons b)) := by
      rw [disjoint_left]
      intro xs hx hy
      obtain ⟨ys, _, rfl⟩ := mem_image.mp hy
      have h := sound _ _ _ _ hx
      rw [alternating] at h
      omega
    rw [lists, sum_union hd, sum_image (by
      intro xs _ ys _ he
      exact (List.cons.inj he).2)]
    simp only [List.sum_cons, pow_add, ← mul_sum, ih]
    rw [scan, ← scan_mul, ← scan_add]
    congr 1
    funext k
    rw [step, weight, raise_bound]

theorem count_coeff {α : Type} (s : Finset α) (f : α → ℕ) (n : ℕ) :
    (∑ x ∈ s, (X : ℕ[X]) ^ f x).coeff n = (s.filter fun x => f x = n).card := by
  rw [Polynomial.finsetSum_coeff, card_filter]
  simp only [coeff_X_pow, eq_comm]

theorem part_coeff (t : Bool) (n : ℕ) :
    (scan n (weight t 1)).coeff n = partitions t n := by
  have h : {xs : List ℕ | alternating t 1 xs ∧ xs.sum = n} =
      (↑((lists n t 1).filter fun xs => xs.sum = n) : Set (List ℕ)) := by
    ext xs
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter]
    exact ⟨fun ⟨ha, hs⟩ => ⟨complete _ _ _ _ (by decide) ha (by omega), hs⟩,
      fun ⟨hm, hs⟩ => ⟨sound _ _ _ _ hm, hs⟩⟩
  unfold partitions
  rw [h, Set.ncard_coe_finset, ← list_poly, count_coeff]

/-- 非空集合的最大元素一定计入周长。 -/
theorem bounded (s : Finset ℕ) : s ⊆ range (perimeter s + 1) := by
  intro i hi
  have hn : s.Nonempty := ⟨i, hi⟩
  let a := s.max' hn
  have ha : a ∈ s := max'_mem s hn
  have hnext : a+1 ∉ s := by
    intro hx
    have : a+1 ≤ a := le_max' s _ hx
    omega
  have hle : a ≤ perimeter s := by
    unfold perimeter
    have h := single_le_sum (f := fun j : ℕ =>
      if 0 < j ∧ j - 1 ∈ s ∧ j + 1 ∈ s then 0 else j)
      (fun _ _ => Nat.zero_le _) ha
    simpa only [hnext, and_false, ↓reduceIte] using h
  rw [mem_range]
  exact Nat.lt_succ_of_le ((le_max' s i hi).trans hle)

theorem set_coeff (n : ℕ) :
    (S (n+1)).coeff n = {s : Finset ℕ | perimeter s = n}.ncard := by
  have h : {s : Finset ℕ | perimeter s = n} =
      (↑((range (n+1)).powerset.filter fun s => perimeter s = n) : Set (Finset ℕ)) := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_powerset]
    exact ⟨fun he => ⟨he ▸ bounded s, he⟩, And.right⟩
  unfold S
  rw [h, Set.ncard_coe_finset, count_coeff]

end
end Arndt

open Arndt in
theorem OMA.solution : type_of% @OMA.S_oeis_a182372_c2.main := by
  intro n
  rw [← set_coeff, ← (simultaneous n).1]
  unfold A
  rw [scan_add, coeff_add, part_coeff, part_coeff]
