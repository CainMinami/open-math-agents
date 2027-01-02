import OMAStatements.S_oeis_a341379_c2

open OMA.S_oeis_a341379_c2

namespace A341379

/- D(k) = A' A^k 在两个剩余类环中的候选系数。第 0 行给出 a(n+1)。
下文先证明每张表对所有 k、n 满足原递推，再用三角性识别其系数。 -/
def d₂ (k n : ℕ) : ZMod 2 :=
  if k % 2 = 0 then
    if n = 1 ∨ n % 4 = 0 ∨ n % 4 = 3 then 1 else 0
  else
    if n = 0 ∨ n % 4 = 2 ∨ (n ≠ 1 ∧ n % 4 = 1) then 1 else 0

def d₃ (k n : ℕ) : ZMod 3 :=
  if k % 3 = 0 then
    if n % 6 = 4 then 2 else 1
  else if k % 3 = 1 then
    if n = 1 ∨ n % 6 ≥ 3 then 2 else 1
  else
    if n = 0 ∨ (n ≠ 1 ∧ n % 3 = 1) then 1 else 0

/- 在特征 p 下，沿 Pascal 递推走 p 步后，中间的混合项全部抵消。
这样可以把两个坐标各自的周期传给对角和。 -/
def Cyc {R : Type} (b t : ℕ) (f : ℕ → R) : Prop :=
  ∀ n, f (n+b+t) = f (n+b)

def ClosedDiag (R : Type) [Add R] (b t : ℕ) : Prop :=
  ∀ f : ℕ → ℕ → R, (∀ j, Cyc b t (fun i => f i j)) →
    (∀ i, Cyc b t (f i)) → Cyc b t (fun n => diag f n 0 0)

theorem closed_of_steps {R : Type} [Add R] {b t : ℕ}
    (hb : ∀ (f : ℕ → ℕ → R) i j, diag f b i j = f (i+b) j + f i (j+b))
    (hbt : ∀ (f : ℕ → ℕ → R) i j, diag f (b+t) i j = f (i+b+t) j + f i (j+b+t)) :
    ClosedDiag R b t := by
  intro f hi hj n
  suffices h : ∀ i j, diag f (n+b+t) i j = diag f (n+b) i j from h 0 0
  induction n with
  | zero =>
    intro i j
    rw [Nat.zero_add, hbt, hb, show f (i+b+t) j = f (i+b) j from hi j i,
      show f i (j+b+t) = f i (j+b) from hj i j]
  | succ n ih =>
    intro i j
    rw [Nat.succ_add, Nat.succ_add, diag, diag, ih, ih]

theorem step₂ (f : ℕ → ℕ → ZMod 2) (n i j : ℕ) :
    diag f (n+2) i j = diag f n (i+2) j + diag f n i (j+2) := by
  change diag f (n+1+1) i j = _
  rw [diag, diag, diag]
  exact (show ∀ a b c : ZMod 2, (a+b)+(b+c) = a+c by decide) _ _ _

theorem step₄ (f : ℕ → ℕ → ZMod 2) (n i j : ℕ) :
    diag f (n+4) i j = diag f n (i+4) j + diag f n i (j+4) := by
  change diag f (n+2+2) i j = _
  rw [step₂, step₂, step₂]
  exact (show ∀ a b c : ZMod 2, (a+b)+(b+c) = a+c by decide) _ _ _

theorem closed₂ : ClosedDiag (ZMod 2) 4 4 := by
  apply closed_of_steps
  · exact fun f i j => step₄ f 0 i j
  · intro f i j
    change diag f (0+4+4) i j = _
    rw [step₄, step₄, step₄]
    exact (show ∀ a b c : ZMod 2, (a+b)+(b+c) = a+c by decide) _ _ _

theorem step₃ (f : ℕ → ℕ → ZMod 3) (n i j : ℕ) :
    diag f (n+3) i j = diag f n (i+3) j + diag f n i (j+3) := by
  change diag f (n+1+1+1) i j = _
  rw [diag, diag, diag, diag, diag, diag]
  exact (show ∀ a b c d : ZMod 3, ((a+b)+(b+c))+((b+c)+(c+d)) = a+d by decide) _ _ _ _

theorem closed₃ : ClosedDiag (ZMod 3) 3 6 := by
  apply closed_of_steps
  · exact fun f i j => step₃ f 0 i j
  · intro f i j
    change diag f (0+3+3+3) i j = _
    rw [step₃, step₃, step₃, step₃, step₃, step₃, step₃ f 0 i (j+3+3)]
    exact (show ∀ a b c d : ZMod 3, ((a+b)+(b+c))+((b+c)+(c+d)) = a+d by decide) _ _ _ _

theorem cyc_eq {R : Type} {b t : ℕ} {f g : ℕ → R} (ht : 0 < t)
    (hf : Cyc b t f) (hg : Cyc b t g) (h : ∀ n : Fin (b+t), f n = g n) (n : ℕ) :
    f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < b+t
    · exact h ⟨n, hn⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m+b+t := ⟨n-(b+t), by omega⟩
    rw [hf, hg, ih (m+b) (by omega)]

theorem triple_cyc {R : Type} [Add R] {b t : ℕ} (hc : ClosedDiag R b t)
    (f : ℕ → ℕ → ℕ → R)
    (hi : ∀ j r, Cyc b t (fun i => f i j r))
    (hj : ∀ i r, Cyc b t (fun j => f i j r))
    (hr : ∀ i j, Cyc b t (f i j)) :
    Cyc b t (triple f) := by
  apply hc (fun m r => diag (fun i j => f i j r) m 0 0)
  · intro r
    exact hc _ (fun j => hi j r) (fun i => hj i r)
  · intro m n
    change diag (fun i j => f i j (n+b+t)) m 0 0 = diag (fun i j => f i j (n+b)) m 0 0
    rw [show (fun i j => f i j (n+b+t)) = (fun i j => f i j (n+b)) from
      funext fun i => funext fun j => hr i j n]

def Shift {R : Type} (p : ℕ) (f : ℕ → R) : Prop := ∀ k, f (k+p) = f k

theorem Shift.mul {R : Type} {p : ℕ} {f : ℕ → R} (h : Shift p f) (k m : ℕ) :
    f (k+p*m) = f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

section Period
variable {p b t : ℕ} {D : ℕ → ℕ → ZMod p}

theorem pos_shift (hk : Shift p D) : Shift p (positive D) := by
  intro k
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [positive, positive, Nat.cast_add, ZMod.natCast_self, add_zero]
    cases k with
    | zero => simp
    | succ k =>
      rw [show k+1+p-1 = k+p by omega, hk, Nat.add_sub_cancel]

theorem pow_shift (hk : Shift p D) : Shift p (powerCoeff D) := by
  intro k
  funext n
  simp only [powerCoeff, pos_shift hk k]

theorem tail_shift (hk : Shift p D) : Shift p (tailProd D) := by
  intro k
  funext n
  simp only [tailProd, pos_shift hk k]

theorem row_cyc (hr : ∀ k, Cyc b t (D k)) (k : ℕ) : Cyc (b+1) t (D k) := by
  intro n
  rw [show n+(b+1) = (n+1)+b by omega, hr]

theorem pos_cyc (hr : ∀ k, Cyc b t (D k)) (k : ℕ) : Cyc (b+1) t (positive D k) := by
  intro n
  rw [← Nat.add_assoc n b 1, show n+b+1+t = n+b+t+1 by omega, positive, positive, hr]

theorem pow_cyc (hr : ∀ k, Cyc b t (D k)) (k : ℕ) : Cyc (b+1) t (powerCoeff D k) := by
  intro n
  simp only [powerCoeff, if_neg (show n+(b+1)+t ≠ 0 by omega),
    if_neg (show n+(b+1) ≠ 0 by omega), pos_cyc hr k n]

theorem tail_cyc (hc : ClosedDiag (ZMod p) (b+1) t) (hr : ∀ k, Cyc b t (D k))
    (k : ℕ) : Cyc (b+1) t (tailProd D k) := by
  apply hc (fun i j => D 0 i * positive D k j)
  · intro j n
    exact congrArg (· * positive D k j) (row_cyc hr 0 n)
  · intro i n
    exact congrArg (D 0 i * ·) (pos_cyc hr k n)

theorem rhs_cyc (hc : ClosedDiag (ZMod p) (b+1) t) (hb : 2 ≤ b) (ht : t = 2*p)
    (hk : Shift p D) (hr : ∀ k, Cyc b t (D k)) :
    Cyc (b+1) t (rhs D) := by
  have h₁ : Cyc (b+1) t (triple (fun i j r => powerCoeff D ((i+1)*j) r)) := by
    apply triple_cyc hc
    · intro j r n
      dsimp only
      rw [show (n+(b+1)+t+1)*j = (n+(b+1)+1)*j + p*(2*j) by rw [ht]; ring,
        (pow_shift hk).mul]
    · intro i r n
      dsimp only
      rw [show (i+1)*(n+(b+1)+t) = (i+1)*(n+(b+1)) + p*(2*(i+1)) by rw [ht]; ring,
        (pow_shift hk).mul]
    · exact fun i j => pow_cyc hr _
  have h₂ : Cyc (b+1) t (triple (fun i j r => D (i*j+i+j) r)) := by
    apply triple_cyc hc
    · intro j r n
      dsimp only
      rw [show (n+(b+1)+t)*j+(n+(b+1)+t)+j =
          (n+(b+1))*j+(n+(b+1))+j + p*(2*(j+1)) by rw [ht]; ring, hk.mul]
    · intro i r n
      dsimp only
      rw [show i*(n+(b+1)+t)+i+(n+(b+1)+t) =
          i*(n+(b+1))+i+(n+(b+1)) + p*(2*(i+1)) by rw [ht]; ring, hk.mul]
    · exact fun i j => row_cyc hr _
  have h₃ := hc (fun h m => if h = 2 then triple (fun i j r => D (i*j+i+j) r) m else 0)
  have hh : ∀ m, Cyc (b+1) t (fun h => if h = 2 then
      triple (fun i j r => D (i*j+i+j) r) m else 0) := by
    intro m n
    simp only [if_neg (show n+(b+1)+t ≠ 2 by omega), if_neg (show n+(b+1) ≠ 2 by omega)]
  have hm : ∀ h : ℕ, Cyc (b+1) t (fun m => if h = 2 then
      triple (fun i j r => D (i*j+i+j) r) m else 0) := by
    intro h n
    simp only [h₂ n]
  intro n
  exact congrArg₂ (· + ·) (h₁ n) (h₃ hh hm n)

def Satisfies {R : Type} [CommRing R] (F : ℕ → ℕ → R) : Prop :=
  ∀ k n, F k n = rhs F n - tailProd F 1 n + tailProd F k n

/- 分别检验 B = D(1) 和 T(k) + D(0) = D(k)。
指数 k 只须检查模 p 的代表元，次数 n 只须检查周期开始前的项及一个完整周期。 -/
theorem periodic_check (hp : 0 < p) (hb : 2 ≤ b) (ht : t = 2*p)
    (hc : ClosedDiag (ZMod p) (b+1) t)
    (hk : Shift p D) (hr : ∀ k, Cyc b t (D k))
    (h₁ : ∀ n : Fin (b+1+t), rhs D n = D 1 n)
    (h₂ : ∀ k : Fin p, ∀ n : Fin (b+1+t), tailProd D k n + D 0 n = D k n) :
    Satisfies D := by
  have hpos : 0 < t := by omega
  have hB := cyc_eq hpos (rhs_cyc hc hb ht hk hr) (row_cyc hr 1) h₁
  have hT (k n : ℕ) : tailProd D k n + D 0 n = D k n := by
    have hsmall (s : Fin p) : tailProd D s n + D 0 n = D s n := by
      apply cyc_eq (f := fun m => tailProd D s m + D 0 m) hpos _ (row_cyc hr s) (h₂ s) n
      intro m
      exact congrArg₂ (· + ·) (tail_cyc hc hr s m) (row_cyc hr 0 m)
    rw [← Nat.mod_add_div k p, (tail_shift hk).mul, hk.mul]
    exact hsmall ⟨k%p, Nat.mod_lt _ hp⟩
  intro k n
  rw [hB n, ← hT 1 n, ← hT k n]
  abel

end Period

theorem good₂ : Satisfies d₂ := by
  apply periodic_check (p := 2) (b := 3) (t := 4) (by decide) (by decide) rfl closed₂
  · intro k
    funext n
    simp only [d₂, show (k+2)%2 = k%2 by omega]
  · intro k n
    simp only [d₂, Ne, show (n+3+4)%4 = (n+3)%4 by omega, show n+3+4 ≠ 0 by omega,
      show n+3 ≠ 0 by omega, show n+3+4 ≠ 1 by omega, show n+3 ≠ 1 by omega]
  · decide +kernel
  · decide +kernel

theorem good₃ : Satisfies d₃ := by
  apply periodic_check (p := 3) (b := 2) (t := 6) (by decide) (by decide) rfl closed₃
  · intro k
    funext n
    simp only [d₃, show (k+3)%3 = k%3 by omega]
  · intro k n
    simp only [d₃, Ne, show (n+2+6)%6 = (n+2)%6 by omega, show (n+2+6)%3 = (n+2)%3 by omega,
      show n+2+6 ≠ 0 by omega, show n+2 ≠ 0 by omega,
      show n+2+6 ≠ 1 by omega, show n+2 ≠ 1 by omega]
  · decide +kernel
  · decide +kernel

/- 递推的三角性。T(k) 中 A^k - 1 的常数项为零，B 的第一项用到
A^k 的正次系数时只依赖低一次的 D，第二项带有 x^[2] 因子。 -/
section Cast
variable {p : ℕ}

theorem diag_cast (f : ℕ → ℕ → ℤ) (g : ℕ → ℕ → ZMod p) (n i j : ℕ)
    (h : ∀ x y, x+y = n+i+j → (f x y : ZMod p) = g x y) :
    ((diag f n i j : ℤ) : ZMod p) = diag g n i j := by
  induction n generalizing i j with
  | zero => exact h i j (by omega)
  | succ n ih =>
    rw [diag, diag, Int.cast_add, ih (i+1) j, ih i (j+1)]
    all_goals
      intro x y hxy
      exact h x y (by omega)

theorem triple_cast (f : ℕ → ℕ → ℕ → ℤ) (g : ℕ → ℕ → ℕ → ZMod p) (n : ℕ)
    (h : ∀ i j r, i+j+r = n → (f i j r : ZMod p) = g i j r) :
    ((triple f n : ℤ) : ZMod p) = triple g n := by
  unfold triple
  apply diag_cast
  intro m r hmr
  apply diag_cast
  intro i j hij
  exact h i j r (by omega)

variable {F : ℕ → ℕ → ℤ} {D : ℕ → ℕ → ZMod p} {n : ℕ}

theorem tail_cast (h : ∀ k r, r < n → (F k r : ZMod p) = D k r) (k : ℕ) :
    ((tailProd F k n : ℤ) : ZMod p) = tailProd D k n := by
  unfold tailProd
  apply diag_cast
  intro i j hij
  cases j with
  | zero => simp [positive]
  | succ j =>
    simp only [positive, Int.cast_mul, Int.cast_natCast, h 0 i (by omega), h (k-1) j (by omega)]

theorem rhs_cast (h : ∀ k r, r < n → (F k r : ZMod p) = D k r) :
    ((rhs F n : ℤ) : ZMod p) = rhs D n := by
  unfold rhs
  rw [Int.cast_add]
  apply congrArg₂ (· + ·)
  · apply triple_cast
    intro i j r hijr
    cases r with
    | zero => simp [powerCoeff]
    | succ r =>
      simp only [powerCoeff, Nat.succ_ne_zero, ↓reduceIte, positive, Int.cast_mul,
        Int.cast_natCast, h _ r (by omega)]
  · apply diag_cast
    intro i m him
    by_cases hi : i = 2
    · rw [if_pos hi, if_pos hi]
      apply triple_cast
      intro x y r hxyr
      exact h _ _ (by omega)
    · simp [hi]

theorem iterate_cast (hd : Satisfies D) (t k n : ℕ) (hn : n < t) :
    (iterateD t k n : ZMod p) = D k n := by
  induction t generalizing k n with
  | zero => omega
  | succ t ih =>
    have h (l r : ℕ) (hr : r < n) : (iterateD t l r : ZMod p) = D l r :=
      ih l r (by omega)
    rw [iterateD, Int.cast_add, Int.cast_sub, rhs_cast h, tail_cast h, tail_cast h, ← hd]

theorem a_cast (hd : Satisfies D) (n : ℕ) : (a (n+1) : ZMod p) = D 0 n :=
  iterate_cast hd (n+1) 0 n (by omega)

end Cast

end A341379

open A341379

theorem OMA.solution : type_of% @OMA.S_oeis_a341379_c2.main := by
  constructor
  · intro n hn
    refine ⟨ZMod.intCast_eq_one_iff_odd.mp ?_, ZMod.intCast_eq_one_iff_odd.mp ?_,
      ZMod.intCast_eq_zero_iff_even.mp ?_, ZMod.intCast_eq_zero_iff_even.mp ?_⟩
    · rw [show 4*n = 4*n-1+1 by omega, a_cast good₂]
      simp [d₂, show (4*n-1)%4 = 3 by omega]
    · rw [a_cast good₂]
      simp [d₂]
    · rw [show 4*n+2 = 4*n+1+1 by omega, a_cast good₂]
      simp [d₂, show (4*n+1)%4 = 1 by omega, show n ≠ 0 by omega]
    · rw [show 4*n+3 = 4*n+2+1 by omega, a_cast good₂]
      simp [d₂, show (4*n+2)%4 = 2 by omega, show 4*n+2 ≠ 1 by omega]
  · intro n
    apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 3).mpr
    cases n with
    | zero => norm_num [a]
    | succ n =>
      rw [a_cast good₃]
      change (if n % 6 = 4 then (2 : ZMod 3) else 1) ≠ 0
      split_ifs <;> decide
