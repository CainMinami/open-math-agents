import OMAStatements.S_oeis_a379104_c2

/-!
# Fibonacci 与 Lucas 前缀的初等对称函数

公共递推的构造沿用父题 proofs/oeis-a379104.lean 的矩阵证明。
状态向量的第 r 层是 e_{k-r}(n) 乘以 u(n), u(n+1) 的 r 次单项式。
转移矩阵与初值无关，故 Cayley–Hamilton 定理给出公共整系数递推。

下界在 Sharp 中独立证明。将 u(n) 写成 A p^n + B q^n，令 F(k,x)
为系数 x^n e_k(n) 的形式幂级数。逐次应用 step 后，可能的分母因子
为 1-tX，其中 t = p^i q^j 且 i+j ≤ k。由于 p²q² = 1，同一因子
可能反复出现。我们证明两列中每个因子都达到所需重数，再将重数求和。
-/

namespace A379104Proof

open scoped BigOperators Polynomial
open Finset Polynomial Matrix OMA.S_oeis_a379104_c2

private theorem elementary_zero (u : ℕ → ℤ) (n : ℕ) : elementary u 0 n = 1 := by
  simp [elementary, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]

private theorem elementary_succ (u : ℕ → ℤ) (j n : ℕ) :
    elementary u (j + 1) (n + 1) = elementary u (j + 1) n + u n * elementary u j n := by
  simp only [elementary, prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc,
    coeff_mul_X, coeff_mul_C, mul_comm (u n)]

private abbrev Index (k : ℕ) := Σ r : Fin (k + 1), Fin (r.val + 1)

private noncomputable def state (u : ℕ → ℤ) (k n : ℕ) (v : Index k) : ℤ :=
  elementary u (k - v.1.val) n * u n ^ v.2.val * u (n + 1) ^ (v.1.val - v.2.val)

private def T (k : ℕ) : Matrix (Index k) (Index k) ℤ := fun v w =>
  (if w.1 = v.1 then ((v.1.val - v.2.val).choose w.2.val : ℤ) else 0) +
    (if w.1.val = v.1.val + 1 ∧ 0 < w.2.val then
      ((v.1.val - v.2.val).choose (w.2.val - 1) : ℤ) else 0)

private theorem binomial_sum (x y : ℤ) {r i : ℕ} (hi : i ≤ r) :
    (∑ j ∈ range (r + 1), ((r - i).choose j : ℤ) * x ^ j * y ^ (r - j)) =
      y ^ i * (x + y) ^ (r - i) := by
  rw [add_pow, mul_sum]
  rw [← sum_subset (range_mono (show r - i + 1 ≤ r + 1 by omega))]
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show r - j = i + (r - i - j) by omega, pow_add]
    ring
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega)]
    simp

private theorem binomial_succ_sum (x y : ℤ) {r i : ℕ} (hi : i ≤ r) :
    (∑ j ∈ range (r + 2), (if 0 < j then ((r - i).choose (j - 1) : ℤ) else 0) *
        x ^ j * y ^ (r + 1 - j)) = x * (y ^ i * (x + y) ^ (r - i)) := by
  rw [sum_range_succ']
  simp only [Nat.zero_lt_succ, if_true, Nat.add_sub_cancel, add_tsub_add_eq_tsub_right,
    lt_self_iff_false, if_false, zero_mul, add_zero, pow_succ]
  rw [← binomial_sum x y hi, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem card_index (k : ℕ) : Fintype.card (Index k) = (k + 1) * (k + 2) / 2 := by
  have h : (∑ r ∈ range (k + 2), r) = ∑ r ∈ range (k + 1), (r + 1) := by
    rw [sum_range_succ']
    simp
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have e : (∑ r : Fin (k + 1), (r.val + 1)) = ∑ r ∈ range (k + 1), (r + 1) :=
    Fin.sum_univ_eq_sum_range (fun r => r + 1) (k + 1)
  rw [e, ← h, sum_range_id]
  rw [show k + 2 - 1 = k + 1 by omega, Nat.mul_comm]

private theorem state_step (u : ℕ → ℤ) (hu : ∀ n, u (n + 2) = u n + u (n + 1))
    (k n : ℕ) : T k *ᵥ state u k n = state u k (n + 1) := by
  ext v
  rcases v with ⟨r, i⟩
  have hi : i.val ≤ r.val := by have := i.isLt; omega
  let x := u n
  let y := u (n + 1)
  let factor := y ^ i.val * (x + y) ^ (r.val - i.val)
  unfold Matrix.mulVec dotProduct T
  simp only [add_mul, sum_add_distrib, Fintype.sum_sigma]
  have hsame :
      (∑ s : Fin (k + 1), ∑ j : Fin (s.val + 1),
        (if s = r then ((r.val - i.val).choose j.val : ℤ) else 0) * state u k n ⟨s,j⟩) =
      elementary u (k - r.val) n * factor := by
    rw [Finset.sum_eq_single r]
    · simp only [state, if_true]
      rw [Fin.sum_univ_eq_sum_range (fun j => ((r.val - i.val).choose j : ℤ) *
        (elementary u (k - r.val) n * u n ^ j * u (n + 1) ^ (r.val - j)))]
      unfold factor
      rw [← binomial_sum x y hi, mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [x,y]
      ring
    · intro s _ hs
      simp [hs]
    · simp
  rw [hsame]
  by_cases hr : r.val < k
  · let next : Fin (k+1) := ⟨r.val+1, by omega⟩
    have hnext :
        (∑ s : Fin (k + 1), ∑ j : Fin (s.val + 1),
          (if s.val = r.val + 1 ∧ 0 < j.val then
              ((r.val - i.val).choose (j.val - 1) : ℤ) else 0) * state u k n ⟨s,j⟩) =
        elementary u (k - (r.val + 1)) n * (x * factor) := by
      rw [Finset.sum_eq_single next]
      · simp only [state, next, true_and]
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          (if 0 < j then ((r.val - i.val).choose (j - 1) : ℤ) else 0) *
            (elementary u (k - (r.val + 1)) n * u n ^ j * u (n + 1) ^ (r.val + 1 - j)))]
        unfold factor
        rw [← binomial_succ_sum x y hi, mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [x,y]
        ring
      · intro s _ hs
        have hneq : s.val ≠ r.val + 1 := fun h => hs (Fin.ext h)
        simp [hneq]
      · simp
    rw [hnext]
    have he : elementary u (k-r.val) (n+1) =
        elementary u (k-r.val) n + u n * elementary u (k-(r.val+1)) n := by
      have hj : k - (r.val + 1) + 1 = k - r.val := by omega
      simpa only [hj] using elementary_succ u (k - (r.val + 1)) n
    simp only [state, hu, he]
    dsimp [x,y,factor]
    ring
  · have htop : r.val = k := by have := r.isLt; omega
    have hnext :
        (∑ s : Fin (k + 1), ∑ j : Fin (s.val + 1),
          (if s.val = r.val + 1 ∧ 0 < j.val then
              ((r.val - i.val).choose (j.val - 1) : ℤ) else 0) * state u k n ⟨s,j⟩) = 0 := by
      apply sum_eq_zero
      intro s _
      have hneq : s.val ≠ r.val + 1 := by have := s.isLt; omega
      simp [hneq]
    rw [hnext, add_zero]
    simp [state, hu, factor, x,y, htop, elementary_zero]

private def diagonalBlock (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j => ((r - i.val).choose j.val : ℤ)

private theorem diagonalBlock_det_ne_zero (r : ℕ) : (diagonalBlock r).det ≠ 0 := by
  let reversed := (diagonalBlock r).submatrix id Fin.revPerm
  have htri : reversed.IsUpperTriangular := by
    intro i j hj
    change ((r - i.val).choose ((r + 1) - (j.val + 1)) : ℤ) = 0
    have hi := i.isLt
    change j.val < i.val at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  have hdiag (i : Fin (r + 1)) : reversed i i = 1 := by
    change ((r - i.val).choose ((r + 1) - (i.val + 1)) : ℤ) = 1
    rw [show (r + 1) - (i.val + 1) = r - i.val by omega, Nat.choose_self]
    rfl
  have hdet : reversed.det = 1 := by rw [det_of_isUpperTriangular htri]; simp [hdiag]
  intro hz
  have hreversed := Matrix.det_permute' Fin.revPerm (diagonalBlock r)
  change reversed.det = _ at hreversed
  simp [hdet, hz] at hreversed

private def blockIndex (k : ℕ) (r : Fin (k + 1)) :
    Fin (r.val + 1) ≃ {v : Index k // v.1 = r} where
  toFun j := ⟨⟨r, j⟩, rfl⟩
  invFun := fun ⟨⟨s, j⟩, h⟩ => by
    change s = r at h
    subst s
    exact j
  left_inv := fun j => rfl
  right_inv := by
    rintro ⟨⟨s, j⟩, h⟩
    change s = r at h
    subst s
    rfl

private theorem transition_det_ne_zero (k : ℕ) : (T k).det ≠ 0 := by
  classical
  let degree : Index k → Fin (k + 1) := Sigma.fst
  have htri : (T k).BlockTriangular degree := by
    intro v w h
    change w.1 < v.1 at h
    have hne : w.1.val ≠ v.1.val + 1 := by
      change w.1.val < v.1.val at h
      omega
    simp [T, ne_of_lt h, hne]
  rw [htri.det_fintype]
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  let e : Fin (r.val + 1) ≃ {v : Index k // degree v = r} := blockIndex k r
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblock : ((T k).toSquareBlock degree r).submatrix e e = diagonalBlock r.val := by
    ext i j
    change (T k) ⟨r, i⟩ ⟨r, j⟩ = diagonalBlock r.val i j
    simp [T, diagonalBlock]
  rw [hblock]
  exact diagonalBlock_det_ne_zero r.val

private theorem pow_mulVec_state (u : ℕ → ℤ)
    (hu : ∀ n, u (n + 2) = u n + u (n + 1)) (k n i : ℕ) :
    T k ^ i *ᵥ state u k n = state u k (n + i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, state_step u hu, Nat.add_assoc]

private theorem recurrence (u : ℕ → ℤ) (hu : ∀ n, u (n + 2) = u n + u (n + 1))
    (k : ℕ) : IsRecurrence (T k).charpoly u k := by
  intro n
  have h := Matrix.aeval_self_charpoly (T k)
  rw [Polynomial.aeval_eq_sum_range] at h
  have hv := congrArg (fun m : Matrix (Index k) (Index k) ℤ => m *ᵥ state u k n) h
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
    pow_mulVec_state u hu] at hv
  let first : Index k := ⟨⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ 0⟩⟩
  have hfirst := congrArg (fun v : Index k → ℤ => v first) hv
  simpa [first, state, Finset.sum_apply, smul_eq_mul] using hfirst

/-- 同一整系数递推适用于两列。 -/
theorem main (k : ℕ) (_hk : 1 ≤ k) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree = (k + 1) * (k + 2) / 2 ∧ p.coeff 0 ≠ 0 ∧
      IsRecurrence p a k ∧ IsRecurrence p b k := by
  refine ⟨(T k).charpoly, Matrix.charpoly_monic _, ?_, ?_,
    recurrence a (fun _ => rfl) k, recurrence b (fun _ => rfl) k⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, card_index]
  · intro hz
    apply transition_det_ne_zero k
    rw [Matrix.det_eq_sign_charpoly_coeff, hz, mul_zero]

end A379104Proof

noncomputable section
namespace Sharp
open Polynomial OMA.S_oeis_a379104_c2 A379104Proof

abbrev PS := PowerSeries ℝ
def D (x : ℝ) : ℝ[X] := 1 - C x * X
def F (u : ℕ → ℤ) (k : ℕ) (x : ℝ) : PS :=
  PowerSeries.mk fun n => x^n * (elementary u k n : ℝ)

theorem base (u : ℕ → ℤ) (x : ℝ) : (D x : PS) * F u 0 x = 1 := by
  ext n
  cases n with
  | zero => simp [D, F, elementary_zero, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp [D, F, elementary_zero, sub_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, pow_succ', PowerSeries.coeff_one]

structure Data (u : ℕ → ℤ) where
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  ps : p^2 = p+1
  qs : q^2 = q+1
  pq : p*q = -1
  sm : p+q = 1
  an : A ≠ 0
  bn : B ≠ 0
  form : ∀ n : ℕ, (u n : ℝ) = A*p^n+B*q^n

variable {u : ℕ → ℤ}
theorem step (v : Data u) (k : ℕ) (x : ℝ) :
    (D x : PS) * F u (k+1) x =
      ((C x * X : ℝ[X]) : PS) * ((C v.A : PS) * F u k (x*v.p) +
        (C v.B : PS) * F u k (x*v.q)) := by
  ext n
  cases n with
  | zero =>
    simp [D, F, elementary, PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_one]
  | succ n =>
    simp only [D, F, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      Polynomial.coe_one, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_mk, elementary_succ,
      Int.cast_add, Int.cast_mul, v.form, mul_pow, pow_succ]
    ring

/- Val z f c 表示存在局部表示 f = a/b，且 b(z) 非零、a(z)/b(z) = c。
   W t m f c 对 (1-tX)^m f 在 1/t 处作此断言。若 c 非零，则任何
   能把 f 化为多项式的分母在 1/t 处的根重数至少为 m。 -/
def Val (z : ℝ) (f : PS) (c : ℝ) : Prop :=
  ∃ b a : ℝ[X], b.eval z ≠ 0 ∧ a.eval z = c * b.eval z ∧ (b : PS) * f = (a : PS)

def W (t : ℝ) (m : ℕ) (f : PS) (c : ℝ) : Prop :=
  Val t⁻¹ ((D t : PS)^m * f) c

variable {z t x a₁ a₂ : ℝ} {f g : PS} {m : ℕ}

lemma Val.add (h : Val z f a₁) (j : Val z g a₂) : Val z (f+g) (a₁+a₂) := by
  obtain ⟨b,a,hb,ha,e⟩ := h
  obtain ⟨d,c,hd,hc,r⟩ := j
  refine ⟨b*d,a*d+c*b,by simpa using mul_ne_zero hb hd,?_,?_⟩
  · simp only [eval_add, eval_mul, ha, hc]; ring
  · simp only [Polynomial.coe_mul, Polynomial.coe_add, ← e, ← r]; ring

lemma Val.mul (h : Val z f a₁) (p : ℝ[X]) :
    Val z ((p : PS)*f) (p.eval z * a₁) := by
  obtain ⟨b,a,hb,ha,e⟩ := h
  refine ⟨b,p*a,hb,by rw [eval_mul,ha,mul_assoc],?_⟩
  rw [Polynomial.coe_mul, ← e]; ring

lemma Val.cancel (p : ℝ[X]) (hp : p.eval z ≠ 0)
    (h : Val z ((p : PS)*f) a₁) : Val z f (a₁ / p.eval z) := by
  obtain ⟨b,a,hb,ha,e⟩ := h
  refine ⟨b*p,a,by simpa using mul_ne_zero hb hp,?_,?_⟩
  · rw [eval_mul,ha]; field_simp
  · rw [Polynomial.coe_mul,mul_assoc,e]

lemma W.raise (ht : t ≠ 0) (h : W t m f a₁) : W t (m+1) f 0 := by
  unfold W at *
  simpa [D,ht,pow_succ',mul_assoc] using h.mul (D t)

lemma W.bound (ht : t ≠ 0) (h : W t m f a₁) (ha : a₁ ≠ 0)
    {Q P : ℝ[X]} (hq : Q ≠ 0) (he : (Q : PS)*f = (P : PS)) :
    m ≤ Q.rootMultiplicity t⁻¹ := by
  obtain ⟨b,a,hb,e,r⟩ := h
  have na : a.eval t⁻¹ ≠ 0 := by rw [e]; exact mul_ne_zero ha hb
  have E : Q*a = D t ^ m * (b*P) := by
    apply Polynomial.coe_injective ℝ
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, ← r, ← he]
    ring
  have hn : Q*a ≠ 0 := mul_ne_zero hq (by intro h; simp [h] at na)
  have hv : X - C t⁻¹ ∣ D t := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot,D,ht]
  have hh : m ≤ (Q*a).rootMultiplicity t⁻¹ := by
    rw [le_rootMultiplicity_iff hn,E]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv m) _
  rwa [rootMultiplicity_mul hn, rootMultiplicity_eq_zero (show ¬a.IsRoot t⁻¹ from na),
    add_zero] at hh


lemma val_one : Val z 1 1 := ⟨1,1,by simp,by simp,by simp⟩

variable {k : ℕ} {r : ℝ}
lemma baseReg (u : ℕ → ℤ) (ht : t ≠ 0) (hx : x*r = t) (hr : r ≠ 1) :
    W t 0 (F u 0 x) (r/(r-1)) := by
  have nx : x ≠ 0 := left_ne_zero_of_mul (hx ▸ ht : x*r ≠ 0)
  have nr : r ≠ 0 := right_ne_zero_of_mul (hx ▸ ht : x*r ≠ 0)
  have E : (D x).eval t⁻¹ = (r-1)/r := by
    rw [D,eval_sub,eval_mul,eval_one,eval_C,eval_X,← hx]; field_simp
  have h : Val t⁻¹ ((D x : PS)* F u 0 x) 1 := by rw [base]; exact val_one
  have H := Val.cancel (D x) (by rw [E]; exact div_ne_zero (sub_ne_zero.mpr hr) nr) h
  simpa [W,E] using H

lemma stepVal (v : Data u)
    (h : W t m (F u k (x*v.p)) a₁) (j : W t m (F u k (x*v.q)) a₂) :
    Val t⁻¹ ((D x : PS)*((D t : PS)^m * F u (k+1) x))
      (x*t⁻¹*(v.A*a₁+v.B*a₂)) := by
  unfold W at h j
  have V := ((h.mul (C v.A)).add (j.mul (C v.B))).mul (C x * X)
  rw [eval_mul,eval_X,eval_C,eval_C,eval_C] at V
  rw [mul_left_comm, step v]
  convert V using 1
  ring

lemma side (v : Data u) (ht : t ≠ 0) (hx : x*r = t) (hr : r ≠ 1)
    (h : W t m (F u k (x*v.p)) a₁) (j : W t m (F u k (x*v.q)) a₂) :
    W t m (F u (k+1) x) ((v.A*a₁+v.B*a₂)/(r-1)) := by
  have ne : x*r ≠ 0 := by rwa [hx]
  have nx := left_ne_zero_of_mul ne
  have nr := right_ne_zero_of_mul ne
  have E : (D x).eval t⁻¹ = (r-1)/r := by
    rw [D,eval_sub,eval_mul,eval_one,eval_C,eval_X,← hx]; field_simp
  have H := Val.cancel (D x) (by rw [E]; exact div_ne_zero (sub_ne_zero.mpr hr) nr)
    (stepVal v h j)
  rw [E] at H
  unfold W
  convert H using 1
  rw [← hx]; field_simp

lemma center (v : Data u) (ht : t ≠ 0)
    (h : W t m (F u k (t*v.p)) a₁) (j : W t m (F u k (t*v.q)) a₂) :
    W t (m+1) (F u (k+1) t) (v.A*a₁+v.B*a₂) := by
  simpa [W, pow_succ', mul_assoc, ht, ← mul_assoc t t⁻¹] using stepVal v h j


def Data.sw (v : Data u) : Data u where
  p := v.q
  q := v.p
  A := v.B
  B := v.A
  ps := v.qs
  qs := v.ps
  pq := by rw [mul_comm,v.pq]
  sm := by rw [add_comm,v.sm]
  an := v.bn
  bn := v.an
  form n := by rw [v.form,add_comm]

lemma dich {p : ℝ} (h : p^2=p+1) : 1 < p ∨ (-1 < p ∧ p < 0) := by
  by_cases hp : 1 < p
  · exact Or.inl hp
  right
  constructor
  · nlinarith [sq_nonneg p]
  · nlinarith

lemma pp {p : ℝ} (h : p^2=p+1) (n : ℕ) :
    p^(n+1) ≠ 1 ∧ 0 < p^(n+1)+1 := by
  rcases dich h with hp|⟨hl,hr⟩
  · have : 1 < p^(n+1) := one_lt_pow₀ hp (Nat.succ_ne_zero n)
    constructor <;> linarith
  · have ab : |p| < 1 := abs_lt.mpr ⟨hl,by linarith⟩
    have ha : |p|^(n+1) < 1 := pow_lt_one₀ (abs_nonneg p) ab (Nat.succ_ne_zero n)
    rw [← abs_pow, abs_lt] at ha
    constructor <;> linarith

lemma pn {p : ℝ} (h : p^2=p+1) : p ≠ 0 := by intro e; simp [e] at h

/- 布尔值 true 与 false 分别对应 t = x p^d 和 t = -x p^d。
   交换两根可得其余情形。两种重数分别为 ⌊(k+4-d)/4⌋ 和
   ⌊(k+2-d)/4⌋，负的分子按自然数减法截为零。
   lead 计算消去这些因子后的值，spectrum 证明这一递推。 -/
def lead : ℕ → Data u → Bool → ℕ → ℝ
  | 0, _, true, 0 => 1
  | 0, v, true, d+1 => v.p^(d+1)/(v.p^(d+1)-1)
  | 0, v, false, d => (-v.p^d)/(-v.p^d-1)
  | k+1, v, true, 0 => v.A * lead k v.sw false 1 + v.B * lead k v false 1
  | k+1, v, true, d+1 =>
    (v.A * lead k v true d +
      v.B * (if d ≤ k then 0 else lead k v false (d+2))) / (v.p^(d+1)-1)
  | k+1, v, false, 0 =>
    (v.A * lead k v.sw true 1 + v.B * lead k v true 1) / (-1-1)
  | k+1, v, false, d+1 =>
    (v.A * lead k v false d + v.B * lead k v true (d+2)) / (-v.p^(d+1)-1)

def Plus (k : ℕ) (v : Data u) (d : ℕ) : Prop :=
  ∀ {x t : ℝ}, t ≠ 0 → x*v.p^d = t →
    W t ((k+4-d)/4) (F u k x) (lead k v true d)
def Minus (k : ℕ) (v : Data u) (d : ℕ) : Prop :=
  ∀ {x t : ℝ}, t ≠ 0 → x*(-v.p^d) = t →
    W t ((k+2-d)/4) (F u k x) (lead k v false d)

lemma spectrum (k : ℕ) : ∀ (v : Data u) (d : ℕ), Plus k v d ∧ Minus k v d := by
  induction k with
  | zero =>
    intro v d
    constructor
    · intro x t ht hx
      cases d with
      | zero =>
        simp only [pow_zero,mul_one] at hx
        subst x
        rw [lead]
        change W t 1 _ _
        unfold W
        rw [pow_one,base]
        exact val_one
      | succ d =>
        rw [show (0+4-(d+1))/4 = 0 by omega,lead]
        exact baseReg u ht hx (pp v.ps d).1
    · intro x t ht hx
      rw [show (0+2-d)/4 = 0 by omega,lead]
      apply baseReg u ht hx
      cases d with
      | zero => norm_num
      | succ d => linarith [(pp v.ps d).2]
  | succ k ih =>
    intro v d
    constructor
    · intro x t ht hx
      cases d with
      | zero =>
        simp only [pow_zero,mul_one] at hx
        subst x
        rw [lead,show (k+1+4-0)/4 = (k+2-1)/4+1 by omega]
        apply center v ht
        · apply (ih v.sw 1).2 ht
          change t*v.p*(-v.q^1) = t
          rw [pow_one,mul_neg,mul_assoc,v.pq]; ring
        · apply (ih v 1).2 ht
          rw [pow_one,mul_neg,mul_assoc,mul_comm v.q,v.pq]; ring
      | succ d =>
        rw [lead,show (k+1+4-(d+1))/4 = (k+4-d)/4 by omega]
        apply side v ht hx (pp v.ps d).1
        · apply (ih v d).1 ht
          rw [mul_assoc, ← pow_succ']; exact hx
        · have h := (ih v (d+2)).2 (x:=x*v.q) ht (by
            rw [pow_succ, mul_neg, mul_assoc, mul_left_comm v.q, mul_comm v.q, v.pq]
            linarith)
          split
          · rw [show (k+4-d)/4 = (k+2-(d+2))/4 + 1 by omega]
            exact W.raise ht h
          · rw [show (k+4-d)/4 = (k+2-(d+2))/4 by omega]
            exact h
    · intro x t ht hx
      cases d with
      | zero =>
        rw [lead,show (k+1+2-0)/4 = (k+4-1)/4 by omega]
        rw [pow_zero] at hx
        apply side v ht hx (by norm_num)
        · apply (ih v.sw 1).1 ht
          change x*v.p*v.q^1 = t
          rw [pow_one,mul_assoc,v.pq,hx]
        · apply (ih v 1).1 ht
          rw [pow_one,mul_assoc,mul_comm v.q,v.pq,hx]
      | succ d =>
        rw [lead,show (k+1+2-(d+1))/4 = (k+2-d)/4 by omega]
        apply side v ht hx (by linarith [(pp v.ps d).2])
        · apply (ih v d).2 ht
          rw [mul_assoc,mul_neg,← pow_succ']; exact hx
        · rw [show (k+2-d)/4 = (k+4-(d+2))/4 by omega]
          apply (ih v (d+2)).1 ht
          rw [pow_succ, mul_assoc, mul_left_comm v.q, mul_comm v.q, v.pq]
          linarith


/- 比较 -p^d 与 p^(d+1) 两支的首项系数，具体等式见 other。
   对绝对值小于 1 的根，自第 1 项起比值恒负。对大于 1 的根，
   前八项用有理区间判定非零，此后绝对值至少为 1/40。 -/
def ratio (p : ℝ) : ℕ → ℝ
  | 0 => (1-p)/2
  | n+1 => ((p^(n+2)-1)*ratio p n + 1)/(-p^(n+1)-1)

lemma ratio_one {p : ℝ} (h : p^2=p+1) : ratio p 1 = (p-2)/2 := by
  rw [ratio,ratio,div_eq_iff (by linarith [(pp h 0).2] : -p^(0+1)-1 ≠ 0)]
  norm_num
  rw [h]
  nlinarith

lemma ratio_small {p : ℝ} (h : p^2=p+1) (hl : -1 < p) (hr : p < 0)
    (n : ℕ) : ratio p (n+1) < 0 := by
  induction n with
  | zero => rw [ratio_one h]; linarith
  | succ n ih =>
    rw [ratio]
    apply div_neg_of_pos_of_neg
    · have ab : |p| < 1 := abs_lt.mpr ⟨hl,by linarith⟩
      have ha : |p|^(n+1+2) < 1 := pow_lt_one₀ (abs_nonneg p) ab (by omega)
      rw [← abs_pow, abs_lt] at ha
      have hh := mul_pos_of_neg_of_neg (sub_neg.mpr ha.2) ih
      linarith
    · linarith [(pp h (n+1)).2]

lemma ratio_large_step {p : ℝ} (h : p^2=p+1)
    (d : ℕ) (hd : 42 ≤ p^d) (hr : 1/40 ≤ |ratio p d|) :
    1/40 ≤ |ratio p (d+1)| := by
  have hh : p^(d+2) = p^(d+1) + p^d := by
    rw [pow_add, h, pow_succ]; ring
  have hn := (pp h d).2
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ p^(d+2)-1 by linarith)
  rw [ratio,abs_div,abs_of_neg (by linarith : -p^(d+1)-1 < 0), le_div_iff₀ (by linarith)]
  rcases le_total 0 (ratio p d) with he|he
  · rw [abs_of_nonneg he] at hm
    exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos he] at hm
    exact le_trans (by linarith) (neg_le_abs _)

lemma ratio_large {p : ℝ} (h : p^2=p+1) (hp : 1 < p) (d : ℕ) :
    ratio p d ≠ 0 := by
  have lo : (161803:ℝ)/100000 < p := by
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ p + 161803/100000 - 1 by linarith)]
  have hi : p < (161804:ℝ)/100000 := by
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ p + 161804/100000 - 1 by linarith)]
  have e2 : p^2 = p+1 := h
  have r1 := ratio_one h
  have e3 : p^3 = 2*p+1 := by rw [pow_succ,e2]; nlinarith only [h]
  have r2 : ratio p 2 = (4*p+(-7))/5 := by
    have hn : -p^2-1 ≠ 0 := by linarith [(pp h 1).2]
    rw [ratio, r1, div_eq_iff hn, e2, e3]
    nlinarith only [h]
  have e4 : p^4 = 3*p+2 := by rw [pow_succ,e3]; nlinarith only [h]
  have r3 : ratio p 3 = (3*p+(-5))/2 := by
    have hn : -p^3-1 ≠ 0 := by linarith [(pp h 2).2]
    rw [ratio, r2, div_eq_iff hn, e3, e4]
    nlinarith only [h]
  have e5 : p^5 = 5*p+3 := by rw [pow_succ,e4]; nlinarith only [h]
  have r4 : ratio p 4 = (11*p+(-18))/6 := by
    have hn : -p^4-1 ≠ 0 := by linarith [(pp h 3).2]
    rw [ratio, r3, div_eq_iff hn, e4, e5]
    nlinarith only [h]
  have e6 : p^6 = 8*p+5 := by rw [pow_succ,e5]; nlinarith only [h]
  have r5 : ratio p 5 = (79*p+(-129))/33 := by
    have hn : -p^5-1 ≠ 0 := by linarith [(pp h 4).2]
    rw [ratio, r4, div_eq_iff hn, e5, e6]
    nlinarith only [h]
  have e7 : p^7 = 13*p+8 := by rw [pow_succ,e6]; nlinarith only [h]
  have r6 : ratio p 6 = (919*p+(-1487))/330 := by
    have hn : -p^6-1 ≠ 0 := by linarith [(pp h 5).2]
    rw [ratio, r5, div_eq_iff hn, e6, e7]
    nlinarith only [h]
  have e8 : p^8 = 21*p+13 := by rw [pow_succ,e7]; nlinarith only [h]
  have r7 : ratio p 7 = (2087*p+(-3398))/638 := by
    have hn : -p^7-1 ≠ 0 := by linarith [(pp h 6).2]
    rw [ratio, r6, div_eq_iff hn, e7, e8]
    nlinarith only [h]
  have e9 : p^9 = 34*p+21 := by rw [pow_succ,e8]; nlinarith only [h]
  have r8 : ratio p 8 = (8288*p+(-13341))/2233 := by
    have hn : -p^8-1 ≠ 0 := by linarith [(pp h 7).2]
    rw [ratio, r7, div_eq_iff hn, e8, e9]
    nlinarith only [h]
  by_cases hd : d < 8
  · interval_cases d
    · rw [ratio]; linarith only [hp]
    · rw [r1]; linarith only [hi]
    · rw [r2]; linarith only [hi]
    · rw [r3]; linarith only [hi]
    · rw [r4]; linarith only [hi]
    · rw [r5]; linarith only [hi]
    · rw [r6]; linarith only [hi]
    · rw [r7]; linarith only [hi]
  have hb : 1/40 ≤ |ratio p d| := by
    have hd' : 8 ≤ d := by omega
    induction d, hd' using Nat.le_induction with
    | base =>
      rw [r8]
      exact le_trans (by linarith only [lo]) (le_abs_self _)
    | succ d hd ih =>
      apply ratio_large_step h
      · exact le_trans (by linarith only [lo,e8]) (pow_le_pow_right₀ hp.le (show 8 ≤ d by omega))
      · exact ih (by omega)
  intro he
  rw [he,abs_zero] at hb
  norm_num at hb

lemma ratio_ne {p : ℝ} (h : p^2=p+1) (d : ℕ) : ratio p d ≠ 0 := by
  rcases dich h with hp|⟨hl,hr⟩
  · exact ratio_large h hp d
  cases d with
  | zero => rw [ratio]; linarith
  | succ d => exact (ratio_small h hl hr d).ne

lemma flip (k : ℕ) (v : Data u) : lead k v.sw true 0 = lead k v true 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [lead, lead]
    exact add_comm _ _

lemma ray (v : Data u) {d k : ℕ} (hd : d ≤ k) :
    lead (k+1) v true (d+1) = v.A * lead k v true d / (v.p^(d+1)-1) := by
  rw [lead,if_pos hd,mul_zero,add_zero]

lemma ray_one (v : Data u) (k : ℕ) :
    lead (k+1) v true 1 = v.p * v.A * lead k v true 0 := by
  rw [ray v (Nat.zero_le k), pow_one, div_eq_iff (sub_ne_zero.mpr (show v.p ≠ 1 by
    simpa using (pp v.ps 0).1))]
  linear_combination -v.A * lead k v true 0 * v.ps

lemma ray_two (v : Data u) (k : ℕ) :
    lead (k+2) v true 2 = v.A^2 * lead k v true 0 := by
  rw [ray v (show 1 ≤ k+1 by omega), ray_one, v.ps, add_sub_cancel_right,
      div_eq_iff (pn v.ps)]
  ring

lemma other (v : Data u) (d k : ℕ) :
    lead (k+d+2) v false d =
      v.B * ratio v.p d * lead (k+d+1) v true (d+1) := by
  induction d with
  | zero =>
    rw [Nat.add_zero]
    conv_lhs => rw [lead]
    rw [ray_one,ray_one,flip,ratio]
    change (v.A * (v.q*v.B*lead k v true 0) + v.B * (v.p*v.A*lead k v true 0)) /
      (-1-1) = _
    rw [show v.q = 1-v.p by linarith [v.sm]]
    linear_combination v.A*v.B*lead k v true 0 / 2 * v.ps
  | succ d ih =>
    have E : v.p^(d+2)-1 ≠ 0 := sub_ne_zero.mpr (pp v.ps (d+1)).1
    have e : (v.p^(d+2)-1)*lead (k+d+2) v true (d+2) =
        v.A*lead (k+d+1) v true (d+1) := by
      rw [ray v (show d+1 ≤ k+d+1 by omega), mul_div_cancel₀ _ E]
    conv_lhs => rw [lead]
    rw [show k+(d+1)+1 = k+d+2 by omega,show d+1+1=d+2 by omega, ih,ratio]
    rw [show v.A * (v.B * ratio v.p d * lead (k+d+1) v true (d+1)) =
        v.B*ratio v.p d*(v.A*lead (k+d+1) v true (d+1)) by ring,← e]
    ring

/- 当 k 增加 4 时，中心极点的重数增加 1，消去极点后的值乘以
   -3 A² B² / 2。因此只需直接计算 k = 0, 1, 2, 3 的中心值。 -/
lemma four (v : Data u) (k : ℕ) :
    lead (k+4) v true 0 =
      (-3/2)*v.A^2*v.B^2*lead k v true 0 := by
  rw [lead,other v.sw 1 k,other v 1 k,ray_two,ray_two,flip,
    ratio_one v.sw.ps,ratio_one v.ps]
  change v.A*(v.A*((v.q-2)/2)*(v.B^2*lead k v true 0)) +
    v.B*(v.B*((v.p-2)/2)*(v.A^2*lead k v true 0)) = _
  linear_combination (v.A^2*v.B^2*lead k v true 0/2) * v.sm

def Good (v : Data u) : Prop :=
  lead 1 v true 0 ≠ 0 ∧ lead 2 v true 0 ≠ 0 ∧ lead 3 v true 0 ≠ 0

lemma main_ne (v : Data u) (h : Good v) (k : ℕ) : lead k v true 0 ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · interval_cases k
      · rw [lead]; norm_num
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    rw [Nat.add_comm,four]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ v.an))
      (pow_ne_zero _ v.bn)) (ih l (by omega))

lemma ray_ne (v : Data u) (h : Good v) (d k : ℕ) (hd : d ≤ k) :
    lead k v true d ≠ 0 := by
  induction d generalizing k with
  | zero => exact main_ne v h k
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ray v (show d ≤ k by omega)]
      exact div_ne_zero (mul_ne_zero v.an (ih k (by omega))) (sub_ne_zero.mpr (pp v.ps d).1)

lemma other_ne (v : Data u) (h : Good v) (d k : ℕ) (hd : d+2 ≤ k) :
    lead k v false d ≠ 0 := by
  rw [show k = k-(d+2)+d+2 by omega,other]
  exact mul_ne_zero (mul_ne_zero v.bn (ratio_ne v.ps d)) (ray_ne v h _ _ (by omega))


/- 验证两个初值选择在 k = 1, 2, 3 时的中心值均非零。 -/
lemma initial (v : Data u) :
    lead 0 v false 1 = v.p-1 ∧
    lead 0 v true 1 = v.p+1 ∧
    lead 0 v true 2 = v.p ∧
    lead 0 v false 3 = v.p/2 := by
  have h := v.ps
  have n := pn h
  have m : v.p ≠ 1 := by simpa using (pp h 0).1
  have r : 0 < v.p+1 := by simpa using (pp h 0).2
  refine ⟨?_,?_,?_,?_⟩
  · rw [lead,pow_one,div_eq_iff (by linarith)]
    nlinarith
  · rw [lead,pow_one,div_eq_iff (sub_ne_zero.mpr m)]
    nlinarith
  · rw [lead,h,add_sub_cancel_right,div_eq_iff n]
    nlinarith
  · have E : v.p^3 = 2*v.p+1 := by rw [pow_succ,h]; nlinarith
    rw [lead,E,div_eq_iff (by linarith)]
    nlinarith

lemma frac (v : Data u) (y : ℝ) : y/(-v.p-1) = y*(v.p-2) := by
  have r : 0 < v.p+1 := by simpa using (pp v.ps 0).2
  rw [div_eq_iff (by linarith)]
  linear_combination y * v.ps

lemma second (v : Data u) :
    lead 1 v false 1 = (v.A/2+v.B*v.p)*(v.p-2) := by
  rw [lead,(initial v).2.2.1,pow_one,frac,lead,pow_zero]
  ring

lemma third (v : Data u) :
    lead 2 v false 1 =
      (-v.A*(v.A*(v.q+1)+v.B*(v.p+1))/2+v.B*(v.A*v.p+v.B/2))*(v.p-2) := by
  have e : lead 1 v true 2 = v.A*v.p+v.B/2 := by
    rw [lead,if_neg (by decide : ¬1 ≤ 0),(initial v).2.1,(initial v).2.2.2,
      v.ps,add_sub_cancel_right,div_eq_iff (pn v.ps)]
    linear_combination -v.A * v.ps
  rw [lead,e,pow_one,frac,lead,(initial v.sw).2.1,(initial v).2.1]
  change (v.A*((v.A*(v.q+1)+v.B*(v.p+1))/(-1-1))+_) * _ = _
  ring

lemma good (v : Data u)
    (h : (v.A = 1 ∧ v.B = 1) ∨
         (v.A = (3*v.p+1)/5 ∧ v.B = (3*v.q+1)/5)) : Good v := by
  have eq : v.q = 1-v.p := by linarith [v.sm]
  have e1 : lead 1 v true 0 = v.A*(v.q-1)+v.B*(v.p-1) := by
    rw [lead,(initial v.sw).1,(initial v).1]; rfl
  have e2 : lead 2 v true 0 = v.A*((v.B/2+v.A*v.q)*(v.q-2))+
      v.B*((v.A/2+v.B*v.p)*(v.p-2)) := by
    rw [lead,second,second]; rfl
  have e3 : lead 3 v true 0 =
      v.A*((-v.B*(v.B*(v.p+1)+v.A*(v.q+1))/2+v.A*(v.B*v.q+v.A/2))*(v.q-2))+
      v.B*((-v.A*(v.A*(v.q+1)+v.B*(v.p+1))/2+v.B*(v.A*v.p+v.B/2))*(v.p-2)) := by
    rw [lead,third,third]; rfl
  unfold Good
  rw [e1,e2,e3]
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,eq]
  · refine ⟨?_,?_,?_⟩ <;> intro hz <;> nlinarith only [hz,v.ps]
  · refine ⟨?_,?_,?_⟩
    · intro hz; nlinarith only [hz,v.ps]
    · intro hz
      have : (5:ℝ)/2 = 0 := by
        linear_combination hz - (18*v.p^2/25 - 18*v.p/25 + 139/50) * v.ps
      norm_num at this
    · intro hz
      have : (-5:ℝ)/2 = 0 := by
        linear_combination hz - (-9*v.p^2/25 + 9*v.p/25 - 56/25) * v.ps
      norm_num at this


/- 用整数 i 标记绝对值 p^i。每个绝对值下两个符号的重数之和为
   weight k |i|，当 k 增加 2 时，每个新范围内的权重恰好增加 1。 -/
open Finset

def weight (k d : ℕ) : ℕ := (k+4-d)/4 + (k+2-d)/4
def band (k : ℕ) := Icc (-(k : ℤ)) (k : ℤ)

lemma weight_sum (k : ℕ) :
    (∑ i ∈ band k, weight k i.natAbs) = (k+1)*(k+2)/2 := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h _ =>
    have hs : band k ⊆ band (k+2) := by
      intro i hi
      simp only [band,mem_Icc] at *
      omega
    have e : (∑ i ∈ band (k+2), weight k i.natAbs) = (k+1)*(k+2)/2 := by
      rw [← h]
      symm
      apply sum_subset hs
      intro i _ hi
      simp only [band,mem_Icc] at hi
      unfold weight
      omega
    calc
      _ = ∑ i ∈ band (k+2), (weight k i.natAbs + 1) := by
        apply sum_congr rfl
        intro i hi
        simp only [band,mem_Icc] at hi
        unfold weight
        omega
      _ = _ := by
        rw [sum_add_distrib,e,sum_const,smul_eq_mul,mul_one,band,Int.card_Icc]
        have E : (k+2+1)*(k+2+2) = (k+1)*(k+2)+2*(2*k+5) := by ring
        omega

def freq (v : Data u) (i : ℤ) : ℝ :=
  if 0 ≤ i then v.p^i.natAbs else v.q^i.natAbs

lemma freq_abs (v : Data u) (hp : 1 < v.p) (i : ℤ) :
    |freq v i| = v.p ^ i := by
  have hp' : 0 < v.p := by linarith
  have eq : v.q = -v.p⁻¹ := by
    apply mul_left_cancel₀ hp'.ne'
    rw [v.pq,mul_neg,mul_inv_cancel₀ hp'.ne']
  cases i with
  | ofNat n => simp [freq,abs_pow,abs_of_pos hp']
  | negSucc n =>
    rw [freq,if_neg (by omega),abs_pow,eq,abs_neg,abs_inv,abs_of_pos hp',inv_pow,
      show (Int.negSucc n).natAbs = n+1 by omega,
      show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast]

lemma both (v : Data u) (h : Good v) (d k : ℕ)
    {Q P : ℝ[X]} (hq : Q ≠ 0) (he : (Q : PS)*F u k 1 = (P : PS)) :
    weight k d ≤ Q.rootMultiplicity (v.p^d)⁻¹ + Q.rootMultiplicity (-v.p^d)⁻¹ := by
  have hn := pow_ne_zero d (pn v.ps)
  apply Nat.add_le_add
  · by_cases hd : d ≤ k
    · exact W.bound hn ((spectrum k v d).1 hn (one_mul _)) (ray_ne v h d k hd) hq he
    · omega
  · by_cases hd : d+2 ≤ k
    · exact W.bound (neg_ne_zero.mpr hn) ((spectrum k v d).2 (neg_ne_zero.mpr hn)
        (one_mul _)) (other_ne v h d k hd) hq he
    · omega

lemma roots_bound (Q : ℝ[X]) (s : Finset ℝ) :
    ∑ r ∈ s, Q.rootMultiplicity r ≤ Q.natDegree := by
  classical
  simp only [← Polynomial.count_roots]
  apply le_trans _ (Polynomial.card_roots' Q)
  calc
    _ ≤ ∑ r ∈ s ∪ Q.roots.toFinset, Q.roots.count r :=
      sum_le_sum_of_subset (subset_union_left)
    _ = _ := Multiset.sum_count_eq_card (fun _ ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))

lemma denominator (v : Data u) (hp : 1 < v.p) (h : Good v) (k : ℕ)
    (Q P : ℝ[X]) (hq : Q ≠ 0) (E : (Q : PS)*F u k 1 = (P : PS)) :
    (k+1)*(k+2)/2 ≤ Q.natDegree := by
  classical
  let f : ℤ → ℝ := fun i => (freq v i)⁻¹
  let g : ℤ → ℝ := fun i => (-freq v i)⁻¹
  have uniq : ∀ i j, |freq v i| = |freq v j| → i = j := by
    intro i j hij
    rw [freq_abs v hp,freq_abs v hp] at hij
    exact (zpow_right_strictMono₀ hp).injective hij
  have fi : Function.Injective f := by
    intro i j hij
    exact uniq i j (congrArg abs (inv_injective hij))
  have gi : Function.Injective g := by
    intro i j hij
    exact uniq i j (congrArg abs (neg_injective (inv_injective hij)))
  have dis : Disjoint ((band k).image f) ((band k).image g) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    have hh : -freq v j = freq v i := inv_injective hj
    have ji := uniq j i (by rw [← hh,abs_neg])
    subst j
    have hpos : 0 < |freq v i| := by
      rw [freq_abs v hp]; exact zpow_pos (by linarith) _
    exact (abs_pos.mp hpos) (by linarith)
  have hs : Good v.sw := by
    unfold Good
    rw [flip,flip,flip]
    exact h
  rw [← weight_sum]
  calc
    _ ≤ ∑ i ∈ band k, (Q.rootMultiplicity (f i) + Q.rootMultiplicity (g i)) := by
      apply sum_le_sum
      intro i _
      dsimp [f,g,freq]
      split
      · exact both v h _ k hq E
      · exact both v.sw hs _ k hq E
    _ = ∑ r ∈ (band k).image f ∪ (band k).image g, Q.rootMultiplicity r := by
      rw [sum_union dis,sum_image fi.injOn,sum_image gi.injOn,sum_add_distrib]
    _ ≤ _ := roots_bound Q _


/- 将递推多项式反转后与普通生成函数相乘。递推从 N 起成立时，
   乘积中所有次数至少为 N + q.natDegree 的系数都为零。 -/
lemma lower (v : Data u) (hp : 1 < v.p) (h : Good v) (k : ℕ) :
    OrderAtLeast u k ((k+1)*(k+2)/2) := by
  intro q hq N recu
  let G := (q.reverse : PS) * F u k 1
  refine le_trans (denominator v hp h k q.reverse
    (PowerSeries.trunc (N+q.natDegree) G) (by simpa using hq) ?_) q.reverse_natDegree_le
  change G = _
  ext m
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i hm
    unfold G
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe,F,PowerSeries.coeff_mk,one_pow,one_mul]
    rw [← sum_subset (range_mono (show q.natDegree+1 ≤ m.succ by omega))]
    · have H := recu (m-q.natDegree) (by omega)
      rw [← sum_range_reflect] at H
      refine Eq.trans (sum_congr rfl ?_) H
      intro i hi
      have he : i ≤ q.natDegree := by simpa using hi
      rw [coeff_reverse,revAt_le he,Nat.add_sub_cancel,
          show m-q.natDegree+(q.natDegree-i) = m-i by omega]
    · intro i _ hi
      have hi' : q.natDegree < i := by simp only [mem_range] at hi; omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.reverse_natDegree_le hi'),zero_mul]

open Real goldenRatio

lemma binet {A B : ℝ} (hu : ∀ n, u (n+2) = u n + u (n+1))
    (h₀ : (u 0 : ℝ) = A+B) (h₁ : (u 1 : ℝ) = A*φ+B*ψ) (n : ℕ) :
    (u n : ℝ) = A*φ^n+B*ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one => simpa using h₁
  | more n hn hn' =>
    rw [hu,Int.cast_add,hn,hn',pow_add φ n 2,pow_add ψ n 2,goldenRatio_sq,goldenConj_sq,
      pow_succ,pow_succ ψ]
    ring

def fibData : Data a where
  p := φ
  q := ψ
  A := (3*φ+1)/5
  B := (3*ψ+1)/5
  ps := goldenRatio_sq
  qs := goldenConj_sq
  pq := goldenRatio_mul_goldenConj
  sm := goldenRatio_add_goldenConj
  an := by linarith [one_lt_goldenRatio]
  bn := by
    intro h
    have hh : ψ = -1/3 := by linarith
    have hs := goldenConj_sq
    rw [hh] at hs
    norm_num at hs
  form := by
    apply binet (fun _ => rfl)
    · norm_num [a]; linarith [goldenRatio_add_goldenConj]
    · norm_num [a]; nlinarith [goldenRatio_sq,goldenConj_sq,goldenRatio_add_goldenConj]

def lucasData : Data b where
  p := φ
  q := ψ
  A := 1
  B := 1
  ps := goldenRatio_sq
  qs := goldenConj_sq
  pq := goldenRatio_mul_goldenConj
  sm := goldenRatio_add_goldenConj
  an := one_ne_zero
  bn := one_ne_zero
  form := by
    apply binet (fun _ => rfl)
    · norm_num [b]
    · norm_num [b]

end Sharp
end

theorem OMA.solution : type_of% @OMA.S_oeis_a379104_c2.main := by
  intro k hk
  obtain ⟨p,hm,hd,hz,ha,hb⟩ := A379104Proof.main k hk
  refine ⟨p,hm,hd,hz,ha,hb,?_,?_⟩
  · rw [hd]
    exact Sharp.lower Sharp.fibData Real.one_lt_goldenRatio
      (Sharp.good _ (Or.inr ⟨rfl,rfl⟩)) k
  · rw [hd]
    exact Sharp.lower Sharp.lucasData Real.one_lt_goldenRatio
      (Sharp.good _ (Or.inl ⟨rfl,rfl⟩)) k

