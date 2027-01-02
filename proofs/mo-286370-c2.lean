import OMAStatements.S_mo_286370_c2

/-!
沿用 Walter Shur, Two Game-Set Inequalities 的导数比较方法。
下标 n、k 分别比获胜所需局数、分数小一。用 x = 2p - 1 表示胜率偏差，
biasW 从比赛递推导出偏差的有限和。fact 用求导证明 U (bias k x) 的分解，
从而在 dB 中分离出两种赛制的导数共有的 U x 幂次。
第二条不等式中，用 G 表示导数比的对数，以 u = U x 作变量。
G 的导数与 H 同号。按总次数配对比较 H 的系数，再用中值定理排除交点。
-/
open OMA.S_mo_286370_c2 Finset
noncomputable section
namespace Tennis

noncomputable def c (i : ℕ) : ℝ := (i.centralBinom : ℝ) / 4 ^ i

noncomputable def bias (m : ℕ) (x : ℝ) : ℝ :=
  x * ∑ i ∈ Finset.range (m + 1), c i * (1 - x ^ 2) ^ i


def D (m : ℕ) : ℝ := (2 * m + 1) * c m
def a (m i : ℕ) : ℝ := D m * c i / (m + 1 + (i : ℝ))
def F (m : ℕ) (u : ℝ) := ∑ i ∈ range (m+1), a m i * u^i
def U (x : ℝ) := 1 - x^2

lemma cp (i : ℕ) : 0 < c i := by
  have := Nat.centralBinom_pos i
  unfold c
  positivity

lemma dp (m : ℕ) : 0 < D m := by
  have := cp m
  unfold D
  positivity

lemma ap (m i : ℕ) : 0 < a m i := by
  have := dp m
  have := cp i
  unfold a
  positivity

lemma fp (m : ℕ) {u : ℝ} (hu : 0 < u) : 0 < F m u :=
  sum_pos (fun i _ => mul_pos (ap m i) (pow_pos hu i)) ⟨0, mem_range.mpr (by omega)⟩

lemma f_inc {m : ℕ} (hm : 0 < m) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    F m u < F m v := by
  apply sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hv.le i) (ap m i).le
  · exact ⟨1, mem_range.mpr (by omega), mul_lt_mul_of_pos_left (by simpa) (ap m 1)⟩

lemma cr (i : ℕ) : 2 * (i + 1 : ℝ) * c (i+1) = D i := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ i)
  push_cast at h
  unfold D c
  rw [pow_succ]
  field_simp
  linarith

@[simp] lemma bz (x : ℝ) : bias 0 x = x := by
  simp [bias, c, Nat.centralBinom]
@[simp] lemma b0 (n : ℕ) : bias n 0 = 0 := by simp [bias]
@[simp] lemma b1 (n : ℕ) : bias n 1 = 1 := by
  induction n with
  | zero => exact bz 1
  | succ n ih =>
    unfold bias at *
    rw [sum_range_succ]
    simpa using ih

lemma du (x : ℝ) : HasDerivAt U (-2*x) x := by
  unfold U
  convert (((hasDerivAt_id' x).pow 2).const_sub 1) using 1 <;> try rfl
  norm_num

lemma db (n : ℕ) (x : ℝ) : HasDerivAt (bias n) (D n * U x ^ n) x := by
  induction n with
  | zero =>
    simp only [show bias 0 = fun x => x from funext bz, D, c, Nat.centralBinom]
    simpa using hasDerivAt_id' x
  | succ n ih =>
    have h : bias (n+1) = fun t => bias n t + t * (c (n+1) * U t ^ (n+1)) := by
      ext t
      unfold bias U
      rw [sum_range_succ, mul_add]
    rw [h]
    convert ih.add ((hasDerivAt_id' x).mul (((du x).pow (n+1)).const_mul (c (n+1)))) using 1 <;> try rfl
    simp only [Pi.pow_apply, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    rw [← cr n]
    unfold D U
    push_cast
    ring

lemma mvt {g g' : ℝ → ℝ} {x y : ℝ} (h : x < y)
    (hg : ∀ z, HasDerivAt g (g' z) z) :
    ∃ z ∈ Set.Ioo x y, g' z = (g y - g x) / (y - x) :=
  exists_hasDerivAt_eq_slope g g' h (continuous_iff_continuousAt.mpr
    fun z => (hg z).continuousAt).continuousOn fun z _ => hg z

lemma factD (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => U t ^ (m+1) * F m (U t))
      (-2 * bias m x * (D m * U x ^ m)) x := by
  have e : (fun t => U t ^ (m+1) * F m (U t)) =
      fun t => ∑ i ∈ range (m+1), a m i * U t ^ (m+1+i) := by
    ext t
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [e]
  unfold bias
  rw [← mul_assoc (-2 : ℝ) x, mul_sum, sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((du x).pow (m+1+i)).const_mul (a m i) using 1 <;> try rfl
  simp only [show m+1+i-1 = m+i by omega, pow_add, Nat.cast_add, Nat.cast_one]
  unfold a U
  field_simp

lemma fact (m : ℕ) (x : ℝ) :
    U (bias m x) = U x ^ (m+1) * F m (U x) := by
  let g := fun t => U (bias m t) - U t ^ (m+1) * F m (U t)
  have hg (z : ℝ) : HasDerivAt g 0 z := by
    simpa only [sub_self] using! ((du (bias m z)).comp z (db m z)).sub (factD m z)
  have hc {b d : ℝ} (h : b < d) : g d = g b := by
    obtain ⟨z, _, hz⟩ := mvt (g' := fun _ => 0) h hg
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr h.ne'))
  have h : g x = g 1 := by
    rcases lt_trichotomy x 1 with h | h | h
    · exact (hc h).symm
    · rw [h]
    · exact hc h
  have h1 : g 1 = 0 := by simp [g, U]
  exact sub_eq_zero.mp (h.trans h1)

lemma f1 (m : ℕ) : F m 1 = 1 := by
  simpa [U] using (fact m 0).symm

def N (n k : ℕ) := (k+1)*n+k
def B (n k : ℕ) (x : ℝ) := bias n (bias k x)

lemma dB (n k : ℕ) (x : ℝ) :
    HasDerivAt (B n k) (D n * D k * U x ^ N n k * F k (U x)^n) x := by
  convert (db n (bias k x)).comp x (db k x) using 1 <;> try rfl
  rw [fact k x, mul_pow, ← pow_mul, N, pow_add]
  ring

lemma up {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < U x := by
  unfold U
  nlinarith [hx.1, hx.2]

lemma udec {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : U y < U x := by
  unfold U
  nlinarith

lemma compareB {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hc : ∀ x y : ℝ, 0 < x → x < y → y < 1 → d x ≤ 0 → 0 ≤ d y → False)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < g t := by
  by_contra! h
  obtain ⟨x, ⟨hx, hxt⟩, ex⟩ := mvt ht.1 hd
  obtain ⟨y, ⟨hty, hy⟩, ey⟩ := mvt ht.2 hd
  apply hc x y hx (hxt.trans hty) hy
  · rw [ex, h0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht.1.le)
  · rw [ey, h1]
    exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2.le)

lemma first (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : bias (N n k) t < B n k t := by
  apply sub_pos.mp
  apply compareB (g := fun x => B n k x - bias (N n k) x)
    (d := fun x => D n * D k * U x ^ N n k * F k (U x)^n - D (N n k) * U x^N n k)
    (fun x => (dB n k x).sub (db (N n k) x)) (by simp [B]) (by simp [B]) _ ht
  intro x y hx h hy hdx hdy
  have px := up (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx,h.trans hy⟩)
  have py := up (show y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx.trans h,hy⟩)
  have aux (z : ℝ) : D n * D k * U z ^ N n k * F k (U z)^n - D (N n k) * U z^N n k =
      (D n * D k * F k (U z)^n - D (N n k)) * U z^N n k := by ring
  rw [aux] at hdx hdy
  have hlt := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (f_inc hk py (udec hx.le h)) (fp k py).le hn.ne')
    (mul_pos (dp n) (dp k))
  exact (not_lt_of_ge (sub_nonneg.mp (nonneg_of_mul_nonneg_left hdy (pow_pos py _))))
    (hlt.trans_le (sub_nonpos.mp (nonpos_of_mul_nonpos_left hdx (pow_pos px _))))

/- 沿每条对角线 i+j=s 收集系数。 -/
def grid (n k : ℕ) := range (n+1) ×ˢ range (k+1)
def diag (n k s : ℕ) := (grid n k).filter fun z => z.1 + z.2 = s
def weight (n k i j : ℕ) : ℝ := (n * (j : ℝ) - k * (i : ℝ)) * a n i * a k j
def C (n k s : ℕ) := ∑ z ∈ diag n k s, weight n k z.1 z.2

lemma memD {n k s i j : ℕ} : (i,j) ∈ diag n k s ↔ i ≤ n ∧ j ≤ k ∧ i+j=s := by
  simp [diag, grid, and_assoc]

lemma pairs {n k s : ℕ} (σ : ℕ × ℕ → ℕ × ℕ)
    (h : ∀ z ∈ diag n k s, σ z ∈ diag n k s ∧ σ (σ z) = z) :
    C n k s + C n k s = ∑ z ∈ diag n k s,
      (weight n k z.1 z.2 + weight n k (σ z).1 (σ z).2) := by
  rw [sum_add_distrib]
  unfold C
  congr 1
  exact sum_bij' (fun z _ => σ z) (fun z _ => σ z)
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2) (fun z hz => (h z hz).2)
    (fun z hz => by rw [(h z hz).2])

lemma lowPart {n k : ℕ} (h : k < n) (i j : ℕ) :
    (k : ℝ) * a n j * a k i < n * a n i * a k j := by
  have hp := dp n
  have hq := dp k
  have hi := cp i
  have hj := cp j
  have hk : (k : ℝ) < n := by exact_mod_cast h
  unfold a
  field_simp
  have ht : 0 < ((n : ℝ) - k) * ((k+1)*(n+1) + j + (n+k+1)*(i : ℝ) + i*(j : ℝ)) :=
    mul_pos (sub_pos.mpr hk) (by positivity)
  linarith only [ht]

/- 低次项交换 i 与 j 配对。 -/
lemma low {n k s : ℕ} (h : k < n) (hs : s ≤ k) (hp : 0 < s) : 0 < C n k s := by
  have e := pairs (n := n) (k := k) (s := s) Prod.swap (by
    rintro ⟨i,j⟩ hz
    simp only [memD, Prod.swap_prod_mk] at *
    exact ⟨by omega, trivial⟩)
  have hh : 0 < C n k s + C n k s := by
    rw [e]
    apply sum_pos
    · rintro ⟨i,j⟩ hz
      obtain ⟨_, _, he⟩ := memD.mp hz
      simp only [Prod.swap_prod_mk, weight]
      have u := lowPart h i j
      have v := lowPart h j i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        push_cast
        linarith only [mul_lt_mul_of_pos_left u hj]
      · have hi' : (0 : ℝ) < i := by exact_mod_cast hi
        linarith only [mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg j),
          mul_lt_mul_of_pos_left v hi']
    · exact ⟨(0,s), memD.mpr (by omega)⟩
  linarith

def R (m i : ℕ) : ℝ :=
  ((2*i+1 : ℝ) / (2*(i+1))) * ((m+1+(i : ℝ)) / (m+1+i+1))

lemma rp (m i : ℕ) : 0 < R m i := by unfold R; positivity

lemma ar (m i : ℕ) : a m (i+1) = a m i * R m i := by
  have h := cr i
  unfold D at h
  unfold a R
  push_cast
  rw [← add_assoc ((m:ℝ)+1) (i:ℝ) 1]
  field_simp
  linear_combination D m * h

lemma rinc {m n i j : ℕ} (hm : m ≤ n) (hi : i < j) : R m i < R n j := by
  have h : (i : ℝ) < j := by exact_mod_cast hi
  have h' : (m : ℝ) ≤ n := by exact_mod_cast hm
  unfold R
  have h₁ : (2*i+1 : ℝ) / (2*(i+1)) < (2*j+1 : ℝ) / (2*(j+1)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have h₂ : (m+1+(i : ℝ)) / (m+1+i+1) < (n+1+(j : ℝ)) / (n+1+j+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  exact (mul_lt_mul_of_pos_right h₁ (by positivity)).trans
    (mul_lt_mul_of_pos_left h₂ (by positivity))

lemma shifted (k d : ℕ) :
    Monotone fun i => a (k+d) (d+i) / a k i := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [← Nat.add_assoc, ar k i]
  rw [ar (k+d) (d+i)]
  have hr : R k i ≤ R (k+d) (d+i) := by
    by_cases hd : d = 0
    · simp [hd]
    · exact (rinc (by omega) (by omega)).le
  apply (div_le_div_iff₀ (ap k i) (mul_pos (ap k i) (rp k i))).mpr
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos (ap (k+d) (d+i)) (ap k i)).le]

lemma highPart (k d i j : ℕ) (hi : i ≤ j) (hj : j ≤ k) :
    weight (k+d) k (d+i) j + weight (k+d) k (d+j) i ≤ 0 := by
  have h := (div_le_div_iff₀ (ap k i) (ap k j)).mp (shifted k d hi)
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast hi
  have h2 : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hp := mul_pos (ap (k+d) (d+i)) (ap k j)
  have hq := mul_pos (ap (k+d) (d+j)) (ap k i)
  unfold weight
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h
      (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h1)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr h2)) hp.le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr (h1.trans h2))) hq.le]

/- 高次项先从 i 减去差值 d = n-k，再和 j 交换。 -/
lemma high {n k s : ℕ} (h : k < n) (hs : n ≤ s) : C n k s ≤ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have e := pairs (n := k+d) (k := k) (s := s) (fun z => (d+z.2,z.1-d)) (by
    rintro ⟨i,j⟩ hz
    simp only [memD, Prod.mk.injEq] at *
    omega)
  have hh : C (k+d) k s + C (k+d) k s ≤ 0 := by
    rw [e]
    apply sum_nonpos
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj,he⟩ := memD.mp hz
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ i by omega)
    simp only [Nat.add_sub_cancel_left]
    rcases le_total t j with ht | ht
    · exact highPart k d t j ht hj
    · rw [add_comm]
      exact highPart k d j t ht (by omega)
  linarith

/- 负项的权比每个正项的权都大时，非正的和在加权后严格为负。 -/
lemma reweight {S : Finset ℕ} {b w : ℕ → ℝ}
    (hw : ∀ i ∈ S, 0 < w i)
    (h : ∀ i ∈ S, ∀ j ∈ S, 0 < b i → b j < 0 → w i < w j)
    (hneg : ∃ j ∈ S, b j < 0) (hs : ∑ i ∈ S, b i ≤ 0) :
    ∑ i ∈ S, b i * w i < 0 := by
  obtain ⟨j,hj,bj⟩ := hneg
  by_cases hp : ∃ i ∈ S, 0 < b i
  · obtain ⟨i,hi,hm⟩ := exists_max_image (S.filter fun i => 0 < b i) w
      (by simpa [Finset.Nonempty] using hp)
    obtain ⟨hi,bi⟩ := mem_filter.mp hi
    calc
      _ < ∑ l ∈ S, b l * w i := by
        apply sum_lt_sum
        · intro l hl
          rcases lt_trichotomy (b l) 0 with bl | bl | bl
          · exact mul_le_mul_of_nonpos_left (h i hi l hl bi bl).le bl.le
          · simp [bl]
          · exact mul_le_mul_of_nonneg_left (hm l (mem_filter.mpr ⟨hl,bl⟩)) bl.le
        · exact ⟨j,hj,mul_lt_mul_of_neg_left (h i hi j hj bi bj) bj⟩
      _ ≤ 0 := by rw [← sum_mul]; exact mul_nonpos_of_nonpos_of_nonneg hs (hw i hi).le
  · push Not at hp
    exact sum_neg' (fun i hi => mul_nonpos_of_nonpos_of_nonneg (hp i hi) (hw i hi).le)
      ⟨j,hj,mul_neg_of_neg_of_pos bj (hw j hj)⟩

lemma middle {n k s : ℕ} (hs : k ≤ s) (hn : s ≤ n) :
    C n k s = ∑ j ∈ range (k+1), weight n k (s-j) j := by
  symm
  apply sum_bij' (fun j _ => (s-j,j)) (fun z _ => z.2)
  · intro j hj
    rw [mem_range] at hj
    exact memD.mpr (by omega)
  · rintro ⟨i,j⟩ hz
    exact mem_range.mpr (Nat.lt_succ_of_le (memD.mp hz).2.1)
  · intros; rfl
  · rintro ⟨i,j⟩ hz
    have := memD.mp hz
    change (s-j,j) = (i,j)
    rw [← this.2.2, Nat.add_sub_cancel]
  · intros; rfl

/- 中间段固定 j，提高一次总次数。负项对应更大的 i，因而增长因子更大。 -/
lemma step {n k s : ℕ} (hs : k ≤ s) (hn : s < n) (hc : C n k s < 0) :
    C n k (s+1) < 0 := by
  rw [middle hs hn.le] at hc
  rw [middle (by omega) hn]
  let b := fun i => weight n k (s-i) i
  let w := fun i => R n (s-i)
  have neg : ∃ i ∈ range (k+1), b i < 0 := by
    by_contra! h
    exact hc.not_ge (sum_nonneg h)
  have order : ∀ i ∈ range (k+1), ∀ j ∈ range (k+1), 0 < b i → b j < 0 → w i < w j := by
    intro i hi j hj h₁ h₂
    rw [mem_range] at hi hj
    unfold b weight at h₁ h₂
    have p := pos_of_mul_pos_left (pos_of_mul_pos_left h₁ (ap k i).le) (ap n (s-i)).le
    have q := neg_of_mul_neg_left (neg_of_mul_neg_left h₂ (ap k j).le) (ap n (s-j)).le
    have lt : j < i := by
      by_contra! e
      have e₁ : (i : ℝ) ≤ j := by exact_mod_cast e
      have e₂ : ((s-j : ℕ) : ℝ) ≤ (s-i : ℕ) := by exact_mod_cast (show s-j ≤ s-i by omega)
      linarith only [p,q,mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg k)]
    exact rinc le_rfl (by omega)
  refine lt_of_le_of_lt (sum_le_sum ?_) (reweight (b := b) (w := w)
    (fun _ _ => rp _ _) order neg hc.le)
  intro i hi
  rw [mem_range] at hi
  unfold b w weight
  rw [show s+1-i=s-i+1 by omega, ar, Nat.cast_add, Nat.cast_one]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (mul_pos (mul_pos (ap n (s-i)) (rp n (s-i))) (ap k i)).le]

lemma signOrder {n k : ℕ} (h : k < n) {i j : ℕ}
    (hi : 0 < C n k i) (hj : C n k j < 0) : i < j := by
  have hn : i < n := lt_of_not_ge fun e => hi.not_ge (high h e)
  have hk : k ≤ j := by
    by_contra! he
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · have hz : C n k 0 = 0 := by
        apply sum_eq_zero
        rintro ⟨r,t⟩ ht
        have := memD.mp ht
        simp [show r=0 by omega, show t=0 by omega, weight]
      linarith
    · exact hj.not_ge (low h he.le hp).le
  by_contra! hjj
  suffices ∀ t, j ≤ t → t ≤ n → C n k t < 0 from hi.not_ge (this i hjj hn.le).le
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hj
  | succ t ht ih => exact fun htn => step (by omega) htn (ih (by omega))

def H (n k : ℕ) (u : ℝ) := ∑ i ∈ range (n+k+1), C n k i * u^i

lemma cross {n k : ℕ} (h : k < n) (hk : 0 < k) {u v : ℝ}
    (hu : 0 < u) (hv : u < v) (he : H n k u ≤ 0) : H n k v < 0 := by
  let b := fun i => C n k i * u^i
  let w := fun i : ℕ => (v/u)^i
  have hw : 1 < v/u := (one_lt_div hu).mpr hv
  have hp : 0 < b 1 := mul_pos (low h hk (by omega)) (pow_pos hu 1)
  have neg : ∃ j ∈ range (n+k+1), b j < 0 := by
    by_contra! hn
    exact he.not_gt (sum_pos' hn ⟨1,mem_range.mpr (by omega),hp⟩)
  have order : ∀ i ∈ range (n+k+1), ∀ j ∈ range (n+k+1), 0 < b i → b j < 0 → w i < w j := by
    intro i _ j _ hi hj
    exact pow_lt_pow_right₀ hw (signOrder h
      (pos_of_mul_pos_left hi (pow_pos hu i).le) (neg_of_mul_neg_left hj (pow_pos hu j).le))
  have e := reweight (b := b) (w := w) (fun i _ => pow_pos (zero_lt_one.trans hw) i)
    order neg he
  have eq : H n k v = ∑ i ∈ range (n+k+1), b i * w i := by
    apply sum_congr rfl
    intro i _
    unfold b w
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hu.ne']
  exact eq.symm ▸ e

def L (m : ℕ) (u : ℝ) := ∑ i ∈ range (m+1), i * (a m i * u^i)

lemma expand (n k : ℕ) (u : ℝ) :
    H n k u = n * (F n u * L k u) - k * (L n u * F k u) := by
  let f := fun z : ℕ × ℕ => weight n k z.1 z.2 * u ^ (z.1 + z.2)
  have eg : H n k u = ∑ z ∈ grid n k, f z := by
    have h : ∀ z ∈ grid n k, z.1 + z.2 ∈ range (n+k+1) := by
      intro z hz
      simp [grid] at hz
      rw [mem_range]
      omega
    rw [← sum_fiberwise_of_maps_to (g := fun z => z.1 + z.2) h f]
    apply sum_congr rfl
    intro i _
    unfold C diag
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    unfold f
    rw [(mem_filter.mp hz).2]
  rw [eg]
  unfold grid L F
  rw [sum_product, sum_mul_sum, sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [f,weight,pow_add]
  ring

lemma dF (m : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (F m) (L m u / u) u := by
  unfold F L
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_id' u).pow i).const_mul (a m i) using 1 <;> try rfl
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

def G (n k : ℕ) (u : ℝ) := n * Real.log (F k u) - k * Real.log (F n u)

lemma dG (n k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G n k) (H n k u / (u * F n u * F k u)) u := by
  have hn := fp n hu
  have hk := fp k hu
  convert (((dF k hu).log hk.ne').const_mul (n : ℝ)).sub
    (((dF n hu).log hn.ne').const_mul (k : ℝ)) using 1 <;> try rfl
  rw [expand]
  field_simp

lemma gMVT (n k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ t ∈ Set.Ioo u v, H n k t / (t * F n t * F k t) = (G n k v - G n k u) / (v-u) := by
  apply exists_hasDerivAt_eq_slope (G n k) (fun t => H n k t / (t * F n t * F k t)) hv
  · intro x hx
    exact (dG n k (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    exact dG n k (hu.trans hx.1)

lemma noCross {n k : ℕ} (h : k < n) (hk : 0 < k) {u v : ℝ}
    (hu : 0 < u) (hv : u < v) (hv1 : v < 1)
    (hu' : F n u ^ k ≤ F k u ^ n) (hv' : F k v ^ n ≤ F n v ^ k) : False := by
  have pv := hu.trans hv
  have gu : 0 ≤ G n k u := by
    have he := Real.log_le_log (pow_pos (fp n hu) k) hu'
    rw [Real.log_pow, Real.log_pow] at he
    exact sub_nonneg.mpr he
  have gv : G n k v ≤ 0 := by
    have he := Real.log_le_log (pow_pos (fp k pv) n) hv'
    rw [Real.log_pow, Real.log_pow] at he
    exact sub_nonpos.mpr he
  have g1 : G n k 1 = 0 := by simp [G, f1]
  obtain ⟨x,⟨hx,hxv⟩,ex⟩ := gMVT n k hu hv
  obtain ⟨y,⟨hvy,_⟩,ey⟩ := gMVT n k pv hv1
  have px := hu.trans hx
  have py := pv.trans hvy
  have hn : H n k x ≤ 0 := by
    rw [div_eq_iff (mul_pos (mul_pos px (fp n px)) (fp k px)).ne'] at ex
    rw [ex]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gv.trans gu)) (sub_nonneg.mpr hv.le))
      (mul_pos (mul_pos px (fp n px)) (fp k px)).le
  have hp : H n k y < 0 := cross h hk px (hxv.trans hvy) hn
  rw [g1] at ey
  exact (div_neg_of_neg_of_pos hp (mul_pos (mul_pos py (fp n py)) (fp k py))).not_ge
    (ey.symm ▸ div_nonneg (sub_nonneg.mpr gv) (sub_nonneg.mpr hv1.le))

lemma second {n k : ℕ} (h : k < n) (hk : 0 < k)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : B k n t < B n k t := by
  apply sub_pos.mp
  apply compareB (g := fun x => B n k x - B k n x)
    (d := fun x => D n * D k * U x ^ N n k * F k (U x)^n -
      D k * D n * U x ^ N k n * F n (U x)^k)
    (fun x => (dB n k x).sub (dB k n x)) (by simp [B]) (by simp [B]) _ ht
  intro x y hx hxy hy hdx hdy
  have px := up (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx,hxy.trans hy⟩)
  have py := up (show y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx.trans hxy,hy⟩)
  have en : N k n = N n k := by unfold N; ring
  rw [en, mul_comm (D k) (D n)] at hdx hdy
  apply noCross h hk py (udec hx.le hxy) (by simpa [U] using udec le_rfl hx)
  · exact le_of_mul_le_mul_left (sub_nonneg.mp hdy)
      (mul_pos (mul_pos (dp n) (dp k)) (pow_pos py _))
  · exact le_of_mul_le_mul_left (sub_nonpos.mp hdx)
      (mul_pos (mul_pos (dp n) (dp k)) (pow_pos px _))

lemma recW (p : ℝ) (a b : ℕ) :
    W p (a+1) (b+1) = p * W p a (b+1) + (1-p) * W p (a+1) b := by rw [W]

/- 对手的目标提高一轮，己方增加的胜率等于恰在该比分获胜的概率。 -/
lemma diff (p : ℝ) (a b : ℕ) :
    W p (a+1) (b+1) - W p (a+1) b =
    ((a+b).choose b : ℝ) * p^(a+1) * (1-p)^b := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp [W]
    | succ b ih =>
      simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_one] at ih ⊢
      rw [pow_succ]
      have h1 := recW p 0 (b+1)
      have h2 := recW p 0 b
      simp only [W.eq_1] at h1 h2
      linear_combination h1 - h2 + (1-p) * ih
  | succ a ih =>
    induction b with
    | zero =>
      have h := ih 0
      have e := recW p (a+1) 0
      simp only [W.eq_2, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero] at h e ⊢
      rw [pow_succ p (a+1)]
      linear_combination e + p * h
    | succ b hb =>
      rw [show a+1+(b+1) = (a+1+b)+1 by omega, Nat.choose_succ_succ,
        show a+1+b = a+(b+1) by omega, Nat.cast_add, pow_succ p (a+1), pow_succ (1-p) b]
      rw [show a+1+b = a+(b+1) by omega] at hb
      have h := ih (b+1)
      rw [pow_succ (1-p) b] at h
      linear_combination recW p (a+1) (b+1) - recW p (a+1) b + p * h + (1-p) * hb

lemma compW (p : ℝ) (a b : ℕ) (h : 0 < a + b) :
    W p a b + W (1-p) b a = 1 := by
  induction a generalizing b with
  | zero => cases b <;> first | omega | simp [W]
  | succ a ih =>
    induction b with
    | zero => simp [W]
    | succ b hb =>
      rw [recW p a b, recW (1-p) b a]
      linear_combination p * ih (b+1) (by omega) + (1-p) * hb (by omega)

lemma central (m : ℕ) :
    ((m+1).centralBinom : ℝ) = 2 * ((m+(m+1)).choose (m+1) : ℝ) := by
  unfold Nat.centralBinom
  rw [show 2*(m+1) = m+(m+1)+1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_add (a := m) (b := m+1)]
  push_cast
  ring

lemma biasW (p : ℝ) (m : ℕ) :
    2 * W p (m+1) (m+1) - 1 = bias m (2*p-1) := by
  induction m with
  | zero =>
    rw [bz]
    simp [W]
  | succ m ih =>
    have h := diff p m (m+1)
    have h' := diff (1-p) m (m+1)
    rw [show 1-(1-p) = p by ring] at h'
    have e : c (m+1) * (1-(2*p-1)^2)^(m+1) =
        2 * ((m+(m+1)).choose (m+1) : ℝ) * p^(m+1) * (1-p)^(m+1) := by
      rw [c, central, show 1-(2*p-1)^2 = 4*p*(1-p) by ring, mul_pow, mul_pow]
      field_simp
    unfold bias at ih ⊢
    rw [sum_range_succ, e]
    linear_combination ih + 2 * recW p (m+1) (m+1) + 2*p*h +
      2*(1-p)*(compW p (m+2) (m+1) (by omega) - compW p (m+1) (m+1) (by omega) - h')

lemma setBias (p : ℝ) (n k : ℕ) :
    P p (n+1) (k+1) = (1 + bias n (bias k (2*p-1))) / 2 := by
  unfold P
  rw [← biasW p k, ← biasW]
  ring

end Tennis
open Tennis

theorem OMA.solution : type_of% @OMA.S_mo_286370_c2.main := by
  intro p hp hp' n k hn hk
  obtain _ | n := n
  · omega
  obtain _ | k := k
  · omega
  have ht : 2*p-1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hn' : 0 < n := by omega
  have hk' : 0 < k := by omega
  have he : (n+1)*(k+1) = N n k + 1 := by unfold N; ring
  rw [he]
  rw [setBias, setBias p (N n k) 0, setBias p 0 (N n k), setBias p k n, bz, bz]
  refine ⟨⟨?_,rfl⟩,?_⟩
  · have hb := first n k hn' hk' ht
    unfold B at hb
    linarith
  · intro h
    have hb := second (n := n) (by omega) hk' ht
    unfold B at hb
    linarith
