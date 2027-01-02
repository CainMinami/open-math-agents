import OMAStatements.S_oeis_a092468_c2

open OMA.S_oeis_a092468_c2 Finset Filter Topology
noncomputable section
namespace A92468

abbrev T := ℕ × ℕ × ℕ
def I (t : T) : ℝ := t.1
def J (t : T) : ℝ := t.2.1
def K (t : T) : ℝ := t.2.2
def N (t : T) : ℝ := I t + J t + 3 * K t
def X (t : T) : T := (t.1+1,t.2.1,t.2.2)
def Y (t : T) : T := (t.1,t.2.1+1,t.2.2)
def Z (t : T) : T := (t.1,t.2.1,t.2.2+1)
def E (n : ℕ) (f : T → ℝ) : ℝ := ∑ t ∈ triples n, weight t * f t
def b (n : ℕ) := E n (fun _ => 1)

lemma mem {n : ℕ} {t : T} : t ∈ triples n ↔ t.1 + t.2.1 + t.2.2 = n := by
  simp only [triples, mem_filter, mem_product, mem_range]
  omega

lemma coords {n : ℕ} {t : T} (h : t ∈ triples n) :
    I t + J t + K t = n ∧ 0 ≤ I t ∧ 0 ≤ J t ∧ 0 ≤ K t := by
  unfold I J K
  exact ⟨by exact_mod_cast mem.mp h, by positivity, by positivity, by positivity⟩

lemma wp (t : T) : 0 < weight t := by
  unfold weight
  positivity

lemma bp (n : ℕ) : 0 < b n := by
  apply sum_pos
  · intro t _
    exact mul_pos (wp t) one_pos
  · exact ⟨(n,0,0), mem.mpr (by simp)⟩

lemma mono {n : ℕ} {f g : T → ℝ} (h : ∀ t ∈ triples n, f t ≤ g t) : E n f ≤ E n g :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (wp t).le

lemma eqE {n : ℕ} {f g : T → ℝ} (h : ∀ t ∈ triples n, f t = g t) : E n f = E n g :=
  sum_congr rfl fun t ht => congrArg (weight t * ·) (h t ht)

lemma add (n : ℕ) (f g : T → ℝ) : E n (fun t => f t + g t) = E n f + E n g := by
  simp [E, mul_add, sum_add_distrib]
lemma sub (n : ℕ) (f g : T → ℝ) : E n (fun t => f t - g t) = E n f - E n g := by
  simp [E, mul_sub, sum_sub_distrib]
lemma scale (n : ℕ) (c : ℝ) (f : T → ℝ) : E n (fun t => c * f t) = c * E n f := by
  simp only [E, mul_sum, mul_left_comm c]
lemma constE (n : ℕ) (c : ℝ) : E n (fun _ => c) = c * b n := by
  simp [b, E, sum_mul, mul_comm c]

lemma shift (n : ℕ) (u : T → T) (c d : T → ℝ) (f : T → ℝ)
    (inj : Function.Injective u)
    (into : ∀ t ∈ triples n, u t ∈ triples (n+1))
    (back : ∀ t ∈ triples (n+1), c t ≠ 0 → ∃ s ∈ triples n, u s = t)
    (step : ∀ t, weight (u t) * c (u t) = weight t * d t) :
    E (n+1) (fun t => c t * f t) = E n (fun t => d t * f (u t)) := by
  unfold E
  rw [← sum_subset (show (triples n).image u ⊆ triples (n+1) from
    image_subset_iff.mpr into) (by
      intro t ht h
      have hc : c t = 0 := by
        by_contra hn
        exact h (mem_image.mpr (back t ht hn))
      simp [hc]), sum_image inj.injOn]
  apply sum_congr rfl
  intro t _
  rw [← mul_assoc, step, mul_assoc]

def A (t : T) := 3*K t * (3*K t-1) * (3*K t-2)
def B (t : T) := (N t+2)*(N t+1)

lemma shiftX (n : ℕ) (f : T → ℝ) :
    E (n+1) (fun t => I t * f t) =
    E n (fun t => (N t+1) * f (X t)) := by
  apply shift n X I (fun t => N t+1) f
  · rintro ⟨i,j,k⟩ ⟨l,m,p⟩
    simp [X]
  · rintro ⟨i,j,k⟩ h
    simp only [mem, X] at *
    omega
  · rintro ⟨i,j,k⟩ h hc
    cases i with
    | zero => simp [I] at hc
    | succ m =>
      refine ⟨(m,j,k), mem.mpr ?_, rfl⟩
      simp only [mem] at h
      dsimp
      omega
  · rintro ⟨i,j,k⟩
    simp only [weight, X, I, N, I, J, K]
    rw [show i+1+j+3*k = i+j+3*k+1 by omega]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp

lemma shiftY (n : ℕ) (f : T → ℝ) :
    E (n+1) (fun t => J t * f t) =
    E n (fun t => (N t+1) * f (Y t)) := by
  apply shift n Y J (fun t => N t+1) f
  · rintro ⟨i,j,k⟩ ⟨l,m,p⟩
    simp [Y]
  · rintro ⟨i,j,k⟩ h
    simp only [mem, Y] at *
    omega
  · rintro ⟨i,j,k⟩ h hc
    cases j with
    | zero => simp [J] at hc
    | succ m =>
      refine ⟨(i,m,k), mem.mpr ?_, rfl⟩
      simp only [mem] at h
      dsimp
      omega
  · rintro ⟨i,j,k⟩
    simp only [weight, Y, J, N, I, J, K]
    rw [show i+(j+1)+3*k = i+j+3*k+1 by omega]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp

lemma shiftZ (n : ℕ) (f : T → ℝ) :
    E (n+1) (fun t => A t * f t) =
    E n (fun t => ((N t+3)*B t) * f (Z t)) := by
  apply shift n Z A (fun t => (N t+3)*B t) f
  · rintro ⟨i,j,k⟩ ⟨l,m,p⟩
    simp [Z]
  · rintro ⟨i,j,k⟩ h
    simp only [mem, Z] at *
    omega
  · rintro ⟨i,j,k⟩ h hc
    cases k with
    | zero => simp [A, K] at hc
    | succ m =>
      refine ⟨(i,j,m), mem.mpr ?_, rfl⟩
      simp only [mem] at h
      dsimp
      omega
  · rintro ⟨i,j,k⟩
    simp only [weight, Z, A, B, N, I, J, K]
    rw [show i+j+3*(k+1) = i+j+3*k+3 by omega, show 3*(k+1) = 3*k+3 by omega]
    simp only [Nat.factorial_succ]
    push_cast
    rw [show (3:ℝ)*(k+1)-1 = 3*k+1+1 by ring,
        show (3:ℝ)*(k+1)-2 = 3*k+1 by ring, show (3:ℝ)*(k+1) = 3*k+1+1+1 by ring]
    field_simp
    ring


/- 根式给出的 L 满足 (L - 2)^3 = L^2。r 是 k/n 的集中位置。 -/
def r : ℝ := (L-2)/(L+4)

lemma polyL : (L-2)^3 = L^2 := by
  let u := (73 + 6 * Real.sqrt 87) ^ (1 / 3 : ℝ)
  have hu : u ^ 3 = 73 + 6 * Real.sqrt 87 := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have up : 0 < u := by unfold u; positivity
  have h : u^6 - 146*u^3 + 2197 = 0 := by
    rw [show u^6 = (u^3)^2 by ring, hu]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 87 by norm_num)]
  change (u/3 + 13/(3*u) + 7/3 - 2)^3 = (u/3 + 13/(3*u) + 7/3)^2
  field_simp
  linear_combination h

lemma lp : 2 < L := by
  unfold L
  have h : 0 < (73 + 6 * Real.sqrt 87) ^ (1 / 3 : ℝ) := by positivity
  linarith [show 0 < 13 / (3 * (73 + 6 * Real.sqrt 87) ^ (1 / 3 : ℝ)) by positivity]

lemma poly : 58*r^3 - 3*r - 1 = 0 := by
  have h : 0 < L+4 := by linarith [lp]
  unfold r
  field_simp
  linear_combination 54 * polyL

lemma rp : 0 < r := div_pos (by linarith [lp]) (by linarith [lp])

lemma ru : r < 1/3 := by
  by_contra! h
  have h' : 58*r^2-3 ≥ 31/9 := by nlinarith
  nlinarith [mul_le_mul h h' (by norm_num) rp.le, poly]

lemma slope : 4 ≤ 58*r^2 := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h rp, poly, ru]

lemma rate : 2*(1+2*r)/(1-r) = L := by
  rw [div_eq_iff (by linarith [ru] : 1-r ≠ 0)]
  have h : 0 < L+4 := by linarith [lp]
  unfold r
  field_simp
  ring

/- 对 i 和 j 的移位给出横向偏差的精确二阶矩。 -/
lemma transverse (n : ℕ) :
    E (n+1) (fun t => (I t - J t)^2) ≤ ((n:ℝ)+1) * b (n+1) := by
  have h := shiftX n (fun t => I t - J t - 1)
  have h' := shiftY n (fun t => I t - J t + 1)
  have he : E n (fun t => (N t+1) * (I (X t) - J (X t) - 1)) =
      E n (fun t => (N t+1) * (I (Y t) - J (Y t) + 1)) := by
    apply eqE
    intro t _
    simp only [I,J,X,Y,Nat.cast_add,Nat.cast_one]
    ring
  have m : E (n+1) (fun t => (I t - J t)^2) ≤
      E (n+1) (fun t => (I t * (I t - J t - 1) - J t * (I t - J t + 1)) + ((n:ℝ)+1)) := by
    apply mono
    intro t ht
    obtain ⟨e,_,_,hk⟩ := coords ht
    push_cast at e
    nlinarith
  rw [add, sub, constE, h, h', he, sub_self, zero_add] at m
  exact m

lemma balance (n : ℕ) (c : ℝ) :
    2 * E (n+1) (fun t => A t * (K t-c)) =
    E (n+1) (fun t => (I t + J t) * (B t * (K t-c+1))) := by
  simp_rw [add_mul (I _) (J _) (B _ * _)]
  rw [add, shiftX, shiftY, shiftZ, ← add, ← scale]
  apply eqE
  intro t _
  simp only [N, B, X, Y, Z, I, J, K, Nat.cast_add, Nat.cast_one]
  ring

/- 主项 (58k³-3n²k-n³)(k-rn) 控制 n²(k-rn)²。 -/
lemma coercive (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 * (y-r*x)^2 ≤ (58*y^3-3*x^2*y-x^3)*(y-r*x) := by
  have hh : x^2 ≤ 58*(y^2+y*(r*x)+(r*x)^2)-3*x^2 := by
    have h := rp
    nlinarith only [mul_le_mul_of_nonneg_right slope (sq_nonneg x), sq_nonneg y,
      show 0 ≤ y*(r*x) by positivity]
  calc
    _ ≤ (58*(y^2+y*(r*x)+(r*x)^2)-3*x^2)*(y-r*x)^2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by linear_combination -(x^3*(y-r*x)) * poly

lemma drift (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    x^2*(y-r*x)^2 ≤ 2*(3*y*(3*y-1)*(3*y-2)*(y-r*x)) -
      (x-y)*(((x+2*y+2)*(x+2*y+1))*(y-r*x+1)) + 100*x^3 := by
  have x0 : 0 ≤ x := by linarith
  have h1 : x ≤ x^2 := by nlinarith
  have h2 : y^2 ≤ x^2 := by nlinarith
  have h3 : 0 ≤ x*y := by positivity
  have h4 : x*y ≤ x^2 := by nlinarith
  have he : |54*y^2-12*y+(x-y)*(3*(x+2*y)+2)| ≤ 78*x^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hd : |y-r*x| ≤ x := by
    apply abs_le.mpr
    constructor <;> nlinarith [rp,ru]
  have hmul := le_trans (le_abs_self _) (by
    rw [abs_mul]
    exact mul_le_mul he hd (abs_nonneg _) (by positivity) :
      |(54*y^2-12*y+(x-y)*(3*(x+2*y)+2))*(y-r*x)| ≤ 78*x^2*x)
  have hb : (x-y)*((x+2*y+2)*(x+2*y+1)) ≤ x*(5*x*(4*x)) := by
    exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)) (by positivity) x0
  linarith only [hmul, hb, coercive x y x0 hy, show 0 ≤ x^3 by positivity]

lemma longitudinal (n : ℕ) :
    E (n+1) (fun t => (K t-r*((n:ℝ)+1))^2) ≤ 100*((n:ℝ)+1)*b (n+1) := by
  let x : ℝ := (n:ℝ)+1
  have hm : E (n+1) (fun t => x^2 * (K t-r*x)^2) ≤
      E (n+1) (fun t => (2 * (A t * (K t-r*x)) -
        (I t + J t) * (B t * (K t-r*x+1))) + 100*x^3) := by
    apply mono
    intro t ht
    obtain ⟨e,hi,hj,hk⟩ := coords ht
    push_cast at e
    change I t + J t + K t = x at e
    unfold A B N
    rw [show I t + J t = x - K t by linarith, show x-K t+3*K t = x+2*K t by ring]
    exact drift x (K t) (by unfold x; simp) hk (by linarith)
  rw [scale, add, sub, scale, balance, sub_self, zero_add, constE] at hm
  apply le_of_mul_le_mul_left _ (show 0 < x^2 by unfold x; positivity)
  change _ ≤ x^2 * (100*x*b (n+1))
  linarith only [hm]

def D (n : ℕ) (t : T) := |I t-J t| + |K t-r*n|
def err (n : ℕ) := E n (D n) / (n * b n)
def μ (n : ℕ) := E n K / (n * b n)

lemma second (n : ℕ) (hn : 0 < n) :
    E n (fun t => D n t ^ 2) ≤ 202*(n:ℝ)*b n := by
  obtain _|n := n
  · omega
  have h : E (n+1) (fun t => D (n+1) t ^ 2) ≤
      E (n+1) (fun t => 2 * ((I t-J t)^2 + (K t-r*((n:ℝ)+1))^2)) := by
    apply mono
    intro t _
    unfold D
    push_cast
    have m : ∀ a b : ℝ, (|a|+|b|)^2 ≤ 2*(a^2+b^2) := by
      intro a b
      nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
    exact m _ _
  rw [scale, add] at h
  push_cast
  linarith only [h, transverse n, longitudinal n]

lemma variance (n : ℕ) (f : T → ℝ) : (E n f)^2 ≤ E n (fun t => f t ^ 2) * b n := by
  let c := E n f / b n
  have hc : c * b n = E n f := div_mul_cancel₀ _ (bp n).ne'
  have h : E n (fun _ => (0:ℝ)) ≤ E n (fun t => (f t ^ 2 - (2*c) * f t) + c^2) := by
    apply mono
    intro t _
    nlinarith [sq_nonneg (f t-c)]
  rw [constE, add, sub, scale, constE, zero_mul] at h
  have h' : c * E n f ≤ E n (fun t => f t ^ 2) := by
    linarith only [h, congrArg (c * ·) hc]
  have h'' := mul_le_mul_of_nonneg_right h' (bp n).le
  rwa [mul_right_comm c, hc, ← sq] at h''

lemma err_lim : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (202 / (n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (202:ℝ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (neg_zero (G := ℝ) ▸ h.neg) h
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hb := bp n
    have hh := (variance n (D n)).trans
      (mul_le_mul_of_nonneg_right (second n hn) hb.le)
    have hsq : err n ^ 2 ≤ 202/(n:ℝ) := by
      unfold err
      rw [div_pow, div_le_div_iff₀ (by positivity) hn']
      linarith only [mul_le_mul_of_nonneg_right hh hn'.le]
    have ha := Real.sq_sqrt (show 0 ≤ 202/(n:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (202/(n:ℝ))]

lemma mean_lim : Tendsto μ atTop (𝓝 r) := by
  have low : Tendsto (fun n => r - err n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub err_lim
  have high : Tendsto (fun n => r + err n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add err_lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := bp n
    have h : E n (fun _ => r * n) ≤ E n (fun t => K t + D n t) := by
      apply mono
      intro t _
      unfold D
      linarith [neg_le_abs (K t-r*n), abs_nonneg (I t-J t)]
    have h' : E n K ≤ E n (fun t => r * n + D n t) := by
      apply mono
      intro t _
      unfold D
      linarith [le_abs_self (K t-r*n), abs_nonneg (I t-J t)]
    rw [constE, add] at h
    rw [add, constE] at h'
    unfold μ err
    field_simp
    linarith

/- 对称化时 i=j 的项被计算两次。用 i 方向与 j 方向的移位控制它。 -/
def F (t : T) := I t * (if I t ≤ J t then (1:ℝ) else 0) -
                  J t * (if I t < J t then (1:ℝ) else 0)

lemma edge (n : ℕ) (hn : 0 < n) : E n F ≤ 0 := by
  obtain _|n := n
  · omega
  unfold F
  rw [sub, shiftX, shiftY, sub_nonpos]
  apply mono
  intro t _
  have hn' : 0 ≤ N t + 1 := by unfold N I J K; positivity
  apply mul_le_mul_of_nonneg_left _ hn'
  simp only [I,J,X,Y,Nat.cast_add,Nat.cast_one]
  split_ifs <;> linarith

def P (t : T) : ℝ := if K t ≤ J t ∧ J t ≤ I t then 1 else 0
def swap (t : T) : T := (t.2.1,t.1,t.2.2)

lemma ordered (n : ℕ) : E n P = a n := by
  unfold E a P I J K
  rw [sum_filter]
  simp

lemma exchanged (n : ℕ) : E n (fun t => P (swap t)) = a n := by
  rw [← ordered]
  unfold E
  apply sum_bij' (fun t _ => swap t) (fun t _ => swap t)
  · intro t ht
    simp only [mem] at *
    simp only [swap]
    omega
  · intro t ht
    simp only [mem] at *
    simp only [swap]
    omega
  · intro t _
    rfl
  · intro t _
    rfl
  · intro t _
    have h : weight (swap t) = weight t := by
      simp only [weight, swap, add_comm t.2.1 t.1, mul_comm (t.2.1.factorial : ℝ) (t.1.factorial : ℝ)]
    rw [h]

lemma point (n : ℕ) (t : T) (ht : t ∈ triples n) :
    |(1-3*r)*n*(P t+P (swap t)-1)| ≤ 6 * D n t + 2 * F t := by
  obtain ⟨e,hi,hj,hk⟩ := coords ht
  have h0 : 0 ≤ (1-3*r)*n := mul_nonneg (by linarith [ru]) (by positivity)
  have h1 := le_abs_self (I t-J t)
  have h2 := neg_le_abs (I t-J t)
  have h3 := le_abs_self (K t-r*n)
  have h4 := neg_le_abs (K t-r*n)
  have h5 := mul_nonneg rp.le (Nat.cast_nonneg (α := ℝ) n)
  have hp : P (swap t) = if K t ≤ I t ∧ I t ≤ J t then 1 else 0 := rfl
  rw [hp]
  unfold D F P
  apply abs_le.mpr
  rcases lt_trichotomy (I t) (J t) with h|h|h
  · simp only [h.le,h,not_le.mpr h, and_false, and_true, if_true, if_false]
    split_ifs <;> constructor <;> linarith
  · rw [h] at e h1 h2
    simp only [h,le_refl,lt_self_iff_false,and_true,if_true,if_false]
    split_ifs <;> constructor <;> linarith
  · simp only [h.le, not_le.mpr h, not_lt.mpr h.le, and_false,and_true,if_false]
    split_ifs <;> constructor <;> linarith

lemma compare_sum (n : ℕ) (hn : 0 < n) :
    |(1-3*r)*n*(a n+a n-b n)| ≤ 6 * E n (D n) := by
  have hh : |E n (fun t => (1-3*r)*n*(P t+P (swap t)-1))| ≤
      E n (fun t => 6 * D n t + 2 * F t) := by
    unfold E
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro t ht
    rw [abs_mul, abs_of_pos (wp t)]
    exact mul_le_mul_of_nonneg_left (point n t ht) (wp t).le
  rw [scale, sub, add, ordered, exchanged, constE, one_mul, add, scale, scale] at hh
  linarith only [hh, edge n hn]

def fraction (n : ℕ) := 2 * a n / b n

lemma fraction_lim : Tendsto fraction atTop (𝓝 1) := by
  have hr : 0 < 1-3*r := by linarith [ru]
  have h : Tendsto (fun n => 6 * err n / (1-3*r)) atTop (𝓝 0) := by
    simpa using ((err_lim.const_mul 6).div_const (1-3*r))
  have lo : Tendsto (fun n => 1 - 6 * err n / (1-3*r)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  have hi : Tendsto (fun n => 1 + 6 * err n / (1-3*r)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := bp n
    obtain ⟨h1,h2⟩ := abs_le.mp (compare_sum n hn)
    unfold fraction err
    field_simp
    linarith only [h1,h2]

/- 对不限制下标顺序的全和 b，相邻两层的关系只用到 k 的一阶矩。 -/
lemma recurrence (n : ℕ) :
    ((n:ℝ)+1)*b (n+1) - E (n+1) K =
      2 * (((n:ℝ)+1)*b n + 2 * E n K) := by
  have h := shiftX n (fun _ => 1)
  have h' := shiftY n (fun _ => 1)
  simp only [mul_one] at h h'
  have e : E (n+1) (fun t => I t + J t) = E (n+1) (fun t => ((n:ℝ)+1) - K t) := by
    apply eqE
    intro t ht
    have hc := (coords ht).1
    push_cast at hc
    linarith
  have e' : E n (fun t => N t + 1) = E n (fun t => ((n:ℝ)+1) + 2 * K t) := by
    apply eqE
    intro t ht
    unfold N
    linarith [(coords ht).1]
  rw [add, sub, constE, h, h', e', add, constE, scale] at e
  linarith only [e]

lemma ratio_eq (n : ℕ) (hn : 0 < n) :
    b (n+1) / b n * (1 - μ (n+1)) =
      2 * (1 + 2 * (1 - 1/((n:ℝ)+1)) * μ n) := by
  have hb := bp n
  have hb' := bp (n+1)
  unfold μ
  push_cast
  field_simp
  linarith only [recurrence n, congrArg (fun x : ℝ => (n:ℝ) * x) (recurrence n)]

lemma ratio_lim : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ => 1 - 1/((n:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
    have he : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop he)
  have h2 : Tendsto (fun n => 1 - μ (n+1)) atTop (𝓝 (1-r)) :=
    tendsto_const_nhds.sub (mean_lim.comp (tendsto_add_atTop_nat 1))
  have h3 : Tendsto (fun n : ℕ => 2 * (1 + 2 * (1 - 1/((n:ℝ)+1)) * μ n))
      atTop (𝓝 (2 * (1+2*r))) := by
    simpa using ((((h1.const_mul 2).mul mean_lim).const_add 1).const_mul 2)
  have hn : 1-r ≠ 0 := by linarith [ru]
  rw [← rate]
  apply (h3.div h2 hn).congr'
  filter_upwards [eventually_gt_atTop 0, h2.eventually_ne hn] with n hp he
  exact (div_eq_iff he).mpr (ratio_eq n hp).symm

end A92468

open A92468

theorem OMA.solution : type_of% @OMA.S_oeis_a092468_c2.main := by
  have h := (ratio_lim.mul (fraction_lim.comp (tendsto_add_atTop_nat 1))).div
    fraction_lim (by norm_num)
  rw [mul_one, div_one] at h
  apply h.congr'
  filter_upwards [fraction_lim.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with n hn
  have h0 : a n ≠ 0 := by
    intro he
    simp [fraction, he] at hn
  have hb := bp n
  have hb' := bp (n+1)
  change b (n+1)/b n * fraction (n+1) / fraction n = a (n+1)/a n
  unfold fraction
  field_simp
