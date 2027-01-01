import OMAReductions.R_Singmaster_singmaster_R1_H2_R1_H3_R2

-- Credit: @Qwert-ly
/-!
# A discrete curvature reduction for interior Pascal levels

Order points by increasing column. The rows decrease. For a chord with
row drop d and column rise e, put X = d + e, the drop in the complementary
column. The fraction e / X lies strictly between the endpoint values of
log (n / (n-k)) / log (n / k). This follows by summing exact one-step
logarithmic increments in the two coordinate directions.

For three points the adjacent fractions therefore have a positive integral
cross determinant. Bounding the variation of the two logarithms forces
k ≤ 6 W³, where k is the first column and W the total complementary drop.
This argument requires neither a smooth interpolation nor Stirling bounds.

The analytic input concerns only pairs. A distant pair with a prime-free
top interval must be distinguishable by a carry count. Kummer's formula
then excludes equality. The second input compares the two growth scales.
-/

namespace OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2_H3_R1

open Real Finset

private noncomputable def F (n k : ℕ) : ℝ := log (n.choose k : ℝ)
private noncomputable def A (n k : ℕ) : ℝ := log (n : ℝ) - log ((n - k : ℕ) : ℝ)
private noncomputable def B (n k : ℕ) : ℝ := log ((n - k : ℕ) : ℝ) - log (k : ℝ)
private noncomputable def L (n k : ℕ) : ℝ := log (n : ℝ) - log (k : ℝ)

private lemma total (n k : ℕ) : L n k = A n k + B n k := by
  unfold L A B
  ring

private lemma total_lower {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    1 / 2 ≤ L n k := by
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (k : ℝ) ≠ 0)] at hlog
  unfold L
  linarith only [hlog, Real.log_two_gt_d9]

private lemma log_balance {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : a * b = c * d) :
    log (a : ℝ) + log (b : ℝ) = log (c : ℝ) + log (d : ℝ) := by
  rw [← Real.log_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0),
    ← Real.log_mul (by positivity : (c : ℝ) ≠ 0) (by positivity : (d : ℝ) ≠ 0),
    ← Nat.cast_mul, ← Nat.cast_mul, h]

private lemma row_step {i k : ℕ} (hi : k ≤ i) :
    F (i+1) k - F i k = A (i+1) k := by
  have h := log_balance (Nat.choose_pos hi) (show 0 < i+1 by omega)
    (Nat.choose_pos (show k ≤ i+1 by omega)) (by omega : 0 < i+1-k)
    (Nat.choose_mul_succ_eq i k)
  unfold F A
  linarith only [h]

private lemma col_step {m i : ℕ} (hi : i < m) :
    F m (i+1) - F m i = log ((m-i : ℕ) : ℝ) - log ((i+1 : ℕ) : ℝ) := by
  have h := log_balance (Nat.choose_pos (show i+1 ≤ m from hi)) (show 0 < i+1 by omega)
    (Nat.choose_pos hi.le) (Nat.sub_pos_of_lt hi) (Nat.choose_succ_right_eq m i)
  unfold F
  linarith only [h]

private lemma row_order {n m k l : ℕ} (hm : l < m) (h : m ≤ n) (hc : k ≤ l) :
    A n k ≤ A m l := by
  have hp : 0 < (↑(n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  have hq : 0 < (↑(m-l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold A
  rw [← Real.log_div hn.ne' hp.ne', ← Real.log_div hm'.ne' hq.ne']
  apply Real.log_le_log (div_pos hn hp)
  apply (div_le_div_iff₀ hp hq).2
  rw [Nat.cast_sub hm.le, Nat.cast_sub (show k ≤ n by omega)]
  have hprod : (m : ℝ) * k ≤ n * (l : ℝ) := by exact_mod_cast Nat.mul_le_mul h hc
  linarith only [hprod]

private lemma telescope (f : ℕ → ℝ) {a b : ℕ} {u v : ℝ} (hab : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → u ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ v) :
    ((b-a : ℕ) : ℝ) * u ≤ f b - f a ∧ f b - f a ≤ ((b-a : ℕ) : ℝ) * v := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    obtain ⟨lo, hi⟩ := ih fun i ha h => step i ha (by omega)
    obtain ⟨s, t⟩ := step b hb (by omega)
    rw [show b+1-a = b-a+1 by omega, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [lo, hi, s, t]

private lemma col_bounds {n m k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hm : 2*l ≤ m) (hmn : m ≤ n) :
    ((l-k : ℕ) : ℝ) * B m l < F m l - F m k ∧
      F m l - F m k < ((l-k : ℕ) : ℝ) * B n k := by
  have step (i : ℕ) (hi : k ≤ i) (hil : i < l) :
      B m l < F m (i+1) - F m i ∧ F m (i+1) - F m i < B n k := by
    rw [col_step (show i < m by omega)]
    unfold B
    constructor
    · rw [sub_eq_add_neg, sub_eq_add_neg]
      apply add_lt_add_of_lt_of_le
      · apply Real.log_lt_log
        · exact_mod_cast (show 0 < m-l by omega)
        · exact_mod_cast (show m-l < m-i by omega)
      · apply neg_le_neg
        apply Real.log_le_log
        · exact_mod_cast (show 0 < i+1 by omega)
        · exact_mod_cast (show i+1 ≤ l by omega)
    · rw [sub_eq_add_neg, sub_eq_add_neg]
      apply add_lt_add_of_le_of_lt
      · apply Real.log_le_log
        · exact_mod_cast (show 0 < m-i by omega)
        · exact_mod_cast (show m-i ≤ n-k by omega)
      · apply neg_lt_neg
        apply Real.log_lt_log
        · exact_mod_cast hk
        · exact_mod_cast (show k < i+1 by omega)
  obtain ⟨s, t⟩ := step k le_rfl hkl
  obtain ⟨lo, hi⟩ := telescope (F m) (u := B m l) (v := B n k)
    (show k+1 ≤ l from hkl) fun i ha hb =>
      ⟨(step i (by omega) hb).1.le, (step i (by omega) hb).2.le⟩
  rw [show l-k = l-(k+1)+1 by omega, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi, s, t]

private lemma row_drop {n m k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hm : 2*l ≤ m) (eq : n.choose k = m.choose l) : m < n := by
  by_contra! hn
  have hb : 0 ≤ B m l := by
    unfold B
    apply sub_nonneg.mpr
    apply Real.log_le_log
    · exact_mod_cast (show 0 < l by omega)
    · exact_mod_cast (show l ≤ m-l by omega)
  have hpos : 0 ≤ ((l-k : ℕ) : ℝ) * B m l := by positivity
  have hlt := sub_pos.mp (hpos.trans_lt (col_bounds hk hkl hm le_rfl).1)
  have hle : m.choose l ≤ m.choose k := eq.symm.le.trans (Nat.choose_le_choose k hn)
  apply hlt.not_ge
  unfold F
  apply Real.log_le_log
  · exact_mod_cast Nat.choose_pos (show l ≤ m by omega)
  · exact_mod_cast hle

private lemma chord {n m k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hm : 2*l ≤ m) (hmn : m < n) (eq : n.choose k = m.choose l) :
    ((n-k-(m-l) : ℕ) : ℝ) * A n k < ((l-k : ℕ) : ℝ) * L n k ∧
    ((l-k : ℕ) : ℝ) * L m l < ((n-k-(m-l) : ℕ) : ℝ) * A m l := by
  obtain ⟨lo, hi⟩ := telescope (fun i => F i k) (u := A n k) (v := A m l) hmn.le
    (by
      intro i ha hb
      rw [row_step (show k ≤ i by omega)]
      exact ⟨row_order (by omega) hb le_rfl, row_order (by omega) (by omega) hkl.le⟩)
  obtain ⟨s, t⟩ := col_bounds hk hkl hm hmn.le
  have hF : F n k = F m l := by unfold F; rw [eq]
  rw [show n-k-(m-l) = n-m+(l-k) by omega, Nat.cast_add, total n k, total m l]
  constructor <;> linarith only [lo, hi, s, t, hF]

private lemma log_change {k x y : ℕ} (hk : 0 < k) (h : k ≤ y) (hxy : y ≤ x) :
    (k : ℝ) * (log (x : ℝ) - log (y : ℝ)) ≤ ((x-y : ℕ) : ℝ) := by
  have hy : 0 < (y : ℝ) := by exact_mod_cast (hk.trans_le h)
  have hx : 0 < (x : ℝ) := by exact_mod_cast (hk.trans_le (h.trans hxy))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  rw [Nat.cast_sub hxy]
  calc
    _ ≤ (y : ℝ) * (log (x : ℝ) - log (y : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h)
        (sub_nonneg.mpr (Real.log_le_log hy (by exact_mod_cast hxy)))
    _ ≤ _ := by
      have hh := (le_div_iff₀ hy).mp
        (show log (x : ℝ) - log (y : ℝ) + 1 ≤ (x : ℝ) / y by linarith only [hlog])
      linarith only [hh]

private lemma variation {n r k s : ℕ} (hk : 0 < k) (hks : k < s)
    (hr : 2*s ≤ r) (hrn : r < n) :
    (k : ℝ) * (A r s - A n k) ≤ ((n-k-(r-s) : ℕ) : ℝ) ∧
    (k : ℝ) * (L n k - L r s) ≤ 2 * ((n-k-(r-s) : ℕ) : ℝ) := by
  constructor
  · have h := log_change hk (show k ≤ r-s by omega) (show r-s ≤ n-k by omega)
    have ht := Real.log_le_log (show (0 : ℝ) < r by exact_mod_cast (show 0 < r by omega))
      (show (r : ℝ) ≤ n by exact_mod_cast hrn.le)
    unfold A
    linarith only [h, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]
  · have h := log_change hk (show k ≤ r by omega) hrn.le
    have h' := log_change hk le_rfl hks.le
    have u : ((n-r : ℕ) : ℝ) ≤ ((n-k-(r-s) : ℕ) : ℝ) := by
      exact_mod_cast (show n-r ≤ n-k-(r-s) by omega)
    have v : ((s-k : ℕ) : ℝ) ≤ ((n-k-(r-s) : ℕ) : ℝ) := by
      exact_mod_cast (show s-k ≤ n-k-(r-s) by omega)
    unfold L
    linarith only [h, h', u, v]

private lemma det_gap {X Y e g : ℕ} {a b : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hb : 1/2 ≤ b)
    (left : (e : ℝ) * b < X * a) (right : (Y : ℝ) * a < g * b) :
    (Y : ℝ) * e + 1 ≤ (X : ℝ) * g := by
  have hh : (Y : ℝ) * e * b < (X : ℝ) * g * b := by
    linarith only [mul_lt_mul_of_pos_left left (show 0 < (Y : ℝ) by positivity),
      mul_lt_mul_of_pos_left right (show 0 < (X : ℝ) by positivity)]
  have hn : Y * e < X * g := by
    exact_mod_cast (lt_of_mul_lt_mul_right hh (by linarith only [hb] : 0 ≤ b))
  exact_mod_cast (show Y * e + 1 ≤ X * g from hn)

private lemma det_bound {X Y e g w k a b c d : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hg : 0 ≤ g) (hk : 0 < k)
    (xw : X ≤ w) (yw : Y ≤ w) (gw : g ≤ w)
    (hb : 1/2 ≤ b) (gap : Y * e + 1 ≤ X * g)
    (left : X * a < e * b) (right : g * d < Y * c)
    (ha : k * (c - a) ≤ w) (hd : k * (b - d) ≤ 2 * w) :
    k ≤ 6 * w ^ 3 := by
  have hw := hx.trans_le xw
  have h₁ : X * Y * (k * (c - a)) ≤ w * w * w := by
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ X * Y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul xw yw hy.le hw.le) hw.le)
  have h₂ : X * g * (k * (b - d)) ≤ w * w * (2 * w) := by
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ X * g)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul xw gw hg hw.le) (by positivity))
  have h₃ : 1/2 ≤ X * Y * (c-a) + X * g * (b-d) := by
    linarith only [hb, mul_le_mul_of_nonneg_right gap (by linarith only [hb] : 0 ≤ b),
      mul_lt_mul_of_pos_left left hy, mul_lt_mul_of_pos_left right hx]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ hk.le]

private lemma three_points {n m r k l s : ℕ}
    (hk : 0 < k) (hkl : k < l) (hls : l < s) (hr : 2*s ≤ r) (hm : 2*l ≤ m)
    (eq : n.choose k = m.choose l) (eq' : m.choose l = r.choose s) :
    (k : ℝ) ≤ 6 * ((n-k-(r-s) : ℕ) : ℝ) ^ 3 := by
  have hmn := row_drop hk hkl hm eq
  have hrm := row_drop (hk.trans hkl) hls hr eq'
  have hn : 2*k ≤ n := by omega
  obtain ⟨a, b⟩ := chord hk hkl hm hmn eq
  obtain ⟨c, d⟩ := chord (hk.trans hkl) hls hr hrm eq'
  have gap := det_gap (by omega : 0 < n-k-(m-l)) (by omega : 0 < m-l-(r-s))
    (total_lower (hk.trans hkl) hm) b c
  obtain ⟨u,v⟩ := variation hk (hkl.trans hls) hr (hrm.trans hmn)
  refine det_bound ?_ ?_ (by positivity) (by positivity) ?_ ?_ ?_
    (total_lower hk hn) gap a d u v
  · exact_mod_cast (show 0 < n-k-(m-l) by omega)
  · exact_mod_cast (show 0 < m-l-(r-s) by omega)
  · exact_mod_cast (show n-k-(m-l) ≤ n-k-(r-s) by omega)
  · exact_mod_cast (show m-l-(r-s) ≤ n-k-(r-s) by omega)
  · exact_mod_cast (show s-l ≤ n-k-(r-s) by omega)

private lemma row_strict {n m k : ℕ} (hk : 0 < k) (hn : k < n) (h : n < m) :
    n.choose k < m.choose k := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose k (show n+1 ≤ m from h))
  rw [Nat.choose_succ_left n k hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : k-1 ≤ n))

private lemma prime_gap {n m k l : ℕ} (hn : 2*k ≤ n) (hm : l ≤ m)
    (eq : n.choose k = m.choose l) :
    ∀ p : ℕ, p.Prime → m < p → n-k < p → p ≤ n → False := by
  intro p hp hmp hkp hpn
  have hd := hp.dvd_choose (show k < p by omega) hkp hpn
  rw [eq] at hd
  have hf : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact hmp.not_ge (hp.dvd_factorial.mp hf)

private lemma carries {n m k l p : ℕ} (hn : k ≤ n) (hm : l ≤ m)
    (hmn : m < n) (eq : n.choose k = m.choose l) (hp : p.Prime) :
    ((Ico 1 (n+1)).filter fun i => p^i ≤ k % p^i + (n-k) % p^i).card =
    ((Ico 1 (n+1)).filter fun i => p^i ≤ l % p^i + (m-l) % p^i).card := by
  have h₁ : Nat.log p n < n+1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  have h₂ : Nat.log p m < n+1 := by have := Nat.log_le_self p m; omega
  rw [← Nat.factorization_choose hp hn h₁, ← Nat.factorization_choose hp hm h₂, eq]

private lemma frequency {n : ℕ} {P : ℝ} (hn : 1 ≤ (n : ℝ))
    (h : 2 * log (n : ℝ) < log (n : ℝ) ^ ((69/100 : ℝ) * (3/2 - 1/20)))
    (hp : exp (log (n : ℝ) ^ (69/100 : ℝ)) ≤ P) :
    (n : ℝ)^2 ≤ exp (log P ^ (3/2 - 1/20 : ℝ)) := by
  have hlog := Real.log_nonneg hn
  have hP := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)).2 hp
  rw [Real.rpow_mul hlog] at h
  have hh := h.le.trans (Real.rpow_le_rpow (Real.rpow_nonneg hlog _) hP
    (by norm_num : (0 : ℝ) ≤ 3/2 - 1/20))
  have hn' := lt_of_lt_of_le zero_lt_one hn
  rw [← Real.log_le_iff_le_exp (pow_pos hn' 2), Real.log_pow]
  simpa only [Nat.cast_ofNat] using hh

private lemma narrow {n : ℕ}
    (h : 3 * log (n : ℝ) ^ (18/25 : ℝ) + log 6 < log (n : ℝ) ^ (3/4 : ℝ)) :
    6 * exp (log (n : ℝ) ^ (18/25 : ℝ)) ^ 3 < exp (log (n : ℝ) ^ (3/4 : ℝ)) := by
  have hh := Real.exp_lt_exp.mpr h
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6), mul_comm (exp _) (6 : ℝ)] at hh
  rw [← Real.exp_nat_mul]
  simpa only [Nat.cast_ofNat] using hh

private lemma cover_two (P : ℕ × ℕ → Prop)
    (uniq : ∀ p q, P p → P q → p.2 = q.2 → p = q)
    (triple : ∀ p q r, P p → P q → P r → p.2 < q.2 → q.2 < r.2 → False) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 2 ∧ ∀ p, P p → p ∈ S := by
  classical
  by_cases h : ∃ p q, P p ∧ P q ∧ p.2 < q.2
  · obtain ⟨p,q,hp,hq,hpq⟩ := h
    refine ⟨{p,q}, Finset.card_le_two, ?_⟩
    intro r hr
    rw [mem_insert, mem_singleton]
    rcases lt_trichotomy r.2 p.2 with h₁ | h₁ | h₁
    · exact (triple r p q hr hp hq h₁ hpq).elim
    · exact Or.inl (uniq r p hr hp h₁)
    rcases lt_trichotomy r.2 q.2 with h₂ | h₂ | h₂
    · exact (triple p r q hp hr hq h₁ h₂).elim
    · exact Or.inr (uniq r q hr hq h₂)
    · exact (triple p q r hp hq hr hpq h₂).elim
  · by_cases h' : ∃ p, P p
    · obtain ⟨p,hp⟩ := h'
      refine ⟨{p}, by simp, ?_⟩
      intro q hq
      apply mem_singleton.mpr
      apply uniq q p hq hp
      exact le_antisymm (le_of_not_gt fun hlt => h ⟨p,q,hp,hq,hlt⟩)
        (le_of_not_gt fun hlt => h ⟨q,p,hq,hp,hlt⟩)
    · exact ⟨∅, by simp, fun p hp => (h' ⟨p,hp⟩).elim⟩

def H1 : Prop :=
  ∃ N : ℕ, ∀ n m k l : ℕ, N ≤ n → m < n → 0 < k → k < l → 2*l ≤ m →
    exp (log (n : ℝ) ^ (3/4 : ℝ)) ≤ k →
    exp (log (n : ℝ) ^ (18/25 : ℝ)) ≤ ((n-k-(m-l) : ℕ) : ℝ) →
    (∀ p : ℕ, p.Prime → m < p → n-k < p → p ≤ n → False) →
    (∀ (P a b : ℝ) (j : ℕ), exp (log (n : ℝ) ^ (69/100 : ℝ)) ≤ P →
      1 ≤ j → |a| ≤ (n : ℝ)^2 → |b| ≤ (n : ℝ)^2 →
      let D := P / log P ^ (100 : ℝ)
      let S := (Finset.Icc ⌈P⌉₊ ⌊P + D⌋₊).filter Nat.Prime
      ‖(S.card : ℂ)⁻¹ * ∑ p ∈ S, Complex.exp
          (2 * (π : ℂ) * Complex.I * ((a / p + b / (p : ℝ) ^ j : ℝ) : ℂ)) -
        (D : ℂ)⁻¹ * ∫ t in P..(P + D), Complex.exp
          (2 * (π : ℂ) * Complex.I * ((a / t + b / t ^ j : ℝ) : ℂ))‖ ≤
        1 / log P ^ (99 : ℝ)) →
    ∃ p : ℕ, p.Prime ∧
      ((Ico 1 (n+1)).filter fun i => p^i ≤ k % p^i + (n-k) % p^i).card ≠
      ((Ico 1 (n+1)).filter fun i => p^i ≤ l % p^i + (m-l) % p^i).card

def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ C D : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    C * log (n : ℝ) ^ a + D < log (n : ℝ) ^ b

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2.H3 := by
  intro separate growth estimates
  obtain ⟨N, sep⟩ := separate
  obtain ⟨P₀, prime⟩ := estimates (1/20) (by norm_num) (by norm_num)
  obtain ⟨N₁, base⟩ := growth (1/2) (69/100) (by norm_num) (by norm_num) 0 P₀
  obtain ⟨N₂, freq⟩ := growth 1 ((69/100) * (3/2 - 1/20)) (by norm_num) (by norm_num) 2 0
  obtain ⟨N₃, width⟩ := growth (18/25) (3/4) (by norm_num) (by norm_num) 3 (log 6)
  let M := max (max N N₁) (max N₂ N₃)
  refine ⟨2^M, ?_⟩
  intro t ht _
  let good (p : ℕ × ℕ) := p ∈ Singmaster.solutions t ∧
    exp (log (p.1 : ℝ) ^ (3/4 : ℝ)) ≤ (p.2 : ℝ) ∧ 2*p.2 ≤ p.1
  have uniq : ∀ p q, good p → good q → p.2 = q.2 → p = q := by
    rintro ⟨n,k⟩ ⟨m,l⟩ ⟨⟨hk,hn,eq⟩,_,_⟩ ⟨⟨hl,hm,eq'⟩,_,_⟩ h
    change k = l at h
    subst l
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact ((row_strict hk hn hlt).ne (eq.trans eq'.symm)).elim
    · rw [heq]
    · exact ((row_strict hl hm hgt).ne (eq'.trans eq.symm)).elim
  have triple : ∀ p q r, good p → good q → good r → p.2 < q.2 → q.2 < r.2 → False := by
    rintro ⟨n,k⟩ ⟨m,l⟩ ⟨r,s⟩ ⟨⟨hk,hn,eq⟩,cut,left⟩ ⟨⟨_,_,eq'⟩,_,mid⟩
      ⟨⟨_,hs,eq''⟩,_,last⟩ hkl hls
    change k < l at hkl
    change l < s at hls
    change exp (log (n : ℝ) ^ (3/4 : ℝ)) ≤ (k : ℝ) at cut
    have big : M ≤ n := by
      by_contra! h
      have low : 2^M ≤ n.choose k := ht.trans eq.ge
      exact (Nat.choose_lt_two_pow n k (show 0 < n by omega)).not_ge
        ((pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) h.le).trans low)
    have bounds : (N ≤ n ∧ N₁ ≤ n) ∧ (N₂ ≤ n ∧ N₃ ≤ n) := by
      simpa only [M, max_le_iff] using big
    have hrn := row_drop hk (hkl.trans hls) last (eq.trans eq''.symm)
    have size := three_points hk hkl hls last mid (eq.trans eq'.symm) (eq'.trans eq''.symm)
    have far : exp (log (n : ℝ) ^ (18/25 : ℝ)) ≤ ((n-k-(r-s) : ℕ) : ℝ) := by
      by_contra! h
      have upper := (narrow (width n bounds.2.2)).trans_le (cut.trans size)
      exact upper.not_ge (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h.le 3) (by norm_num))
    have gap := prime_gap left hs.le (eq.trans eq''.symm)
    obtain ⟨p,hp,hdiff⟩ := sep n r k s bounds.1.1 hrn hk (hkl.trans hls) last cut far gap
      (by
        intro P a b j hP hj ha hb
        have start := base n bounds.1.2
        rw [zero_mul, zero_add] at start
        have hp₀ : P₀ ≤ P := by
          have hh := Real.add_one_le_exp (log (n : ℝ) ^ (69/100 : ℝ))
          linarith only [start, hh, hP]
        have hf := freq n bounds.2.1
        rw [Real.rpow_one, add_zero] at hf
        have bound := frequency (by exact_mod_cast (show 1 ≤ n by omega)) hf hP
        exact prime P a b j hp₀ hj (ha.trans bound) (hb.trans bound))
    exact hdiff (carries hn.le hs.le hrn (eq.trans eq''.symm) hp)
  obtain ⟨S,card,cover⟩ := cover_two good uniq triple
  exact ⟨S,card,fun p hp hcut hleft => cover p ⟨hp,hcut,hleft⟩⟩

end OMA.R_Singmaster_singmaster_R1_H2_R1_H3_R2_H3_R1
