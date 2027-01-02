import OMAStatements.S_oeis_a216442_c2

/-!
二项和部分采用二次型的初等方法。若 p^m = c + q^n 且 p^M = c + q^N，
令 D = c q^n。比较两个范数表示时，取最接近大指数的一个小指数倍数。
两个行列式的乘积有很高的 p 整除性，而范数又限制其大小，故必有一个为零。
随后利用二倍或三倍公式。这个方法只需要给出有限上界。
-/

namespace TwoPowers

private lemma nearest (t T : ℕ) (ht : 0 < t) (hT : t < T) :
    ∃ k : ℕ, 0 < k ∧ 2 * (t * k + T) ≤ 4 * min (t * k) T + t := by
  have h := Nat.mod_add_div T t
  have h₁ := Nat.mod_lt T ht
  have h₂ : 0 < T / t := Nat.div_pos (by omega) ht
  by_cases e : 2 * (T % t) ≤ t
  · exact ⟨T / t, h₂, by omega⟩
  · exact ⟨T / t + 1, by omega, by rw [Nat.mul_add t, Nat.mul_one]; omega⟩

private lemma removeTwo {A B : ℤ} {s : ℕ} (h : ¬ (4 : ℤ) ∣ A)
    (hp : 2 * 2 ^ s ∣ A * B) : 2 ^ s ∣ B := by
  by_cases h₂ : 2 ∣ A
  · obtain ⟨a, rfl⟩ := h₂
    apply Int.prime_two.pow_dvd_of_dvd_mul_left s (a := a) (by omega)
    rw [mul_assoc] at hp
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hp
  · exact Int.prime_two.pow_dvd_of_dvd_mul_left s h₂ (dvd_trans (dvd_mul_left _ _) hp)

private lemma splitProduct {p d A B : ℤ} (cases : (p = 2 ∧ d = 2) ∨ (p = 3 ∧ d = 1))
    (s : ℕ) (ev : 2 ∣ A + B) (h : ¬ 2 * p ∣ A + B) (hp : d ^ 2 * p ^ s ∣ A * B) :
    d * p ^ s ∣ A ∨ d * p ^ s ∣ B := by
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : 2 * 2 ^ s = (2 : ℤ) ^ (s+1) := by ring
    rw [he]
    rw [show (2 : ℤ)^2 * 2^s = 2 * 2^(s+1) by ring] at hp
    by_cases ha : 4 ∣ A
    · exact Or.inl (removeTwo (A := B) (by omega) (by rwa [mul_comm B]))
    · exact Or.inr (removeTwo ha hp)
  · simp only [one_pow, one_mul] at hp ⊢
    by_cases ha : 3 ∣ A
    · by_cases hb : 3 ∣ B
      · exfalso
        omega
      · exact Or.inl (Int.prime_three.pow_dvd_of_dvd_mul_right s hb hp)
    · exact Or.inr (Int.prime_three.pow_dvd_of_dvd_mul_left s ha hp)

private lemma detZero {D x y X Y C W : ℤ} (hD : 0 < D)
    (h : C ∣ x * Y - X * y)
    (hb : (x ^ 2 + D * y ^ 2) * (X ^ 2 + D * Y ^ 2) = W)
    (hs : W < D * C ^ 2) : x * Y - X * y = 0 := by
  by_contra he
  obtain ⟨a, ha⟩ := h
  have han : a ≠ 0 := by rintro rfl; simp_all
  have ha₂ : 1 ≤ a ^ 2 := by
    rcases lt_or_gt_of_ne han with h | h <;> nlinarith
  have hi : D * C ^ 2 ≤ D * (x * Y - X * y) ^ 2 := by
    rw [ha, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg C) ha₂) hD.le
  nlinarith only [hb, hs, hi, sq_nonneg (x * X + D * y * Y)]

private lemma sameNorm {p d D x y X Y : ℤ} {a b t : ℕ}
    (cases : (p = 2 ∧ d = 2) ∨ (p = 3 ∧ d = 1))
    (large : d ^ 2 * p ^ t < D)
    (close : 2 * (a + b) ≤ 4 * min a b + t)
    (nx : x ^ 2 + D * y ^ 2 = d ^ 2 * (p ^ a) ^ 2)
    (nX : X ^ 2 + D * Y ^ 2 = d ^ 2 * (p ^ b) ^ 2)
    (px : ¬ p ∣ x) (py : ¬ p ∣ y) (pY : ¬ p ∣ Y) :
    a = b ∧ y ^ 2 = Y ^ 2 := by
  have hp : 1 < p := by rcases cases with h|h <;> omega
  have hd : 0 < d := by rcases cases with h|h <;> omega
  have pp : Prime p := by
    rcases cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exact Int.prime_two
    exact Int.prime_three
  have hD : 0 < D := lt_trans (by positivity) large
  let l := min a b
  have bound : (d ^ 2 * (p ^ a) ^ 2) * (d ^ 2 * (p ^ b) ^ 2) <
      D * (d * p ^ (l * 2)) ^ 2 := by
    calc
      _ = d ^ 4 * p ^ ((a+b)*2) := by rw [pow_mul, pow_add]; ring
      _ ≤ d ^ 4 * p ^ (t + l*2*2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ hp.le (by dsimp [l]; omega)
      _ = (d ^ 2 * p ^ t) * (d * p ^ (l * 2)) ^ 2 := by rw [pow_add, pow_mul p (l*2)]; ring
      _ < _ := mul_lt_mul_of_pos_right large (by positivity)
  have dv : d ^ 2 * p ^ (l*2) ∣ (x * Y - X * y) * (x * Y + X * y) := by
    have ha := mul_dvd_mul_left (d^2) (pow_dvd_pow p (show l*2 ≤ a*2 by dsimp [l]; omega))
    have hb := mul_dvd_mul_left (d^2) (pow_dvd_pow p (show l*2 ≤ b*2 by dsimp [l]; omega))
    rw [pow_mul p a, ← nx] at ha
    rw [pow_mul p b, ← nX] at hb
    rw [show (x*Y-X*y)*(x*Y+X*y) =
        (x^2+D*y^2)*Y^2 - (X^2+D*Y^2)*y^2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have ns : ¬ 2*p ∣ (x * Y - X * y) + (x * Y + X * y) := by
    rw [show x*Y-X*y+(x*Y+X*y) = 2*(x*Y) by ring,
      mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)]
    exact fun h => (pp.dvd_or_dvd h).elim px pY
  have de : (x*Y)^2 = (X*y)^2 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rcases splitProduct cases (l*2) (by ring_nf; omega) ns dv with h|h
    · left
      exact sub_eq_zero.mp (detZero hD h (by rw [nx,nX]) bound)
    · right
      have e := detZero (x := x) (y := y) (X := -X) (Y := Y) hD
        (by simpa using h) (by rw [neg_sq, nx, nX]) bound
      linarith
  have eq : (p ^ a * Y)^2 = (p ^ b * y)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne' : d^2 ≠ 0)
    linear_combination de - Y^2 * nx + y^2 * nX
  have ee : p ^ a ∣ p ^ b * y ∧ p ^ b ∣ p ^ a * Y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ⟨h ▸ (dvd_mul_right _ _ : p^a ∣ p^a * Y), h.symm ▸ (dvd_mul_right _ _ : p^b ∣ p^b * y)⟩
    · constructor
      · apply dvd_neg.mp; rw [← h]; exact dvd_mul_right _ _
      · rw [h]; exact dvd_neg.mpr (dvd_mul_right _ _)
  have e := Int.dvd_antisymm (by positivity) (by positivity)
    (pp.pow_dvd_of_dvd_mul_right a py ee.1) (pp.pow_dvd_of_dvd_mul_right b pY ee.2)
  have eab := (pow_right_strictMono₀ hp).injective e
  rw [e, mul_pow, mul_pow] at eq
  exact ⟨eab, (mul_left_cancel₀ (by positivity : (p^b)^2 ≠ 0) eq).symm⟩


/- 在基底 1, z 下计算 z^k，其中 z² = a z - P。 -/
private def coeff (a P : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k+1 => let w := coeff a P k
           (-P * w.2, w.1 + a * w.2)

private def u (a P : ℤ) (k : ℕ) := (coeff a P k).1
private def v (a P : ℤ) (k : ℕ) := (coeff a P k).2

private lemma u_step (a P : ℤ) (k : ℕ) : u a P (k+1) = -P * v a P k := rfl
private lemma v_step (a P : ℤ) (k : ℕ) : v a P (k+1) = u a P k + a * v a P k := rfl

private lemma coeff_add (a P : ℤ) (k j : ℕ) :
    u a P (k+j) = u a P k * u a P j - P * v a P k * v a P j ∧
    v a P (k+j) = u a P k * v a P j + v a P k * u a P j + a * v a P k * v a P j := by
  induction j with
  | zero => simp [u, v, coeff]
  | succ j ih =>
    rw [← Nat.add_assoc, u_step, v_step a P (k+j), ih.1, ih.2, u_step, v_step]
    constructor <;> ring

private lemma norm_coeff (a P : ℤ) (k : ℕ) :
    u a P k ^ 2 + a * u a P k * v a P k + P * v a P k ^ 2 = P ^ k := by
  induction k with
  | zero => simp [u, v, coeff]
  | succ k ih =>
    rw [u_step, v_step, pow_succ]
    linear_combination P * ih

private lemma not_dvd_v {p a P : ℤ} (hp : Prime p) (ha : ¬ p ∣ a) (hP : p ∣ P)
    (k : ℕ) (hk : 0 < k) : ¬ p ∣ v a P k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [v, coeff] using hp.not_dvd_one
    | succ k =>
      rw [v_step, u_step]
      intro h
      have hh := (dvd_add_right (dvd_mul_of_dvd_left (dvd_neg.mpr hP) _)).mp h
      exact (hp.dvd_or_dvd hh).elim ha (ih (by omega))

private lemma comparePower {p d D x y X Q a : ℤ} {t T : ℕ}
    (cases : (p = 2 ∧ d = 2) ∨ (p = 3 ∧ d = 1))
    (ht : 0 < t) (hT : t < T)
    (large : d ^ 2 * p ^ t < D)
    (tr : d*a = 2*x)
    (nx : x ^ 2 + D * y ^ 2 = d ^ 2 * (p ^ t) ^ 2)
    (nX : X ^ 2 + D * (y*Q) ^ 2 = d ^ 2 * (p ^ T) ^ 2)
    (px : ¬ p ∣ x) (py : ¬ p ∣ y) (pa : ¬ p ∣ a) (pQ : ¬ p ∣ Q) :
    ∃ k : ℕ, 0 < k ∧ t*k = T ∧ v a ((p^t)^2) k ^ 2 = Q ^ 2 := by
  obtain ⟨k,hk,hclose⟩ := nearest t T ht hT
  let P := (p^t)^2
  let U := u a P k
  let V := v a P k
  have pp : Prime p := by
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩
    exact Int.prime_two
    exact Int.prime_three
  have pP : p ∣ P := dvd_pow (dvd_pow dvd_rfl ht.ne') (by decide)
  have pV : ¬ p ∣ V := not_dvd_v pp pa pP k hk
  have pU : p ∣ U := by
    dsimp [U]
    cases k with
    | zero => omega
    | succ k => rw [u_step]; exact dvd_mul_of_dvd_left (dvd_neg.mpr pP) _
  have pn : ¬ p ∣ d*U+x*V := by
    intro h
    have hh := (dvd_add_right (dvd_mul_of_dvd_right pU d)).mp h
    exact (pp.dvd_or_dvd hh).elim px pV
  have nn : (d*U+x*V)^2 + D*(y*V)^2 = d ^ 2 * (p ^ (t*k)) ^ 2 := by
    rw [pow_mul, ← pow_mul (p^t), Nat.mul_comm k 2, pow_mul]
    change _ = d^2 * P^k
    have nc : U^2 + a*U*V + P*V^2 = P^k := norm_coeff a P k
    change x ^ 2 + D * y ^ 2 = d ^ 2 * P at nx
    linear_combination d^2 * nc + V^2 * nx - d*U*V * tr
  obtain ⟨he,hy⟩ := sameNorm cases large hclose nn nX pn
    (fun h => (pp.dvd_or_dvd h).elim py pV) (fun h => (pp.dvd_or_dvd h).elim py pQ)
  have yn : y ≠ 0 := fun h => py (h.symm ▸ dvd_zero p)
  rw [mul_pow, mul_pow] at hy
  exact ⟨k, hk, he, mul_left_cancel₀ (pow_ne_zero 2 yn) hy⟩

private lemma even_index {a P : ℤ} (ha : 2 ∣ a) (hp : ¬ 2 ∣ P)
    (k : ℕ) (h : 2 ∣ v a P k) : 2 ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => norm_num [v, coeff] at h
    | k+2 =>
      rw [v_step, u_step] at h
      have he := (dvd_add_left (dvd_mul_of_dvd_left ha _)).mp h
      have hk := ih k (by omega)
        ((Int.prime_two.dvd_or_dvd he).resolve_left (fun h => hp (dvd_neg.mp h)))
      omega

private lemma triple_index {a P : ℤ} (ha : ¬ 3 ∣ a) (hp : ¬ 3 ∣ P) (he : 3 ∣ a^2-P)
    (k : ℕ) (h : 3 ∣ v a P k) : 3 ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => norm_num [v, coeff] at h
    | 2 => simp [v, coeff] at h; contradiction
    | k+3 =>
      have e : v a P (k+3) = (a^2-P)*v a P (k+1) - a*P*v a P k := by
        rw [v_step a P (k+2), u_step, v_step a P (k+1), u_step]
        ring
      rw [e] at h
      have hh := dvd_sub (dvd_mul_of_dvd_left he (v a P (k+1))) h
      rw [sub_sub_cancel] at hh
      have hk := ih k (by omega) ((Int.prime_three.dvd_or_dvd hh).resolve_left
        (fun h => (Int.prime_three.dvd_or_dvd h).elim ha hp))
      omega


private lemma divisor_power {p : ℕ} (hp : p.Prime) {b : ℤ} {s : ℕ}
    (h : b ∣ (p : ℤ)^s) : ∃ j : ℕ, b = (p : ℤ)^j ∨ b = - (p : ℤ)^j := by
  have he := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at he
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp he
  have hc : (b.natAbs : ℤ) = (p : ℤ)^j := by exact_mod_cast hj
  exact ⟨j, by omega⟩

private lemma unit_divisor {p b : ℤ} (hp : Prime p) {s : ℕ}
    (h : b ∣ p^s) (hn : ¬ p ∣ b) : b = 1 ∨ b = -1 := by
  have co : IsCoprime b (p^s) := (hp.coprime_iff_not_dvd.mpr hn).pow_left.symm
  have h1 : b ∣ 1 := co.dvd_of_dvd_mul_left (by simpa using h)
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h1)

private lemma small_divisor {b : ℤ} {s : ℕ}
    (h : b ∣ 2^s) (hn : ¬ 4 ∣ b) : -2 ≤ b ∧ b ≤ 2 := by
  obtain ⟨j, hj⟩ := divisor_power Nat.prime_two (b := b) (s := s) (by norm_num; exact h)
  norm_num at hj
  by_cases e : 2 ≤ j
  · have hh : (4 : ℤ) ∣ 2^j := pow_dvd_pow (2 : ℤ) e
    omega
  interval_cases j <;> norm_num at hj <;> omega

private lemma mod_even_three (j : ℕ) : (3 : ℤ)^(j+j) ≡ 1 [ZMOD 8] := by
  rw [← two_mul, pow_mul]
  simpa using (show (3 : ℤ)^2 ≡ 1 [ZMOD 8] by decide).pow j

private lemma mod_odd_three (j : ℕ) : (3 : ℤ)^(j+j+1) ≡ 3 [ZMOD 8] := by
  rw [pow_succ]
  simpa using (mod_even_three j).mul_right 3

private lemma nearPowerTwo {m n : ℕ}
    (h : (2 : ℤ)^m + 1 = 3^n ∨ (3 : ℤ)^n + 1 = 2^m) : m ≤ 3 := by
  by_contra! hm
  have dvd8 : (8 : ℤ) ∣ 2^m := pow_dvd_pow (2 : ℤ) (show 3 ≤ m by omega)
  rcases Nat.even_or_odd n with ⟨j, rfl⟩|⟨j, rfl⟩
  · have hv := (mod_even_three j).dvd
    have he : (2 : ℤ)^m + 1 = 3^(j+j) := by omega
    rw [pow_add] at he
    have hp : (3 : ℤ)^j > 0 := by positivity
    have mul : ((3 : ℤ)^j-1)*(3^j+1) = 2^m := by nlinarith
    have hle : (3 : ℤ)^j ≤ 3 := by
      by_cases hh : 4 ∣ (3 : ℤ)^j-1
      · have hx := small_divisor (b := 3^j+1) (s := m)
          (by rw [← mul]; exact dvd_mul_left _ _) (by omega)
        omega
      · have hx := small_divisor (b := 3^j-1) (s := m)
          (by rw [← mul]; exact dvd_mul_right _ _) hh
        omega
    have hbig : (2 : ℤ)^3 < 2^m := pow_lt_pow_right₀ (by norm_num) hm
    nlinarith
  · have hv := (mod_odd_three j).dvd
    rw [two_mul] at h
    obtain ⟨a, ha⟩ := dvd8
    obtain ⟨b, hb⟩ := hv
    rcases h with h|h
    · have : 2 = 8*(a+b) := by linarith
      omega
    · have : 4 = 8*(a+b) := by linarith
      omega

private lemma ndpow {p x : ℤ} (hp : Prime p) (h : ¬ p ∣ x) {s : ℕ} : ¬ p ∣ x^s :=
  fun hh => h (hp.dvd_of_dvd_pow hh)

private lemma triple_factors {w : ℤ} {L s : ℕ}
    (h : w ^ 2 - ((2 : ℤ)^L)^2 ∣ 3^s) : L ≤ 2 := by
  have hc : ¬ (3 : ℤ) ∣ 2^L :=
    ndpow Int.prime_three (by norm_num)
  rw [sq_sub_sq] at h
  have hp := dvd_trans (dvd_mul_right _ _) h
  have hm := dvd_trans (dvd_mul_left _ _) h
  have close : ∃ j : ℕ, (2 : ℤ)^(L+1) + 1 = 3^j ∨ (3 : ℤ)^j + 1 = 2^(L+1) := by
    rw [pow_succ]
    by_cases e : 3 ∣ w - (2 : ℤ)^L
    · have hu := unit_divisor Int.prime_three hp (by omega)
      obtain ⟨j, hj⟩ := divisor_power Nat.prime_three (s := s) (b := w - 2^L) (by norm_num; exact hm)
      norm_num at hj
      have : 0 < (3 : ℤ)^j := by positivity
      have : 0 < (2 : ℤ)^L := by positivity
      exact ⟨j, by omega⟩
    · have hu := unit_divisor Int.prime_three hm e
      obtain ⟨j, hj⟩ := divisor_power Nat.prime_three (s := s) (b := w + 2^L) (by norm_num; exact hp)
      norm_num at hj
      have : 0 < (3 : ℤ)^j := by positivity
      have : 0 < (2 : ℤ)^L := by positivity
      exact ⟨j, by omega⟩
  obtain ⟨j,hj⟩ := close
  have := nearPowerTwo hj
  omega

private lemma triple_bound {a : ℤ} {t k s : ℕ}
    (ha : ¬ 3 ∣ a) (he : 3 ∣ a^2 - ((2 : ℤ)^t)^2) (hs : 0 < s)
    (hv : v a (((2 : ℤ)^t)^2) k ^ 2 = ((3 : ℤ)^s)^2) : t*k ≤ 6 := by
  let P := ((2 : ℤ)^t)^2
  have hP : ¬ 3 ∣ P := ndpow Int.prime_three (ndpow Int.prime_three (by norm_num))
  have h3 : (3 : ℤ) ∣ 3^s := dvd_pow dvd_rfl hs.ne'
  have hh : 3 ∣ v a P k := by
    change v a P k ^ 2 = _ at hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h <;> rw [h] <;> simpa only [dvd_neg] using h3
  obtain ⟨r, rfl⟩ := triple_index ha hP he k hh
  have hf : v a P (3*r) = v a P r * ((2*u a P r + a*v a P r)^2 - ((2 : ℤ)^(t*r))^2) := by
    rw [show 3*r = r+r+r by omega, (coeff_add a P (r+r) r).2,
      (coeff_add a P r r).1, (coeff_add a P r r).2]
    have hn : ((2 : ℤ)^(t*r))^2 = P^r := by
      dsimp [P]
      rw [pow_mul (2 : ℤ) t r, ← pow_mul ((2 : ℤ)^t) r 2, Nat.mul_comm r, pow_mul]
    rw [hn, ← norm_coeff a P r]
    ring
  have hd : (2*u a P r + a*v a P r)^2 - ((2 : ℤ)^(t*r))^2 ∣ 3^s := by
    have hdiv := dvd_mul_left ((2*u a P r + a*v a P r)^2 - ((2 : ℤ)^(t*r))^2) (v a P r)
    rw [← hf] at hdiv
    change v a P (3*r) ^ 2 = _ at hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h <;> rw [h] at hdiv <;> simpa using hdiv
  have := triple_factors hd
  rw [show t*(3*r) = 3*(t*r) by ring]
  omega


private lemma double_norm {x D : ℤ} {m k s : ℕ}
    (hx : x^2 + 4*D = ((3 : ℤ)^m)^2) (hs : 0 < s)
    (hv : v (2*x) (((3 : ℤ)^m)^2) k ^ 2 = ((2 : ℤ)^s)^2) :
    D * ((2 : ℤ)^s)^2 + 1 = 3^(m*k) := by
  let P := ((3 : ℤ)^m)^2
  have hP : ¬ 2 ∣ P := ndpow Int.prime_two (ndpow Int.prime_two (by norm_num))
  have h2 : (2 : ℤ) ∣ 2^s := dvd_pow dvd_rfl hs.ne'
  have hh : 2 ∣ v (2*x) P k := by
    change v (2*x) P k ^ 2 = _ at hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h <;> rw [h] <;> simpa only [dvd_neg] using h2
  obtain ⟨r, rfl⟩ := even_index (dvd_mul_right 2 x) hP k hh
  let U := u (2*x) P r
  let V := v (2*x) P r
  let w := U + x*V
  have hn : w^2 + 4*D*V^2 = P^r := by
    have hc : U^2 + 2*x*U*V + P*V^2 = P^r := norm_coeff (2*x) P r
    change x^2 + 4*D = P at hx
    dsimp only [w]
    linear_combination hc + V^2 * hx
  have hw : ¬ 2 ∣ w := by
    intro h
    have h₂ : 2 ∣ w^2 := dvd_pow h (by decide)
    have hd : 2 ∣ 4*D*V^2 := by ring_nf; omega
    exact ndpow Int.prime_two hP (s := r) (by rw [← hn]; exact dvd_add h₂ hd)
  have hf : v (2*x) P (2*r) = 2*V*w := by
    rw [two_mul r, (coeff_add (2*x) P r r).2]
    dsimp only [w, U, V]
    ring
  change v (2*x) P (2*r)^2 = _ at hv
  rw [hf] at hv
  have hd : w ∣ 2^s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h
    · rw [← h]; exact dvd_mul_left _ _
    · apply dvd_neg.mp; rw [← h]; exact dvd_mul_left _ _
  have hu : w^2 = 1 := by
    rcases unit_divisor Int.prime_two hd hw with h|h <;> rw [h] <;> norm_num
  rw [hu] at hn
  have he : (3 : ℤ)^(m*(2*r)) = P^r := by dsimp [P]; rw [← Nat.mul_assoc, pow_mul _ _ r, pow_mul]
  rw [he, ← hv, mul_pow, hu]
  linarith

private lemma three_case {m M n N : ℕ} {c : ℤ}
    (hm : m < M) (hn : n < N) (hc : 0 < c)
    (h : (3 : ℤ)^m = c + 2^n) (H : (3 : ℤ)^M = c + 2^N) : M ≤ 2 := by
  have hm0 : 0 < m := by
    have : 0 < (2 : ℤ)^n := by positivity
    by_contra! e
    rw [show m = 0 by omega, pow_zero] at h
    omega
  have hp : ¬ (2 : ℤ) ∣ 3^m := ndpow Int.prime_two (by norm_num)
  have hP : ¬ (2 : ℤ) ∣ 3^M := ndpow Int.prime_two (by norm_num)
  have hN : (2 : ℤ) ∣ 2^N := dvd_pow dvd_rfl (by omega)
  have hn0 : 0 < n := by
    by_contra! e
    rw [show n = 0 by omega, pow_zero] at h
    omega
  by_cases he : c = 1
  · have hn3 := nearPowerTwo (m := N) (n := M) (Or.inl (by omega))
    by_contra! hM
    have e₁ : (3 : ℤ)^3 ≤ 3^M := pow_le_pow_right₀ (by norm_num) hM
    have e₂ : (2 : ℤ)^N ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hn3
    norm_num at e₁ e₂
    omega
  have dv : (3 : ℤ) ∣ 3^m := dvd_pow dvd_rfl hm0.ne'
  have dV : (3 : ℤ) ∣ 3^M := dvd_pow dvd_rfl (by omega)
  have nd : ¬ (3 : ℤ) ∣ 2^n := ndpow Int.prime_three (by norm_num)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn.le
  have par : Even l := by
    rcases Nat.even_or_odd l with hv|⟨j, hj⟩
    · exact hv
    · rw [hl, hj, pow_add] at H
      have ha : (2 : ℤ)^(2*j+1) ≡ 2 [ZMOD 3] := by
        rw [pow_succ, pow_mul]
        simpa using ((show (2 : ℤ)^2 ≡ 1 [ZMOD 3] by decide).pow j).mul_right 2
      have hb := (ha.mul_left ((2 : ℤ)^n)).dvd
      omega
  obtain ⟨s, hs⟩ := par
  rw [hs] at hl
  have hq : (2 : ℤ)^N = 2^n * (2^s)^2 := by rw [hl, pow_add, pow_add, sq]
  let D := c * 2^n
  let x := c - 2^n
  have large : (1 : ℤ)^2 * 3^m < D := by
    have e : (2 : ℤ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hn0
    have dn : (2 : ℤ) ∣ 2^n := dvd_pow dvd_rfl hn0.ne'
    have e' : 3 ≤ c := by omega
    dsimp [D]
    nlinarith
  have nx : x^2 + D * 2^2 = (1 : ℤ)^2 * (3^m)^2 := by rw [h]; dsimp [x, D]; ring
  have nX : (c-2^N)^2 + D*(2*2^s)^2 = (1 : ℤ)^2 * (3^M)^2 := by rw [H,hq]; dsimp [D]; ring
  have px : ¬ 3 ∣ x := by dsimp [x]; omega
  obtain ⟨k, _, hk, hv⟩ := comparePower (Or.inr ⟨rfl,rfl⟩) hm0 hm large
    (a := 2*x) (by ring) nx nX px (by norm_num) (by omega) (ndpow Int.prime_three (by norm_num))
  have hh := double_norm (D := D) (x := x) (m := m) (by nlinarith only [nx]) (by omega) hv
  rw [hk, H] at hh
  have heq : c * 2^N + 1 = c + 2^N := by
    dsimp [D] at hh
    rw [mul_assoc, ← hq] at hh
    exact hh
  have : (1 : ℤ) < 2^N := one_lt_pow₀ (by norm_num) (by omega)
  nlinarith


private lemma pos_two_case {m M n N : ℕ} {c : ℤ}
    (hm : m < M) (hn : n < N) (hn0 : 0 < n) (hc : 0 < c)
    (h : (2 : ℤ)^m = c + 3^n) (H : (2 : ℤ)^M = c + 3^N) : M ≤ 8 := by
  have h3 : (3 : ℤ) ≤ 3^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hn0
  by_cases e : c = 1
  · have := nearPowerTwo (m := M) (n := N) (Or.inr (by omega))
    omega
  have hm3 : 3 ≤ m := by
    by_contra! em
    have hle : (2 : ℤ)^m ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hle
    omega
  have dv : (8 : ℤ) ∣ 2^m := pow_dvd_pow (2 : ℤ) hm3
  have dV : (8 : ℤ) ∣ 2^M := pow_dvd_pow (2 : ℤ) (show 3 ≤ M by omega)
  have nd : ¬ (2 : ℤ) ∣ 3^n := ndpow Int.prime_two (by norm_num)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn.le
  have par : Even l := by
    rcases Nat.even_or_odd l with hv|⟨j, hj⟩
    · exact hv
    · rw [hl, hj, two_mul, pow_add] at H
      have hb := ((mod_odd_three j).mul_left ((3 : ℤ)^n)).dvd
      omega
  obtain ⟨s, hs⟩ := par
  rw [hs] at hl
  have hq : (3 : ℤ)^N = 3^n * (3^s)^2 := by rw [hl, pow_add, pow_add, sq]
  let D := c * 3^n
  let t := m-2
  let T := M-2
  have ht : 0 < t := by dsimp [t]; omega
  have hT : t < T := by dsimp [t,T]; omega
  have he : 4 * (2 : ℤ)^t = c + 3^n := by
    rw [← h, show m = 2+t from (by dsimp [t]; omega), pow_add]; norm_num
  have hE : 4 * (2 : ℤ)^T = c + 3^N := by
    rw [← H, show M = 2+T from (by dsimp [T]; omega), pow_add]; norm_num
  have large : (2 : ℤ)^2 * 2^t < D := by
    have e' : 3 ≤ c := by omega
    dsimp [D]
    nlinarith
  let x := 2 * (2 : ℤ)^t - 3^n
  have nx : x^2 + D * 1^2 = (2 : ℤ)^2 * (2^t)^2 := by
    dsimp [x, D]
    linear_combination - (3 : ℤ)^n * he
  have nX : (2*2^T-3^N)^2 + D*(1*3^s)^2 = (2 : ℤ)^2 * (2^T)^2 := by
    rw [hq] at hE ⊢
    dsimp [D]
    linear_combination - (3 : ℤ)^n * ((3 : ℤ)^s) ^ 2 * hE
  have px : ¬ 2 ∣ x := by dsimp [x]; omega
  obtain ⟨k, _, hk, hv⟩ := comparePower (Or.inl ⟨rfl,rfl⟩) ht hT large
    (a := x) rfl nx nX px (by norm_num) px (ndpow Int.prime_two (by norm_num))
  have hdn : (3 : ℤ) ∣ 3^n := dvd_pow dvd_rfl hn0.ne'
  have ha : ¬ 3 ∣ x := by
    have : ¬ (3 : ℤ) ∣ 2^t := ndpow Int.prime_three (by norm_num)
    dsimp [x]
    omega
  have he' : (3 : ℤ) ∣ x^2 - (2^t)^2 := by
    have dd : 3 ∣ D := dvd_mul_of_dvd_right hdn c
    rw [show x^2 - (2^t)^2 = 3 * (2^t)^2 - D by linarith only [nx]]
    exact dvd_sub (dvd_mul_right _ _) dd
  have := triple_bound ha he' (by omega) hv
  dsimp [T] at hk
  omega


private lemma two_mod_three (j : ℕ) : (2 : ℤ)^(j+j) ≡ 1 [ZMOD 3] := by
  rw [← two_mul, pow_mul]
  simpa using (show (2 : ℤ)^2 ≡ 1 [ZMOD 3] by decide).pow j

private lemma two_mod_five (j : ℕ) : (2 : ℤ)^(j+j) ≡ 1 [ZMOD 5] ∨
    (2 : ℤ)^(j+j) ≡ -1 [ZMOD 5] := by
  rw [← two_mul, pow_mul]
  rcases Nat.even_or_odd j with ⟨l, rfl⟩|⟨l, rfl⟩
  · left
    rw [← two_mul, pow_mul]
    simpa using (show ((2 : ℤ)^2)^2 ≡ 1 [ZMOD 5] by decide).pow l
  · right
    rw [pow_succ, pow_mul]
    simpa using (((show ((2 : ℤ)^2)^2 ≡ 1 [ZMOD 5] by decide).pow l).mul
      (show (2 : ℤ)^2 ≡ -1 [ZMOD 5] by decide))

private lemma three_mod_five {j : ℕ} (h : (16 : ℤ) ∣ (3 : ℤ)^(j+j)-1) :
    (5 : ℤ) ∣ (3 : ℤ)^(j+j)-1 := by
  rw [← two_mul, pow_mul] at h ⊢
  rcases Nat.even_or_odd j with ⟨l, rfl⟩|⟨l, rfl⟩
  · rw [← two_mul, pow_mul]
    have he : ((3 : ℤ)^2)^2 ≡ 1 [ZMOD 5] := by decide
    simpa using ((he.pow l).symm.dvd)
  · rw [pow_succ, pow_mul] at h
    have he : ((3 : ℤ)^2)^2 ≡ 1 [ZMOD 16] := by decide
    have hh := ((he.pow l).mul_right ((3 : ℤ)^2)).dvd
    rw [one_pow, one_mul] at hh
    omega


private lemma zero_two_case {m M N : ℕ} {c : ℤ}
    (hm : m < M) (hn : 0 < N) (hc : 0 < c)
    (h : (2 : ℤ)^m = c + 1) (H : (2 : ℤ)^M = c + 3^N) : M ≤ 8 := by
  by_cases e : c = 1
  · have := nearPowerTwo (m := M) (n := N) (Or.inr (by omega))
    omega
  have hm2 : 2 ≤ m := by
    by_contra! h'
    interval_cases m <;> norm_num at h <;> omega
  have dvd4 : (4 : ℤ) ∣ 2^m := pow_dvd_pow (2 : ℤ) hm2
  have dvD4 : (4 : ℤ) ∣ 2^M := pow_dvd_pow (2 : ℤ) (show 2 ≤ M by omega)
  have nd : ¬ (3 : ℤ) ∣ 2^M := ndpow Int.prime_three (by norm_num)
  have d3 : (3 : ℤ) ∣ 3^N := dvd_pow dvd_rfl hn.ne'
  have pm : Odd m := by
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hj
    · have := (two_mod_three j).dvd
      omega
    · exact hj
  have pM : Even M := by
    rcases Nat.even_or_odd M with hj|⟨j, rfl⟩
    · exact hj
    · obtain ⟨l, rfl⟩ := pm
      rw [two_mul, pow_succ] at H h
      have hh := ((two_mod_three l).mul_right 2).dvd
      have hH := ((two_mod_three j).mul_right 2).dvd
      omega
  have pN : Even N := by
    rcases Nat.even_or_odd N with hj|⟨j, rfl⟩
    · exact hj
    · rw [two_mul, pow_succ] at H
      have hh := ((mod_even_three j).mul_right 3).dvd
      omega
  obtain ⟨j,rfl⟩ := pM
  obtain ⟨l,rfl⟩ := pN
  have hm4 : m < 4 := by
    by_contra! h4
    have dv : (16 : ℤ) ∣ 2^m := pow_dvd_pow (2 : ℤ) h4
    have dV : (16 : ℤ) ∣ 2^(j+j) := pow_dvd_pow (2 : ℤ) (show 4 ≤ j+j by omega)
    have d5 := three_mod_five (j := l) (by omega)
    obtain ⟨r,rfl⟩ := pm
    rw [two_mul r, pow_succ] at h
    rcases two_mod_five j with e₁|e₁ <;> rcases two_mod_five r with e₂|e₂ <;>
      have u₁ := e₁.dvd <;> have u₂ := (e₂.mul_right 2).dvd <;> omega
  have hm3 : m = 3 := by obtain ⟨r,hr⟩ := pm; omega
  rw [hm3] at h
  norm_num at h
  rw [pow_add, pow_add] at H
  have hj : (0 : ℤ) < 2^j := by positivity
  have hl : (0 : ℤ) < 3^l := by positivity
  have hlt : (3 : ℤ)^l < 2^j := by nlinarith
  by_contra! hh
  have big : (2 : ℤ)^4 ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith


private lemma bounded {i j I J n : ℕ} (hi : i < I)
    (h : 2^I + 3^j = n) (H : 2^i + 3^J = n) : n ≤ 512 := by
  have h2 : (2 : ℕ)^i < 2^I := pow_lt_pow_right₀ (by decide) hi
  have hj : j < J := by
    by_contra! hle
    have := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 3) hle
    omega
  have hz : (2 : ℤ)^I + 3^j = n := by exact_mod_cast h
  have hZ : (2 : ℤ)^i + 3^J = n := by exact_mod_cast H
  have dv : (2 : ℤ) ∣ 2^I := dvd_pow dvd_rfl (by omega)
  have nd : ¬ (2 : ℤ) ∣ 3^J := ndpow Int.prime_two (by norm_num)
  rcases lt_or_gt_of_ne (show (2 : ℤ)^I ≠ 3^J by omega) with hlt | hgt
  · let c := (3 : ℤ)^J - 2^I
    have he := three_case (c := c) hj hi (by dsimp [c]; omega)
      (by dsimp [c]; omega) (by dsimp [c]; omega)
    have hu : (3 : ℤ)^J ≤ 3^2 := pow_le_pow_right₀ (by norm_num) he
    have hv : (3 : ℤ)^j ≤ 3^J := pow_le_pow_right₀ (by norm_num) hj.le
    norm_num at hu
    omega
  · let c := (2 : ℤ)^I - 3^J
    have hc : 0 < c := sub_pos.mpr hgt
    have he : (2 : ℤ)^i = c + 3^j := by dsimp [c]; omega
    have hE : (2 : ℤ)^I = c + 3^J := by dsimp [c]; omega
    have hI : I ≤ 8 := by
      cases j with
      | zero => rw [pow_zero] at he; exact zero_two_case hi hj hc he hE
      | succ j => exact pos_two_case hi hj (by omega) hc he hE
    have hu : (2 : ℤ)^I ≤ 2^8 := pow_le_pow_right₀ (by norm_num) hI
    have hv : (3 : ℤ)^j ≤ 3^J := pow_le_pow_right₀ (by norm_num) hj.le
    norm_num at hu
    omega

end TwoPowers

theorem OMA.solution : type_of% @OMA.S_oeis_a216442_c2.main := by
  constructor
  · apply (Set.finite_Iic 512).subset
    rintro n ⟨i,j,I,J,hne,h,H⟩
    change n ≤ 512
    rcases lt_trichotomy i I with hi|rfl|hi
    · exact TwoPowers.bounded hi H h
    · have he : (3 : ℕ)^j = 3^J := by omega
      have : j = J := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 3)).injective he
      exact (hne (by rw [this])).elim
    · exact TwoPowers.bounded hi h H
  · let f : ℕ → ℕ := fun k => 5 + 5^k
    have hf : StrictMono f := by
      intro a b hab
      exact Nat.add_lt_add_left (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 5) hab) _
    apply (Set.infinite_range_of_injective hf.injective).mono
    rintro n ⟨k, rfl⟩
    exact ⟨1,1,k,2,0,k,by simp,by norm_num [f],by norm_num [f]⟩

