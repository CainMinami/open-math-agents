import OMAStatements.S_oeis_a282350_c2

open OMA.S_oeis_a282350_c2

namespace Icosahedral

def Rep (k : ℕ) (n : ℤ) : Prop :=
  ∃ f : Fin k → ℕ, (∑ i, (ico (f i) : ℤ)) = n

theorem Rep.add {k l : ℕ} {u v : ℤ} (h : Rep k u) (h' : Rep l v) :
    Rep (k + l) (u + v) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  exact ⟨Fin.append f g, by rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]⟩

theorem single (i : ℕ) : Rep 1 (ico i) :=
  ⟨fun _ => i, by simp⟩

theorem ico_eq (k : ℕ) :
    2 * (ico k : ℤ) = 5 * (k : ℤ)^3 - 5 * (k : ℤ)^2 + 2 * k := by
  have hk : 5*k ≤ 5*k^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
  have hd : 2 ∣ k * (5*k^2 - 5*k + 2) := by
    apply dvd_mul_of_dvd_right
    rw [show 5*k^2 - 5*k + 2 = 5*(k*(k-1)) + 2 by
          rw [Nat.mul_sub, Nat.mul_one, ← pow_two, Nat.mul_sub]]
    exact dvd_add (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self k)) _) (by decide)
  unfold ico
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem ico_le (k : ℕ) : k ≤ ico k := by
  have hk : 5*k ≤ 5*k^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
  unfold ico
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  exact Nat.mul_le_mul_left _ (by omega)

/- 每一位记录一个可表示的数。左移对应加上一个二十面体数。 -/
def spread (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => spread b j ||| (b <<< ico (j+1))

def bits : ℕ → ℕ
  | 0 => 1
  | k+1 => spread (bits k) 10

theorem spread_sound {k b : ℕ} (h : ∀ i, b.testBit i = true → Rep k i)
    (j n : ℕ) (hn : (spread b j).testBit n = true) : Rep (k+1) n := by
  induction j with
  | zero =>
    have h0 := (h n hn).add (single 0)
    simpa [ico] using h0
  | succ j ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with h' | ⟨hle, hb⟩
    · exact ih h'
    · have ht := (h _ hb).add (single (j+1))
      rwa [Nat.cast_sub hle, sub_add_cancel] at ht

theorem bits_sound (k n : ℕ) (hn : (bits k).testBit n = true) : Rep k n := by
  induction k generalizing n with
  | zero =>
    rw [show bits 0 = 2^1 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hn
    have : n = 0 := by omega
    exact ⟨fun _ => 0, by simp [this]⟩
  | succ k ih => exact spread_sound ih 10 n hn

theorem window {k lo len n : ℕ}
    (h : (bits k >>> lo) % 2^len = 2^len - 1)
    (hlo : lo ≤ n) (hhi : n < lo + len) : Rep k n := by
  have he := congrArg (fun b : ℕ => b.testBit (n-lo)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le hlo, decide_eq_true (show n-lo < len by omega)] at he
  exact bits_sound k n (by simpa using he)

theorem base12 (n : ℕ) (hl : 200 ≤ n) (hu : n ≤ 10000) : Rep 12 n := by
  exact window (lo := 200) (len := 9801) (by decide +kernel) hl (by omega)

theorem base15 (n : ℕ) (hu : n < 200) : Rep 15 n := by
  exact window (lo := 0) (len := 200) (by decide +kernel) (Nat.zero_le n) hu

/- 若相邻项之差不超过已覆盖区间的长度，则平移后的区间首尾相接。 -/
theorem extend {k U : ℕ}
    (h : ∀ n : ℕ, 200 ≤ n → n ≤ U → Rep k n)
    (j : ℕ) (hgap : 15*j^2 + 5*j + 2 + 400 ≤ 2*U)
    (n : ℕ) (hl : 200 ≤ n) (hu : n ≤ ico j + U) : Rep (k+1) n := by
  induction j with
  | zero =>
    rw [show ico 0 = 0 by rfl, zero_add] at hu
    simpa [show ico 0 = 0 by rfl] using (h n hl hu).add (single 0)
  | succ j ih =>
    by_cases hn : ico (j+1) + 200 ≤ n
    · have ht := (h (n - ico (j+1)) (by omega) (by omega)).add (single (j+1))
      rwa [Nat.cast_sub (by omega : ico (j+1) ≤ n), sub_add_cancel] at ht
    · apply ih (by nlinarith)
      have hg : (ico (j+1) : ℤ) + 200 ≤ (ico j : ℤ) + U := by
        have hh : 15*((j : ℤ)+1)^2 + 5*((j : ℤ)+1) + 2 + 400 ≤ 2*(U : ℤ) := by
          exact_mod_cast hgap
        have hj := ico_eq (j+1)
        push_cast at hj
        nlinarith [ico_eq j]
      omega

theorem small (n : ℕ) (hn : n ≤ 300000000) : Rep 15 n := by
  by_cases hl : 200 ≤ n
  · have h13 : ∀ m : ℕ, 200 ≤ m → m ≤ 100000 → Rep 13 m := by
      intro m h1 h2
      exact extend base12 35 (by decide) m h1 (le_trans h2 (by decide))
    have h14 : ∀ m : ℕ, 200 ≤ m → m ≤ 3000000 → Rep 14 m := by
      intro m h1 h2
      exact extend h13 110 (by decide) m h1 (le_trans h2 (by decide))
    exact extend h14 500 (by decide) n hl (le_trans hn (by decide))
  · exact base15 n (by omega)

/- 以下在整数上计算，所有用于取二十面体数的下标均另证非负。 -/
def G (x : ℤ) : ℤ := ico x.toNat

theorem G_eq {x : ℤ} (hx : 0 ≤ x) : 2 * G x = 5*x^3 - 5*x^2 + 2*x := by
  simpa only [G, Int.toNat_of_nonneg hx] using ico_eq x.toNat

theorem pair (x a : ℤ) (h1 : 0 ≤ x+a) (h2 : 0 ≤ x-a) :
    Rep 2 (2*G x + (15*x-5)*a^2) := by
  have h : G (x+a) + G (x-a) = 2*G x + (15*x-5)*a^2 := by
    linarith only [G_eq h1, G_eq h2, G_eq (show 0 ≤ x by omega)]
  rw [← h]
  exact (single (x+a).toNat).add (single (x-a).toNat)

/- 四个对称对吸收任意不超过 x² 的平方和。 -/
theorem eight (x s : ℤ) (hx : 0 ≤ x) (hs : 0 ≤ s) (hu : s ≤ x^2) :
    Rep 8 (8*G x + (15*x-5)*s) := by
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares s.toNat
  have h : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = s := by
    rw [← Int.toNat_of_nonneg hs]
    exact_mod_cast he
  have hp (u : ℕ) (hu' : (u : ℤ)^2 ≤ x^2) :
      Rep 2 (2*G x + (15*x-5)*(u : ℤ)^2) :=
    pair x u (by omega) (by nlinarith)
  have ha := hp a (by nlinarith [sq_nonneg (b : ℤ), sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)])
  have hb := hp b (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)])
  have hc := hp c (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ), sq_nonneg (d : ℤ)])
  have hd := hp d (by nlinarith [sq_nonneg (a : ℤ), sq_nonneg (b : ℤ), sq_nonneg (c : ℤ)])
  rw [← h]
  convert (ha.add hb).add (hc.add hd) using 1
  ring

/- 将一对的中心移到 x+t，另一对移到 x-t，额外产生线性项 15t。 -/
theorem four (x t : ℤ) (h1 : 1 ≤ x+t) (h2 : 0 ≤ x-t) :
    Rep 4 (4*G x + (15*x-5)*(2*t^2+1) + 15*t) := by
  have ha := pair (x+t) 1 (by omega) (by omega)
  have hb := pair (x-t) 0 (by omega) (by omega)
  convert ha.add hb using 1
  linarith only [G_eq (show 0 ≤ x+t by omega), G_eq h2, G_eq (show 0 ≤ x by omega)]

theorem residues (r : ℤ) :
    ∃ e : ℤ, Rep 3 e ∧ 0 ≤ e ∧ e ≤ 296 ∧ e % 15 = r % 15 := by
  have table : ∀ i : Fin 15, ∃ a b c : Fin 5,
      ico a + ico b + ico c ≤ 296 ∧ (ico a + ico b + ico c) % 15 = i.val := by
    decide +kernel
  obtain ⟨a,b,c,h1,h2⟩ := table ⟨(r%15).toNat, by omega⟩
  change (ico a + ico b + ico c) % 15 = (r%15).toNat at h2
  refine ⟨_, ((single a).add (single b)).add (single c), ?_, ?_, ?_⟩ <;> omega

def cutoff (x : ℤ) := 12*G x + 12*x^3

theorem choose_center (n : ℕ) (hn : 300000000 < n) :
    ∃ x : ℤ, 150 ≤ x ∧ cutoff x ≤ n ∧ (n : ℤ) < cutoff (x+1) := by
  let P := fun i : ℕ => cutoff i ≤ (n : ℤ)
  have h0 : P 150 := by
    have : cutoff 150 ≤ 300000000 := by decide
    change cutoff 150 ≤ (n : ℤ)
    omega
  let j := Nat.findGreatest P n
  have hj : 150 ≤ j := Nat.le_findGreatest (by omega : 150 ≤ n) h0
  have hl : cutoff j ≤ n := Nat.findGreatest_spec (P := P) (by omega : 150 ≤ n) h0
  have hjn : j < n := by
    have hc : (j : ℤ) ≤ (j : ℤ)^3 := by
      exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) j
    have hg : 0 ≤ G j := by unfold G; positivity
    unfold cutoff at hl
    omega
  refine ⟨j, by omega, hl, ?_⟩
  have hu : ¬ P (j+1) := Nat.findGreatest_is_greatest (P := P) (by exact Nat.lt_succ_self j) hjn
  simpa only [P, Nat.cast_add, Nat.cast_one, not_le] using hu

/- 取商 B，选余数区间为 [-7x,8x-5)，使调整后的 t 足够小。 -/
theorem quotient (x n : ℤ) (hx : 150 ≤ x) (hl : cutoff x ≤ n) (hu : n < cutoff (x+1)) :
    ∃ B r : ℤ, n = 12*G x + (15*x-5)*B + r ∧
      -7*x ≤ r ∧ r < 8*x ∧ 4*x^2 ≤ 5*B ∧ B ≤ x^2 := by
  let m := 15*x-5
  let y := n - 12*G x + 7*x
  let B := y / m
  let r := y % m - 7*x
  have hm : 0 < m := by unfold m; omega
  have he : n = 12*G x + (15*x-5)*B + r := by
    have hh := Int.emod_add_mul_ediv y m
    change n = 12*G x + m*(y/m) + (y%m - 7*x)
    have hy : y = n - 12*G x + 7*x := rfl
    omega
  have hr : -7*x ≤ r ∧ r < 8*x := by
    have h1 := Int.emod_nonneg y hm.ne'
    have h2 := Int.emod_lt_of_pos y hm
    unfold r
    change y%m < 15*x-5 at h2
    omega
  refine ⟨B, r, he, hr.1, hr.2, ?_, ?_⟩
  · by_contra! hb
    unfold cutoff at hl
    have hmul := mul_lt_mul_of_pos_left hb (show 0 < 15*x-5 by omega)
    nlinarith only [hl, hr.2, he, hmul, show 0 < x^2 - 2*x by nlinarith]
  · by_contra! hb
    unfold cutoff at hu
    have hmul := mul_lt_mul_of_pos_left hb (show 0 < 15*x-5 by omega)
    have hsq : 150*x ≤ x^2 := by nlinarith
    have hcub : 150*x^2 ≤ x^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
    linarith only [G_eq (show 0 ≤ x+1 by omega), G_eq (show 0 ≤ x by omega),
      hu, hr.1, he, hmul, hx, hsq, hcub]

theorem large (n : ℕ) (hn : 300000000 < n) : Rep 15 n := by
  obtain ⟨x,hx,hl,hu⟩ := choose_center n hn
  obtain ⟨B,r,he,hrl,hru,hBl,hBu⟩ := quotient x n hx hl hu
  obtain ⟨e,he3,hel,heu,hr⟩ := residues r
  let t := (r-e)/15
  have het : r = 15*t + e := by unfold t; omega
  have ht1 : -3*x ≤ 5*t := by omega
  have ht2 : 5*t ≤ 3*x := by omega
  have hts : 25*t^2 ≤ 9*x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr ht1)]
  have hs : 0 ≤ B - (2*t^2+1) := by
    have hx2 : 25 ≤ x^2 := by nlinarith
    omega
  have h8 := eight x (B - (2*t^2+1)) (by omega) hs (by nlinarith [sq_nonneg t])
  have h4 := four x t (by omega) (by omega)
  convert (h8.add h4).add he3 using 1
  linarith only [he, het]

theorem positive (n : ℕ) (h : Rep 15 n) : 0 < a n := by
  obtain ⟨f,hf⟩ := h
  have hsum : ∑ i, ico (f i) = n := by exact_mod_cast hf
  have hb (i : Fin 15) : f i < n+1 := by
    have hi : ico (f i) ≤ ∑ j, ico (f j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (ico (f j))) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le ((ico_le _).trans (hi.trans_eq hsum))
  exact Finset.card_pos.mpr ⟨fun i => ⟨f i, hb i⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hsum⟩⟩

end Icosahedral

theorem OMA.solution : type_of% @OMA.S_oeis_a282350_c2.main := by
  intro n
  apply Icosahedral.positive
  rcases le_or_gt n 300000000 with h | h
  · exact Icosahedral.small n h
  · exact Icosahedral.large n h
