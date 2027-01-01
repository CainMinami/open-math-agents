import OMAStatements.S_oeis_a138904_c2
import Mathlib

/-!
Proof of the edition of A138904 with both conjectures.

First conjunct. The lemmas period_exists, count_of_iff, a_dvd, word, word_length, word_getElem,
word_rotate_iff and exists_of_dvd are the Lean proof of the earlier edition by @caa1982
(upstream pull request 22641), in the shortened form of @coulterj (pull request 154246), copied
with only the names of the statement changed.

Second conjunct, new. Let l be the binary expansion of m, of length n, and let p be its least
period (period_exists, from the earlier proof), so that m has n/p symmetries.
* rot_iff: rotating l by d places gives the number m / 2^d + 2^(n-d) * (m mod 2^d), so the
  rotation fixes l exactly when this number is m.
* fwd: if d divides n and the rotation by d fixes l, then m = rep n d * b with b = m mod 2^d,
  and 2^(d-1) ≤ b < 2^d because the leading digit is 1; b = 2^d - 1 only for m = 2^n - 1.
* bwd: conversely every rep n d * b with b < 2^d is fixed by the rotation by d.
* n symmetries means p = 1, that is m = rep n 1 * 1 = 2^n - 1.
* n/d symmetries means p = d. If m = rep n d * b with b < 2^d - 1 then p divides d; p ≠ d would
  make p and d distinct proper divisors, hence coprime, so p = 1 and m = 2^n - 1, which forces
  b = 2^d - 1.
* If m is of neither form then p = n by fwd, so there is one symmetry.
-/

open OMA.S_oeis_a138904_c2

namespace OMA.A138904Proof

/-- A rotation is an iterate of the one-place rotation, so its fixed times
are exactly the multiples of the minimal period. -/
lemma period_exists (l : List ℕ) (hl : 0 < l.length) :
    ∃ p, 0 < p ∧ p ∣ l.length ∧ ∀ r, l.rotate r = l ↔ p ∣ r := by
  let step (w : List ℕ) := w.rotate 1
  have iter (r : ℕ) : step^[r] l = l.rotate r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih]; exact List.rotate_rotate l r 1
  have fixed (r : ℕ) : l.rotate r = l ↔ Function.minimalPeriod step l ∣ r := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← iter]
    rfl
  have full : Function.IsPeriodicPt step l.length l := (iter _).trans (List.rotate_length l)
  exact ⟨_, full.minimalPeriod_pos hl, (fixed _).mp (List.rotate_length l), fixed⟩

lemma count_of_iff {l : List ℕ} {p : ℕ} (hp : 0 < p) (hpl : p ∣ l.length)
    (h : ∀ r, l.rotate r = l ↔ p ∣ r) :
    ((Finset.range l.length).filter (fun r => l.rotate r = l)).card = l.length / p := by
  simp_rw [h, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  simp [Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd hpl]

lemma a_dvd (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) : a m ∣ n := by
  obtain ⟨p, hp, hpl, h⟩ := period_exists (Nat.digits 2 m) (by omega)
  have : a m = (Nat.digits 2 m).length / p := count_of_iff hp hpl h
  rw [this, hm]
  rw [hm] at hpl
  exact Nat.div_dvd_of_dvd hpl

/-- The word with a one at every position `i` with `p ∣ i + 1`. -/
def word (n p : ℕ) : List ℕ := (List.range n).map (fun i => if p ∣ i + 1 then 1 else 0)

lemma word_length (n p : ℕ) : (word n p).length = n := by simp [word]

lemma word_getElem (n p k : ℕ) (hk : k < (word n p).length) :
    (word n p)[k] = if p ∣ k + 1 then 1 else 0 := by
  simp [word]

lemma word_rotate_iff (n p : ℕ) (hp : 0 < p) (hpn : p ∣ n) (hpn' : p ≤ n) (r : ℕ) :
    (word n p).rotate r = word n p ↔ p ∣ r := by
  -- Reducing a rotated index modulo n preserves its residue modulo p.
  have wrap (k : ℕ) : p ∣ (k + r) % n + 1 ↔ p ∣ (k + 1) + r := by
    have h : (k + r) % n ≡ k + r [MOD p] := Nat.mod_mod_of_dvd _ hpn
    simpa only [Nat.add_right_comm k r 1] using (h.add_right 1).dvd_iff dvd_rfl
  constructor
  · intro heq
    -- The marker at position p - 1 must be sent to another marker.
    have hk : p - 1 < ((word n p).rotate r).length := by
      rw [List.length_rotate, word_length]; omega
    have e := List.getElem_of_eq heq hk
    rw [List.getElem_rotate, word_getElem, word_getElem, word_length] at e
    simp only [wrap, show p - 1 + 1 = p by omega, dvd_rfl, if_true] at e
    by_contra hr
    simp [hr] at e
  · intro hr
    apply List.ext_getElem (by simp)
    intro k _ _
    rw [List.getElem_rotate, word_getElem, word_getElem, word_length]
    exact if_congr ((wrap k).trans (Nat.dvd_add_iff_left hr).symm) rfl rfl

lemma exists_of_dvd (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ n) :
    ∃ m : ℕ, (Nat.digits 2 m).length = n ∧ a m = d := by
  obtain ⟨p, hp⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hpn : p ∣ n := ⟨d, by rw [hp, Nat.mul_comm]⟩
  have hpn' : p ≤ n := Nat.le_of_dvd (by omega) hpn
  have hdig : Nat.digits 2 (Nat.ofDigits 2 (word n p)) = word n p := by
    apply Nat.digits_ofDigits 2 (by norm_num)
    · intro x hx
      simp only [word, List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      split_ifs <;> norm_num
    · intro hne
      rw [List.getLast_eq_getElem, word_getElem, word_length]
      have : n - 1 + 1 = n := by omega
      rw [this, if_pos hpn]
      norm_num
  refine ⟨Nat.ofDigits 2 (word n p), by rw [hdig, word_length], ?_⟩
  unfold a
  rw [hdig]
  rw [count_of_iff hp0 (by rw [word_length]; exact hpn) (word_rotate_iff n p hp0 hpn hpn'),
    word_length, hp, Nat.mul_div_cancel _ hp0]

/-! ### New part: the second conjecture -/

/-- The sum `2^0 + 2^d + ... + 2^(d(k-1))`. -/
def G (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

lemma rep_eq (d k : ℕ) (hd : 0 < d) : rep (d * k) d = G d k := by
  unfold rep G
  rw [Nat.mul_div_cancel_left k hd]

lemma G_succ (d k : ℕ) : G d (k + 1) = G d k + 2 ^ (d * k) := Finset.sum_range_succ _ _

lemma G_succ' (d k : ℕ) : G d (k + 1) = 2 ^ d * G d k + 1 := by
  unfold G
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma G_geo (d k c : ℕ) (hc : 2 ^ d = c + 1) : G d k * c + 1 = 2 ^ (d * k) := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    have e : (G d k + 2 ^ (d * k)) * c + 1 = (G d k * c + 1) + 2 ^ (d * k) * c := by ring
    rw [G_succ, e, ih, Nat.mul_succ, pow_add, hc]
    ring

lemma rot_iff (m d : ℕ) (hd : d ≤ (Nat.digits 2 m).length) :
    (Nat.digits 2 m).rotate d = Nat.digits 2 m ↔
      m / 2 ^ d + 2 ^ ((Nat.digits 2 m).length - d) * (m % 2 ^ d) = m := by
  have e : Nat.ofDigits 2 ((Nat.digits 2 m).rotate d) =
      m / 2 ^ d + 2 ^ ((Nat.digits 2 m).length - d) * (m % 2 ^ d) := by
    rw [List.rotate_eq_drop_append_take hd, Nat.ofDigits_append, List.length_drop,
      ← Nat.self_div_pow_eq_ofDigits_drop d m (le_refl 2),
      ← Nat.self_mod_pow_eq_ofDigits_take d m (le_refl 2)]
  constructor
  · intro h
    rw [← e, h, Nat.ofDigits_digits]
  · intro h
    apply Nat.ofDigits_inj_of_len_eq (b := 2) (by norm_num) (by simp)
      (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_rotate.mp hx))
      (fun x hx => Nat.digits_lt_base (by norm_num) hx)
    rw [e, h, Nat.ofDigits_digits]

/-- A number whose expansion has length `n ≥ 1` lies in `[2^(n-1), 2^n)`. -/
lemma len_bounds (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) :
    m < 2 ^ n ∧ 2 ^ n ≤ 2 * m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  constructor
  · rw [← hm]
    exact Nat.lt_base_pow_length_digits (by norm_num)
  · rw [← hm]
    exact Nat.base_pow_length_digits_le 2 m (by norm_num) hm0

lemma fwd (m d k c : ℕ) (hd : 0 < d) (hc : 2 ^ d = c + 1)
    (hm : (Nat.digits 2 m).length = d * (k + 1))
    (hrot : (Nat.digits 2 m).rotate d = Nat.digits 2 m) :
    m = G d (k + 1) * (m % 2 ^ d) ∧ 2 ^ (d - 1) ≤ m % 2 ^ d ∧ m % 2 ^ d < 2 ^ d ∧
      (m % 2 ^ d = c → m = 2 ^ (d * (k + 1)) - 1) := by
  have hle : d ≤ (Nat.digits 2 m).length := by
    rw [hm]
    exact Nat.le_mul_of_pos_right d (by omega)
  have h1 := (rot_iff m d hle).mp hrot
  rw [hm, show d * (k + 1) - d = d * k by rw [Nat.mul_succ]; omega] at h1
  have h2 : 2 ^ d * (m / 2 ^ d) + m % 2 ^ d = m := Nat.div_add_mod m (2 ^ d)
  have h3 := G_geo d (k + 1) c hc
  have hQ : 2 ^ (d * (k + 1)) = 2 ^ (d * k) * (c + 1) := by rw [Nat.mul_succ, pow_add, hc]
  have hc0 : 0 < c := by
    have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    omega
  generalize m / 2 ^ d = h at h1 h2
  generalize hb : m % 2 ^ d = b at h1 h2
  have hblt : b < 2 ^ d := by
    rw [← hb]
    exact Nat.mod_lt _ (by positivity)
  have key : m * c = G d (k + 1) * b * c := by
    have e1 : (h : ℤ) + 2 ^ (d * k) * b = m := by exact_mod_cast h1
    have hcz : (2 : ℤ) ^ d = c + 1 := by exact_mod_cast hc
    have e2 : ((c : ℤ) + 1) * h + b = m := by
      rw [← hcz]
      exact_mod_cast h2
    have e3 : (G d (k + 1) : ℤ) * c + 1 = 2 ^ (d * k) * (c + 1) := by
      have e : (G d (k + 1) : ℤ) * c + 1 = 2 ^ (d * (k + 1)) := by exact_mod_cast h3
      rw [e]
      exact_mod_cast hQ
    have : (m : ℤ) * c = G d (k + 1) * b * c := by
      linear_combination (-(c : ℤ) - 1) * e1 + e2 - (b : ℤ) * e3
    exact_mod_cast this
  have hmG : m = G d (k + 1) * b := Nat.eq_of_mul_eq_mul_right hc0 key
  obtain ⟨hlt, hge⟩ := len_bounds m _ hm (by nlinarith)
  refine ⟨hmG, ?_, hblt, ?_⟩
  · by_contra hcon
    have hd1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hb2 : 2 * b ≤ c := by omega
    have : G d (k + 1) * (2 * b) ≤ G d (k + 1) * c := Nat.mul_le_mul_left _ hb2
    have e : G d (k + 1) * (2 * b) = 2 * m := by rw [hmG]; ring
    omega
  · intro hbc
    rw [hbc] at hmG
    omega

lemma bwd (m d k b : ℕ) (hm : (Nat.digits 2 m).length = d * (k + 1))
    (hb : b < 2 ^ d) (hmb : m = G d (k + 1) * b) :
    (Nat.digits 2 m).rotate d = Nat.digits 2 m := by
  have hle : d ≤ (Nat.digits 2 m).length := by
    rw [hm, Nat.mul_succ]
    omega
  rw [rot_iff m d hle, hm, show d * (k + 1) - d = d * k by rw [Nat.mul_succ]; omega]
  have e : m = 2 ^ d * (G d k * b) + b := by rw [hmb, G_succ']; ring
  have hmod : m % 2 ^ d = b := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hdiv : m / 2 ^ d = G d k * b := by
    rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, add_zero]
  rw [hmod, hdiv, hmb, G_succ]
  ring

/-- The number of symmetries, through the least period. -/
lemma a_period (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) :
    ∃ p, 0 < p ∧ p ∣ n ∧ (∀ r, (Nat.digits 2 m).rotate r = Nat.digits 2 m ↔ p ∣ r) ∧
      a m = n / p := by
  obtain ⟨p, hp, hpl, h⟩ := period_exists (Nat.digits 2 m) (by omega)
  have : a m = (Nat.digits 2 m).length / p := count_of_iff hp hpl h
  rw [hm] at this hpl
  exact ⟨p, hp, hpl, h, this⟩

lemma div_inj (n p d : ℕ) (hn : 1 ≤ n) (hp : p ∣ n) (hd : d ∣ n) (h : n / p = n / d) :
    p = d := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, hy⟩ := hd
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hy; rw [hy] at hn; omega)
  rw [Nat.mul_div_cancel_left x hp0] at h
  have h' : p * x / d = y := by rw [hy, Nat.mul_div_cancel_left y hd0]
  rw [h'] at h
  subst h
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  exact Nat.eq_of_mul_eq_mul_right hx hy

lemma ones_iff (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) :
    (Nat.digits 2 m).rotate 1 = Nat.digits 2 m ↔ m = 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm' : (Nat.digits 2 m).length = 1 * (k + 1) := by rw [hm, one_mul]
  have hg := G_geo 1 (k + 1) 1 (by norm_num)
  rw [one_mul, mul_one] at hg
  constructor
  · intro h
    obtain ⟨h1, h2, h3, -⟩ := fwd m 1 k 1 (by norm_num) (by norm_num) hm' h
    have hb : m % 2 ^ 1 = 1 := by
      simp only [Nat.sub_self, pow_zero, pow_one] at h2 h3
      omega
    rw [hb, mul_one] at h1
    omega
  · intro h
    exact bwd m 1 k 1 hm' (by norm_num) (by rw [mul_one]; omega)

lemma second (n : ℕ) (hn : 1 ≤ n)
    (hcop : ∀ d e : ℕ, d ∣ n → e ∣ n → d < n → e < n → d ≠ e → Nat.Coprime d e) :
    (∀ m : ℕ, (Nat.digits 2 m).length = n → (a m = n ↔ m = 2 ^ n - 1)) ∧
    (∀ d : ℕ, d ∣ n → 1 < d → d < n → ∀ m : ℕ, (Nat.digits 2 m).length = n →
      (a m = n / d ↔ ∃ b : ℕ, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧ m = rep n d * b)) ∧
    (∀ m : ℕ, (Nat.digits 2 m).length = n → m ≠ 2 ^ n - 1 →
      (¬ ∃ d b : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧
        m = rep n d * b) → a m = 1) := by
  -- what a rotation by a divisor d > 0 of n says about m
  have F : ∀ m d : ℕ, (Nat.digits 2 m).length = n → d ∣ n → 0 < d →
      (Nat.digits 2 m).rotate d = Nat.digits 2 m →
      m = rep n d * (m % 2 ^ d) ∧ 2 ^ (d - 1) ≤ m % 2 ^ d ∧
        (m ≠ 2 ^ n - 1 → m % 2 ^ d < 2 ^ d - 1) := by
    intro m d hm hdn hd hrot
    obtain ⟨k', rfl⟩ := hdn
    obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by
      have : k' ≠ 0 := by rintro rfl; simp at hn
      omega⟩
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by
      have : 0 < 2 ^ d := by positivity
      omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := fwd m d k c hd hc hm hrot
    rw [rep_eq d (k + 1) hd]
    refine ⟨h1, h2, fun hne => ?_⟩
    by_contra hcon
    exact hne (h4 (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨p, hp, hpn, hper, ha⟩ := a_period m n hm hn
    rw [ha, ← ones_iff m n hm hn, hper 1]
    constructor
    · intro h
      have : p = 1 := div_inj n p 1 hn hpn (one_dvd n) (by rw [h, Nat.div_one])
      rw [this]
    · intro h
      rw [Nat.dvd_one.mp h, Nat.div_one]
  · intro d hdn hd1 hdlt m hm
    obtain ⟨p, hp, hpn, hper, ha⟩ := a_period m n hm hn
    rw [ha]
    constructor
    · intro h
      have hpd : p = d := div_inj n p d hn hpn hdn h
      subst hpd
      have hrot := (hper p).mpr dvd_rfl
      obtain ⟨h1, h2, h3⟩ := F m p hm hdn hp hrot
      refine ⟨m % 2 ^ p, h2, h3 ?_, h1⟩
      intro hmo
      have := (hper 1).mp ((ones_iff m n hm hn).mpr hmo)
      have : p = 1 := Nat.dvd_one.mp this
      omega
    · rintro ⟨b, hb1, hb2, hmb⟩
      obtain ⟨k', rfl⟩ := hdn
      obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by
        have : k' ≠ 0 := by rintro rfl; simp at hn
        omega⟩
      have hd0 : 0 < d := by omega
      rw [rep_eq d (k + 1) hd0] at hmb
      have hrot := bwd m d k b hm (by omega) hmb
      have hpd : p ∣ d := (hper d).mp hrot
      by_cases hne : p = d
      · rw [hne]
      · exfalso
        have hple : p ≤ d := Nat.le_of_dvd hd0 hpd
        have hc := hcop p d hpn (Dvd.intro _ rfl) (by omega) hdlt hne
        have hp1 : p = 1 := Nat.Coprime.eq_one_of_dvd hc hpd
        have hmo : m = 2 ^ (d * (k + 1)) - 1 :=
          (ones_iff m _ hm hn).mp ((hper 1).mpr (by rw [hp1]))
        obtain ⟨c, hc'⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by
          have : 0 < 2 ^ d := by positivity
          omega⟩
        have hg := G_geo d (k + 1) c hc'
        have hbc : b < c := by omega
        have hG0 : 0 < G d (k + 1) := by rw [G_succ']; omega
        have : G d (k + 1) * b < G d (k + 1) * c := Nat.mul_lt_mul_of_pos_left hbc hG0
        omega
  · intro m hm hne hnot
    obtain ⟨p, hp, hpn, hper, ha⟩ := a_period m n hm hn
    rw [ha]
    have hpn' : p = n := by
      by_contra hpne
      have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn) hpne
      have hrot := (hper p).mpr dvd_rfl
      obtain ⟨h1, h2, h3⟩ := F m p hm hpn hp hrot
      have hp1 : 1 < p := by
        by_contra hcon
        have : p = 1 := by omega
        rw [this] at hrot
        exact hne ((ones_iff m n hm hn).mp hrot)
      exact hnot ⟨p, m % 2 ^ p, hpn, hp1, hplt, h2, h3 hne, h1⟩
    rw [hpn', Nat.div_self (by omega)]

end OMA.A138904Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138904_c2.main := by
  refine ⟨?_, OMA.A138904Proof.second⟩
  intro n hn
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact OMA.A138904Proof.a_dvd m n hm hn
  · intro hs
    exact OMA.A138904Proof.exists_of_dvd n s hn hs
