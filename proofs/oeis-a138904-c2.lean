import OMAStatements.S_oeis_a138904_c2
import Mathlib

/-!
Proof of the edition of A138904 with both conjectures.

The lemma a_period (the least period of the rotations and the count of the fixed rotations) is
taken from the Lean proof of the earlier edition by @caa1982 (upstream pull request 22641), in the
shortened form of @coulterj (pull request 154246), with period_exists and count_of_iff merged;
the step of OMA.solution showing that a m divides n is their a_dvd.

Let l be the binary expansion of m, of length n, and let p be its least period, so that m has
n/p symmetries.
* geo: (2^0 + 2^d + ... + 2^(n-d)) * (2^d - 1) + 1 = 2^n for d dividing n.
* mod_rep: rep n d * b is b modulo 2^d.
* rot_iff: rotating l by d places gives the number m / 2^d + 2^(n-d) * (m mod 2^d), so for d
  dividing n the rotation fixes l exactly when m = rep n d * (m mod 2^d).
* ex (first conjunct): for d dividing n the number rep n d * 2^(d-1) has length n and least
  period d.
* second: n symmetries means p = 1, that is m = 2^n - 1. n/d symmetries means p = d. If
  m = rep n d * b with b < 2^d - 1 then p divides d; p ≠ d would make p and d distinct proper
  divisors, hence coprime, so p = 1 and m = 2^n - 1, which forces b = 2^d - 1. If m is of neither
  form then p = n, so there is one symmetry.
-/

open OMA.S_oeis_a138904_c2

namespace OMA.A138904Proof

/-- A rotation is an iterate of the one-place rotation, so its fixed times are exactly the
multiples of the least period. -/
lemma a_period (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) :
    ∃ p, p ∣ n ∧ (∀ r, (Nat.digits 2 m).rotate r = Nat.digits 2 m ↔ p ∣ r) ∧ a m = n / p := by
  unfold a
  generalize Nat.digits 2 m = l at hm ⊢
  subst hm
  have iter (r : ℕ) : (·.rotate 1)^[r] l = l.rotate r := by
    induction r <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', List.rotate_rotate, *]
  have fixed (r : ℕ) : l.rotate r = l ↔ Function.minimalPeriod (·.rotate 1) l ∣ r := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← iter]
    rfl
  have hpl := (fixed _).mp (List.rotate_length l)
  refine ⟨_, hpl, fixed, ?_⟩
  simp_rw [fixed, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  simp [Nat.count_modEq_card _ (Nat.pos_of_dvd_of_pos hpl hn), Nat.mod_eq_zero_of_dvd hpl]

lemma geo (n d : ℕ) (h : d ∣ n) : rep n d * (2 ^ d - 1) + 1 = 2 ^ n := by
  have := geom_sum_mul_add (2 ^ d - 1) (n / d)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul, Nat.mul_div_cancel' h] at this
  simpa only [rep, pow_mul]

lemma mod_rep (n d b : ℕ) (hd : d ∣ n) (hn : 1 ≤ n) (hb : b < 2 ^ d) :
    rep n d * b % 2 ^ d = b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.div_pos (Nat.le_of_dvd hn hd)
    (Nat.pos_of_dvd_of_pos hd hn))
  simp only [rep, pow_mul, hk, geom_sum_succ, add_one_mul, mul_assoc, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]

lemma rot_iff (m n d : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) (hdn : d ∣ n) :
    (Nat.digits 2 m).rotate d = Nat.digits 2 m ↔ m = rep n d * (m % 2 ^ d) := by
  have hle := Nat.le_of_dvd hn hdn
  have e : Nat.ofDigits 2 ((Nat.digits 2 m).rotate d) =
      m / 2 ^ d + 2 ^ (n - d) * (m % 2 ^ d) := by
    rw [List.rotate_eq_drop_append_take (hm ▸ hle), Nat.ofDigits_append, List.length_drop,
      ← Nat.self_div_pow_eq_ofDigits_drop d m le_rfl,
      ← Nat.self_mod_pow_eq_ofDigits_take d m le_rfl, hm]
  have inj : (Nat.digits 2 m).rotate d = Nat.digits 2 m ↔
      Nat.ofDigits 2 ((Nat.digits 2 m).rotate d) = m :=
    ⟨fun h => by rw [h, Nat.ofDigits_digits], fun h =>
      Nat.ofDigits_inj_of_len_eq one_lt_two (List.length_rotate ..)
        (fun x hx => Nat.digits_lt_base one_lt_two (List.mem_rotate.mp hx))
        (fun x => Nat.digits_lt_base one_lt_two) (h.trans (Nat.ofDigits_digits 2 m).symm)⟩
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := Nat.exists_eq_add_one.mpr (by positivity)
  have hc0 : c ≠ 0 := by
    have := Nat.one_lt_two_pow (Nat.pos_of_dvd_of_pos hdn hn).ne'
    omega
  have hg := geo n d hdn
  rw [← pow_mul_pow_sub 2 hle, hc, Nat.add_sub_cancel] at hg
  have h2 := Nat.div_add_mod m (2 ^ d)
  rw [inj, e]
  rw [hc] at h2 ⊢
  generalize m / (c + 1) = h at h2 ⊢
  generalize m % (c + 1) = b at h2 ⊢
  generalize 2 ^ (n - d) = f at hg ⊢
  exact ⟨fun h1 => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc0)
      (by linear_combination (c + 1) * h1.symm + h2 + b * hg.symm),
    fun h1 => Nat.eq_of_mul_eq_mul_left (by omega : 0 < c + 1)
      (by linear_combination h2 + b * hg.symm + c * h1.symm)⟩

lemma ex (n d : ℕ) (hn : 1 ≤ n) (hdn : d ∣ n) :
    ∃ m : ℕ, (Nat.digits 2 m).length = n ∧ a m = n / d := by
  have hd := Nat.pos_of_dvd_of_pos hdn hn
  have hg := geo n d hdn
  have hR : 0 < rep n d := Nat.pos_of_ne_zero fun h => by
    have := Nat.one_lt_two_pow (show n ≠ 0 by omega)
    rw [h] at hg
    omega
  rw [Nat.mul_sub_one, ← Nat.two_pow_pred_mul_two hd, ← mul_assoc] at hg
  set m := rep n d * 2 ^ (d - 1) with hm'
  have h5 : rep n d ≤ m := hm' ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have h3 := Nat.two_pow_pred_mul_two hn
  have hm : (Nat.digits 2 m).length = n := by
    have := (Nat.digits_length_le_iff one_lt_two m).mpr (show m < 2 ^ n by omega)
    have := (Nat.lt_digits_length_iff (k := n - 1) one_lt_two m).mpr (by omega)
    omega
  obtain ⟨p, hpn, hper, ha⟩ := a_period m n hm hn
  have hpd : p ∣ d := (hper d).mp ((rot_iff m n d hm hn hdn).mpr
    (by rw [hm', mod_rep n d _ hdn hn (Nat.pow_lt_pow_right one_lt_two (by omega))]))
  refine ⟨m, hm, ha.trans (congrArg _ ?_)⟩
  by_contra hne
  have := lt_of_le_of_ne (Nat.le_of_dvd hd hpd) hne
  have h1 := (rot_iff m n p hm hn hpn).mp ((hper p).mpr dvd_rfl)
  rw [Nat.mod_eq_zero_of_dvd (n := m) (m := 2 ^ p)
    (hm' ▸ dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _), mul_zero] at h1
  omega

lemma second (n : ℕ) (hn : 1 ≤ n)
    (hcop : ∀ d e : ℕ, d ∣ n → e ∣ n → d < n → e < n → d ≠ e → Nat.Coprime d e) :
    (∀ m : ℕ, (Nat.digits 2 m).length = n → (a m = n ↔ m = 2 ^ n - 1)) ∧
    (∀ d : ℕ, d ∣ n → 1 < d → d < n → ∀ m : ℕ, (Nat.digits 2 m).length = n →
      (a m = n / d ↔ ∃ b : ℕ, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧ m = rep n d * b)) ∧
    (∀ m : ℕ, (Nat.digits 2 m).length = n → m ≠ 2 ^ n - 1 →
      (¬ ∃ d b : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧ 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧
        m = rep n d * b) → a m = 1) := by
  have hn0 : n ≠ 0 := by omega
  have ones : ∀ m, (Nat.digits 2 m).length = n →
      ((Nat.digits 2 m).rotate 1 = Nat.digits 2 m ↔ m = 2 ^ n - 1) := by
    intro m hm
    have e := geo n 1 (one_dvd n)
    have := mod_rep n 1 1 (one_dvd n) hn one_lt_two
    simp at e this
    rw [rot_iff m n 1 hm hn (one_dvd n), show 2 ^ n - 1 = rep n 1 by omega]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    exact ⟨fun h => by simp [h] at hm; omega, by omega⟩
  have form : ∀ m d, (Nat.digits 2 m).length = n → d ∣ n →
      (Nat.digits 2 m).rotate d = Nat.digits 2 m → m ≠ 2 ^ n - 1 →
      ∃ b, 2 ^ (d - 1) ≤ b ∧ b < 2 ^ d - 1 ∧ m = rep n d * b := by
    intro m d hm hdn hrot hne
    have h1 := (rot_iff m n d hm hn hdn).mp hrot
    have hb : m % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
    have hg := geo n d hdn
    have h2 := Nat.two_pow_pred_mul_two (Nat.pos_of_dvd_of_pos hdn hn)
    generalize m % 2 ^ d = b at h1 hb
    refine ⟨b, ?_, lt_of_le_of_ne (by omega) fun h => hne ?_, h1⟩
    · by_contra h
      have h3 := (Nat.lt_digits_length_iff (k := n - 1) one_lt_two m).mp (by omega)
      have h4 := Nat.mul_le_mul_left (rep n d) (show b * 2 ≤ 2 ^ d - 1 by omega)
      rw [← mul_assoc, ← h1] at h4
      have := Nat.two_pow_pred_mul_two hn
      omega
    · rw [← h, ← h1] at hg
      omega
  refine ⟨fun m hm => ?_, fun d hdn hd1 hdlt m hm => ?_, fun m hm hne hnot => ?_⟩
  all_goals obtain ⟨p, hpn, hper, ha⟩ := a_period m n hm hn
  · rw [ha, ← ones m hm, hper 1, Nat.div_eq_self, Nat.dvd_one, or_iff_right hn0]
  · rw [ha, Nat.div_eq_iff_eq_of_dvd_dvd hn0 hpn hdn]
    constructor
    · rintro rfl
      refine form m p hm hpn ((hper p).mpr dvd_rfl) fun h => ?_
      have := Nat.dvd_one.mp ((hper 1).mp ((ones m hm).mpr h))
      omega
    · rintro ⟨b, -, hb, h⟩
      have hpd : p ∣ d := (hper d).mp ((rot_iff m n d hm hn hdn).mpr
        (by rw [h, mod_rep n d b hdn hn (by omega)]))
      by_contra hne
      have := Nat.le_of_dvd (by omega) hpd
      have hp1 := (hcop p d hpn hdn (by omega) hdlt hne).eq_one_of_dvd hpd
      have h1 := (ones m hm).mp ((hper 1).mpr (by rw [hp1]))
      have hg := geo n d hdn
      have := mod_rep n d (2 ^ d - 1) hdn hn (by omega)
      rw [show rep n d * (2 ^ d - 1) = rep n d * b by omega, mod_rep n d b hdn hn (by omega)] at this
      omega
  · suffices p = n by rw [ha, this, Nat.div_self hn]
    by_contra hpne
    have hrot := (hper p).mpr dvd_rfl
    have hp1 : p ≠ 1 := fun h => hne ((ones m hm).mp (h ▸ hrot))
    have := Nat.pos_of_dvd_of_pos hpn hn
    obtain ⟨b, h⟩ := form m p hm hpn hrot hne
    exact hnot ⟨p, b, hpn, by omega, lt_of_le_of_ne (Nat.le_of_dvd hn hpn) hpne, h⟩

end OMA.A138904Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138904_c2.main := by
  refine ⟨fun n hn => Set.ext fun s => ⟨?_, fun hs => ?_⟩, OMA.A138904Proof.second⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨p, hpn, -, ha⟩ := OMA.A138904Proof.a_period m n hm hn
    exact ha ▸ Nat.div_dvd_of_dvd hpn
  · obtain ⟨m, hm, ha⟩ := OMA.A138904Proof.ex n (n / s) hn (Nat.div_dvd_of_dvd hs)
    exact ⟨m, hm, ha.trans (Nat.div_div_self hs (by omega))⟩
