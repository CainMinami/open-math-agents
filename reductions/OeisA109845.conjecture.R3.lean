import FormalConjectures.OEIS.«109845»

-- Credit: @djinyus
-- Source: https://oeis.org/A109845 (Amarnath Murthy, recurrence by Walter Kehowski)
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/109845.lean

/-
For each term N = a(k+5) choose an explicit F dividing N-1.
On odd indices write v = a(k+2), u = v²+v+1, c = v+1, F = vu.
Then N = (Fc)²-Fc+1. If its least prime factor is 1 modulo F, so is
its complement. Writing them as Fr+1 and Fs+1 would force
  r+s+c + Frs = Fc²,
but 0 < r+s+c ≤ rs+1+c ≤ c²+c < F.
On even indices the analogous factorization yields a gap of three.

Thus the existence of an element of order F whose order survives at
every prime factor is an exact primality test for these terms. H1 asks
for order witnesses at infinitely many indices. H2 only concerns witnesses
at indices with a prime divisor at most the cube root. Indeed, a product
of two distinct primes cannot pass. Here x^N = x forces x^p = x modulo both
factors by Frobenius, and hence F divides p-1. Squares are excluded by
the recurrence.

Related work: @aptimass, Left to Solve note 764926 on the Carmichael
function for the larger divisor a(k+4)+1. The proof here uses direct
reduction in ZMod and a different factor of N-1 for each parity.
-/

namespace OMA.R_OeisA109845_conjecture_R3
open OeisA109845

def H1 : Prop :=
  Set.Infinite {k : ℕ |
    let F := if k % 2 = 0 then a (k+2) * a (k+3) else a (k+4) - 2
    ∃ x : ZMod (a (k+5)), orderOf x = F}

def H2 : Prop :=
  Set.Finite {k : ℕ |
    let F := if k % 2 = 0 then a (k+2) * a (k+3) else a (k+4) - 2
    (a (k+5)).minFac^3 ≤ a (k+5) ∧ ∃ x : ZMod (a (k+5)), orderOf x = F}

/-- Both factors are 1 modulo F, so a composite term forces a
representation of (N-1)/F by two positive integers. -/
lemma factors {N F X : ℕ} (hN : 2 ≤ N) (hF : 0 < F)
    (he : N = F*X + 1) (hd : F ∣ N.minFac - 1) (hn : ¬ N.Prime) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ r+s+F*(r*s) = X := by
  let p := N.minFac
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : N ≠ 1)).two_le
  obtain ⟨q, hq⟩ : p ∣ N := Nat.minFac_dvd N
  have hsq : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  have hq2 : 2 ≤ q := by
    by_contra! h
    nlinarith
  obtain ⟨r, hr⟩ : F ∣ p - 1 := hd
  have hpr : p = F*r + 1 := by omega
  have hdiv : F ∣ q - 1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right F (r*q))).mpr
    refine ⟨X, ?_⟩
    rw [hq, hpr] at he
    have hq' : q - 1 + 1 = q := by omega
    nlinarith only [he, hq']
  obtain ⟨s, hs⟩ := hdiv
  have hqs : q = F*s + 1 := by omega
  have hr0 : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega, mul_zero] at hpr
    omega
  have hs0 : 1 ≤ s := by
    by_contra! h
    rw [show s = 0 by omega, mul_zero] at hqs
    omega
  refine ⟨r, s, hr0, hs0, Nat.eq_of_mul_eq_mul_left hF ?_⟩
  rw [hq, hpr, hqs] at he
  nlinarith only [he]

/-- On odd indices a divisor F of size about N^(3/8) suffices. -/
lemma quadratic_prime {N F c : ℕ} (hN : 2 ≤ N)
    (he : N + F*c = (F*c)^2 + 1) (hF : c^2 + c < F)
    (hd : F ∣ N.minFac - 1) : N.Prime := by
  by_contra hn
  have hc : c ≤ F*c^2 := by nlinarith [Nat.mul_le_mul_right (c^2) (show 1 ≤ F by omega)]
  have he' : N = F*(F*c^2 - c) + 1 := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left F hc
    have : N + F*c = F*(F*c^2) + 1 := by nlinarith only [he]
    omega
  obtain ⟨r, s, hr0, hs0, h⟩ := factors hN (by omega) he' hd hn
  have hprod : r+s+c + F*(r*s) = F*c^2 := by omega
  have hlt : r*s < c^2 := by
    by_contra! h
    have := Nat.mul_le_mul_left F h
    omega
  have hsum : r+s+c < F := by nlinarith
  have hmod : F ∣ r+s+c :=
    (Nat.dvd_add_iff_left (dvd_mul_right F (r*s))).mpr (hprod ▸ dvd_mul_right F (c^2))
  exact (not_le.mpr hsum) (Nat.le_of_dvd (by omega) hmod)

/-- On even indices the two adjacent factors of N-1 differ by three. -/
lemma adjacent_prime {N F : ℕ} (hN : 2 ≤ N)
    (he : N = F*(F+3)+1) (hF : 2 ≤ F)
    (hd : F ∣ N.minFac - 1) : N.Prime := by
  by_contra hn
  obtain ⟨r, s, hr, hs, h⟩ := factors hN (by omega) he hd hn
  have hlt : r*s < 2 := by
    by_contra! hge
    have := Nat.mul_le_mul_left F hge
    omega
  have h1 : r = 1 := by nlinarith
  rw [h1, one_mul] at hlt
  rw [h1, show s = 1 by omega, one_mul, mul_one] at h
  omega

/-- Isolating a primitive root from 1 at each proper divisor of its
order guarantees the order survives reduction to the least prime factor. -/
lemma order_at_factor {N F : ℕ} (hN : 2 ≤ N) (hF : 0 < F)
    (x : ZMod N) (hx : orderOf x = F)
    (hgood : ∀ j : ℕ, j ∣ F → j < F → IsUnit (x^j - 1)) :
    F ∣ N.minFac - 1 := by
  let p := N.minFac
  let : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  let f : ZMod N →+* ZMod p := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have he : f x ^ F = 1 := by rw [← hx, ← map_pow, pow_orderOf_eq_one, map_one]
  have hne : f x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hF.ne'] at he
    exact zero_ne_one he
  have hd : orderOf (f x) ∣ F := orderOf_dvd_iff_pow_eq_one.mpr he
  have ho : orderOf (f x) = F := by
    refine (Nat.le_of_dvd hF hd).eq_or_lt.resolve_right ?_
    intro hlt
    have hu := (hgood _ hd hlt).map f
    rw [map_sub, map_pow, map_one, pow_orderOf_eq_one, sub_self] at hu
    exact not_isUnit_zero hu
  rw [← ho]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hne)

/-- In the prime case a generator of the multiplicative group
supplies a witness and all its nonzero differences are units. -/
lemma prime_witness {N F : ℕ} (hn : N.Prime) (hd : F ∣ N - 1) :
    ∃ x : ZMod N, orderOf x = F ∧
      ∀ j : ℕ, j ∣ F → j < F → IsUnit (x^j - 1) := by
  let : Fact N.Prime := ⟨hn⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod N)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have ho : orderOf (g : ZMod N) = N - 1 := by rw [orderOf_units, hg]
  have hne : orderOf (g : ZMod N) ≠ 0 := by have := hn.two_le; omega
  have hd' : F ∣ orderOf (g : ZMod N) := by rw [ho]; exact hd
  have he := orderOf_pow_orderOf_div hne hd'
  refine ⟨_, he, ?_⟩
  intro j hj hlt
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hdj := orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp hz)
  rw [he] at hdj
  have : 0 < j := Nat.pos_of_dvd_of_pos hj (by omega)
  exact (not_le.mpr hlt) (Nat.le_of_dvd this hdj)

lemma three (n : ℕ) : 3 ≤ a (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a]
    split
    · have : a (n+1) + 1 + 3 ≤ a (n+1) * a (n+1) := by nlinarith
      omega
    · omega

/-- For either parity, the designated F divides N-1 and it suffices
to have the same divisibility at the least prime factor. -/
lemma shape (k : ℕ) :
    let N := a (k+5)
    let F := if k % 2 = 0 then a (k+2) * a (k+3) else a (k+4) - 2
    0 < F ∧ F ∣ N - 1 ∧ (F ∣ N.minFac - 1 → N.Prime) := by
  intro N F
  have hn : 2 ≤ N := le_trans (by decide : 2 ≤ 3) (three (k+4))
  let v := a (k+2)
  let u := a (k+3)
  let t := a (k+4)
  have hv : 3 ≤ v := three (k+1)
  have hu : 3 ≤ u := three (k+2)
  have ht : 3 ≤ t := three (k+3)
  by_cases hk : k % 2 = 0
  · have hF : F = v*u := if_pos hk
    have hu' : u = v*v + v + 1 := by
      unfold u
      rw [a]
      exact if_neg (by omega)
    have ht' : t = u*u - (u+1) := by
      unfold t
      rw [a]
      exact if_pos (by omega)
    have hn' : N = t*t+t+1 := by
      unfold N
      rw [a]
      exact if_neg (by omega)
    have he : t+1 = F*(v+1) := by
      have hh : u+1 ≤ u*u := by nlinarith
      have hadd : t + (u+1) = u*u := by omega
      rw [hF]
      nlinarith only [hadd, congrArg (fun z => z*u) hu']
    have hbig : (v+1)^2+(v+1) < F := by
      rw [hF, hu']
      nlinarith [Nat.mul_le_mul_left (v*v) hv]
    refine ⟨by omega, ⟨(v+1)*t, ?_⟩, quadratic_prime hn ?_ hbig⟩
    · rw [← mul_assoc, ← he, hn', Nat.add_sub_cancel]
      ring
    · rw [← he, hn']
      ring
  · have hF : F = t-2 := if_neg hk
    have ht' : t = u*u + u + 1 := by
      unfold t
      rw [a]
      exact if_neg (by omega)
    have hn' : N = t*t - (t+1) := by
      unfold N
      rw [a]
      exact if_pos (by omega)
    have hbig : 2 ≤ F := by omega
    have he : N = F*(F+3)+1 := by
      have htf : t = F+2 := by omega
      have hh : t+1 ≤ t*t := by nlinarith
      have hadd : N + (t+1) = t*t := by omega
      rw [htf] at hadd
      nlinarith only [hadd]
    exact ⟨by omega, ⟨F+3, by rw [he, Nat.add_sub_cancel]⟩, adjacent_prime hn he hbig⟩

lemma not_square (k z : ℕ) : a (k+5) ≠ z^2 := by
  let t := a (k+4)
  have ht : 3 ≤ t := three (k+3)
  intro h
  rw [a] at h
  split at h
  · change t*t - (t+1) = z^2 at h
    have hh : t+1 ≤ t*t := by nlinarith
    have he : z^2+(t+1) = t*t := by omega
    by_cases hz : t ≤ z
    · nlinarith
    · have : z+1 ≤ t := by omega
      nlinarith
  · change t*t + t + 1 = z^2 at h
    by_cases hz : z ≤ t
    · nlinarith
    · have : t+1 ≤ z := by omega
      nlinarith

lemma order_semiprime {p q F : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hF : 0 < F) (hd : F ∣ p*q-1)
    (x : ZMod (p*q)) (hx : orderOf x = F) : F ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  let f := ZMod.chineseRemainder hc
  have hn : 1 ≤ p*q := Nat.mul_pos hp.pos hq.pos
  have hpow : x^(p*q) = x := by
    have hu : x^(p*q-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hx ▸ hd)
    calc
      _ = x^(p*q-1+1) := by rw [Nat.sub_add_cancel hn]
      _ = x := by rw [pow_succ, hu, one_mul]
  have hsmall : x^p = x := by
    apply f.injective
    rw [map_pow]
    apply Prod.ext
    · exact ZMod.pow_card (f x).1
    · have hqpow := congrArg (fun z => (f z).2) hpow
      rw [map_pow, pow_mul] at hqpow
      change ((f x).2 ^ p)^q = (f x).2 at hqpow
      rw [ZMod.pow_card] at hqpow
      exact hqpow
  have hu : IsUnit x := (orderOf_pos_iff.mp (by omega : 0 < orderOf x)).isUnit
  rw [← hx, orderOf_dvd_iff_pow_eq_one]
  apply hu.mul_right_cancel
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.pos, hsmall]

lemma small_factor {N F : ℕ} (hN : 2 ≤ N) (hn : ¬ N.Prime) (hF : 0 < F)
    (hd : F ∣ N - 1) (hsuff : F ∣ N.minFac - 1 → N.Prime)
    (hns : ∀ t : ℕ, N ≠ t^2)
    (x : ZMod N) (hx : orderOf x = F) : N.minFac^3 ≤ N := by
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ : p ∣ N := Nat.minFac_dvd N
  have hsq : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  have hq2 : 2 ≤ q := by
    by_contra! h
    have := hp.two_le
    nlinarith
  by_cases h : q.Prime
  · have hne : p ≠ q := by
      intro he
      apply hns p
      rw [pow_two, hq, ← he]
    exfalso
    apply hn
    apply hsuff
    change F ∣ p - 1
    have hh : ∃ y : ZMod N, orderOf y = F := ⟨x, hx⟩
    rw [hq] at hh hd
    exact order_semiprime hp h hne hF hd hh.choose hh.choose_spec
  · have hl : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans ⟨p, by rw [hq, mul_comm]⟩)
    have hbound := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) h)
    change p^3 ≤ N
    calc
      _ = p*p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left p hbound
      _ = N := hq.symm

lemma test_iff (k : ℕ) :
    let F := if k % 2 = 0 then a (k+2) * a (k+3) else a (k+4) - 2
    (a (k+5)).Prime ↔ ∃ x : ZMod (a (k+5)), orderOf x = F ∧
      ∀ j : ℕ, j ∣ F → j < F → IsUnit (x^j - 1) := by
  intro F
  obtain ⟨hF, hd, sufficient⟩ := shape k
  refine ⟨fun hp => prime_witness hp hd, ?_⟩
  rintro ⟨x, hx, hg⟩
  have hn : 2 ≤ a (k+5) := le_trans (by decide : 2 ≤ 3) (three (k+4))
  exact sufficient (order_at_factor hn hF x hx hg)

/-- The order test combined with trial division through the cube root
is necessary and sufficient. No primality test on a preceding term
is needed. -/
lemma cube_test_iff (k : ℕ) :
    let N := a (k+5)
    let F := if k % 2 = 0 then a (k+2) * a (k+3) else a (k+4) - 2
    N.Prime ↔ N < N.minFac^3 ∧ ∃ x : ZMod N, orderOf x = F := by
  intro N F
  have hN : 2 ≤ N := le_trans (by decide : 2 ≤ 3) (three (k+4))
  obtain ⟨hF, hd, sufficient⟩ := shape k
  constructor
  · intro hn
    obtain ⟨x, hx, _⟩ := (test_iff k).mp hn
    refine ⟨?_, x, hx⟩
    rw [hn.minFac_eq]
    nlinarith [Nat.mul_le_mul_left (N^2) hN]
  · rintro ⟨hlt, x, hx⟩
    by_contra hn
    exact (not_le.mpr hlt) (small_factor hN hn hF hd sufficient (not_square k) x hx)

/-- Every prime term in the tail has the order witness required by H1. -/
lemma necessary (h : Set.Infinite {n : ℕ | (a n).Prime}) : H1 := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n, hn, hgt⟩ := h.exists_gt (b+5)
  obtain ⟨k, rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
  exact ⟨k, ((cube_test_iff k).mp hn).2, by omega⟩

theorem main : H1 → H2 → type_of% @OeisA109845.conjecture := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, ⟨hx, h⟩, hk⟩ := (h₁.sdiff h₂).exists_gt b
  exact ⟨k+5, (cube_test_iff k).mpr ⟨lt_of_not_ge (fun he => h ⟨he, hx⟩), hx⟩, by omega⟩

end OMA.R_OeisA109845_conjecture_R3
