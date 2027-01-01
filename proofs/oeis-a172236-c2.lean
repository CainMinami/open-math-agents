import OMAStatements.S_oeis_a172236_c2
import Mathlib


namespace A172236
open OMA.S_oeis_a172236_c2 Matrix

variable (n p : ℕ) [hp : Fact p.Prime]

def al (k : ℕ) : ZMod p := (A n k : ZMod p)
def M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(n : ZMod p), 1; 1, 0]

lemma al_rec (k : ℕ) : al n p (k + 2) = n * al n p (k + 1) + al n p k := by
  simp [al, A]
lemma al0 : al n p 0 = 0 := by simp [al, A]
lemma al1 : al n p 1 = 1 := by simp [al, A]

lemma Mpow (k : ℕ) : M n p ^ k =
    !![al n p (k + 1), al n p k; al n p k, al n p (k + 1) - n * al n p k] := by
  induction k with
  | zero => rw [pow_zero, al0, zero_add, al1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, M, al_rec]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Mscal (k : ℕ) (h : al n p k = 0) : M n p ^ k = Matrix.scalar (Fin 2) (al n p (k + 1)) := by
  rw [Mpow, h]; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma Msc_zero (k : ℕ) (s : ZMod p) (h : M n p ^ k = Matrix.scalar (Fin 2) s) :
    al n p k = 0 ∧ al n p (k + 1) = s := by
  rw [Mpow] at h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 0) 0
  simp at h1 h2
  exact ⟨h1, h2⟩

lemma cassini (k : ℕ) : al n p (k + 1) * (al n p (k + 1) - n * al n p k) - al n p k ^ 2 = (-1) ^ k := by
  have h := congrArg Matrix.det (Mpow n p k)
  rw [Matrix.det_pow, Matrix.det_fin_two_of] at h
  have : (M n p).det = -1 := by simp [M, Matrix.det_fin_two_of]
  rw [this] at h
  rw [h]; ring

lemma dbl (k : ℕ) : al n p (2 * k) = al n p k * (2 * al n p (k + 1) - n * al n p k) ∧
    al n p (2 * k + 1) = al n p (k + 1) ^ 2 + al n p k ^ 2 := by
  have h : M n p ^ (2 * k) = M n p ^ k * M n p ^ k := by rw [two_mul, pow_add]
  rw [Mpow, Mpow] at h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- key lemma -/
lemma key (k : ℕ) (h0 : al n p (2 * k) = 0) (hk : al n p k ≠ 0) :
    al n p (2 * k + 1) = -(-1) ^ k := by
  obtain ⟨h1, h2⟩ := dbl n p k
  rw [h0] at h1
  have h3 := (mul_eq_zero.1 h1.symm).resolve_left hk
  have h4 := cassini n p k
  rw [h2, ← h4]
  linear_combination (al n p (k + 1)) * h3

lemma exM : ∃ k, 0 < k ∧ M n p ^ k = 1 := by
  have hd : (M n p).det = -1 := by simp [M, Matrix.det_fin_two_of]
  have hu : IsUnit (M n p) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hd]; exact isUnit_one.neg)
  obtain ⟨u, hu⟩ := hu
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

lemma dvd_al (l : ℕ) : p ∣ A n l ↔ al n p l = 0 := (ZMod.natCast_eq_zero_iff _ _).symm

lemma one_iff (l : ℕ) : M n p ^ l = 1 ↔ al n p l = 0 ∧ al n p (l + 1) = 1 := by
  constructor
  · intro h; exact Msc_zero n p l 1 (by rw [h, map_one])
  · rintro ⟨h1, h2⟩; rw [Mscal n p l h1, h2, map_one]

lemma per_iff (l : ℕ) : (∀ k : ℕ, A n (k + l) ≡ A n k [MOD p]) ↔ M n p ^ l = 1 := by
  have hc : ∀ x y : ℕ, A n x ≡ A n y [MOD p] ↔ al n p x = al n p y := fun x y =>
    (ZMod.natCast_eq_natCast_iff _ _ _).symm
  constructor
  · intro h
    have h0 := (hc _ _).1 (h 0)
    have h1 := (hc _ _).1 (h 1)
    rw [zero_add, al0] at h0
    rw [add_comm, al1] at h1
    exact (one_iff n p l).2 ⟨h0, h1⟩
  · intro h k
    rw [hc]
    have h1 : M n p ^ (k + l) = M n p ^ k := by rw [pow_add, h, mul_one]
    rw [Mpow, Mpow] at h1
    have := congrFun (congrFun h1 0) 1
    simpa using this

lemma Eleast : IsLeast (entries n p) (E n p) := by
  refine ⟨Nat.sInf_mem ?_, fun l hl => Nat.sInf_le hl⟩
  obtain ⟨k, hk, h⟩ := exM n p
  exact ⟨k, hk, (dvd_al n p k).2 ((one_iff n p k).1 h).1⟩

lemma Pleast : IsLeast (periods n p) (pisano n p) := by
  refine ⟨Nat.sInf_mem ?_, fun l hl => Nat.sInf_le hl⟩
  obtain ⟨k, hk, h⟩ := exM n p
  exact ⟨k, hk, (per_iff n p k).2 h⟩

lemma Epos : 0 < E n p := (Eleast n p).1.1
lemma Ezero : al n p (E n p) = 0 := (dvd_al n p _).1 (Eleast n p).1.2

noncomputable def s : ZMod p := al n p (E n p + 1)

lemma sE : M n p ^ E n p = Matrix.scalar (Fin 2) (s n p) := Mscal n p _ (Ezero n p)

lemma s_sq : s n p ^ 2 = (-1) ^ E n p := by
  have := cassini n p (E n p)
  rw [Ezero] at this
  rw [← this, s]; ring

lemma s_ne : s n p ≠ 0 := by
  intro h
  have := s_sq n p
  rw [h] at this
  have h2 : ((-1 : ZMod p)) ^ E n p ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  exact h2 (by rw [← this]; ring)

lemma Ediv (l : ℕ) : al n p l = 0 ↔ E n p ∣ l := by
  constructor
  · intro h
    have h1 : M n p ^ l = Matrix.scalar (Fin 2) (s n p ^ (l / E n p)) * M n p ^ (l % E n p) := by
      rw [map_pow, ← sE, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [Mpow, Mpow] at h1
    have h2 := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h] at h2
    have h3 : al n p (l % E n p) = 0 := by
      rcases h2 with h2 | h2
      · exact absurd h2.1 (s_ne n p)
      · exact h2
    rcases Nat.eq_zero_or_pos (l % E n p) with h4 | h4
    · exact Nat.dvd_of_mod_eq_zero h4
    · have := (Eleast n p).2 ⟨h4, (dvd_al n p _).2 h3⟩
      exact absurd (Nat.mod_lt l (Epos n p)) (not_lt.2 this)
  · rintro ⟨q, rfl⟩
    have h1 : M n p ^ (E n p * q) = Matrix.scalar (Fin 2) (s n p ^ q) := by
      rw [pow_mul, sE, map_pow]
    exact (Msc_zero n p _ _ h1).1

lemma Pq (z : ℕ) (hz : 0 < z) (h1 : s n p ^ z = 1) (h2 : ∀ q, 0 < q → q < z → s n p ^ q ≠ 1) :
    pisano n p = z * E n p := by
  have hq : ∀ q, M n p ^ (E n p * q) = Matrix.scalar (Fin 2) (s n p ^ q) := fun q => by
    rw [pow_mul, sE, map_pow]
  refine le_antisymm ((Pleast n p).2 ⟨Nat.mul_pos hz (Epos n p), (per_iff n p _).2 ?_⟩) ?_
  · rw [mul_comm, hq, h1, map_one]
  · obtain ⟨h3, h4⟩ := (Pleast n p).1
    have h5 := (one_iff n p _).1 ((per_iff n p _).1 h4)
    obtain ⟨q, hq'⟩ := (Ediv n p _).1 h5.1
    have h6 := (Msc_zero n p _ _ (hq q)).2
    rw [← hq', h5.2] at h6
    rw [hq'] at h3 ⊢
    rw [mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    by_contra hlt
    exact h2 q (Nat.pos_of_mul_pos_left h3 |> fun h => by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at h3; simp at h3
      · exact h0) (not_le.1 hlt) h6.symm

lemma two_ne (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 this))

lemma neg_ne (h2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := fun h => two_ne p h2 (by linear_combination -h)

lemma half (e : ℕ) (h : E n p = 2 * e) : s n p = -(-1) ^ e := by
  have h0 : al n p e ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by have := Epos n p; omega) ((Ediv n p e).1 h0)
    have := Epos n p
    omega
  rw [s, h]
  exact key n p e (by rw [← h]; exact Ezero n p) h0

lemma zodd (h2 : p ≠ 2) (h : E n p % 2 = 1) : pisano n p = 4 * E n p := by
  have hs : s n p ^ 2 = -1 := by rw [s_sq, Odd.neg_one_pow (Nat.odd_iff.2 h)]
  have hne := neg_ne p h2
  refine Pq n p 4 (by decide) (by linear_combination (s n p ^ 2 - 1) * hs) fun q h0 h4 hq => ?_
  have : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases this with rfl | rfl | rfl
  · rw [pow_one] at hq; rw [hq] at hs; exact hne (by linear_combination -hs)
  · rw [hs] at hq; exact hne hq
  · have : s n p = -1 := by linear_combination (s n p) * hs - hq
    rw [this] at hs; exact hne (by linear_combination -hs)

lemma ztwo (h : E n p % 4 = 2) : pisano n p = E n p := by
  have hs := half n p (E n p / 2) (by omega)
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_neg] at hs
  have := Pq n p 1 one_pos (by rw [hs, one_pow]) (fun q h0 h1 => by omega)
  rwa [one_mul] at this

lemma zfour (h2 : p ≠ 2) (h : E n p % 4 = 0) : pisano n p = 2 * E n p := by
  have hs := half n p (E n p / 2) (by omega)
  rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))] at hs
  refine Pq n p 2 two_pos (by rw [hs]; ring) (fun q h0 h1 => ?_)
  obtain rfl : q = 1 := by omega
  rw [pow_one, hs]; exact neg_ne p h2

/-! Frobenius -/
lemma Nsq : ((2 : ZMod p) • M n p - Matrix.scalar (Fin 2) (n : ZMod p)) ^ 2 =
    Matrix.scalar (Fin 2) ((n : ZMod p) ^ 2 + 4) := by
  rw [pow_two]
  unfold M
  generalize (n : ZMod p) = t
  ext i j; fin_cases i <;> fin_cases j <;> simp [ Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma frob (h2 : p ≠ 2) : (2 : ZMod p) • M n p ^ p - Matrix.scalar (Fin 2) (n : ZMod p) =
    ((n : ZMod p) ^ 2 + 4) ^ (p / 2) • ((2 : ZMod p) • M n p - Matrix.scalar (Fin 2) (n : ZMod p)) := by
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.out.eq_two_or_odd.resolve_left h2; omega
  have hc : Commute ((2 : ZMod p) • M n p) (Matrix.scalar (Fin 2) (n : ZMod p)) :=
    (Matrix.scalar_commute _ (fun r => Commute.all _ _) _).symm
  have h1 := sub_pow_char_of_commute (p := p) hc
  rw [smul_pow, ZMod.pow_card, ← map_pow, ZMod.pow_card] at h1
  rw [← h1]
  refine (congrArg (fun k => ((2 : ZMod p) • M n p - Matrix.scalar (Fin 2) (n : ZMod p)) ^ k) hodd).trans ?_
  show _ ^ (2 * (p / 2) + 1) = _
  rw [pow_succ, pow_mul, Nsq, ← map_pow]
  ext i j; simp

lemma res (h2 : p ≠ 2) (h : ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = 1) : al n p (p - 1) = 0 := by
  have h1 := frob n p h2
  rw [h, one_smul, sub_left_inj] at h1
  have h3 : M n p ^ p = M n p := smul_right_injective _ (two_ne p h2) h1
  have h4 : al n p p = al n p 1 ∧ al n p (p + 1) = al n p 2 := by
    have h5 : M n p ^ p = M n p ^ 1 := by rw [h3, pow_one]
    rw [Mpow, Mpow] at h5
    have e1 := congrFun (congrFun h5 0) 1
    have e2 := congrFun (congrFun h5 0) 0
    simp at e1 e2
    exact ⟨e1, e2⟩
  have hp2 := hp.out.two_le
  have h5 := al_rec n p (p - 1)
  rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega, h4.1, h4.2, al_rec, al1,
    al0] at h5
  linear_combination -h5

lemma nres (h2 : p ≠ 2) (h : ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = -1) : al n p (p + 1) = 0 := by
  have h1 := frob n p h2
  rw [h] at h1
  have e0 := congrFun (congrFun h1 0) 0
  rw [Mpow] at e0
  simp [M, Matrix.natCast_apply] at e0
  have : (2 : ZMod p) * al n p (p + 1) = 0 := by linear_combination e0
  exact (mul_eq_zero.1 this).resolve_left (two_ne p h2)

lemma ram (h2 : p ≠ 2) (h : ((n : ZMod p) ^ 2 + 4) = 0) : al n p p = 0 := by
  have h1 := frob n p h2
  rw [h, zero_pow (by have := hp.out.two_le; omega)] at h1
  have e0 := congrFun (congrFun h1 0) 1
  rw [Mpow] at e0
  simp [Matrix.natCast_apply] at e0
  exact e0.resolve_left (two_ne p h2)

/-- halving when the value at `2k` is the expected one -/
lemma halve (k : ℕ) (h0 : al n p (2 * k) = 0) (h1 : al n p (2 * k + 1) = (-1) ^ k) (h2 : p ≠ 2) :
    al n p k = 0 := by
  by_contra hk
  have := key n p k h0 hk
  rw [h1] at this
  have h3 : (2 : ZMod p) * (-1) ^ k = 0 := by linear_combination this
  exact (mul_ne_zero (two_ne p h2) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) h3

lemma res1 (h2 : p ≠ 2) (h : ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = 1) : al n p (p - 1 + 1) = 1 := by
  have h1 := frob n p h2
  rw [h, one_smul, sub_left_inj] at h1
  have h3 : M n p ^ p = M n p ^ 1 := by
    rw [pow_one]; exact smul_right_injective _ (two_ne p h2) h1
  rw [Mpow, Mpow] at h3
  have e1 := congrFun (congrFun h3 0) 1
  simp at e1
  rw [Nat.sub_add_cancel hp.out.one_le, e1, al1]

lemma nres1 (h2 : p ≠ 2) (h : ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = -1) : al n p (p + 1 + 1) = -1 := by
  have h0 := nres n p h2 h
  have h1 := frob n p h2
  rw [h] at h1
  have e0 := congrFun (congrFun h1 0) 1
  rw [Mpow] at e0
  simp [M, Matrix.natCast_apply] at e0
  have : (2 : ZMod p) * (al n p p + 1) = 0 := by linear_combination e0
  have := (mul_eq_zero.1 this).resolve_left (two_ne p h2)
  rw [al_rec, h0]; linear_combination this

lemma no_i (h3 : p % 4 = 3) (x : ZMod p) : x ^ 2 ≠ -1 := fun h =>
  ZMod.mod_four_ne_three_of_sq_eq_neg_one h h3

lemma leg (h2 : p ≠ 2) (hD : ¬ p ∣ n ^ 2 + 4) :
    (legendreSym p ((n : ℤ) ^ 2 + 4) = 1 ∧ ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = 1) ∨
    (legendreSym p ((n : ℤ) ^ 2 + 4) = -1 ∧ ((n : ZMod p) ^ 2 + 4) ^ (p / 2) = -1) := by
  have h1 := legendreSym.eq_pow p ((n : ℤ) ^ 2 + 4)
  push_cast at h1
  have h0 : (((n : ℤ) ^ 2 + 4 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    apply hD
    have : ((n ^ 2 + 4 : ℕ) : ZMod p) = 0 := by push_cast at h ⊢; exact h
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  rcases legendreSym.eq_one_or_neg_one p h0 with h | h
  · left; rw [h] at h1; push_cast at h1; exact ⟨h, h1.symm⟩
  · right; rw [h] at h1; push_cast at h1; exact ⟨h, h1.symm⟩

/-! assembling -/
lemma mainp (n p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    IsLeast (entries n p) (E n p) ∧ IsLeast (periods n p) (pisano n p) ∧
    (E n p % 2 = 1 → pisano n p = 4 * E n p) ∧
    (E n p % 4 = 2 → pisano n p = E n p) ∧
    (E n p % 4 = 0 → pisano n p = 2 * E n p) := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨Eleast n p, Pleast n p, zodd n p h2, ztwo n p, zfour n p h2⟩

lemma mainram (n p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hD : p ∣ n ^ 2 + 4) :
    E n p = p ∧ pisano n p = 4 * p := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((n : ZMod p) ^ 2 + 4) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hD
    push_cast at this; exact this
  have h1 := (Ediv n p p).1 (ram n p h2 h0)
  have hE : E n p = p := by
    rcases (Nat.dvd_prime hp).1 h1 with h | h
    · have := Ezero n p
      rw [h, al1] at this
      exact absurd this one_ne_zero
    · exact h
  refine ⟨hE, ?_⟩
  have := zodd n p h2 (by rw [hE]; exact hp.eq_two_or_odd.resolve_left h2)
  rwa [hE] at this

lemma mainres (n p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (hD : ¬ p ∣ n ^ 2 + 4) (h : legendreSym p ((n : ℤ) ^ 2 + 4) = 1) :
    E n p ∣ p - 1 ∧ (p % 4 = 1 → E n p ∣ (p - 1) / 2) ∧
    (p % 4 = 3 → pisano n p = E n p) ∧ (p % 8 = 5 → pisano n p ≠ 2 * E n p) := by
  have h1 := ((leg n p h2 hD).resolve_right (fun hh => by rw [h] at hh; exact absurd hh.1 (by decide))).2
  have a0 := (Ediv n p _).1 (res n p h2 h1)
  have a1 : p % 4 = 1 → E n p ∣ (p - 1) / 2 := by
    intro h4
    have e : 2 * ((p - 1) / 2) = p - 1 := by omega
    refine (Ediv n p _).1 (halve n p _ ?_ ?_ h2)
    · rw [e]; exact res n p h2 h1
    · rw [e, res1 n p h2 h1, Even.neg_one_pow (Nat.even_iff.2 (by omega))]
  refine ⟨a0, a1, fun h4 => ?_, fun h8 hc => ?_⟩
  · obtain ⟨q, hq⟩ := a0
    have hE2 : E n p % 2 = 0 := by
      by_contra hodd
      have := s_sq n p
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at this
      exact no_i p h4 _ this
    refine ztwo n p ?_
    by_contra hc
    obtain ⟨t, ht⟩ : 4 ∣ E n p := by omega
    rw [ht, mul_assoc] at hq
    omega
  · have hpos := Epos n p
    rcases (by omega : E n p % 2 = 1 ∨ E n p % 4 = 2 ∨ E n p % 4 = 0) with h | h | h
    · have := zodd n p h2 h; omega
    · have := ztwo n p h; omega
    · obtain ⟨q, hq⟩ := a1 (by omega)
      obtain ⟨t, ht⟩ : 4 ∣ E n p := by omega
      rw [ht, mul_assoc] at hq
      omega

lemma mainnres (n p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (hD : ¬ p ∣ n ^ 2 + 4) (h : legendreSym p ((n : ℤ) ^ 2 + 4) = -1) :
    E n p ∣ p + 1 ∧ (p % 4 = 1 → E n p ∣ (p + 1) / 2) ∧
    (p % 4 = 1 → pisano n p = 4 * E n p) ∧ (p % 4 = 3 → pisano n p = 2 * E n p) := by
  have h1 := ((leg n p h2 hD).resolve_left (fun hh => by rw [h] at hh; exact absurd hh.1 (by decide))).2
  have a0 := (Ediv n p _).1 (nres n p h2 h1)
  have a1 : p % 4 = 1 → E n p ∣ (p + 1) / 2 := by
    intro h4
    have e : 2 * ((p + 1) / 2) = p + 1 := by omega
    refine (Ediv n p _).1 (halve n p _ ?_ ?_ h2)
    · rw [e]; exact nres n p h2 h1
    · rw [e, nres1 n p h2 h1, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
  refine ⟨a0, a1, fun h4 => ?_, fun h4 => ?_⟩
  · refine zodd n p h2 ?_
    obtain ⟨q, hq⟩ := a1 h4
    by_contra hc
    obtain ⟨t, ht⟩ : 2 ∣ E n p := by omega
    rw [ht, mul_assoc] at hq
    omega
  · refine zfour n p h2 ?_
    have hE2 : E n p % 2 = 0 := by
      by_contra hodd
      have := s_sq n p
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at this
      exact no_i p h4 _ this
    by_contra hc
    have hs := half n p (E n p / 2) (by omega)
    rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_neg] at hs
    obtain ⟨q, hq⟩ := a0
    have h3 : M n p ^ (p + 1) = Matrix.scalar (Fin 2) (1 : ZMod p) := by
      rw [hq, pow_mul, sE, hs, ← map_pow, one_pow]
    have h5 := (Msc_zero n p _ _ h3).2
    rw [nres1 n p h2 h1] at h5
    exact neg_ne p h2 h5
end A172236

theorem OMA.solution : type_of% @OMA.S_oeis_a172236_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ p hp h2; exact A172236.mainp n p hp.out h2
  · intro n _ p hp h2 hD; exact A172236.mainram n p hp.out h2 hD
  · intro n _ p hp h2 hD h; exact A172236.mainres n p h2 hD h
  · intro n _ p hp h2 hD h; exact A172236.mainnres n p h2 hD h
