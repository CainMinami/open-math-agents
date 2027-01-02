import OMAReductions.R_oeis_a290815_R1

-- Credit: @antanairesis
-- For m = t p^a with p coprime to 30t, fourth-power divisibility at m
-- forces p^4 to divide the product of the numerator at p and one
-- factor q^3 - 1 for each distinct prime q in t. This includes a > 1.
-- The small primes are handled separately by a doubled congruence.
-- The largest prime then forces either an exceptional numerator
-- or two distinct cubic roots. In the last branch two further primes
-- are forced, giving p^7 < m^2. A two-way pairing identity converts
-- the remaining task into two moments of the same half system.
-- Parent lemmas on residues and denominators are by @YevhenDiachenko0.

namespace OMA.R_oeis_a290815_R1_H2_R2

open OMA.S_oeis_a290815
open OMA.R_oeis_a290815_R1 (coprime_sub_of_coprime mem_T_lt_m two_mul_ne_of_coprime
  prod_T_coprime den_H1_coprime den_H2_coprime)
open Finset

/-- Break a long interval into blocks before excluding the new prime. -/
lemma blocks {A : Type*} [AddCommMonoid A] (m q : ℕ) (f : ℕ → A) :
    ∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime m), f k =
    ∑ j ∈ range q, ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f (k + j*m) := by
  have hn (b : ℕ) : Icc 1 b = Ico 1 (b+1) := by ext i; simp
  induction q
  · simp
  rename_i q ih
  rw [sum_range_succ, ← ih, Nat.succ_mul, hn, hn, hn]
  simp only [sum_filter]
  rw [← sum_Ico_consecutive _ (show 1 ≤ q * m + 1 by omega) (show q * m + 1 ≤ q * m + m + 1 by omega)]
  congr 1
  rw [show q*m + 1 = 1 + q*m by omega, show q*m + m + 1 = m+1 + q*m by omega, ← sum_Ico_add']
  simp only [Nat.coprime_add_mul_right_left]

/-- The rejected entries are exactly the multiples of a newly introduced prime. -/
lemma remove_prime {A : Type*} [AddCommMonoid A] {m q : ℕ} (hq : q.Prime) (f : ℕ → A) :
    (∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime (q*m)), f k) +
      (if q ∣ m then 0 else ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f (q*k)) =
    ∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime m), f k := by
  let s := (Icc 1 (q*m)).filter (fun k => k.Coprime m)
  have he : (Icc 1 (q*m)).filter (fun k => k.Coprime (q*m)) = s.filter (fun k => ¬q ∣ k) := by
    ext k
    simp only [s, mem_filter, Nat.coprime_mul_iff_right, ← hq.coprime_iff_not_dvd, Nat.coprime_comm (n := k) (m := q)]
    tauto
  rw [he, ← sum_filter_add_sum_filter_not s (fun k => ¬q ∣ k) f]
  congr 1
  simp only [not_not]
  split_ifs with h
  · symm
    apply sum_eq_zero
    intro k hk
    have hc := (mem_filter.mp (mem_filter.mp hk).1).2
    exact (hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (mem_filter.mp hk).2) h).elim
  have hc := hq.coprime_iff_not_dvd.mpr h
  refine sum_bij (fun k _ => q*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk,hkm⟩ := mem_filter.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos h1, Nat.mul_le_mul_left q h2⟩, hc.mul_left hkm⟩,dvd_mul_right q k⟩
  · intro i _ j _ hh
    exact Nat.eq_of_mul_eq_mul_left hq.pos hh
  intro k hk
  obtain ⟨hk,⟨i,rfl⟩⟩ := mem_filter.mp hk
  obtain ⟨hk,hki⟩ := mem_filter.mp hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  have hi : 1 ≤ i := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hi' := Nat.le_of_mul_le_mul_left h2 hq.pos
  exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩, (Nat.coprime_mul_iff_left.mp hki).2⟩, rfl⟩

lemma weighted_pow {R : Type*} [CommRing R] {w x y : R} (h : w*x = w*y) (a : ℕ) :
    w*x^a = w*y^a := by
  induction a
  · simp
  rename_i k ih
  rw [pow_succ, pow_succ, ← mul_assoc, ih]
  linear_combination y^k * h

lemma weighted_cast (a : ℕ) {n m x y : ℕ} (hn : n ∣ m) (he : (x : ZMod n) = y) :
    (m : ZMod (n^(a+1)))^a * x = (m : ZMod (n^(a+1)))^a * y := by
  have hd : (n : ℤ) ∣ (x : ℤ) - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr he
  have h : ((n^(a+1) : ℕ) : ℤ) ∣ (m : ℤ)^a * ((x : ℤ) - y) := by
    rw [Nat.cast_pow, pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hn) a) hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  exact sub_eq_zero.mp (by rwa [mul_sub] at h)

lemma weighted_inv {N : ℕ} {w x y d : ZMod N} (hx : IsUnit x) (hy : IsUnit y)
    (h : w * y = w * (d * x)) : w * x⁻¹ = w * (d * y⁻¹) := by
  apply hx.mul_left_cancel
  apply hy.mul_left_cancel
  calc
    y * (x * (w * x⁻¹)) = w * y * (x * x⁻¹) := by ring
    _ = w * (d * x) * (y * y⁻¹) := by rw [ZMod.mul_inv_of_unit x hx, ZMod.mul_inv_of_unit y hy,h]
    _ = y * (x * (w * (d * y⁻¹))) := by ring

lemma unit_lift {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m) (h2 : Nat.Coprime 2 n) :
    ∃ d : ℕ, IsUnit (d : ZMod m) ∧ (d : ZMod n) = 2 := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 2 n).mpr h2
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective hn u
  refine ⟨(v : ZMod m).val, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]; exact v.isUnit
  rw [ZMod.unitsMap_val] at hu
  rw [← ZMod.cast_natCast hn, ZMod.natCast_zmod_val]
  simpa using hu

lemma residue_perm {m d : ℕ} (hm : 3 ≤ m) (hd : IsUnit (d : ZMod m)) :
    let s := (Icc 1 m).filter (fun k => k.Coprime m)
    let f := fun k : ℕ => (d*k)%m
    Set.MapsTo f s s ∧ Set.InjOn f s := by
  intro s f
  have hv (k : ℕ) : ((f k : ℕ) : ZMod m) = (d : ZMod m)*k := by
    simp only [f, ZMod.natCast_mod, Nat.cast_mul]
  constructor
  · intro k hk
    have hkc := (mem_filter.mp hk).2
    have hu := hd.mul ((ZMod.isUnit_iff_coprime k m).mpr hkc)
    rw [← hv, ZMod.isUnit_iff_coprime] at hu
    have hp : f k ≠ 0 := by
      intro hk0
      rw [hk0,Nat.coprime_zero_left] at hu
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ (by omega : 0 < m)).le⟩, hu⟩
  intro a ha b hb heq
  have h := congrArg (fun r : ℕ => (r : ZMod m)) heq
  change (↑(f a) : ZMod m) = ↑(f b) at h
  rw [hv,hv] at h
  have h' := congrArg ZMod.val (hd.mul_left_cancel h)
  simpa only [ZMod.val_cast_of_lt (mem_T_lt_m hm ha).2.1, ZMod.val_cast_of_lt (mem_T_lt_m hm hb).2.1] using h'

lemma unit_at_power (a : ℕ) {m n k : ℕ} (hn : n ∣ m) (hk : k.Coprime m) :
    IsUnit (k : ZMod (n^a)) := by
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((hk.coprime_dvd_right hn).pow_right a)

lemma unit_at {m n k : ℕ} (hn : n ∣ m) (hk : k.Coprime m) :
    IsUnit (k : ZMod (n^4)) := by
  exact unit_at_power 4 hn hk

/-- A lift of multiplication by two permutes all reduced residues.
The weight m^a allows the comparison to be made modulo n. -/
lemma fourth_zero (a : ℕ) {m n : ℕ} (hm : 3 ≤ m) (hn : n ∣ m)
    (h2 : Nat.Coprime 2 n) (h15 : Nat.Coprime 15 n) :
    (m : ZMod (n^(a+1)))^a * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
      ((k : ZMod (n^(a+1)))⁻¹)^4 = 0 := by
  let s := (Icc 1 m).filter (fun k => k.Coprime m)
  let w := (m : ZMod (n^(a+1)))^a
  let S := ∑ k ∈ s, ((k : ZMod (n^(a+1)))⁻¹)^4
  obtain ⟨d,hd,hdn⟩ := unit_lift hm hn h2
  let f := fun k : ℕ => (d*k)%m
  obtain ⟨hmap,hin⟩ := residue_perm hm hd
  have hsur : Set.SurjOn f s s := surjOn_of_injOn_of_card_le f hmap hin le_rfl
  suffices hw : w * S = 16 * (w * S) by
    have hu : IsUnit (15 : ZMod (n^(a+1))) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr (h15.pow_right (a+1))
    change w * S = 0
    apply hu.mul_left_cancel
    linear_combination -hw
  unfold S
  rw [← mul_assoc, mul_sum, mul_sum]
  refine sum_nbij f hmap hin hsur ?_
  intro k hk
  have hfk : (↑(f k) : ZMod n) = (2*k : ℕ) := by
    have he : (↑(f k) : ZMod n) = ↑(d*k) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hn)
    rw [he, Nat.cast_mul, hdn, Nat.cast_mul, Nat.cast_ofNat]
  have hw := weighted_cast a hn hfk
  rw [Nat.cast_mul, Nat.cast_ofNat] at hw
  have hx := weighted_inv (unit_at_power (a+1) hn (mem_filter.mp hk).2) (unit_at_power (a+1) hn (mem_filter.mp (hmap hk)).2) hw
  rw [weighted_pow hx 4]
  unfold w f; ring

lemma inv_pair {N : ℕ} {x y : ZMod N} (hx : IsUnit x) (hy : IsUnit y) :
    x⁻¹ + y⁻¹ = (x+y)*(x⁻¹*y⁻¹) := by
  symm
  calc
    _ = y⁻¹ * (x*x⁻¹) + x⁻¹ * (y*y⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit x hx, ZMod.mul_inv_of_unit y hy]; ring

lemma inverse_product {N : ℕ} {x y : ZMod N} (hx : IsUnit x) (hy : IsUnit y) :
    (x*y)*(x⁻¹*y⁻¹) = 1 := by
  rw [mul_mul_mul_comm]
  rw [ZMod.mul_inv_of_unit x hx, ZMod.mul_inv_of_unit y hy, mul_one]

lemma weighted_pair {N : ℕ} {w x y u v : ZMod N} (hx : IsUnit x) (hy : IsUnit y)
    (hu : IsUnit u) (hv : IsUnit v) (hxy : w*y = w*(-1*x)) (hu' : w*u = w*(1*x))
    (hv' : w*v = w*(-1*x)) :
    w*(u⁻¹*v⁻¹)*(x⁻¹*y⁻¹) = w*(x⁻¹)^4 := by
  have ha := weighted_inv hx hy hxy
  have hb := weighted_inv hx hu hu'
  have hc := weighted_inv hx hv hv'
  simp only [one_mul,neg_mul] at ha hb hc
  calc
    _ = (w * u⁻¹) * v⁻¹ * (x⁻¹ * y⁻¹) := by ring
    _ = -(w * (-v⁻¹)) * x⁻¹ * (x⁻¹ * y⁻¹) := by rw [← hb]; ring
    _ = w * (-y⁻¹) * (x⁻¹)^3 := by rw [← hc]; ring
    _ = _ := by rw [← ha]; ring

/-- Exact fourth-order expansion for a reflected pair in block j. -/
lemma shifted_pair {N : ℕ} {x y z u v j : ZMod N} (hx : IsUnit x) (hy : IsUnit y)
    (hu : IsUnit u) (hv : IsUnit v) (hs : x+y = z) (hz : z^4 = 0)
    (hu' : u = x+j*z) (hv' : v = y+j*z) :
    u⁻¹ + v⁻¹ = (2*j+1)*(x⁻¹ + y⁻¹) - (2*j+1)*j*(j+1)*(z^3*(x⁻¹)^4) := by
  have hxy : z^3*y = z^3*(-1*x) := by linear_combination z^3 * hs + hz
  have hxu : z^3*u = z^3*(1*x) := by rw [hu']; linear_combination j * hz
  have hxv : z^3*v = z^3*(-1*x) := by rw [hv']; linear_combination hxy + j * hz
  have hp := weighted_pair hx hy hu hv hxy hxu hxv
  have hprod : u*v = x*y+j*(j+1)*z^2 := by
    rw [hu',hv']
    linear_combination j*z * hs
  have hsum : u+v = (2*j+1)*z := by rw [hu',hv']; linear_combination hs
  rw [inv_pair hu hv,inv_pair hx hy,hs,hsum,← hp]
  calc
    _ = (2*j+1)*z*(u⁻¹*v⁻¹)*((x*y)*(x⁻¹*y⁻¹)) := by rw [inverse_product hx hy, mul_one]
    _ = (2*j+1)*(z*(x⁻¹*y⁻¹))*((u*v)*(u⁻¹*v⁻¹)) -
        (2*j+1)*j*(j+1)*(z^3*(u⁻¹*v⁻¹)*(x⁻¹*y⁻¹)) := by rw [hprod]; ring
    _ = _ := by rw [inverse_product hu hv, mul_one]

lemma reflect_sum {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 3 ≤ m) (f : ℕ → A) :
    ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f (m-k) =
    ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f k := by
  let s := (Icc 1 m).filter (fun k => k.Coprime m)
  have hmem (k : ℕ) (hk : k ∈ s) : m-k ∈ s := by
    obtain ⟨hk1,hk2,hc⟩ := mem_T_lt_m hm hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,coprime_sub_of_coprime hk2.le hc⟩
  have hinv (k : ℕ) (hk : k ∈ s) : m-(m-k) = k := Nat.sub_sub_self (mem_T_lt_m hm hk).2.1.le
  exact sum_nbij' (fun k => m-k) (fun k => m-k) hmem hmem hinv hinv (fun _ _ => rfl)

lemma double_sum {N m : ℕ} (hm : 3 ≤ m) (f : ℕ → ZMod N) :
    (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (f k + f (m-k))) =
    2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f k := by
  rw [sum_add_distrib,reflect_sum hm f,two_mul]

lemma block_term (d : ℕ) (hd : d ≤ 4) {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m) (j k : ℕ)
    (hk : k ∈ (Icc 1 m).filter (fun k => k.Coprime m)) :
    (↑(k+j*m) : ZMod (n^d))⁻¹ + (↑(m-k+j*m) : ZMod (n^d))⁻¹ =
    (2*(j : ZMod (n^d))+1)*((k : ZMod (n^d))⁻¹ + (↑(m-k) : ZMod (n^d))⁻¹) -
      (2*(j : ZMod (n^d))+1)*j*(j+1)*((m : ZMod (n^d))^3*((k : ZMod (n^d))⁻¹)^4) := by
  obtain ⟨_,hlt,hcop⟩ := mem_T_lt_m hm hk
  have hcop' := coprime_sub_of_coprime hlt.le hcop
  refine shifted_pair (unit_at_power d hn hcop) (unit_at_power d hn hcop')
    (unit_at_power d hn ((Nat.coprime_add_mul_right_left _ _ _).mpr hcop))
    (unit_at_power d hn ((Nat.coprime_add_mul_right_left _ _ _).mpr hcop')) ?_ ?_ ?_ ?_
  · rw [Nat.cast_sub hlt.le]; ring
  · rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (pow_dvd_pow n hd) (pow_dvd_pow_of_dvd hn 4)
  · push_cast; rfl
  push_cast; rfl

lemma one_block {m n : ℕ} (hm : 3 ≤ m) (hn : n ∣ m)
    (h2 : Nat.Coprime 2 n) (h15 : Nat.Coprime 15 n) (j : ℕ) :
    (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (↑(k+j*m) : ZMod (n^4))⁻¹) =
    (2*(j : ZMod (n^4))+1) * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
      (k : ZMod (n^4))⁻¹ := by
  have hu : IsUnit (2 : ZMod (n^4)) := by simpa using unit_at (n := n) (dvd_refl n) h2
  apply hu.mul_left_cancel
  rw [mul_left_comm (2 : ZMod (n^4)) (2*(j : ZMod (n^4))+1)]
  rw [← double_sum hm (fun k => (↑(k+j*m) : ZMod (n^4))⁻¹),
    ← double_sum hm (fun k => (k : ZMod (n^4))⁻¹)]
  have he := sum_congr (s₁ := (Icc 1 m).filter (fun k => k.Coprime m)) rfl (block_term 4 le_rfl hm hn j)
  rw [he, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  rw [fourth_zero 3 hm hn h2 h15, mul_zero, sub_zero]

lemma odd_sum {R : Type*} [CommRing R] (q : ℕ) :
    (∑ j ∈ range q, (2*(j : R)+1)) = (q : R)^2 := by
  induction q
  · simp
  rename_i k ih
  rw [sum_range_succ,ih,Nat.cast_succ]
  ring

/-- All blocks, before the terms divisible by the new prime are removed. -/
lemma raw_lift {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m)
    (h2 : Nat.Coprime 2 n) (h15 : Nat.Coprime 15 n) (q : ℕ) :
    (∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime m), (k : ZMod (n^4))⁻¹) =
      (q : ZMod (n^4))^2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
        (k : ZMod (n^4))⁻¹ := by
  rw [blocks]
  simp_rw [one_block hm hn h2 h15]
  rw [← sum_mul, odd_sum]

lemma cubic_block {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m) (j : ℕ) :
    2 * (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (↑(k+j*m) : ZMod (n^3))⁻¹) =
    (2*(j : ZMod (n^3))+1) * (2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
      (k : ZMod (n^3))⁻¹) := by
  rw [← double_sum hm (fun k => (↑(k+j*m) : ZMod (n^3))⁻¹),
    ← double_sum hm (fun k => (k : ZMod (n^3))⁻¹)]
  have hz : (m : ZMod (n^3))^3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hn 3
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [block_term 3 (by decide) hm hn j k hk,hz,zero_mul,mul_zero,sub_zero]

lemma cubic_lift {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m) (q : ℕ) :
    2 * (∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime m), (k : ZMod (n^3))⁻¹) =
      2 * ((q : ZMod (n^3))^2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
        (k : ZMod (n^3))⁻¹) := by
  rw [blocks, mul_sum]
  simp_rw [cubic_block hm hn]
  rw [← sum_mul, odd_sum,mul_left_comm]

lemma raw_at (d : ℕ) {n m : ℕ} (hm : 3 ≤ m) (hn : n ∣ m)
    (h2 : Nat.Coprime 2 n) (hc : d = 3 ∨ d = 4 ∧ Nat.Coprime 15 n) (q : ℕ) :
    (∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime m), (k : ZMod (n^d))⁻¹) =
      (q : ZMod (n^d))^2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
        (k : ZMod (n^d))⁻¹ := by
  rcases hc with rfl | ⟨rfl,h15⟩
  · have hu : IsUnit (2 : ZMod (n^3)) := by simpa using unit_at_power 3 (dvd_refl n) h2
    exact hu.mul_left_cancel (cubic_lift hm hn q)
  exact raw_lift hm hn h2 h15 q

lemma removed_part (d : ℕ) {n m q : ℕ} (hn : n ∣ m) (hqn : Nat.Coprime q n) :
    (q : ZMod (n^d)) * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
      (↑(q*k) : ZMod (n^d))⁻¹ =
    ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (k : ZMod (n^d))⁻¹ := by
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hk' := unit_at_power d hn (mem_filter.mp hk).2
  have hq' := unit_at_power d (dvd_refl n) hqn
  apply hk'.mul_left_cancel
  rw [← mul_assoc,mul_comm (k : ZMod (n^d)), Nat.cast_mul]
  rw [ZMod.mul_inv_of_unit _ (hq'.mul hk'), ZMod.mul_inv_of_unit _ hk']

lemma single_prime (d : ℕ) {m n q : ℕ} (hm : 3 ≤ m) (hn : n ∣ m) (h2 : Nat.Coprime 2 n)
    (h15 : d = 3 ∨ d = 4 ∧ Nat.Coprime 15 n) (hq : q.Prime) (hqn : q.Coprime n) (b : ZMod (n^d)) :
    b * (∑ k ∈ (Icc 1 (q*m)).filter (fun k => k.Coprime (q*m)), (k : ZMod (n^d))⁻¹) = 0 ↔
    b * (if q ∣ m then 1 else (q : ZMod (n^d))^3 - 1) *
      (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (k : ZMod (n^d))⁻¹) = 0 := by
  have he := remove_prime (m := m) hq (fun k => (k : ZMod (n^d))⁻¹)
  rw [raw_at d hm hn h2 h15 q] at he
  have hu := unit_at_power d (dvd_refl n) hqn
  by_cases h : q ∣ m
  · rw [if_pos h, add_zero] at he
    rw [he, if_pos h, mul_one, mul_left_comm, (hu.pow 2).mul_right_eq_zero]
  rw [if_neg h] at he ⊢
  have he' := congrArg (fun z : ZMod (n^d) => (q : ZMod (n^d))*z) he
  rw [mul_add,removed_part d hn hqn] at he'
  rw [← hu.mul_right_eq_zero, mul_left_comm, eq_sub_of_add_eq he']
  ring_nf

/-- A prime contributes a cubic factor exactly once, whatever its exponent. -/
lemma all_primes (d : ℕ) {n t : ℕ} (hn : 3 ≤ n) (h2 : Nat.Coprime 2 n)
    (h15 : d = 3 ∨ d = 4 ∧ Nat.Coprime 15 n) (ht : 0 < t) (htn : t.Coprime n) (b : ZMod (n^d)) :
    b * (∑ k ∈ (Icc 1 (t*n)).filter (fun k => k.Coprime (t*n)), (k : ZMod (n^d))⁻¹) = 0 ↔
    b * (∏ q ∈ t.primeFactors, ((q : ZMod (n^d))^3 - 1)) *
      (∑ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), (k : ZMod (n^d))⁻¹) = 0 := by
  induction t using Nat.strong_induction_on generalizing b
  rename_i t ih
  by_cases ht1 : t = 1
  · subst t; simp
  obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd ht1
  subst t
  have hr := (Nat.mul_pos_iff_of_pos_left hq.pos).mp ht
  have hlt : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hr
  obtain ⟨hqn,hrn⟩ := Nat.coprime_mul_iff_left.mp htn
  have hlarge := hn.trans (Nat.le_mul_of_pos_left n hr)
  rw [Nat.mul_assoc, single_prime d hlarge (dvd_mul_left n r) h2 h15 hq hqn,
    ih r hlt hr hrn, Nat.primeFactors_mul hq.ne_zero hr.ne', hq.primeFactors, singleton_union]
  have hnq := hq.coprime_iff_not_dvd.mp hqn
  have hmem : q ∈ r.primeFactors ↔ q ∣ r := by simp [Nat.mem_primeFactors,hq,hr.ne']
  by_cases hqr : q ∣ r
  · rw [if_pos (dvd_mul_of_dvd_left hqr n), insert_eq_of_mem (hmem.mpr hqr), mul_one]
  rw [if_neg (mt hq.dvd_mul.mp (not_or.mpr ⟨hqr,hnq⟩)), prod_insert (mt hmem.mp hqr), mul_assoc b]

/-- Denominator clearing for modular harmonic sums. -/
lemma harmonic_cast (d : ℕ) {n m : ℕ} (hn : n ∣ m) (a : ℕ) :
    ((H a m).num : ZMod (n^d)) = ((H a m).den : ZMod (n^d)) *
      ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), ((k : ZMod (n^d))⁻¹)^a := by
  let s := (Icc 1 m).filter (fun k => k.Coprime m)
  let P := ∏ k ∈ s, k
  have hP : IsUnit (P : ZMod (n^d)) := unit_at_power d hn (prod_T_coprime m)
  have hQ : (P : ℚ)^a * H a m = ((∑ k ∈ s, (P/k)^a : ℕ) : ℚ) := by
    unfold H
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hd : k ∣ P := dvd_prod_of_mem (fun x => x) hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp (mem_filter.mp hk).1).1; omega)
    rw [Nat.cast_pow,Nat.cast_div hd hk0,div_pow]
    ring
  have hz : (P : ℤ)^a * (H a m).num = (H a m).den * (↑(∑ k ∈ s, (P/k)^a : ℕ) : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    simp only [Int.cast_mul,Int.cast_natCast, Int.cast_pow]
    rw [← hQ, ← Rat.den_mul_eq_num]
    ring
  have he := congrArg (fun z : ℤ => (z : ZMod (n^d))) hz
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_sum, Nat.cast_pow, Nat.cast_sum] at he
  apply (hP.pow a).mul_left_cancel
  rw [he, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [← mul_pow]
  have hd : k ∣ P := dvd_prod_of_mem (fun x => x) hk
  have hu := unit_at_power d hn (mem_filter.mp hk).2
  congr 1
  apply hu.mul_right_cancel
  rw [mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one, ← Nat.cast_mul]
  rw [Nat.div_mul_cancel hd]

lemma numerator_test (d : ℕ) {n m : ℕ} (hn : n ∣ m) (b : ℤ) :
    (n : ℤ)^d ∣ b * (H 1 m).num ↔
    (b : ZMod (n^d)) * (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m),
      (k : ZMod (n^d))⁻¹) = 0 := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, harmonic_cast d hn 1]
  simp only [pow_one]
  have hu := unit_at_power d hn (den_H1_coprime m)
  rw [mul_left_comm, hu.mul_right_eq_zero]

/-- The fourth-power condition at an arbitrary unitary divisor coprime to 30.
The cofactor can be even and need not be squarefree. -/
lemma divisor_test {n t : ℕ} (hn : 3 ≤ n) (hc : Nat.Coprime 30 n)
    (ht : 0 < t) (htn : t.Coprime n) :
    (n : ℤ)^4 ∣ (H 1 (t*n)).num ↔
      (n : ℤ)^4 ∣ (∏ q ∈ t.primeFactors, ((q : ℤ)^3 - 1)) * (H 1 n).num := by
  obtain ⟨h2,h15⟩ := Nat.coprime_mul_iff_left.mp (show Nat.Coprime (2 * 15) n from hc)
  have he := all_primes 4 hn h2 (Or.inr ⟨rfl,h15⟩) ht htn 1
  have hl := numerator_test 4 (dvd_mul_left n t) 1
  rw [one_mul, Int.cast_one, one_mul] at hl
  rw [hl,numerator_test 4 (dvd_refl n)]
  simpa using he

/-- Two further terms are needed only for the lift from p to p². -/
lemma expand_inverse {R : Type*} [CommRing R] {z a X Y D : R}
    (hz : z^6 = 0) (ha : a*X = 1) (hb : (a+D*z^2)*Y = 1) :
    z*Y = z*X - D*z^3*X^2 + D^2*z^5*X^3 := by
  have hu : IsUnit (a+D*z^2) := ⟨⟨_,Y,hb, (mul_comm _ _).trans hb⟩,rfl⟩
  apply hu.mul_left_cancel
  rw [mul_left_comm, hb, mul_one]
  symm
  linear_combination (z-D*z^3*X+D^2*z^5*X^2)*ha + D^3*z*X^3*hz

lemma paired_series {N : ℕ} {x y z u v j : ZMod N} (hx : IsUnit x) (hy : IsUnit y)
    (hu : IsUnit u) (hv : IsUnit v) (hs : x+y = z) (hz : z^6 = 0)
    (hu' : u = x+j*z) (hv' : v = y+j*z) :
    u⁻¹+v⁻¹ = (2*j+1)*((x⁻¹+y⁻¹)-j*(j+1)*z^3*(x⁻¹*y⁻¹)^2+
      (j*(j+1))^2*z^5*(x⁻¹*y⁻¹)^3) := by
  have hprod : u*v = x*y+j*(j+1)*z^2 := by
    rw [hu',hv']
    linear_combination j*z * hs
  have hsum : u+v = (2*j+1)*z := by rw [hu',hv']; linear_combination hs
  have h := inverse_product hu hv
  rw [hprod] at h
  rw [inv_pair hu hv, inv_pair hx hy, hs, hsum, mul_assoc]
  rw [expand_inverse hz (inverse_product hx hy) h]

/-- The two error coefficients also have discrete antiderivatives. -/
lemma telescope {R : Type*} [CommRing R] (p : ℕ) (z A X : R)
    (hp : (p : R) = z) (hz : z^6 = 0) :
    6 * (∑ j ∈ range p, (2*(j : R)+1)*(A-j*(j+1)*z^3*X^2+
      (j*(j+1))^2*z^5*X^3)) = 6*z^2*A + 3*(z^5*X^2) := by
  let F := fun j : ℕ => 6*(j : R)^2*A - 3*((j : R)^4-j^2)*z^3*X^2 +
      2*(j : R)^2*((j : R)^2-1)^2*z^5*X^3
  rw [mul_sum]
  trans ∑ j ∈ range p, (F (j+1)-F j)
  · refine sum_congr rfl ?_
    intro j _
    simp only [F,Nat.cast_add,Nat.cast_one]
    ring
  rw [sum_range_sub]
  simp only [F,hp,Nat.cast_zero]
  linear_combination (2*z*(z^2-1)^2*X^3-3*z*X^2)*hz

lemma lift_pair {p k : ℕ} (hp : 3 ≤ p)
    (hk : k ∈ (Icc 1 p).filter (fun k => k.Coprime p)) :
    6 * (∑ j ∈ range p, ((↑(k+j*p) : ZMod (p^6))⁻¹ + (↑(p-k+j*p) : ZMod (p^6))⁻¹)) =
    6 * (p : ZMod (p^6))^2 * ((k : ZMod (p^6))⁻¹ + (↑(p-k) : ZMod (p^6))⁻¹) +
      3 * ((p : ZMod (p^6))^5 * ((k : ZMod (p^6))⁻¹)^4) := by
  obtain ⟨_,hlt,hcop⟩ := mem_T_lt_m hp hk
  have hcop' := coprime_sub_of_coprime hlt.le hcop
  have hx := unit_at_power 6 (dvd_refl p) hcop
  have hy := unit_at_power 6 (dvd_refl p) hcop'
  have hs : (k : ZMod (p^6)) + ↑(p-k) = ↑p := by rw [Nat.cast_sub hlt.le]; ring
  have hz : (p : ZMod (p^6))^6 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hxy : (p : ZMod (p^6))^5 * ↑(p-k) = (p : ZMod (p^6))^5 * (-1*k) := by
    linear_combination (p : ZMod (p^6))^5 * hs + hz
  have hxx : (p : ZMod (p^6))^5 * k = (p : ZMod (p^6))^5 * (1*k) := by rw [one_mul]
  have hc := weighted_pair hx hy hx hy hxy hxx hxy
  rw [mul_assoc ((p : ZMod (p^6))^5), ← pow_two] at hc
  rw [← hc,← telescope p _ _ _ rfl hz]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  refine paired_series hx hy (unit_at_power 6 (dvd_refl p) ((Nat.coprime_add_mul_right_left _ _ _).mpr hcop))
    (unit_at_power 6 (dvd_refl p) ((Nat.coprime_add_mul_right_left _ _ _).mpr hcop')) hs hz ?_ ?_
  · push_cast; rfl
  push_cast; rfl

/-- Precision six, including the boundary between the first and second powers. -/
lemma square_lift {p : ℕ} (hp : 3 ≤ p) (hc : Nat.Coprime 30 p) :
    (∑ k ∈ (Icc 1 (p*p)).filter (fun k => k.Coprime (p*p)), (k : ZMod (p^6))⁻¹) =
      (p : ZMod (p^6))^2 * ∑ k ∈ (Icc 1 p).filter (fun k => k.Coprime p), (k : ZMod (p^6))⁻¹ := by
  obtain ⟨h2,h15⟩ := Nat.coprime_mul_iff_left.mp (show Nat.Coprime (2 * 15) p from hc)
  have hu : IsUnit (6 : ZMod (p^6)) := by
    have h6 := hc.coprime_dvd_left (by decide : 6 ∣ 30)
    simpa using unit_at_power 6 (dvd_refl p) h6
  have hu' : IsUnit (2 : ZMod (p^6)) := by simpa using unit_at_power 6 (dvd_refl p) h2
  have he := sum_congr (s₁ := (Icc 1 p).filter (fun k => k.Coprime p)) rfl (fun k => lift_pair (k := k) hp)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at he
  rw [fourth_zero 5 hp (dvd_refl p) h2 h15, mul_zero, add_zero] at he
  rw [sum_comm, double_sum hp (fun k => (k : ZMod (p^6))⁻¹)] at he
  have hr (j : ℕ) := double_sum hp (fun k => (↑(k+j*p) : ZMod (p^6))⁻¹)
  simp_rw [hr] at he
  rw [← mul_sum] at he
  have ht : (Icc 1 (p*p)).filter (fun k => k.Coprime (p*p)) =
      (Icc 1 (p*p)).filter (fun k => k.Coprime p) := by simp [Nat.coprime_mul_iff_right]
  rw [ht,blocks]
  apply hu'.mul_left_cancel
  apply hu.mul_left_cancel
  linear_combination he

lemma cast_lift {m n p d : ℕ} (hn : n ∣ m) (b : ℤ)
    (he : (∑ k ∈ (Icc 1 (p*m)).filter (fun k => k.Coprime (p*m)), (k : ZMod (n^d))⁻¹) =
      (p : ZMod (n^d))^2 * ∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (k : ZMod (n^d))⁻¹) :
    (n : ℤ)^d ∣ b * (H 1 (p*m)).num ↔ (n : ℤ)^d ∣ (b * (p : ℤ)^2) * (H 1 m).num := by
  rw [numerator_test d (hn.trans (dvd_mul_left m p)), numerator_test d hn, he]
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc]

lemma lower_precision {p : ℤ} {d e : ℕ} (hp : p ≠ 0) (h : e ≤ d)
    {x y : ℤ} (ht : ∀ b : ℤ, p^d ∣ b*x ↔ p^d ∣ b*y) (b : ℤ) :
    p^e ∣ b*x ↔ p^e ∣ b*y := by
  have he := ht (p^(d-e)*b)
  rw [show p^d = p^(d-e)*p^e by rw [← pow_add,Nat.sub_add_cancel h],mul_assoc, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp),mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at he
  exact he

lemma power_step {p a : ℕ} (hp : 3 ≤ p) (hc : Nat.Coprime 30 p) (ha : 1 ≤ a) (b : ℤ) :
    (p : ℤ)^(2*(a+1)+2) ∣ b * (H 1 (p^(a+1))).num ↔
    (p : ℤ)^(2*a+2) ∣ b * (H 1 (p^a)).num := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  rw [pow_succ' p a]
  have aux : (p : ℤ)^(2*(a+1)+2) ∣ b * (H 1 (p*p^a)).num ↔
      (p : ℤ)^(2*(a+1)+2) ∣ b * ((p : ℤ)^2 * (H 1 (p^a)).num) := by
    by_cases h : a = 1
    · subst a
      rw [pow_one, ← mul_assoc]
      exact cast_lift (dvd_refl p) b (square_lift hp hc)
    apply lower_precision (d := a * 4) hp0 (by omega)
    intro c
    have hm := hp.trans (Nat.le_self_pow (by omega : a ≠ 0) p)
    have hco := hc.pow_right a
    obtain ⟨h2,h15⟩ := Nat.coprime_mul_iff_left.mp (show Nat.Coprime (2*15) (p^a) from hco)
    have he := raw_lift hm (dvd_refl _) h2 h15 p
    have ht : (Icc 1 (p*p^a)).filter (fun k => k.Coprime (p*p^a)) =
        (Icc 1 (p*p^a)).filter (fun k => k.Coprime (p^a)) := by
      simp [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff ha]
    rw [← ht] at he
    rw [pow_mul, ← Nat.cast_pow p a, ← mul_assoc]
    exact cast_lift (dvd_refl (p^a)) c he
  rw [aux, show 2*(a+1)+2 = 2 + (2*a+2) by omega, pow_add,mul_left_comm]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ hp0)

/-- The useful precision at a repeated base is twice its exponent plus two. -/
lemma power_test {p a : ℕ} (hp : 3 ≤ p) (hc : Nat.Coprime 30 p) (ha : 1 ≤ a) (b : ℤ) :
    (p : ℤ)^(2*a+2) ∣ b * (H 1 (p^a)).num ↔ (p : ℤ)^4 ∣ b * (H 1 p).num := by
  induction a, ha using Nat.le_induction
  · rw [pow_one]
  rename_i a ha ih
  rw [power_step hp hc ha, ih]

/-- A necessary condition involving only the base and the distinct primes
in the complementary factor. It holds simultaneously for all such decompositions. -/
lemma necessary {p t a m e : ℕ} (hp : 3 ≤ p) (hc : Nat.Coprime 30 p)
    (ha : 1 ≤ a) (ht : 0 < t) (htp : t.Coprime p) (hm : m = t*p^a)
    (he : 4 ≤ e) (hd : (m : ℤ)^e ∣ (H 1 m).num) :
    (p : ℤ)^4 ∣ (∏ q ∈ t.primeFactors, ((q : ℤ)^3 - 1)) * (H 1 p).num := by
  subst m
  have hpa := hp.trans (Nat.le_self_pow (by omega : a ≠ 0) p)
  have hd' : ((p^a : ℕ) : ℤ)^4 ∣ (H 1 (t*p^a)).num := by
    apply dvd_trans _ hd
    exact dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left (p^a) t)) 4)
      (pow_dvd_pow _ he)
  have hj := (divisor_test hpa (hc.pow_right a) ht (htp.pow_right a)).mp hd'
  rw [Nat.cast_pow, ← pow_mul] at hj
  apply (power_test hp hc ha _).mp
  exact dvd_trans (pow_dvd_pow _ (by omega : 2*a+2 ≤ a*4)) hj

lemma need_two {p A B : ℤ} (hp : Prime p) (h : p^4 ∣ A*B) (hb : ¬p^3 ∣ B) :
    p^2 ∣ A := by
  have ha : p ∣ A := by
    by_contra hn
    exact hb ((pow_dvd_pow p (by decide : 3 ≤ 4)).trans (hp.pow_dvd_of_dvd_mul_left 4 hn h))
  obtain ⟨C,rfl⟩ := ha
  rw [show p^4 = p*p^3 by ring, mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at h
  rw [pow_two, mul_dvd_mul_iff_left hp.ne_zero]
  by_contra hn
  exact hb (hp.pow_dvd_of_dvd_mul_left 3 hn h)

lemma two_factors {s : Finset ℕ} {f : ℕ → ℤ} {p : ℤ} (hp : Prime p)
    (hd : p^2 ∣ ∏ q ∈ s, f q) (hs : ∀ q ∈ s, ¬p^2 ∣ f q) :
    ∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ p ∣ f q ∧ p ∣ f r := by
  have h : p ∣ ∏ q ∈ s, f q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  obtain ⟨q,hq,hqp⟩ := (hp.dvd_finsetProd_iff f).mp h
  rw [← mul_prod_erase s f hq, mul_comm] at hd
  have h' : p ∣ ∏ r ∈ s.erase q, f r := by
    by_contra hn
    exact hs q hq (hp.pow_dvd_of_dvd_mul_left 2 hn hd)
  obtain ⟨r,hr,hrp⟩ := (hp.dvd_finsetProd_iff f).mp h'
  obtain ⟨hne,hrr⟩ := mem_erase.mp hr
  exact ⟨q,hq,r,hrr,hne.symm,hqp,hrp⟩

lemma cyclotomic_factor {p q : ℕ} (hp : Prime (p : ℤ)) (hq : 2 ≤ q)
    (hlt : q < p) {a : ℕ} (hd : (p : ℤ)^a ∣ (q : ℤ)^3 - 1) :
    (p : ℤ)^a ∣ (q : ℤ)^2 + q + 1 := by
  have hn : ¬(p : ℤ) ∣ (q : ℤ) - 1 := fun h => by have := Int.le_of_dvd (by omega) h; omega
  rw [show (q : ℤ)^3 - 1 = (q-1 : ℤ)*((q : ℤ)^2 + q + 1) by ring] at hd
  exact hp.pow_dvd_of_dvd_mul_left a hn hd

lemma cube_simple {p q : ℕ} (hp : Prime (p : ℤ)) (hq : 2 ≤ q) (hlt : q < p) :
    ¬ (p : ℤ)^2 ∣ (q : ℤ)^3 - 1 := by
  intro hd
  have h := Int.le_of_dvd (by positivity) (cyclotomic_factor hp hq hlt hd)
  have h' : (q : ℤ)+1 ≤ p := by omega
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℤ)+1) h' 2]

lemma roots_sum {p q r : ℕ} (hp : Prime (p : ℤ)) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hqp : q < p) (hrp : r < p) (hne : q ≠ r)
    (hdq : (p : ℤ) ∣ (q : ℤ)^3 - 1) (hdr : (p : ℤ) ∣ (r : ℤ)^3 - 1) :
    q + r + 1 = p := by
  have h1 := cyclotomic_factor hp hq hqp (a := 1) (by rwa [pow_one])
  have h2 := cyclotomic_factor hp hr hrp (a := 1) (by rwa [pow_one])
  have h3 : (p : ℤ) ∣ ((q : ℤ)-r)*(q+r+1) := by
    rw [show ((q : ℤ)-r)*(q+r+1) = ((q : ℤ)^2+q+1)-((r : ℤ)^2+r+1) by ring,
      ← pow_one (p : ℤ)]
    exact dvd_sub h1 h2
  have h4 : ¬(p : ℤ) ∣ (q : ℤ)-r := by
    intro hh
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
    omega
  have h5 := dvd_sub ((hp.dvd_mul.mp h3).resolve_left h4) (dvd_refl (p : ℤ))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h5 (by omega)
  omega

lemma large_coprime {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p) : Nat.Coprime 30 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have h : p ∣ 2*3*5 := hd
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
  have := Nat.le_of_dvd (by decide) h; omega

lemma doubled_lift {p a : ℕ} (hp : 2 ≤ p) (ha : 3 ≤ a) (b : ℤ) :
    (p : ℤ)^(a*3) ∣ b * (2 * (H 1 (p^(a+1))).num) ↔
    (p : ℤ)^(a*3) ∣ b * ((p : ℤ)^2 * (2 * (H 1 (p^a)).num)) := by
  have ha' : 0 < a := by omega
  have hm : 3 ≤ p^a := by
    have h : 2^3 ≤ p^a := le_trans (Nat.pow_le_pow_left hp 3) (Nat.pow_le_pow_right (by omega) ha)
    omega
  have he := cubic_lift hm (dvd_refl _) p
  have ht : (Icc 1 (p*p^a)).filter (fun k => k.Coprime (p*p^a)) =
      (Icc 1 (p*p^a)).filter (fun k => k.Coprime (p^a)) := by
    simp [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff ha']
  rw [← ht] at he
  rw [pow_succ' p a, pow_mul, ← Nat.cast_pow p a, ← mul_assoc, ← mul_assoc b ((p : ℤ)^2),
    ← mul_assoc (b * (p : ℤ)^2),numerator_test 3 (dvd_mul_left (p^a) p),numerator_test 3 (dvd_refl (p^a))]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [mul_assoc (b : ZMod ((p^a)^3)) 2, he]; ring_nf

lemma low_at_power {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hbase : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ¬(p : ℤ)^(2*i+1) ∣ 2 * (H 1 (p^i)).num) :
    ¬(p : ℤ)^(2*a+1) ∣ 2 * (H 1 (p^a)).num := by
  induction a, ha using Nat.le_induction
  · exact hbase 1 le_rfl (by decide)
  rename_i a ha ih
  by_cases h : a < 3
  · exact hbase (a+1) (by omega) (by omega)
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have el := lower_precision hp0 (by omega : 2*(a+1)+1 ≤ a*3) (doubled_lift hp (by omega : 3 ≤ a)) 1
  rw [one_mul, one_mul,show 2*(a+1)+1 = 2+(2*a+1) by omega, pow_add, mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)] at el
  rw [← pow_add, show 2+(2*a+1) = 2*(a+1)+1 by omega] at el
  exact mt el.mp ih

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma low_cases {p a : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5) (ha : 1 ≤ a) :
    ¬(p : ℤ)^(2*a+1) ∣ 2 * (H 1 (p^a)).num := by
  apply low_at_power (by omega) ha
  intro i hi hle
  interval_cases i <;> rcases hp with rfl | rfl | rfl <;> decide +kernel

lemma split_at {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) :
    ∃ t a : ℕ, 0 < t ∧ 1 ≤ a ∧ t.Coprime p ∧ m = t*p^a ∧ t.primeFactors = m.primeFactors.erase p := by
  obtain ⟨a,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; omega)
  have ha : a ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at he
    exact ht (he ▸ hd)
  refine ⟨t,a,ht0,by omega,(hp.coprime_iff_not_dvd.mpr ht).symm,he.trans (mul_comm _ _),?_⟩
  have hn : p ∉ t.primeFactors := fun h => ht (Nat.mem_primeFactors.mp h).2.1
  rw [he,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ht0.ne',Nat.primeFactors_prime_pow ha hp,
    singleton_union,erase_insert hn]

lemma small_supply {m p e : ℕ} (hm : 3 ≤ m) (he : 4 ≤ e)
    (hd : (m : ℤ)^e ∣ (H 1 m).num) (hp : p = 3 ∨ p = 5) (hpm : p ∣ m) :
    ∃ q ∈ m.primeFactors.erase p, (p : ℤ) ∣ (q : ℤ)^3 - 1 := by
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  obtain ⟨t,a,ht,ha,htp,heq,her⟩ := split_at hp' (by omega) hpm
  have h2 : Nat.Coprime 2 p := by rcases hp with rfl|rfl <;> decide
  have hpa := le_trans (by omega : 3 ≤ p) (Nat.le_self_pow (by omega : a ≠ 0) p)
  have hz : ((p^a : ℕ) : ℤ)^3 ∣ (1 : ℤ) * (H 1 (t*p^a)).num := by
    rw [one_mul]
    rw [heq] at hd
    apply dvd_trans _ hd
    exact dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left (p^a) t)) 3)
      (pow_dvd_pow _ (by omega))
  rw [numerator_test 3 (dvd_mul_left (p^a) t),
    all_primes 3 hpa (h2.pow_right a) (Or.inl rfl) ht (htp.pow_right a)] at hz
  have hh : ((p^a : ℕ) : ℤ)^3 ∣
      (∏ q ∈ t.primeFactors, ((q : ℤ)^3 - 1)) * (H 1 (p^a)).num := by
    rw [numerator_test 3 (dvd_refl (p^a))]
    simpa using hz
  rw [Nat.cast_pow, ← pow_mul] at hh
  have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp')
  rw [← her, ← hpp.dvd_finsetProd_iff]
  by_contra hon
  have h1 := hpp.pow_dvd_of_dvd_mul_left (a*3) hon hh
  have h' := dvd_trans (pow_dvd_pow _ (by omega : 2*a+1 ≤ a*3)) h1
  exact low_cases (p := p) (by omega) ha (dvd_mul_of_dvd_right h' 2)

/-- No number supported just on 2, 3, 5 can pass even the fourth-power test. -/
lemma has_large_prime {m e : ℕ} (hm : 3 ≤ m) (he : 4 ≤ e)
    (hd : (m : ℤ)^e ∣ (H 1 m).num) :
    ∃ p ∈ m.primeFactors, 7 ≤ p ∧ ∀ q ∈ m.primeFactors, q ≤ p := by
  obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hn : m.primeFactors.Nonempty := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrm,by omega⟩⟩
  let p := m.primeFactors.max' hn
  have hpm : p ∈ m.primeFactors := max'_mem _ hn
  have hmax : ∀ q ∈ m.primeFactors, q ≤ p := fun q hq => le_max' _ _ hq
  refine ⟨p,hpm,?_,hmax⟩
  obtain ⟨hp,hmp,_⟩ := Nat.mem_primeFactors.mp hpm
  by_contra hlt
  have hp2 := hp.two_le
  have hodd := hp.eq_two_or_odd
  by_cases h : p = 2
  · obtain ⟨t,a,ht,ha,htp,heq,her⟩ := split_at hp (by omega) hmp
    have ht1 : t = 1 := by
      by_contra ht1
      obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht1
      have hq' : q ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqt,ht.ne'⟩
      rw [her,mem_erase] at hq'
      have := hmax q hq'.2
      have := hq.two_le
      omega
    rw [ht1,one_mul] at heq
    rw [heq,Nat.cast_pow, ← pow_mul] at hd
    have hle : 2*a+1 ≤ a*e := by nlinarith
    exact low_cases (Or.inl h) ha (dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans hd) 2)
  have h35 : p = 3 ∨ p = 5 := by omega
  obtain ⟨q,hq,hq3⟩ := small_supply hm he hd h35 hmp
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hq' := (Nat.mem_primeFactors.mp hq).1
  have hq2 := hq'.two_le
  have hqo := hq'.eq_two_or_odd
  have hle := hmax q hq
  have hq23 : q = 2 ∨ q = 3 := by omega
  rcases h35 with ph|ph <;> rcases hq23 with qh|qh <;> norm_num [ph,qh] at hq3

/-- The necessary condition depends only on which primes occur. -/
lemma support_test {m e p : ℕ} (hm : 3 ≤ m) (he : 4 ≤ e)
    (hd : (m : ℤ)^e ∣ (H 1 m).num) (hp : p ∈ m.primeFactors) (hl : 7 ≤ p) :
    (p : ℤ)^4 ∣ (∏ q ∈ m.primeFactors.erase p, ((q : ℤ)^3 - 1)) * (H 1 p).num := by
  obtain ⟨hp',hmp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨t,a,ht,ha,htp,heq,her⟩ := split_at hp' (by omega) hmp
  rw [← her]
  exact necessary (by omega) (large_coprime hp' hl) ha ht htp heq he hd

lemma cubic_unity {s u : ℕ} (hs : s.Prime) (hs2 : s % 3 = 2)
    (h : (s : ℤ) ∣ (u : ℤ)^3-1) : (u : ZMod s) = 1 := by
  let : Fact (s.Prime) := ⟨hs⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  have hc := sub_eq_zero.mp h
  have hu : (u : ZMod s) ≠ 0 := fun h0 => by rw [h0] at hc; norm_num at hc
  have hp := ZMod.pow_card_sub_one_eq_one hu
  rw [show s-1 = 3*(s/3)+1 by omega,pow_succ,pow_mul,hc,one_pow,one_mul] at hp
  exact hp

lemma root_size {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : q+r+1 = p) (hc : p ∣ q^2+q+1) : 7 ≤ q := by
  have hsq : p ≠ q^2+q+1 := by
    intro hh
    have he : r = q^2 := by omega
    have hh' := hr.eq_one_or_self_of_dvd q (he.symm ▸ dvd_pow_self q (by decide : 2 ≠ 0))
    have := hq.two_le
    rcases hh' with h|h
    · omega
    · nlinarith
  by_contra h
  have := hq.two_le
  have := hq.eq_two_or_odd
  have hs' : q = 2 ∨ q = 3 ∨ q = 5 := by omega
  have hpr : Nat.Prime (q^2+q+1) := by rcases hs' with rfl|rfl|rfl <;> decide
  exact hsq ((hpr.eq_one_or_self_of_dvd p hc).resolve_left hp.ne_one)

lemma linear_supply {s u : ℕ} (hs : s.Prime) (hl : 7 ≤ s) (hs2 : s % 3 = 2)
    (hu : u.Prime) (hb : u ≤ s^2+s+1) (hd : (s : ℤ) ∣ (u : ℤ)^3-1) :
    s ∣ u-1 ∧ s < u ∧ ¬(s : ℤ)^2 ∣ (u : ℤ)^3-1 := by
  have hx := cubic_unity hs hs2 hd
  have hu2 := hu.two_le
  have hd' : s ∣ u-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 1 ≤ u),hx,Nat.cast_one,sub_self]
  have hsu := Nat.le_of_dvd (by omega) hd'
  refine ⟨hd',by omega,?_⟩
  intro hsq
  have hn : ¬(s : ℤ) ∣ (u : ℤ)^2+u+1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx, show (1 : ZMod s)^2+1+1 = ↑(3 : ℕ) by norm_num,ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hsp : Prime (s : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hs)
  rw [show (u : ℤ)^3-1 = ((u : ℤ)-1)*((u : ℤ)^2+u+1) by ring] at hsq
  have hu' := hsp.pow_dvd_of_dvd_mul_right 2 hn hsq
  rw [← Nat.cast_pow,← Int.natCast_one,← Int.natCast_sub (by omega : 1 ≤ u),Int.ofNat_dvd] at hu'
  obtain ⟨b,hb'⟩ := hu'
  have hb1 : b = 1 := by
    by_cases h : b = 0
    · rw [h,mul_zero] at hb'; omega
    by_contra h1
    have := Nat.mul_le_mul_left (s^2) (by omega : 2 ≤ b)
    have hsq' : s < s^2 := by nlinarith
    omega
  rw [hb1,mul_one] at hb'
  obtain ⟨a,ha⟩ := (hs.eq_two_or_odd'.resolve_left (by omega))
  obtain ⟨b,hb2⟩ := (hu.eq_two_or_odd'.resolve_left (by omega))
  have hsum : u = s^2+1 := by omega
  rw [ha,hb2] at hsum
  ring_nf at hsum
  omega

lemma non_suppliers {p s r : ℕ} (hs : s.Prime) (hr : r.Prime) (hne : s ≠ r)
    (he : s+r+1 = p) (hc : p ∣ s^2+s+1) : ¬ s ∣ p-1 ∧ ¬ s ∣ r-1 := by
  constructor
  · intro h
    rw [← he,Nat.add_sub_cancel] at h
    have hsr : s ∣ r := (Nat.dvd_add_right (dvd_refl s)).mp h
    exact hne ((Nat.prime_dvd_prime_iff_eq hs hr).mp hsr)
  intro h
  have hs2 := hs.two_le
  have hr2 := hr.two_le
  have hl := Nat.le_of_dvd (by omega) h
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,hd⟩ := hc
  have hp : p = s * (a+1)+2 := by rw [mul_add,mul_one]; omega
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hd; omega)
  have he' : s*(s+1)+1 = s*((a+1)*d)+2*d := by rw [hp] at hd; nlinarith
  have hdiv : s ∣ 2*d-1 := by
    have hb : s ∣ s*(s+1)-s*((a+1)*d) := Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    rwa [show 2*d-1 = s*(s+1)-s*((a+1)*d) by omega]
  have hle := Nat.le_of_dvd (by omega) hdiv
  have hmul := Nat.mul_le_mul (by omega : 2*s+2 ≤ p) (by omega : s+1 ≤ 2*d)
  nlinarith

lemma top_pair {m p : ℕ} (hp : p ∈ m.primeFactors) (hl : 7 ≤ p)
    (hmax : ∀ x ∈ m.primeFactors, x ≤ p)
    (hpow : (p : ℤ)^2 ∣ ∏ q ∈ m.primeFactors.erase p, ((q : ℤ)^3 - 1)) :
    ∃ s ∈ m.primeFactors, ∃ r ∈ m.primeFactors,
      s ≠ r ∧ 7 ≤ s ∧ 7 ≤ r ∧ s % 3 = 2 ∧ s+r+1 = p ∧
        p ∣ s^2+s+1 ∧ p ∣ r^2+r+1 := by
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp')
  have hlt (q : ℕ) (hq : q ∈ m.primeFactors.erase p) : q < p :=
    lt_of_le_of_ne (hmax q (mem_erase.mp hq).2) (mem_erase.mp hq).1
  have hpr (q : ℕ) (hq : q ∈ m.primeFactors.erase p) := (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).1
  obtain ⟨x,hx,y,hy,hne,hdx,hdy⟩ := two_factors hpz hpow
    (fun q hq => cube_simple hpz (hpr q hq).two_le (hlt q hq))
  have hsum := roots_sum hpz (hpr x hx).two_le (hpr y hy).two_le (hlt x hx) (hlt y hy) hne hdx hdy
  have hcycl (q : ℕ) (hq : q ∈ m.primeFactors.erase p) (hd : (p : ℤ) ∣ (q : ℤ)^3-1) :
      p ∣ q^2+q+1 := by
    have hc := cyclotomic_factor hpz (hpr q hq).two_le (hlt q hq) (a := 1) (by rwa [pow_one])
    rw [pow_one] at hc
    exact_mod_cast hc
  have hx' := hcycl x hx hdx
  have hy' := hcycl y hy hdy
  have hlx := root_size hp' (hpr x hx) (hpr y hy) hsum hx'
  have hly := root_size hp' (hpr y hy) (hpr x hx) (by omega) hy'
  have hmod (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) : ¬3 ∣ q :=
    fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega)
  have : x%3 = 2 ∨ y%3 = 2 := by
    have := hmod p hp' hl
    have := hmod x (hpr x hx) hlx
    have := hmod y (hpr y hy) hly
    omega
  rcases this with h|h
  · exact ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,hne,hlx,hly,h,hsum,hx',hy'⟩
  exact ⟨y,(mem_erase.mp hy).2,x,(mem_erase.mp hx).2,hne.symm,hly,hlx,h,by omega,hy',hx'⟩

lemma two_more {m p s r : ℕ} (hmax : ∀ x ∈ m.primeFactors, x ≤ p)
    (hs : s ∈ m.primeFactors) (hr : r ∈ m.primeFactors) (hne : s ≠ r) (hl : 7 ≤ s)
    (hs2 : s % 3 = 2) (he : s+r+1 = p) (hc : p ∣ s^2+s+1)
    (hpow : (s : ℤ)^2 ∣ ∏ q ∈ m.primeFactors.erase s, ((q : ℤ)^3 - 1)) :
    ∃ u ∈ m.primeFactors, ∃ v ∈ m.primeFactors,
      s < u ∧ u < v ∧ v < p ∧ u ≠ r ∧ v ≠ r ∧ s ∣ u-1 ∧ s ∣ v-1 := by
  have hs' := (Nat.mem_primeFactors.mp hs).1
  have hr' := (Nat.mem_primeFactors.mp hr).1
  have hsz : Prime (s : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hs')
  have hb := Nat.le_of_dvd (by positivity) hc
  obtain ⟨hnp,hnr⟩ := non_suppliers hs' hr' hne he hc
  have hsupp (q : ℕ) (hq : q ∈ m.primeFactors.erase s) (hd : (s : ℤ) ∣ (q : ℤ)^3-1) :=
    linear_supply hs' hl hs2 (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).1
      ((hmax q (mem_erase.mp hq).2).trans hb) hd
  have hsingle (q : ℕ) (hq : q ∈ m.primeFactors.erase s) : ¬ (s : ℤ)^2 ∣ (q : ℤ)^3-1 := by
    intro hd
    exact (hsupp q hq ((dvd_pow_self (s : ℤ) (by decide : 2 ≠ 0)).trans hd)).2.2 hd
  obtain ⟨u,hu,v,hv,huv,hdu,hdv⟩ := two_factors hsz hpow hsingle
  obtain ⟨hsu,hlu,_⟩ := hsupp u hu hdu
  obtain ⟨hsv,hlv,_⟩ := hsupp v hv hdv
  have hu' := (mem_erase.mp hu).2
  have hv' := (mem_erase.mp hv).2
  have ne (q : ℕ) (hq : q ∈ m.primeFactors) (hd : s ∣ q-1) : q < p ∧ q ≠ r := by
    exact ⟨lt_of_le_of_ne (hmax q hq) (fun h => hnp (h ▸ hd)), fun h => hnr (h ▸ hd)⟩
  obtain ⟨hup,hur⟩ := ne u hu' hsu
  obtain ⟨hvp,hvr⟩ := ne v hv' hsv
  rcases lt_or_gt_of_ne huv with h|h
  · exact ⟨u,hu',v,hv',hlu,h,hvp,hur,hvr,hsu,hsv⟩
  exact ⟨v,hv',u,hu',hlv,h,hup,hvr,hur,hsv,hsu⟩

lemma twice_below {u s : ℕ} (hu : u.Prime) (hs : s.Prime) (hl : 7 ≤ s)
    (h : s < u) (hd : s ∣ u-1) : 2*s < u := by
  obtain ⟨a,ha⟩ := hd
  by_cases ha1 : a = 1
  · rw [ha1,mul_one] at ha
    have := hu.eq_two_or_odd
    have := hs.eq_two_or_odd
    omega
  have ha0 : a ≠ 0 := by intro h0; rw [h0,mul_zero] at ha; omega
  have hi := Nat.mul_le_mul_left s (by omega : 2 ≤ a)
  omega

lemma five_product {m p s r u v : ℕ}
    (hp : p ∈ m.primeFactors) (hs : s ∈ m.primeFactors) (hr : r ∈ m.primeFactors)
    (hu : u ∈ m.primeFactors) (hv : v ∈ m.primeFactors) (hne : s ≠ r)
    (hsum : s+r+1 = p) (hsu : s < u) (huv : u < v) (hvp : v < p)
    (hur : u ≠ r) (hvr : v ≠ r) :
    p * (r * (s * (u*v))) ∣ m := by
  have hsub : ({p,r,s,u,v} : Finset ℕ) ⊆ m.primeFactors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  have h := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hsub).trans (Nat.prod_primeFactors_dvd m)
  rw [prod_insert (by simp; omega : p ∉ ({r,s,u,v} : Finset ℕ)),
    prod_insert (by simp; omega : r ∉ ({s,u,v} : Finset ℕ)),
    prod_insert (by simp; omega : s ∉ ({u,v} : Finset ℕ)),
    prod_insert (by simp; omega : u ∉ ({v} : Finset ℕ)),prod_singleton] at h
  exact h

lemma size_bound {m p s r u v : ℕ} (hm : 3 ≤ m) (hs : 7 ≤ s) (he : s+r+1 = p)
    (hc : p ∣ s^2+s+1) (hu : 2*s < u) (hv : u < v) (hp : v < p)
    (hd : p * (r * (s * (u*v))) ∣ m) : p^7 < m^2 := by
  have hp0 : 0 < p := by omega
  have hs0 : 0 < s := by omega
  have hp2 := Nat.le_of_dvd (by positivity) hc
  have h3 : p^3 < 4*s^6 := by
    have h := Nat.pow_le_pow_left (by nlinarith : 2*p ≤ 3*s^2) 3
    nlinarith [show 0 < s^6 by positivity]
  have hr : p ≤ 2*r := by omega
  have hlow : 2*p*s^3 ≤ r*(s*(u*v)) := by
    calc
      _ = p*s*(2*s^2) := by ring
      _ ≤ (2*r)*s*(2*s^2) := by gcongr
      _ = r*(s*((2*s)*(2*s))) := by ring
      _ ≤ _ := by gcongr; omega
  have hle := (Nat.mul_le_mul_left p hlow).trans (Nat.le_of_dvd (by omega) hd)
  calc
    _ = p^4 * p^3 := by ring
    _ < p^4 * (4*s^6) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    _ = (p*(2*p*s^3))^2 := by ring
    _ ≤ m^2 := Nat.pow_le_pow_left hle 2

/-- Reflection on the reduced residues, now with values in an arbitrary additive monoid.
This uses the coprimality lemmas of the parent reduction by @YevhenDiachenko0. -/
lemma half_sum {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 3 ≤ m) (f : ℕ → A) :
    (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), f k) =
    ∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      (f k + f (m-k)) := by
  let s := (Icc 1 m).filter (fun k => k.Coprime m)
  have hmem (k : ℕ) (hk : k ∈ s) : m-k ∈ s := by
    obtain ⟨hk1,hk2,hc⟩ := mem_T_lt_m hm hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,coprime_sub_of_coprime hk2.le hc⟩
  rw [← sum_filter_add_sum_filter_not s (fun k => 2*k < m) f, sum_add_distrib]
  congr 1
  symm
  refine sum_nbij' (fun k => m-k) (fun k => m-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hmem k hk,by omega⟩
  · intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    have := two_mul_ne_of_coprime hm (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨hmem k hk,by omega⟩
  · exact fun k hk => Nat.sub_sub_self (mem_T_lt_m hm (mem_filter.mp hk).1).2.1.le
  exact fun k hk => Nat.sub_sub_self (mem_T_lt_m hm (mem_filter.mp hk).1).2.1.le

lemma peel {m e a : ℕ} (hm : 3 ≤ m) (ha : a ≤ e) (x : ZMod (m^e)) :
    (m : ZMod (m^e))^a*x = 0 ↔
      ZMod.castHom (pow_dvd_pow m (Nat.sub_le e a)) (ZMod (m^(e-a))) x = 0 := by
  let : NeZero (m^e) := ⟨pow_ne_zero _ (by omega)⟩
  have hm0 : m ≠ 0 := by omega
  let t := x.val
  have ht : (t : ZMod (m^e)) = x := ZMod.natCast_zmod_val x
  rw [← ht,map_natCast, ← Nat.cast_pow,← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have h : m^e = m^a*m^(e-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  rw [h,mul_dvd_mul_iff_left (pow_ne_zero _ hm0)]

lemma map_inv_cast {m e d k : ℕ} (hle : d ≤ e) (hk : k.Coprime m) :
    ZMod.castHom (pow_dvd_pow m hle) (ZMod (m^d)) ((k : ZMod (m^e))⁻¹) = (k : ZMod (m^d))⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have h := ZMod.mul_inv_of_unit _ (unit_at_power e (dvd_refl m) hk)
  have h' := congrArg (ZMod.castHom (pow_dvd_pow m hle) (ZMod (m^d))) h
  simpa only [map_mul,map_natCast,map_one] using h'

lemma lower_pair_sum {m e a : ℕ} (hm : 3 ≤ m) (ha : a ≤ e) (b : ℕ) :
    (m : ZMod (m^e))^a * (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^e))⁻¹ * (↑(m-k) : ZMod (m^e))⁻¹)^b) = 0 ↔
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-a)))⁻¹ * (↑(m-k) : ZMod (m^(e-a)))⁻¹)^b) = 0 := by
  rw [peel hm ha, map_sum]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨_,hlt,hcp⟩ := mem_T_lt_m hm (mem_filter.mp hk).1
  rw [map_pow,map_mul,map_inv_cast (Nat.sub_le e a) hcp,map_inv_cast (Nat.sub_le e a) (coprime_sub_of_coprime hlt.le hcp)]

lemma paired_first {m : ℕ} (hm : 3 ≤ m) (e : ℕ) :
    (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), (k : ZMod (m^e))⁻¹) =
    (m : ZMod (m^e)) * (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^e))⁻¹ * (↑(m-k) : ZMod (m^e))⁻¹)) := by
  rw [half_sum hm,mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨_,hlt,hc⟩ := mem_T_lt_m hm (mem_filter.mp hk).1
  rw [inv_pair (unit_at_power e (dvd_refl _) hc)
    (unit_at_power e (dvd_refl _) (coprime_sub_of_coprime hlt.le hc))]
  rw [Nat.cast_sub hlt.le, add_sub_cancel]

lemma paired_second {m : ℕ} (hm : 3 ≤ m) (e : ℕ) :
    (∑ k ∈ (Icc 1 m).filter (fun k => k.Coprime m), ((k : ZMod (m^e))⁻¹)^2) =
    (m : ZMod (m^e))^2 * (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^e))⁻¹ * (↑(m-k) : ZMod (m^e))⁻¹)^2) -
      2 * (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^e))⁻¹ * (↑(m-k) : ZMod (m^e))⁻¹)) := by
  rw [half_sum hm,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨_,hlt,hc⟩ := mem_T_lt_m hm (mem_filter.mp hk).1
  have h := inv_pair (unit_at_power e (dvd_refl _) hc)
    (unit_at_power e (dvd_refl _) (coprime_sub_of_coprime hlt.le hc))
  rw [Nat.cast_sub hlt.le, add_sub_cancel] at h
  rw [Nat.cast_sub hlt.le, ← mul_pow, ← h]
  ring

lemma first_iff {m e : ℕ} (hm : 3 ≤ m) (he : 1 ≤ e) :
    (m : ℤ)^e ∣ (H 1 m).num ↔
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-1)))⁻¹ * (↑(m-k) : ZMod (m^(e-1)))⁻¹)) = 0 := by
  have h := numerator_test e (dvd_refl m) 1
  rw [one_mul,Int.cast_one,one_mul,paired_first hm] at h
  have hl := lower_pair_sum hm he 1
  simp only [pow_one] at hl
  exact h.trans hl

lemma second_iff {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hx : (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^d))⁻¹ * (↑(m-k) : ZMod (m^d))⁻¹)) = 0) :
    (m : ℤ)^d ∣ (H 2 m).num ↔
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(d-2)))⁻¹ * (↑(m-k) : ZMod (m^(d-2)))⁻¹)^2) = 0 := by
  have hu := unit_at_power d (dvd_refl m) (den_H2_coprime m)
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,harmonic_cast d (dvd_refl m),
    hu.mul_right_eq_zero, paired_second hm, hx, mul_zero, sub_zero]
  exact lower_pair_sum hm hd 2

lemma paired_criterion {m e : ℕ} (hm : 3 ≤ m) (he : 5 ≤ e) :
    ((m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num) ↔
    ((∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-1)))⁻¹ * (↑(m-k) : ZMod (m^(e-1)))⁻¹)) = 0 →
     (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-3)))⁻¹ * (↑(m-k) : ZMod (m^(e-3)))⁻¹)^2) = 0) := by
  rw [first_iff hm (by omega : 1 ≤ e)]
  apply forall_congr'
  intro hx
  have h := second_iff hm (by omega : 2 ≤ e-1) hx
  rwa [show e-1-2 = e-3 by omega] at h

/-- The largest prime is exceptional. Test the second moment on the half system
at two fewer powers, subject to the simultaneous prime conditions. -/
def H1 : Prop :=
  ∀ m e p : ℕ, 3 ≤ m → 5 ≤ e →
    p ∈ m.primeFactors → 7 ≤ p → (∀ x ∈ m.primeFactors, x ≤ p) →
    (p : ℤ)^3 ∣ (H 1 p).num →
    (∀ x ∈ m.primeFactors, 7 ≤ x →
      (x : ℤ)^4 ∣ (∏ y ∈ m.primeFactors.erase x, ((y : ℤ)^3 - 1)) * (H 1 x).num) →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-1)))⁻¹ * (↑(m-k) : ZMod (m^(e-1)))⁻¹)) = 0 →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-3)))⁻¹ * (↑(m-k) : ZMod (m^(e-3)))⁻¹)^2) = 0

/-- The largest prime is ordinary but its cubic root congruent to 2 modulo 3
is exceptional. The other root is also a prime divisor of the modulus. -/
def H2 : Prop :=
  ∀ m e p s r : ℕ, 3 ≤ m → 5 ≤ e →
    p ∈ m.primeFactors → 7 ≤ p → (∀ x ∈ m.primeFactors, x ≤ p) →
    ¬(p : ℤ)^3 ∣ (H 1 p).num →
    s ∈ m.primeFactors → r ∈ m.primeFactors → s ≠ r → 7 ≤ s → 7 ≤ r →
    s % 3 = 2 → s+r+1 = p → p ∣ s^2+s+1 → p ∣ r^2+r+1 →
    (s : ℤ)^3 ∣ (H 1 s).num →
    (∀ x ∈ m.primeFactors, 7 ≤ x →
      (x : ℤ)^4 ∣ (∏ y ∈ m.primeFactors.erase x, ((y : ℤ)^3 - 1)) * (H 1 x).num) →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-1)))⁻¹ * (↑(m-k) : ZMod (m^(e-1)))⁻¹)) = 0 →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-3)))⁻¹ * (↑(m-k) : ZMod (m^(e-3)))⁻¹)^2) = 0

/-- In the ordinary case there are five distinct prime divisors. In particular
the modulus is larger than the largest prime raised to the power 7/2. -/
def H3 : Prop :=
  ∀ m e p s r u v : ℕ, 3 ≤ m → 5 ≤ e →
    p ∈ m.primeFactors → 7 ≤ p → (∀ x ∈ m.primeFactors, x ≤ p) →
    ¬(p : ℤ)^3 ∣ (H 1 p).num →
    s ∈ m.primeFactors → r ∈ m.primeFactors → s ≠ r → 7 ≤ s → 7 ≤ r →
    s % 3 = 2 → s+r+1 = p → p ∣ s^2+s+1 → p ∣ r^2+r+1 →
    ¬(s : ℤ)^3 ∣ (H 1 s).num →
    u ∈ m.primeFactors → v ∈ m.primeFactors → 2*s < u → u < v → v < p →
    u ≠ r → v ≠ r → s ∣ u-1 → s ∣ v-1 → p^7 < m^2 →
    (∀ x ∈ m.primeFactors, 7 ≤ x →
      (x : ℤ)^4 ∣ (∏ y ∈ m.primeFactors.erase x, ((y : ℤ)^3 - 1)) * (H 1 x).num) →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-1)))⁻¹ * (↑(m-k) : ZMod (m^(e-1)))⁻¹)) = 0 →
    (∑ k ∈ ((Icc 1 m).filter (fun k => k.Coprime m)).filter (fun k => 2*k < m),
      ((k : ZMod (m^(e-3)))⁻¹ * (↑(m-k) : ZMod (m^(e-3)))⁻¹)^2) = 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a290815_R1.H2 := by
  intro h1 h2 h3 m e hm he hd
  refine (paired_criterion hm he).mpr ?_ hd
  intro hzero
  have he' : 4 ≤ e := by omega
  obtain ⟨p,hp,hl,hmax⟩ := has_large_prime hm he' hd
  have hall (x : ℕ) (hx : x ∈ m.primeFactors) (hx7 : 7 ≤ x) := support_test hm he' hd hx hx7
  have hsq (x : ℕ) (hx : x ∈ m.primeFactors) (hx7 : 7 ≤ x) (hn : ¬(x : ℤ)^3 ∣ (H 1 x).num) :
      (x : ℤ)^2 ∣ ∏ y ∈ m.primeFactors.erase x, ((y : ℤ)^3-1) := by
    have hx' : Prime (x : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Nat.mem_primeFactors.mp hx).1)
    exact need_two hx' (hall x hx hx7) hn
  by_cases hwp : (p : ℤ)^3 ∣ (H 1 p).num
  · exact h1 m e p hm he hp hl hmax hwp hall hzero
  obtain ⟨s,hs,r,hr,hne,hls,hlr,hs2,hsum,hcs,hcr⟩ := top_pair hp hl hmax (hsq p hp hl hwp)
  by_cases hws : (s : ℤ)^3 ∣ (H 1 s).num
  · exact h2 m e p s r hm he hp hl hmax hwp hs hr hne hls hlr hs2 hsum hcs hcr hws hall hzero
  obtain ⟨u,hu,v,hv,hsu,huv,hvp,hur,hvr,hdu,hdv⟩ :=
    two_more hmax hs hr hne hls hs2 hsum hcs (hsq s hs hls hws)
  have hu2 := twice_below (Nat.mem_primeFactors.mp hu).1 (Nat.mem_primeFactors.mp hs).1 hls hsu hdu
  have hprod := five_product hp hs hr hu hv hne hsum hsu huv hvp hur hvr
  have hsize := size_bound hm hls hsum hcs hu2 huv hvp hprod
  exact h3 m e p s r u v hm he hp hl hmax hwp hs hr hne hls hlr hs2 hsum hcs hcr hws
    hu hv hu2 huv hvp hur hvr hdu hdv hsize hall hzero

end OMA.R_oeis_a290815_R1_H2_R2
