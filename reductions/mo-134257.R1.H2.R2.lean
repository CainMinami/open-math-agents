import OMAReductions.R_mo_134257_R1

-- Reduction mo-134257.R1.H2.R2 of step mo-134257.R1.H2
-- Credit: @Coglizer
-- Reduce to a finite search, nine families of integer polynomial
-- identities, and inequalities for individual prime powers. Only the
-- last hypothesis concerns unbounded prime powers. It is independent
-- of cross-divisibility and of any equality of supports.
-- The small-exponent exclusions use descents, residue classes and
-- order transfers. The period lemmas used in that argument are from
-- the merged reduction R1, with the source permalink below.

namespace OMA.R_mo_134257_R1_H2_R2

open OMA.S_mo_134257 (ppd)

/-- Bounded enumeration. Choose the side with the larger exponent first.
A prime no larger than 101 witnesses a disagreement. -/
def H1 : Prop := ∀ r c : ℕ, r.Prime → Odd r → r < 2^24 → 5 ≤ c → c ≤ 75 →
    r^c < 2^120 → ∀ p ∈ (r^c-1).primeFactors, Odd p →
    ∀ f : ℕ, 0 < f → f ≤ c → p^f < 2^120 → r ∣ p^f-1 →
    ∃ s : ℕ, s.Prime ∧ s ≤ 101 ∧ ∃ m : ℕ, 3 ≤ m ∧ m ≤ 10 ∧
      (s ∈ ppd (r^c) m ↔ s ∉ ppd (p^f) m)

/-- Nine families of integer polynomial identities. An entry (c,i,j)
represents c times X^i Y^j. The first eight entries of each row are
the multiplicities at indices 3 through 10. The remaining entries
are the coefficient bit bound, two explicit exponents and two pairs
of weights for expansions at (1,0) and (0,1). The prime support
sets and the two prime powers are absent from this hypothesis. -/
def H2 : Prop := ∀ t : ℕ, t ≤ 8 →
  let row : List ℕ := match t with
    | 0 => [14,14,6,14,4,7,4,6,225,6,4,51,7,0,1]
    | 1 => [6,6,2,6,2,4,2,2,234,2,1,54,2,0,8]
    | 2 => [7,7,3,7,2,4,2,3,218,2,1,47,2,21,7]
    | 3 => [8,8,4,8,3,6,3,4,286,3,2,58,3,0,8]
    | 4 => [9,9,4,9,3,6,3,4,277,4,2,52,3,27,5]
    | 5 => [11,11,5,11,3,6,4,5,272,5,3,52,4,0,8]
    | 6 => [10,11,5,10,3,6,4,5,276,5,3,48,4,31,5]
    | 7 => [12,11,5,12,3,6,4,5,256,5,3,52,5,0,8]
    | _ => [11,12,5,11,3,6,4,5,263,5,3,48,5,26,5]
  let region (i j : ℕ) : Prop := match t with
    | 0 => i+j ≤ 60
    | 1 => i+2*j ≤ 74 ∧ 2*i+3*j ≤ 122
    | 2 => 13*i+14*j ≤ 704 ∧ 21*i+31*j ≤ 1291
    | 3 => 29*i+39*j ≤ 1842
    | 4 => 11*i+12*j ≤ 648 ∧ 21*i+26*j ≤ 1302 ∧ 20*i+27*j ≤ 1306
    | 5 => 37*i+43*j ≤ 2205
    | 6 => 18*i+19*j ≤ 1043 ∧ 19*i+22*j ≤ 1139
    | 7 => 8*i+9*j ≤ 468
    | _ => 17*i+19*j ≤ 1015 ∧ 28*i+29*j ≤ 1580
  let w (m : ℕ) := row.getD (m-3) 0
  let D := row.getD 8 0
  let U := row.getD 9 0
  let V := row.getD 10 0
  let ky := row.getD 11 0
  let By := row.getD 12 0
  let kx := row.getD 13 0
  let Bx := row.getD 14 0
  let E (Q : List (ℤ×ℕ×ℕ)) (x y : ℤ) :=
      (Q.map (fun c : ℤ × ℕ × ℕ => c.1*x^c.2.1*y^c.2.2)).sum
  let F (m : ℕ) (x : ℤ) := (Polynomial.cyclotomic m ℤ).eval x
  ∃ L : List (List (ℤ×ℕ×ℕ)),
      ((∃ Q ∈ L, (E Q 0 1).natAbs = 1) ∨
        ∀ t : ℕ, t=23 ∨ t=47 ∨ t=59 → ∀ i j : ℕ, 0 < i → i < t → 0 < j → j < t →
          ∃ Q ∈ L, ¬ (t:ℤ) ∣ E Q i j) ∧
      ∀ Q ∈ L,
        (Q.map (fun c : ℤ × ℕ × ℕ => c.1.natAbs)).sum < 2^D ∧
        (∀ c ∈ Q, region c.2.1 c.2.2) ∧
        (∃ T : List (ℤ×ℕ×ℕ), (∀ c ∈ T, ky ≤ c.2.1+By*c.2.2) ∧
          ∀ x y : ℤ, E Q x y = E T (x-1) y) ∧
        (∃ T : List (ℤ×ℕ×ℕ), (∀ c ∈ T, kx ≤ c.2.1+Bx*c.2.2) ∧
          ∀ x y : ℤ, E Q x y = E T (y-1) x) ∧
        ∀ m ∈ Finset.Icc 3 10,
          ∃ T : ℕ → List (ℤ×ℕ×ℕ), ∀ x y : ℤ,
            E Q x y * ((y-x)^U * (x*y-1)^V) =
            ∑ i ∈ Finset.range (w m+1), (F m x)^i * (F m y)^(w m-i) * E (T i) x y

/-- Lower bounds on one-variable supports. This estimate uses neither
cross-divisibility nor equality of any sets of primes. At each order
use the larger of the two products of distinct order primes. This
version allows the smaller input to be prime as well. -/
def H3 : Prop := ∀ p r a b : ℕ, p.Prime → r.Prime → Odd p → Odd r →
    0 < a → 2 ≤ b → 5 ≤ max a b → 8 ≤ a+b → (min a b ≤ 2 → 7 ≤ max a b) →
    p^a < r^b → 2^120 ≤ r^b →
    let x := p^a
    let y := r^b
    let t : ℕ := if 6 ≤ b then 0
      else if b=2 then (if x^100 ≤ y^66 then 1 else 2)
      else if b=3 then (if x^100 ≤ y^74 then 3 else 4)
      else if b=4 then (if x^100 ≤ y^86 then 5 else 6)
      else if x^100 ≤ y^89 then 7 else 8
    let row : List ℕ := match t with
      | 0 => [14,14,6,14,4,7,4,6,225,6,4,51,7,0,1]
      | 1 => [6,6,2,6,2,4,2,2,234,2,1,54,2,0,8]
      | 2 => [7,7,3,7,2,4,2,3,218,2,1,47,2,21,7]
      | 3 => [8,8,4,8,3,6,3,4,286,3,2,58,3,0,8]
      | 4 => [9,9,4,9,3,6,3,4,277,4,2,52,3,27,5]
      | 5 => [11,11,5,11,3,6,4,5,272,5,3,52,4,0,8]
      | 6 => [10,11,5,10,3,6,4,5,276,5,3,48,4,31,5]
      | 7 => [12,11,5,12,3,6,4,5,256,5,3,52,5,0,8]
      | _ => [11,12,5,11,3,6,4,5,263,5,3,48,5,26,5]
    let region (i j : ℕ) : Prop := match t with
      | 0 => i+j ≤ 60
      | 1 => i+2*j ≤ 74 ∧ 2*i+3*j ≤ 122
      | 2 => 13*i+14*j ≤ 704 ∧ 21*i+31*j ≤ 1291
      | 3 => 29*i+39*j ≤ 1842
      | 4 => 11*i+12*j ≤ 648 ∧ 21*i+26*j ≤ 1302 ∧ 20*i+27*j ≤ 1306
      | 5 => 37*i+43*j ≤ 2205
      | 6 => 18*i+19*j ≤ 1043 ∧ 19*i+22*j ≤ 1139
      | 7 => 8*i+9*j ≤ 468
      | _ => 17*i+19*j ≤ 1015 ∧ 28*i+29*j ≤ 1580
    let w (m : ℕ) := row.getD (m-3) 0
    let D := row.getD 8 0
    let U := row.getD 9 0
    let V := row.getD 10 0
    let ky := row.getD 11 0
    let By := row.getD 12 0
    let kx := row.getD 13 0
    let Bx := row.getD 14 0
    let S (n m : ℕ) := (n^m-1).primeFactors.filter
      (fun q => ∀ i ∈ Finset.Ico 1 m, ¬ q ∣ n^i-1)
    let fx := sInf (Set.range (fun j : ℕ => kx-Bx*j+a*j))
    let fy := sInf (Set.range (fun j : ℕ => ky-By*j+b*j))
    ∀ i j : ℕ, region i j →
      (2^D*(x^i*y^j))*y^U*(x*y)^V ≤
      p^fx*r^fy*(∏ m ∈ Finset.Icc 3 10,
        (max (∏ s ∈ S x m, s) (∏ s ∈ S y m, s))^(w m))


/- Elementary exclusions for exponents. -/
open OMA.S_mo_134257

namespace MO134257Repunit

lemma ord_dvd {y s : ℕ} (hy : 1 < y) (k : ℕ) :
    s ∣ y ^ k - 1 ↔ orderOf (y : ZMod s) ∣ k := by
  have hk : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

lemma mem_pow {y s : ℕ} (hy : 1 < y) (hs : s.Prime) {m : ℕ}
    (ho : orderOf (y : ZMod s) = m) : s ∈ ppd y m := by
  refine ⟨hs, (ord_dvd hy _).mpr (ho ▸ dvd_refl _), ?_⟩
  intro i hi hlt hd
  exact hlt.not_ge (ho ▸ Nat.le_of_dvd hi ((ord_dvd hy _).mp hd))

lemma order_pow2 {s n : ℕ} [Fact s.Prime] {x : ZMod s} (hs : s ≠ 2)
    (hn : n = 2 ∨ n = 4) (he : x ^ n = -1) : orderOf x = 2*n := by
  have hne : (-1:ZMod s) ≠ 1 := by
    intro h
    have hc : ((2:ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h
    exact hs ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hc))
  have hd : orderOf x ∣ 2*n := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, he]
    norm_num
  have hnd : ¬ orderOf x ∣ n := by rw [orderOf_dvd_iff_pow_eq_one, he]; exact hne
  have hle : orderOf x ≤ 8 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  generalize orderOf x = d at *
  rcases hn with rfl | rfl <;> interval_cases d <;> norm_num at *

lemma transfer {s n q r b : ℕ} [Fact s.Prime] (hs : s ≠ 2) (hq : 1 < q)
    (hr : 1 < r ^ b) (hb : Odd b) (hn : n = 2 ∨ n = 4)
    (h : ppd q (2*n) = ppd (r ^ b) (2*n)) (he : (r : ZMod s)^n = -1) :
    (q : ZMod s)^n = -1 := by
  have ho : ((r^b : ℕ) : ZMod s)^n = -1 := by
    rw [Nat.cast_pow, pow_right_comm, he, hb.neg_one_pow]
  have hm := mem_pow hr Fact.out (order_pow2 hs hn ho)
  rw [← h] at hm
  have hg := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hq _).mp hm.2.1)
  have hne : (q : ZMod s)^n ≠ 1 := by
    intro hq'
    exact hm.2.2 n (by omega) (by omega) ((ord_dvd hq _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr hq'))
  rw [mul_comm, pow_mul] at hg
  exact (sq_eq_one_iff.mp hg).resolve_left hne

lemma odd_prime_divisor {p : ℕ} (hp : 1 < p) (op : Odd p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ p ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ := op
  obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd
    (show 2*k^2+2*k+1 ≠ 1 by nlinarith)
  refine ⟨s,hs,?_,?_⟩
  · intro he
    rw [he] at hd
    omega
  · rw [show (2*k+1)^2+1 = 2*(2*k^2+2*k+1) by ring]
    exact dvd_mul_of_dvd_right hd _

lemma three_odd {p b : ℕ} (hp : 1 < p) (op : Odd p) (hb : 0 < b)
    (h : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4) : Odd b := by
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hp op
  let : Fact s.Prime := ⟨hs⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
  have hp2 : (p : ZMod s)^2 = -1 := by linear_combination hd
  have hp4 : (p : ZMod s)^4 = 1 := by
    rw [show 4 = 2*2 by rfl, pow_mul, hp2]; norm_num
  have hp6 : ((p^3 : ℕ) : ZMod s)^2 = -1 := by
    rw [Nat.cast_pow, pow_right_comm, hp2]; norm_num
  have hm := mem_pow (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0)) hs
    (order_pow2 hs2 (Or.inl rfl) hp6)
  change s ∈ ppd (p^3) 4 at hm
  rw [h] at hm
  rcases Nat.even_or_odd b with ⟨k,hk⟩|hodd
  · exfalso
    apply hm.2.2 2 (by decide) (by decide)
    rw [ord_dvd (one_lt_pow₀ (by omega : 1 < p^2+p+1) hb.ne'), orderOf_dvd_iff_pow_eq_one]
    push_cast
    rw [hp2, show (-1:ZMod s) + p + 1 = p by ring, hk, ← two_mul,
      ← pow_mul, show 2*k*2 = 4*k by ring, pow_mul, hp4, one_pow]
  · exact hodd

lemma only_five_thirteen {n : ℕ} (hn : 0 < n)
    (h : ∀ s : ℕ, s.Prime → s ∣ n → s ∣ 65) : ∃ c d : ℕ, n = 5^c * 13^d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact ⟨0,0,by simp [he]⟩
    obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd he
    have hd' := h s hs hd
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
    have hlt : k < n := by rw [hk]; exact (lt_mul_iff_one_lt_left hkpos).mpr hs.one_lt
    obtain ⟨c,d,he'⟩ := ih k hlt hkpos (fun t ht hdt => h t ht (dvd_trans hdt
      (by rw [hk]; exact dvd_mul_left _ _)))
    rcases hs.dvd_mul.mp (show s ∣ 5*13 from hd') with h5|h13
    · have hs5 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 5)).mp h5
      exact ⟨c+1,d,by rw [hk, hs5, he']; ring⟩
    · have hs13 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 13)).mp h13
      exact ⟨c,d+1,by rw [hk, hs13, he']; ring⟩

lemma three_smooth {p b : ℕ} (hp : 1 < p) (op : Odd p) (hb : 0 < b)
    (h : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4) :
    ∃ c d : ℕ, (p+1)^2 + 1 = 5^c * 13^d := by
  apply only_five_thirteen (by positivity)
  intro s hs hd
  let : Fact s.Prime := ⟨hs⟩
  have hs2 : s ≠ 2 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := op
    rw [show (2*k+1+1)^2+1 = 2*(2*k^2 + 4*k + 2)+1 by ring] at hd
    omega
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  have he : ((p^2+p+1:ℕ) : ZMod s)^2 = -1 := by
    push_cast
    linear_combination ((p:ZMod s)^2+1) * hd
  have hq := transfer hs2 (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0))
    (one_lt_pow₀ (by omega : 1 < p^2+p+1) hb.ne') (three_odd hp op hb h) (Or.inl rfl) h he
  push_cast at hq
  have hl : 8 * (p : ZMod s) + 9 = 0 := by
    linear_combination hq - ((p : ZMod s)^4 - 2*p^3 + 2*p^2 - 4) * hd
  linear_combination 64 * hd - (8*(p:ZMod s)+7) * hl

lemma three_mod {p c d : ℕ} (hp : p.Prime) (op : Odd p)
    (hr : (p^2+p+1).Prime) (ht : (p+1)^2+1=5^c*13^d) :
    (c+d)%4 = 0 ∨ (c+d)%4 = 3 := by
  have h3 : p % 3 = 2 := by
    have h3p : p % 3 ≠ 0 := by
      intro hp0
      have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hp0)
      subst p
      have h17 : 17 ∣ 5^c*13^d := by rw [← ht]; decide
      have hs : Nat.Prime 17 := by decide
      exact (hs.dvd_mul.mp h17).elim (fun h => (by decide : ¬ 17 ∣ 5) (hs.dvd_of_dvd_pow h))
        (fun h => (by decide : ¬ 17 ∣ 13) (hs.dvd_of_dvd_pow h))
    have h3r : p % 3 ≠ 1 := by
      intro hp1
      have hd : 3 ∣ p^2+p+1 := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, Nat.add_mod (p^2) p, Nat.pow_mod, hp1])
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      nlinarith [hp.two_le]
    omega
  have hmod : 2^c % 3 = 1 := by
    have H := congrArg (· % 3) ht
    rw [Nat.add_mod, Nat.pow_mod, Nat.add_mod p 1, h3, Nat.mul_mod, Nat.pow_mod 5, Nat.pow_mod 13] at H
    norm_num at H
    exact H.symm
  have hev : Even c := by
    rcases Nat.even_or_odd c with h|⟨k,hk⟩
    · exact h
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hmod
    norm_num at hmod
  have h16 : ((13:ZMod 16) ^ (c+d)) = 1 ∨ ((13:ZMod 16) ^ (c+d)) = 5 := by
    have He : (5:ZMod 16)^c = 13^c := by
      obtain ⟨k,hk⟩ := hev
      rw [hk, ← two_mul, pow_mul, pow_mul, show (5:ZMod 16)^2 = 13^2 by decide]
    have ht' := congrArg (Nat.cast : ℕ → ZMod 16) ht
    push_cast at ht'
    rw [He, ← pow_add] at ht'
    rw [← ht']
    obtain ⟨k,hk⟩ := op
    rw [hk]
    push_cast
    exact (by decide : ∀ z : ZMod 16, (2*z+1+1)^2+1=1 ∨ (2*z+1+1)^2+1=5) k
  have hq : (13 : ZMod 16)^(c+d) = 13^((c+d)%4) := by
    conv => lhs; rw [← Nat.mod_add_div (c+d) 4, pow_add, pow_mul, show (13:ZMod 16)^4=1 by decide,
      one_pow, mul_one]
  rw [hq] at h16
  have hle : (c+d)%4 < 4 := Nat.mod_lt _ (by decide)
  generalize (c+d)%4 = m at *
  interval_cases m <;> revert h16 <;> decide

lemma three_candidates {s : ℕ} (hs : s.Prime) (hs2 : s ≠ 2)
    {x : ZMod s} (h : (x^3)^4 = -1) (hr : (x^2+x+1)^4 = -1) :
    s = 97 ∨ s = 193 := by
  have hd : s ∣ 748840 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination
      (80528 - 991078*x - 2532804*x^2 - 3651864*x^3 - 3391168*x^4 - 2192109*x^5
        - 891092*x^6 - 211653*x^7)*h +
      (334156 - 172773*x - 58832*x^2 + 134213*x^3 - 70980*x^4 + 5701*x^5 -
        14352*x^6 + 65051*x^7 - 30716*x^8 - 102341*x^9 + 44480*x^10 + 211653*x^11)*hr
  change s ∣ 2^3 * (5 * (97 * 193)) at hd
  rcases hs.dvd_mul.mp hd with h2|h'
  · exact (hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h2))).elim
  rcases hs.dvd_mul.mp h' with h5|h''
  · have hs5 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 5)).mp h5
    subst s
    exact ((by decide : ∀ w : ZMod 5, w^4 ≠ -1) _ hr).elim
  exact (hs.dvd_mul.mp h'').imp
    (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 97)).mp
    (Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 193)).mp

lemma three_test {s p c d : ℕ} {j : ℕ} {x : ZMod s}
    (H : ((p:ZMod s)^3)^4 = -1)
    (R : ((p:ZMod s)^2+p+1)^4 = -1)
    (ht : (p+1)^2+1=5^c*13^d) (hc : (c+d)%4 = 0 ∨ (c+d)%4 = 3)
    (hx5 : (5:ZMod s)^j = x) (hx13 : (13:ZMod s)^j = x) (hx4 : x^4=1)
    (hcheck : ∀ z : ZMod s, (z^3)^4 = -1 → (z^2+z+1)^4 = -1 →
      ((z+1)^2+1)^j ≠ 1 ∧ ((z+1)^2+1)^j ≠ x^3) : False := by
  have he' := congrArg (Nat.cast : ℕ → ZMod s) ht
  push_cast at he'
  have he : (((p:ZMod s)+1)^2+1)^j = x^((c+d)%4) := by
    rw [he', mul_pow, pow_right_comm _ c, pow_right_comm _ d, hx5, hx13, ← pow_add]
    conv => lhs; rw [← Nat.mod_add_div (c+d) 4, pow_add, pow_mul, hx4, one_pow, mul_one]
  obtain ⟨h1,h3⟩ := hcheck _ H R
  rcases hc with h|h
  · rw [h,pow_zero] at he
    exact h1 he
  · rw [h] at he
    exact h3 he

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem rep_three {p b : ℕ} (hp : p.Prime) (op : Odd p) (hr : (p^2+p+1).Prime)
    (hb : 0 < b) (h4 : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4)
    (h8 : ppd (p^3) 8 = ppd ((p^2+p+1)^b) 8) : False := by
  obtain ⟨c,d,ht⟩ := three_smooth hp.one_lt op hb h4
  have hc := three_mod hp op hr ht
  have hor : Odd (p^2+p+1) := (op.pow.add_odd op).add_odd (by decide)
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hr.one_lt (by decide : (2:ℕ) ≠ 0)) hor.pow
  have he : ((p^2+p+1 : ℕ) : ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hd
  have hq : ((p^3:ℕ) : ZMod s)^4 = -1 := by
    let : Fact s.Prime := ⟨hs⟩
    exact transfer hs2 (one_lt_pow₀ hp.one_lt (by decide : (3:ℕ) ≠ 0))
      (one_lt_pow₀ hr.one_lt hb.ne') (three_odd hp.one_lt op hb h4) (Or.inr rfl) h8 he
  push_cast at hq he
  rcases three_candidates hs hs2 hq he with rfl|rfl
  · exact three_test (j:=24) (x:=22) hq he ht hc (by decide) (by decide) (by decide) (by decide)
  · exact three_test (j:=48) (x:=112) hq he ht hc (by decide) (by decide) (by decide) (by decide)

lemma sixth_prime {p : ℕ} (hp : 3 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ∣ p^2-p+1 := by
  have hsq : p ≤ p^2 := by nlinarith
  let t := p^2-p+1
  have hgt : 3 < t := by
    dsimp [t]
    have : p+6 ≤ p^2 := by nlinarith
    omega
  have h2 (s : ℕ) (hd : s ∣ t) : s ≠ 2 := by
    rintro rfl
    dsimp [t] at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hd
    exact (by decide : ∀ x : ZMod 2, x^2-x+1 ≠ 0) _ hd
  by_cases hd : 3 ∣ t
  · obtain ⟨k,hk⟩ := hd
    obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hdt : s ∣ t := hk.symm ▸ dvd_mul_of_dvd_right hds 3
    refine ⟨s,hs,h2 _ hdt,?_,hdt⟩
    rintro rfl
    have h9 : 9 ∣ t := by rw [hk]; exact Nat.mul_dvd_mul (dvd_refl 3) hds
    dsimp [t] at h9
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at h9
    exact (by decide : ∀ x : ZMod 9, x^2-x+1 ≠ 0) _ h9
  · obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    exact ⟨s,hs,h2 _ hds,fun h => hd (h ▸ hds), hds⟩

lemma rep_six {p r a b : ℕ} (hp : 3 ≤ p) (hr : 1 < r) (hb : 0 < b)
    (ha : ¬ 2 ∣ a) (ha' : ¬ 3 ∣ a) (hh : p^a+r=p*r+1) :
    ppd (p^a) 6 ≠ ppd (r^b) 6 := by
  obtain ⟨s,hs,hs2,hs3,hd⟩ := sixth_prime hp
  let : Fact s.Prime := ⟨hs⟩
  have hsq : p ≤ p^2 := by nlinarith
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hd
  have h3 : (p : ZMod s)^3 = -1 := by linear_combination ((p:ZMod s)+1)*hd
  have h6 : (p : ZMod s)^6 = 1 := by rw [show 6 = 3*2 by rfl, pow_mul, h3]; norm_num
  have h2ne : (p : ZMod s)^2 ≠ 1 := by
    intro he
    have h2 : (p : ZMod s) = 2 := by linear_combination he - hd
    have h0 : ((3:ℕ):ZMod s) = 0 := by
      push_cast
      linear_combination he - ((p:ZMod s)+2)*h2
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h3ne : (p : ZMod s)^3 ≠ 1 := by
    intro he
    have h0 : ((2:ℕ):ZMod s) = 0 := by push_cast; linear_combination h3 - he
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have ho : orderOf (p : ZMod s) = 6 := by
    have hd6 := orderOf_dvd_iff_pow_eq_one.mpr h6
    rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one] at h2ne h3ne
    have hle := Nat.le_of_dvd (by decide) hd6
    generalize orderOf (p : ZMod s) = d at hd6 h2ne h3ne hle ⊢
    interval_cases d <;> norm_num at *
  have hcop : (orderOf (p : ZMod s)).Coprime a := by
    rw [ho, show 6 = 2*3 by rfl, Nat.coprime_mul_iff_left]
    exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr ha, Nat.prime_three.coprime_iff_not_dvd.mpr ha'⟩
  have hpord : orderOf ((p^a:ℕ) : ZMod s) = 6 := by rw [Nat.cast_pow, hcop.orderOf_pow, ho]
  have hm := mem_pow (one_lt_pow₀ (by omega : 1 < p) (by omega : a ≠ 0)) hs hpord
  have hh' := congrArg (Nat.cast : ℕ → ZMod s) hh
  push_cast at hh'
  have hn : (p : ZMod s)-1 ≠ 0 := by
    intro he
    exact h2ne (by rw [sub_eq_zero.mp he, one_pow])
  have hrc : (r : ZMod s)^3 = 1 := by
    rw [← pow_mod_orderOf, ho] at hh'
    rcases show a%6 = 1 ∨ a%6 = 5 by omega with h|h
    · have hr1 : (r:ZMod s) = 1 := by
        apply mul_left_cancel₀ hn
        rw [h, pow_one] at hh'
        linear_combination -hh'
      rw [hr1,one_pow]
    · have hr2 : (r:ZMod s) = (p:ZMod s)^2 := by
        apply mul_left_cancel₀ hn
        rw [h] at hh'
        linear_combination -hh' + ((p:ZMod s)^2-1)*h3
      rw [hr2, pow_right_comm, h3]; norm_num
  intro heq
  rw [heq] at hm
  apply hm.2.2 3 (by decide) (by decide)
  rw [ord_dvd (one_lt_pow₀ hr hb.ne'), orderOf_dvd_iff_pow_eq_one, Nat.cast_pow,
    pow_right_comm, hrc, one_pow]

/-- No prime repunit r = (p^a - 1) / (p - 1) can be a partner base,
for any positive power of r. -/
theorem prime_repunit {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (ho : Odd r) (hb : 0 < b) (hh : p^a+r=p*r+1) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  intro he
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := op; omega
  have hx : p^a-1=(p-1)*r := by rw [Nat.sub_mul,one_mul]; omega
  have h2 : ¬ 2 ∣ a := by
    intro h
    have hd := Nat.pow_sub_one_dvd_pow_sub_one p h
    rw [hx,show p^2-1=(p-1)*(p+1) by
      rw [Nat.sub_mul,one_mul,show p*(p+1)=p^2+p by ring]; omega] at hd
    have h2 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hh2 := (hr.eq_one_or_self_of_dvd _ h2).resolve_left (by omega)
    obtain ⟨j,hj⟩ := op
    obtain ⟨k,hk⟩ := ho
    omega
  by_cases h3 : 3 ∣ a
  · have hd := Nat.pow_sub_one_dvd_pow_sub_one p h3
    have heq : p^3-1=(p-1)*(p^2+p+1) := by
      rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]
      omega
    rw [hx,heq] at hd
    have h3d := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hr3 := (hr.eq_one_or_self_of_dvd _ h3d).resolve_left (by omega)
    subst r
    have hq : p^a=p^3 := by nlinarith
    rw [hq] at he
    exact rep_three hp op hr hb (he 4 (by decide)) (he 8 (by decide))
  · exact rep_six hp3 hr.one_lt hb h2 h3 hh (he 6 (by decide))

end MO134257Repunit

namespace MO134257Prime
open OMA.S_mo_134257 (ppd)
open MO134257Repunit

lemma descend {x k C z : ℕ} (hlt : k < x) (hk : 0 < k) (hz : z ≤ 1) (hc : 1 < C)
    (h : x^2+k^2 = C*(x*k+1)+z) (hg : x.Coprime k) : False := by
  induction x using Nat.strong_induction_on generalizing k with
  | h x ih =>
    have hck : x ≤ C*k := by
      by_contra! hf
      have hce : C ≤ C*k := Nat.le_mul_of_pos_right _ hk
      nlinarith [Nat.mul_le_mul_left x (show C*k+1 ≤ x by omega)]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hck
    have hgt : k.Coprime t := by
      rw [Nat.coprime_comm]
      exact (Nat.coprime_iff_gcd_eq_one.mpr (by
        have hd : Nat.gcd t k ∣ x := by
          have hu : Nat.gcd t k ∣ x+t := by
            rw [← ht]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
          exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left t k)).mpr hu
        exact Nat.eq_one_of_dvd_one (by
          rw [← hg.gcd_eq_one]
          exact Nat.dvd_gcd hd (Nat.gcd_dvd_right t k))))
    have h1 : k^2=x*t+C+z := by nlinarith [congrArg (fun j : ℕ => x*j) ht]
    have ht0 : 0 < t := by
      by_contra! hf
      rw [show t=0 by omega] at hgt
      simp at hgt
      nlinarith
    have htlt : t < k := by
      by_contra! hg'
      nlinarith [Nat.mul_le_mul hlt.le hg']
    exact ih k hlt htlt ht0 (by nlinarith [congrArg (fun j : ℕ => t*j) ht]) hgt

private lemma small_factor {x k z : ℕ} (hx : x.Prime) (hk : 0 < k) (hl : x*k+1 ≤ x^2)
    (hz : z ≤ 1) (hd : x*k+1 ∣ x^4+1-z*x^2) : False := by
  have hx1 := hx.one_lt
  have hlt : k < x := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left x hh]
  have hle : z*x^2 ≤ x^4+1 := by
    nlinarith [Nat.mul_le_mul_right (x^2) hz, show x^2 ≤ x^4 from
      Nat.pow_le_pow_right hx.pos (by decide)]
  have hv : x*k+1 ∣ x^2+k^2-z := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hle] at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show z ≤ x^2+k^2 by nlinarith)]
    have hh := (ZMod.natCast_eq_zero_iff (x*k+1) (x*k+1)).mpr dvd_rfl
    push_cast at *
    linear_combination (k:ZMod (x*k+1))^2 * hd -
      (x*k-1)*(x^2-z)*hh
  obtain ⟨C,hC⟩ := hv
  have he : x^2+k^2=C*(x*k+1)+z := by
    rw [Nat.mul_comm C]; have : z ≤ x^2+k^2 := by nlinarith
    omega
  have hc : 1 < C := by
    by_contra! hf
    nlinarith [Nat.mul_le_mul_right (x*k+1) hf]
  exact descend hlt hk hz hc he (hx.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hk hlt))

theorem quartic {x p z : ℕ} (hx : x.Prime) (hp : 1 < p) (hz : z ≤ 1)
    (hd : x ∣ p-1) (hv : p ∣ x^4+1-z*x^2) : p = x^4+1-z*x^2 := by
  have hx1 := hx.one_lt
  have hle : z*x^2 ≤ x^4 := by
    nlinarith [Nat.mul_le_mul_right (x^2) hz, show x^2 ≤ x^4 from
      Nat.pow_le_pow_right hx.pos (by decide)]
  obtain ⟨t,ht⟩ := hv
  let : Fact x.Prime := ⟨hx⟩
  have he : (p:ZMod x)=1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' hp.le]
    exact hd
  have he' : x ∣ t-1 := by
    have hx0 := (ZMod.natCast_eq_zero_iff x x).mpr dvd_rfl
    have hh := congrArg (Nat.cast : ℕ → ZMod x) ht
    rw [Nat.cast_sub (by omega)] at hh
    push_cast at hh
    rw [he,hx0] at hh
    norm_num at hh
    have htpos : 0 < t := by
      by_contra! hf
      rw [show t=0 by omega,mul_zero] at ht
      omega
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub htpos,Nat.cast_one,← hh,sub_self]
  by_cases h : t=1
  · rw [ht,h,mul_one]
  exfalso
  have h1 : 1 < t := by
    by_contra! hf
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hs : p ≤ x^2 ∨ t ≤ x^2 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul hh.1 hh.2
    have : x^2 > 0 := by positivity
    nlinarith [show p*t ≤ x^4+1 by omega]
  rcases hs with h|h
  · obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ x : k ∣ p-1) (by omega)
    have hpk : p=x*k+1 := by omega
    exact small_factor hx hk0 (by omega) hz (by rw [← hpk,ht]; exact dvd_mul_right _ _)
  · obtain ⟨k,hk⟩ := he'
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ x : k ∣ t-1) (by omega)
    have htk : t=x*k+1 := by omega
    exact small_factor hx hk0 (by omega) hz (by rw [← htk,ht]; exact dvd_mul_left _ _)

lemma bezout {s : ℕ} [Fact s.Prime] {x : ZMod s}
    (hs : s ≠ 2) (hx : x^4 = -1) (hh : (x^2+x+1)^4 = -1) : False := by
  have hv : ((8:ℕ):ZMod s)=0 := by
    push_cast
    linear_combination (4-3*x+3*x^3)*hh -
      (10*x+28*x^2+40*x^3+40*x^4+27*x^5+12*x^6+3*x^7)*hx
  have h2 := (Fact.out : s.Prime).dvd_of_dvd_pow
    (show s ∣ 2^3 from (ZMod.natCast_eq_zero_iff _ _).mp hv)
  exact hs ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

private lemma at_four {x p : ℕ} (hx : 1 < x) (ox : Odd x) (hp : 1 < p)
    (he : p=x^2+x+1 ∨ p+x=x^2+1) :
    ∃ s : ℕ, s ∈ ppd p 4 ∧ (x:ZMod s)^2 = -1 := by
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hx ox
  let : Fact s.Prime := ⟨hs⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
  have hx2 : (x:ZMod s)^2 = -1 := by linear_combination hd
  refine ⟨s,mem_pow hp hs (order_pow2 hs2 (Or.inl rfl) ?_),hx2⟩
  rcases he with h|h
  · rw [h]; push_cast
    rw [hx2,show (-1:ZMod s)+x+1=x by ring,hx2]
  · have hz := congrArg (Nat.cast : ℕ → ZMod s) h
    push_cast at hz
    have ht : (p:ZMod s)= -x := by linear_combination hz+hd
    rw [ht,neg_sq,hx2]

theorem quadratic_partner {x p b : ℕ} (hx : 1 < x) (ox : Odd x) (hp : 1 < p)
    (hb : 0 < b) (he : p=x^2+x+1 ∨ p+x=x^2+1)
    (h4 : ppd p 4 = ppd (x^b) 4) (h8 : ppd p 8 = ppd (x^b) 8) : False := by
  have ho : Odd b := by
    obtain ⟨s,hm,hx2⟩ := at_four hx ox hp he
    rw [h4] at hm
    rcases Nat.even_or_odd b with ⟨k,hk⟩|hodd
    · exfalso
      apply hm.2.2 2 (by decide) (by decide)
      rw [ord_dvd (one_lt_pow₀ hx hb.ne'), orderOf_dvd_iff_pow_eq_one]
      rw [Nat.cast_pow,pow_right_comm,hx2,hk,← two_mul,pow_mul, neg_sq,one_pow,one_pow]
    · exact hodd
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hx (by decide : (2:ℕ)≠0)) ox.pow
  let : Fact s.Prime := ⟨hs⟩
  have hx4 : (x:ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl,pow_mul]
    linear_combination hd
  have hv := transfer hs2 hp (one_lt_pow₀ hx hb.ne') ho (Or.inr rfl) h8 hx4
  rcases he with h|h
  · rw [h] at hv
    push_cast at hv
    exact bezout hs2 hx4 hv
  · have hz := congrArg (Nat.cast : ℕ → ZMod s) h
    push_cast at hz
    have ht : (p:ZMod s)=(-x)^2+(-x)+1 := by linear_combination hz
    rw [ht] at hv
    exact bezout hs2 (by rw [show (-(x:ZMod s))^4 = x^4 by ring, hx4]) hv

private lemma quadratic {r p n : ℕ} (hr : r.Prime) (hp : 1 < p)
    (hd : r ∣ p-1) (hn : 1 < n) (hn' : n ≤ r^2+r+1) (hnr : r ∣ n-1)
    (hv : p ∣ n) : p=n := by
  have hr1 := hr.one_lt
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd
  have he : (p:ZMod r)=1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' hp.le]
    exact hd
  obtain ⟨t,ht⟩ := hv
  have htr : (t:ZMod r) = 1 := by
    have h : (n:ZMod r)=1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
        Nat.modEq_iff_dvd' hn.le]
      exact hnr
    rw [ht,Nat.cast_mul,he,one_mul] at h
    exact h
  have ht1 : 1 ≤ t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have ht' : r ∣ t-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ht1, Nat.cast_one,htr,sub_self]
  by_cases h : t=1
  · rw [ht,h,mul_one]
  have hle := Nat.le_of_dvd (by omega : 0 < t-1) ht'
  nlinarith [Nat.mul_le_mul (show r+1 ≤ p by omega) (show r+1 ≤ t by omega)]

private lemma no_even {p r : ℕ} (op : Odd p) (orr : Odd r) {j : ℕ} (he : p=r^j+1) :
    False := by
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := orr.pow (n:=j)
  omega

theorem not_eight_twelve {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hb : 0 < b) (hd : r ∣ p-1)
    (h4 : ppd p 4 = ppd (r^b) 4) (h8 : ppd p 8 = ppd (r^b) 8) :
    ¬ p ∣ r^8-1 ∧ ¬ p ∣ r^12-1 := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hd
  have h1 := Nat.not_dvd_of_pos_of_lt (by omega : 0 < r-1) (by omega : r-1 < p)
  have h2 : ¬ p ∣ r+1 := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h3 : ¬ p ∣ r^2+r+1 := by
    intro h
    have he := quadratic hr hp1 hd (by nlinarith : 1 < r^2+r+1) le_rfl
      (by rw [Nat.add_sub_cancel]; exact dvd_add (dvd_pow_self _ (by decide)) dvd_rfl) h
    exact quadratic_partner hr1 orr hp1 hb (.inl he) h4 h8
  have h4' : ¬ p ∣ r^2+1 := by
    intro h
    have he := quadratic hr hp1 hd (by nlinarith : 1 < r^2+1) (by omega)
      (by rw [Nat.add_sub_cancel]; exact dvd_pow_self _ (by decide)) h
    exact no_even op orr he
  have h6 : ¬ p ∣ r^2+1-r := by
    intro h
    have hle : r < r^2 := by nlinarith
    have he := quadratic hr hp1 hd (by omega : 1 < r^2+1-r) (by omega)
      (by rw [show r^2+1-r-1=r^2-r by omega]; exact Nat.dvd_sub (dvd_pow_self _ (by decide)) dvd_rfl) h
    exact quadratic_partner hr1 orr hp1 hb (.inr (by omega)) h4 h8
  have h8' : ¬ p ∣ r^4+1 := by
    intro h
    have he := quartic hr hp1 (z:=0) (by decide) hd (by simpa using h)
    simp only [zero_mul,Nat.sub_zero] at he
    exact no_even op orr he
  have h12 : ¬ p ∣ r^4+1-r^2 := by
    intro h
    have he := quartic hr hp1 (z:=1) (by decide) hd (by simpa using h)
    have he' : p+r^2=(r^2)^2+1 := by
      have hle : r^2 ≤ r^4 := Nat.pow_le_pow_right hr.pos (by decide)
      rw [← pow_mul,show 2*2=4 by rfl]; rw [one_mul] at he; omega
    have hh := one_lt_pow₀ hr1 (by decide : (2:ℕ) ≠ 0)
    rcases Nat.even_or_odd b with ⟨k,hk⟩|ho
    · rw [hk,← two_mul,pow_mul] at h4 h8
      exact quadratic_partner hh orr.pow hp1 (by omega : 0<k) (.inr he') h4 h8
    obtain ⟨s,hm,hx⟩ := at_four hh orr.pow hp1 (.inr he')
    have hs := hm.1
    let : Fact s.Prime := ⟨hs⟩
    rw [h4] at hm
    have hq := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd (one_lt_pow₀ hr1 hb.ne') _).mp hm.2.1)
    rw [Nat.cast_pow, pow_right_comm, show 4=2*2 by rfl, pow_mul, ← Nat.cast_pow, hx, ho.neg_one_pow] at hq
    have ht : ((2:ℕ):ZMod s) = 0 := by push_cast; linear_combination -hq
    have he2 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ht)
    subst s
    have hp2 : (p:ZMod 2)=1 := by
      obtain ⟨u,hu⟩ := op
      rw [hu]; push_cast at ht ⊢; rw [ht,zero_mul,zero_add]
    rw [← h4] at hm
    exact hm.2.2 1 (by decide) (by decide) ((ord_dvd hp1 _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_one,hp2])))
  have ht : r^2+1-r+r=r^2+1 := Nat.sub_add_cancel (by nlinarith)
  have hz : r^4+1-r^2+r^2=r^4+1 := Nat.sub_add_cancel
    (by have : r^2 ≤ r^4 := Nat.pow_le_pow_right hr.pos (by decide); omega)
  constructor
  · rw [show r^8-1=(r-1)*(r+1)*(r^2+1)*(r^4+1) by
          apply Nat.sub_eq_of_eq_add
          nlinarith [congrArg (fun z : ℕ => z*(r+1)*(r^2+1)*(r^4+1)) (Nat.sub_add_cancel hr1.le)]]
    simp only [hp.dvd_mul,h1,h2,h4',h8',or_self,not_false_eq_true]
  · have hv : r^12-1=(r-1)*(r+1)*(r^2+1)*(r^2+r+1)*(r^2+1-r)*(r^4+1-r^2) := by
      have hq : (r^2+r+1)*(r^2+1-r)=r^4+r^2+1 := by
        nlinarith [congrArg (fun w : ℕ => (r^2+r+1)*w) ht]
      have ht' : (r^4+r^2+1)*(r^4+1-r^2)=r^8+r^4+1 := by
        nlinarith [congrArg (fun w : ℕ => (r^4+r^2+1)*w) hz]
      rw [Nat.mul_assoc _ (r^2+r+1),hq,Nat.mul_assoc _ (r^4+r^2+1),ht']
      apply Nat.sub_eq_of_eq_add
      nlinarith [congrArg (fun z : ℕ => z*(r+1)*(r^2+1)*(r^8+r^4+1)) (Nat.sub_add_cancel hr1.le)]
    rw [hv]
    simp only [hp.dvd_mul,h1,h2,h3,h4',h6,h12,or_self,not_false_eq_true]

end MO134257Prime

namespace MO134257Fibonacci

private lemma consecutive (m : ℤ) : m*(m+1)=0 ∨ 2 ≤ m*(m+1) := by
  by_cases hp : 1 ≤ m
  · right; nlinarith
  by_cases hn : m ≤ -2
  · right; nlinarith
  rcases show m = -1 ∨ m = 0 by omega with h|h <;> left <;> rw [h] <;> norm_num

private lemma parameter {x y A T : ℤ} (hx : 0 < x) (hy : 0 < y)
    (ha : A=1 ∨ A= -1)
    (he : x^2+y^2+A*(x-y)+1=T*(x*y+1)) : 3 ≤ T := by
  have hm : (x-y)*(x-y+A)=0 ∨ 2 ≤ (x-y)*(x-y+A) := by
    rcases ha with h|h
    · rw [h]; exact consecutive (x-y)
    · rw [h,show (x-y)*(x-y + -1)=(y-x)*(y-x+1) by ring]
      exact consecutive (y-x)
  by_contra! h
  have hp : 0 < x*y := mul_pos hx hy
  by_cases ht : T = 2
  · rw [ht] at he
    rcases hm with h'|h' <;> nlinarith
  have hle := mul_le_mul_of_nonneg_right (show T ≤ 1 by omega)
    (show 0 ≤ x*y+1 by omega)
  rcases hm with h'|h' <;> nlinarith

private lemma jump {x y A T : ℤ} (hy : 0 < y) (hxy : y < x)
    (ha : A=1 ∨ A= -1) (ht : 3 ≤ T)
    (he : x^2+y^2+A*(x-y)+1=T*(x*y+1)) :
    let z := T*y-A-x
    0 ≤ z ∧ z < y ∧ y^2+z^2+(-A)*(y-z)+1=T*(y*z+1) := by
  let z := T*y-A-x
  have hsum : x+z = T*y-A := by dsimp [z]; ring
  have hprod : x*z = y^2-A*y+1-T := by dsimp [z]; linear_combination -he
  have hl : 0 < (x+1)*(z+1) := by
    have hf : (x+1)*(z+1) = y*(y-A)+(2-A)+T*(y-1) := by
      linear_combination hprod + hsum
    rw [hf]
    have h1 := mul_nonneg hy.le (show 0 ≤ y-A by omega)
    have h2 := mul_nonneg (by omega : 0 ≤ T) (show 0 ≤ y-1 by omega)
    omega
  have hu : 0 < (x-y)*(y-z) := by
    have hf : (x-y)*(y-z) = (T-2)*y^2+T-1 := by
      linear_combination y*hsum - hprod
    rw [hf]
    have h1 := mul_nonneg (show 0 ≤ T-2 by omega) (sq_nonneg y)
    omega
  have hz0 := pos_of_mul_pos_right hl (by omega : 0 ≤ x+1)
  have hz1 := pos_of_mul_pos_right hu (by omega : 0 ≤ x-y)
  refine ⟨by change 0 ≤ z; omega,by change z < y; omega,?_⟩
  linear_combination he

/-- Choose the sign of the terminal parameter to keep the original
coefficient A. Its size is bounded by the smaller coordinate. -/
private lemma terminal {x A T : ℤ} {y : ℕ} (hy : 0 < y) (hxy : (y:ℤ) < x)
    (ha : A=1 ∨ A= -1) (ht : 3 ≤ T)
    (he : x^2+(y:ℤ)^2+A*(x-y)+1=T*(x*y+1)) :
    ∃ t : ℤ, -(y:ℤ) < t ∧ t ≤ y ∧ t^2-A*t+1=T := by
  induction y using Nat.strong_induction_on generalizing x A with
  | h y ih =>
    let z := T*y-A-x
    obtain ⟨hz0,hz1,hnew⟩ := jump (by omega) hxy ha ht he
    change 0 ≤ z at hz0
    change z < y at hz1
    change (y:ℤ)^2+z^2+(-A)*(y-z)+1=T*(y*z+1) at hnew
    by_cases heq : z=0
    · refine ⟨y,by omega,le_rfl,?_⟩
      rw [heq] at hnew
      linear_combination hnew
    have hnew' : (y:ℤ)^2+(z.toNat:ℤ)^2+(-A)*(y-z.toNat)+1=T*(y*z.toNat+1) := by
      rw [Int.toNat_of_nonneg hz0]
      exact hnew
    obtain ⟨t,ht0,ht1,hte⟩ := ih z.toNat (by omega) (by omega) (x:=(y:ℤ))
      (A:= -A) (by omega) (by omega) hnew'
    exact ⟨-t,by omega,by omega,by linear_combination hte⟩

private lemma ordered {r h k : ℕ} (hr : r.Prime) (hor : Odd r)
    (hh : 0 < h) (hhk : h ≤ k) (A : ℤ) (ha : A=1 ∨ A= -1)
    (he : ((r:ℤ)*h+1)*(r*k+1)=r^4+A*r^3+r^2+A*r+1) :
    A=1 ∧ r=5 ∧ h=2 ∧ k=14 := by
  have hr0 : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hh0 : 0 < (h:ℤ) := by omega
  let T : ℤ := (r:ℤ)^2+A*r+1-h*k
  have hs : (h:ℤ)+k-A = (r:ℤ)*T := by
    apply mul_left_cancel₀ hr0.ne'
    dsimp [T]
    linear_combination he
  have heq : (r:ℤ)^2+(h:ℤ)^2+A*(r-h)+1=T*(r*h+1) := by
    have hT : T = (r:ℤ)^2+A*r+1-h*k := rfl
    linear_combination (h:ℤ)*hs - hT
  have ht := parameter hr0 hh0 ha heq
  have hlt : (h:ℤ) < r := by
    have hdiff : ((h:ℤ)-r)*((k:ℤ)-r) = (2-T)*(r:ℤ)^2+1-T := by
      have hT : T = (r:ℤ)^2+A*r+1-h*k := rfl
      linear_combination hT - (r:ℤ)*hs
    have hneg := mul_nonpos_of_nonpos_of_nonneg (show 2-T ≤ 0 by omega) (sq_nonneg (r:ℤ))
    by_contra! hcontr
    have hpos := mul_nonneg (show 0 ≤ (h:ℤ)-r by omega) (show 0 ≤ (k:ℤ)-r by omega)
    omega
  have h2 : 2*(h:ℤ) < r := by
    have hz := (jump hh0 hlt ha ht heq).2.1
    have := mul_le_mul_of_nonneg_right ht hh0.le
    obtain ⟨u,hu⟩ := hor
    omega
  obtain ⟨t,ht0,ht1,ht2⟩ := terminal hh hlt ha ht heq
  have hd : (r:ℤ) ∣ ((h:ℤ)-t)*((h:ℤ)+t-A) := by
    refine ⟨T*h-A-r,?_⟩
    linear_combination heq - ht2
  have hterm : (h:ℤ)^2-A*h+1=T := by
    by_cases heq' : t=h
    · rwa [heq'] at ht2
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hd with h1|h1
    · have := Int.le_of_dvd (by omega : 0 < (h:ℤ)-t) h1
      omega
    · have hh1 : (h:ℤ)+t-A=0 := by
        by_contra hcontr
        have := Int.le_of_dvd (by omega : 0 < (h:ℤ)+t-A) h1
        omega
      linear_combination ht2 + ((h:ℤ)-t)*hh1
  have hfac : (r:ℤ) = ((h:ℤ)-A)*((h:ℤ)^2+1) := by
    apply mul_left_cancel₀ hr0.ne'
    linear_combination heq - ((r:ℤ)*h+1)*hterm
  have hd' : h^2+1 ∣ r := by
    have hd'' : (h:ℤ)^2+1 ∣ (r:ℤ) := hfac.symm ▸ dvd_mul_left _ _
    exact_mod_cast hd''
  have hrh := (hr.eq_one_or_self_of_dvd _ hd').resolve_left (by nlinarith)
  have hri : (h:ℤ)^2+1 = (r:ℤ) := by exact_mod_cast hrh
  rw [hri] at hfac
  have hh1 : (h:ℤ)-A=1 := by
    apply mul_right_cancel₀ hr0.ne'
    rw [one_mul]
    exact hfac.symm
  have ha1 : A=1 := by omega
  have hh2 : h=2 := by omega
  subst A h
  norm_num at hrh
  have hr5 : r = 5 := by omega
  subst r
  norm_num at he
  exact ⟨rfl,rfl,rfl,by omega⟩

theorem classify {r h k : ℕ} (hr : r.Prime) (hor : Odd r) (hh : 0 < h) (hk : 0 < k)
    (A : ℤ) (ha : A=1 ∨ A= -1)
    (he : ((r:ℤ)*h+1)*(r*k+1)=r^4+A*r^3+r^2+A*r+1) :
    A=1 ∧ r=5 ∧ ((h=2 ∧ k=14) ∨ (h=14 ∧ k=2)) := by
  rcases le_total h k with hhk|hkh
  · obtain ⟨h1,h2,h3,h4⟩ := ordered hr hor hh hhk A ha he
    exact ⟨h1,h2,Or.inl ⟨h3,h4⟩⟩
  · rw [mul_comm ((r:ℤ)*h+1)] at he
    obtain ⟨h1,h2,h3,h4⟩ := ordered hr hor hk hkh A ha he
    exact ⟨h1,h2,Or.inr ⟨h4,h3⟩⟩

end MO134257Fibonacci

namespace MO134257Ten
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

private lemma order_five {s : ℕ} {z : ZMod s} (h : z^5=1) (hn : z≠1) :
    orderOf z = 5 := by
  apply ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _
    (orderOf_dvd_iff_pow_eq_one.mpr h)).resolve_left
  exact fun he => hn (orderOf_eq_one_iff.mp he)

private lemma exceptions {p b : ℕ} (hb : 0 < b) (hv : p ∣ 5^b-1)
    (he : p=11 ∨ p=71) (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6) → ppd p m = ppd (5^b) m) :
    False := by
  have h5 : 1 < 5^b := one_lt_pow₀ (by decide) hb.ne'
  rcases he with rfl|rfl
  · let : Fact (Nat.Prime 61) := ⟨by decide⟩
    have ho : orderOf ((11:ℕ):ZMod 61)=4 :=
      order_pow2 (by decide) (Or.inl rfl) (by decide)
    have hm := mem_pow (by decide : 1 < (11:ℕ)) (by decide : Nat.Prime 61) ho
    rw [same 4 (by decide)] at hm
    have h4 := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd h5 _).mp hm.2.1)
    have h30 : ((5^b:ℕ):ZMod 61)^30=1 := by
      rw [Nat.cast_pow,pow_right_comm,show ((5:ℕ):ZMod 61)^30=1 by decide,one_pow]
    apply hm.2.2 2 (by decide) (by decide)
    rw [ord_dvd h5,orderOf_dvd_iff_pow_eq_one]
    rw [show 30=4*7+2 by rfl,pow_add,pow_mul,h4,one_pow,one_mul] at h30
    exact h30
  · have ho : orderOf ((5:ℕ):ZMod 71)=5 := order_five (by decide) (by decide)
    have hdiv := (ord_dvd (by decide : 1 < (5:ℕ)) _).mp hv
    rw [ho] at hdiv
    have ho' : orderOf ((71:ℕ):ZMod 11)=5 := order_five (by decide) (by decide)
    have hm := mem_pow (by decide : 1 < (71:ℕ)) (by decide : Nat.Prime 11) ho'
    rw [same 5 (by decide)] at hm
    apply hm.2.2 1 (by decide) (by decide)
    rw [ord_dvd h5,orderOf_dvd_iff_pow_eq_one,pow_one,Nat.cast_pow]
    obtain ⟨k,hk⟩ := hdiv
    rw [hk,pow_mul,show ((5:ℕ):ZMod 11)^5=1 by decide,one_pow]

private lemma order_six {s : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hs3 : s ≠ 3)
    {x : ZMod s} (hd : x^2-x+1=0) : orderOf x = 6 := by
  have h3 : x^3 = -1 := by linear_combination (x+1)*hd
  have h6 : x^6 = 1 := by rw [show 6 = 3*2 by rfl,pow_mul,h3]; norm_num
  have h2ne : x^2 ≠ 1 := by
    intro he
    have h2 : x = 2 := by linear_combination he - hd
    have h0 : ((3:ℕ):ZMod s)=0 := by push_cast; linear_combination he - (x+2)*h2
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h3ne : x^3 ≠ 1 := by
    intro he
    have h0 : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination h3 - he
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hd6 := orderOf_dvd_iff_pow_eq_one.mpr h6
  rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one] at h2ne h3ne
  have hle := Nat.le_of_dvd (by decide) hd6
  generalize orderOf x = d at hd6 h2ne h3ne hle ⊢
  interval_cases d <;> norm_num at *

private lemma full {p r b : ℕ} (hp : 1 < p) (hr : 3 ≤ r) (hb : 0 < b) (A : ℤ)
    (ha : A=1 ∨ A= -1) (heb : A=1 ∨ Even b)
    (he : (p:ℤ) = (r:ℤ)^4+A*r^3+r^2+A*r+1)
    (same : ppd p 6 = ppd (r^b) 6) : False := by
  have hex : ∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧
      ((A:ZMod s)*r)^2+((A:ZMod s)*r)+1=0 := by
    rcases ha with rfl|rfl
    · obtain ⟨s,hs,h2,h3,hd⟩ := sixth_prime (show 3 ≤ r+1 by omega)
      rw [show (r+1)^2-(r+1)+1 = r^2+r+1 by
        rw [show (r+1)^2=r^2+r+(r+1) by ring,Nat.add_sub_cancel]] at hd
      rw [← ZMod.natCast_eq_zero_iff] at hd
      exact ⟨s,hs,h2,h3,by simpa using hd⟩
    · obtain ⟨s,hs,h2,h3,hd⟩ := sixth_prime hr
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sub (show r ≤ r^2 by nlinarith),
        Nat.cast_pow,Nat.cast_one] at hd
      exact ⟨s,hs,h2,h3,by push_cast; linear_combination hd⟩
  obtain ⟨s,hs,h2,h3,hd⟩ := hex
  let z := (A:ZMod s)*r
  change z^2+z+1=0 at hd
  have hz : z^3=1 := by linear_combination (z-1)*hd
  have hpc : (p:ZMod s)=z^4+z^3+z^2+z+1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod s) he
    dsimp [z]
    rcases ha with rfl|rfl <;> push_cast at hcast ⊢ <;> linear_combination hcast
  have hpz : (p:ZMod s)=z+1 := by
    linear_combination hpc + (z+1)*hz + hd
  have hpo : orderOf (p:ZMod s)=6 := order_six hs h2 h3 (by
    rw [hpz]; linear_combination hd)
  have hm := mem_pow hp hs hpo
  rw [same] at hm
  have haz : (A:ZMod s)^b=1 := by
    rcases heb with h|h
    · rw [h]; simp
    rcases ha with rfl|rfl
    · simp
    · simpa using (h.neg_one_pow : (-1:ZMod s)^b=1)
  have hy : z^b=((r^b:ℕ):ZMod s) := by
    dsimp [z]
    rw [mul_pow,haz,one_mul,Nat.cast_pow]
  apply hm.2.2 3 (by decide) (by decide)
  rw [ord_dvd (one_lt_pow₀ (by omega : 1 < r) hb.ne'),orderOf_dvd_iff_pow_eq_one,
    ← hy,pow_right_comm,hz,one_pow]

private lemma sign {p r b : ℕ} (hp : p.Prime) (hr : 1 < r) (hlt : r+1 < p)
    (hv : p ∣ r^b-1) (h : p ∣ r^10-1) :
    ∃ A : ℤ, (A=1 ∨ A= -1) ∧ (A=1 ∨ Even b) ∧
      (p:ℤ) ∣ (r:ℤ)^4+A*r^3+r^2+A*r+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hr _).mp h)
  rw [show 10=5*2 by rfl,pow_mul] at hc
  obtain ⟨A,ha,hA⟩ : ∃ A : ℤ, (A=1 ∨ A= -1) ∧ (r:ZMod p)^5=A := by
    rcases sq_eq_one_iff.mp hc with he|he
    · exact ⟨1,.inl rfl,by simpa using he⟩
    · exact ⟨-1,.inr rfl,by simpa using he⟩
  refine ⟨A,ha,?_,?_⟩
  · rcases ha with hA'|hA'
    · exact .inl hA'
    right
    rcases Nat.even_or_odd b with he|ho
    · exact he
    have ht := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hr _).mp hv)
    have hne : (-1:ZMod p)=1 := by
      have he : ((r:ZMod p)^5)^b = 1 := by rw [pow_right_comm,ht,one_pow]
      rw [hA,hA',Int.cast_neg,Int.cast_one,ho.neg_one_pow] at he
      exact he
    have hd : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      linear_combination -hne
    have := Nat.le_of_dvd (by decide) hd
    omega
  · have hn : (r:ZMod p)-(A:ZMod p)≠0 := by
      intro he
      rcases ha with rfl|rfl
      · rw [sub_eq_zero,Int.cast_one, ← Nat.cast_one,ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at he
        omega
      · have hd : p ∣ r+1 := by
          rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
          rw [Int.cast_neg,Int.cast_one,sub_neg_eq_add] at he
          exact he
        exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    apply (mul_eq_zero.mp (show ((r:ZMod p)-A)*
      ((r:ZMod p)^4+A*r^3+r^2+A*r+1)=0 by
        rcases ha with rfl|rfl <;> push_cast at hA ⊢ <;> linear_combination hA)).resolve_left hn

private lemma cofactor {p r h : ℕ} (hr : 1 < r) (hh : p=r*h+1)
    (A : ℤ) (ha : A=1 ∨ A= -1) (hd : (p:ℤ) ∣ (r:ℤ)^4+A*r^3+r^2+A*r+1) :
    ∃ k : ℕ, (p:ℤ)*(r*k+1)=(r:ℤ)^4+A*r^3+r^2+A*r+1 := by
  obtain ⟨t,ht⟩ := hd
  have hpos : 0 < (r:ℤ)^4+A*r^3+r^2+A*r+1 := by
    obtain ⟨v,hv⟩ : ∃ v : ℕ, r=v+2 := ⟨r-2,by omega⟩
    rcases ha with rfl|rfl <;> rw [hv] <;> push_cast <;> ring_nf <;> positivity
  rw [ht] at hpos
  have htpos : 0 < t := pos_of_mul_pos_right hpos (Int.natCast_nonneg _)
  let k : ℤ := (r:ℤ)^3+A*r^2+r+A-(h:ℤ)*t
  have hk : t=(r:ℤ)*k+1 := by
    dsimp [k]
    have hc : (p:ℤ)=(r:ℤ)*h+1 := by exact_mod_cast hh
    linear_combination -ht - t*hc
  have hk0 : 0 ≤ k := by
    by_contra! hn
    have hr' : 1 < (r:ℤ) := by exact_mod_cast hr
    nlinarith
  exact ⟨k.toNat, by rw [Int.toNat_of_nonneg hk0,← hk,ht]⟩

/-- Under agreement at four, five and six, the order of r modulo p cannot divide ten. -/
theorem ten {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hb : 0 < b) (hd : r ∣ p-1) (hv : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6) → ppd p m = ppd (r^b) m) :
    ¬ p ∣ r^10-1 := by
  intro ht
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hr3 : 3 ≤ r := by obtain ⟨u,hu⟩ := orr; omega
  have hlt : r+1 < p := by
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    omega
  obtain ⟨h,hh⟩ := hd
  have he : p=r*h+1 := by omega
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he; omega)
  obtain ⟨A,ha,heb,hdv⟩ := sign hp hr1 hlt hv ht
  obtain ⟨k,hk⟩ := cofactor hr1 he A ha hdv
  by_cases hk0 : k=0
  · subst k
    simp only [Nat.cast_zero,mul_zero,zero_add,mul_one] at hk
    exact full hp1 hr3 hb A ha heb hk (same 6 (by decide))
  have he' : (p:ℤ)=(r:ℤ)*h+1 := by exact_mod_cast he
  rw [he'] at hk
  obtain ⟨_,hr5,hh'⟩ := MO134257Fibonacci.classify hr orr hh0 (by omega : 0 < k) A ha hk
  subst r
  exact exceptions hb hv (by omega) same

end MO134257Ten

namespace MO134257PrimeBound
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

/-- A prime on one side forces an exponent at least seven on the other.
The same exclusions apply to the order of its base modulo the first prime. -/
theorem seven {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hb : 0 < b) (hd : r ∣ p-1) (hv : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6 ∨ m=8) → ppd p m = ppd (r^b) m) :
    7 ≤ b ∧ b ≠ 8 ∧ b ≠ 10 ∧ b ≠ 12 ∧ 7 ≤ orderOf (r : ZMod p) := by
  obtain ⟨h8,h12⟩ := MO134257Prime.not_eight_twelve hp op hr orr hb hd
    (same 4 (by decide)) (same 8 (by decide))
  have h10 := MO134257Ten.ten hp op hr orr hb hd hv (fun m h => same m (by omega))
  have h := (ord_dvd hr.one_lt _).mp hv
  have hpos := Nat.pos_of_dvd_of_pos h hb
  rw [ord_dvd hr.one_lt] at h8 h10 h12
  have hge : 7 ≤ orderOf (r:ZMod p) := by
    by_contra! hlt
    generalize orderOf (r:ZMod p) = d at *
    interval_cases d <;> norm_num at *
  have hle := Nat.le_of_dvd hb h
  exact ⟨by omega, fun he => h8 (he ▸ h), fun he => h10 (he ▸ h),
    fun he => h12 (he ▸ h), hge⟩

/-- The plus branch for a fifth power fails at index six for every b. -/
theorem fifth {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hb : 0 < b)
    (hd : p ∣ r-1) (hv : r ∣ p^5-1) : ppd (p^5) 6 ≠ ppd (r^b) 6 := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hr1) hd
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  rw [show p^5-1=(p-1)*(p^4+p^3+p^2+p+1) by
        apply Nat.sub_eq_of_eq_add
        nlinarith [congrArg (fun z : ℕ => z*(p^4+p^3+p^2+p+1)) (Nat.sub_add_cancel hp1.le)]] at hv
  obtain ⟨t,ht⟩ := (hr.dvd_mul.mp hv).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨h,hh⟩ := hd
  have he : r=p*h+1 := by omega
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he; omega)
  have ht1 : 1 ≤ t := by
    by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht
    omega
  by_cases h1 : t=1
  · rw [h1,mul_one] at ht
    exact rep_six hp3 hr1 hb (by decide) (by decide) (by rw [← ht];ring)
  have hd' : p ∣ t-1 := by
    have hp0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
    have hz := congrArg (Nat.cast : ℕ → ZMod p) ht
    rw [he] at hz
    push_cast at hz
    rw [hp0] at hz
    norm_num at hz
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht1,Nat.cast_one,← hz,sub_self]
  obtain ⟨k,hk⟩ := hd'
  have he' : t=p*k+1 := by omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he'; omega)
  have hi : ((p:ℤ)*h+1)*(p*k+1)=p^4+(1:ℤ)*p^3+p^2+(1:ℤ)*p+1 := by
    rw [one_mul,one_mul]
    rw [he,he'] at ht
    exact_mod_cast ht.symm
  obtain ⟨_,hp5,H⟩ := MO134257Fibonacci.classify hp op hh0 hk0 1 (Or.inl rfl) hi
  subst p
  have hr' : r=11 ∨ r=71 := by omega
  intro eq
  have hm : 7 ∈ ppd (5^5) 6 := by
    refine ⟨by decide, by decide, ?_⟩
    intro i h h'
    interval_cases i <;> decide
  rw [eq] at hm
  apply hm.2.2 3 (by decide) (by decide)
  rw [ord_dvd (one_lt_pow₀ hr1 hb.ne'),orderOf_dvd_iff_pow_eq_one,Nat.cast_pow,pow_right_comm]
  have hr3 : (r:ZMod 7)^3=1 := by rcases hr' with rfl|rfl <;> decide
  rw [hr3,one_pow]
end MO134257PrimeBound

namespace MO134257FiveMinus
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

private lemma terminal {y T : ℤ} (hy : 1 ≤ y) (ht : 3 ≤ T)
    (hh : 0 ≤ (2-T)*y^2+2*y+1+T)
    {x : ℤ} (hx : y ≤ x) (he : x^2+y^2+x+y+1=T*(x*y-1)) :
    T=3 ∨ T=9 := by
  have hy3 : y ≤ 3 := by
    by_contra! h
    nlinarith [mul_nonneg (by omega : 0 ≤ T-3) (show 0 ≤ y^2-1 by nlinarith)]
  interval_cases y
  · have hdiv : x-1 ∣ 5 := ⟨T-x-2,by linear_combination he⟩
    have hx2 : 2 ≤ x := by
      by_contra! h
      rw [show x=1 by omega] at he
      norm_num at he
    have hx6 := Int.le_of_dvd (by decide : (0:ℤ)<5) hdiv
    have hx6upper : x ≤ 6 := by omega
    interval_cases x <;> norm_num at he hdiv <;> omega
  · norm_num at hh
    have hT : T=3 ∨ T=4 := by omega
    rcases hT with h|h
    · subst T; nlinarith [sq_nonneg (2*x-5)]
    · subst T
      rcases le_or_gt x 2 with h|h
      · rw [show x=2 by omega] at he; norm_num at he
      rcases le_or_gt x 4 with h|h
      · interval_cases x <;> norm_num at he
      nlinarith
  · norm_num at hh; omega

private lemma descent {x T : ℤ} {y : ℕ} (hy : 0 < y) (hx : (y:ℤ) ≤ x)
    (he : x^2+(y:ℤ)^2+x+y+1=T*(x*y-1)) : T=3 ∨ T=9 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    have hy1 : 1 ≤ (y:ℤ) := by omega
    have ht : 3 ≤ T := by
      by_contra! h
      nlinarith [sq_nonneg (x-y),mul_nonneg (by omega : 0 ≤ 2-T)
        (show 0 ≤ x*y-1 by nlinarith)]
    by_cases hh : 0 ≤ (2-T)*(y:ℤ)^2+2*y+1+T
    · exact terminal hy1 ht hh hx he
    let z := T*y-1-x
    have hz : x*z=(y:ℤ)^2+y+1+T := by dsimp [z]; linear_combination -he
    have hz1 : 0 < z := pos_of_mul_pos_right (by rw [hz]; nlinarith) (by omega : 0 ≤ x)
    have hz2 : z < y := by
      have h : 0 < (x-y)*(y-z) := by
        have heq : (x-y)*(y-z) = -((2-T)*(y:ℤ)^2+2*y+1+T) := by
          dsimp [z]; linear_combination he
        rw [heq]; omega
      exact sub_pos.mp (pos_of_mul_pos_right h (by omega))
    apply ih z.toNat (by omega) (by omega) (x:=(y:ℤ)) (by omega)
    rw [Int.toNat_of_nonneg hz1.le]
    dsimp [z]
    linear_combination he

theorem parameter {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hd : p ∣ r+1) (hv : r ∣ p^5-1) :
    ∃ T : ℕ, (T=3 ∨ T=9) ∧
    r^2+(p+2)*r+(p^4+p^3+p^2+p+1)=T*p^2*r := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hlt : p < r := by
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    by_contra! hf
    have hpr : p=r := by omega
    rw [hpr] at hd
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr hd)
  rw [show p^5-1=(p-1)*(p^4+p^3+p^2+p+1) by
        apply Nat.sub_eq_of_eq_add
        nlinarith [congrArg (fun z : ℕ => z*(p^4+p^3+p^2+p+1)) (Nat.sub_add_cancel hp1.le)]] at hv
  obtain ⟨t,ht⟩ := (hr.dvd_mul.mp hv).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hd' : p ∣ t+1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod p) ht
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd hz ⊢
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at hz
    norm_num at hz
    linear_combination hz + (t:ZMod p)*hd
  obtain ⟨h,hh⟩ := hd
  obtain ⟨k,hk⟩ := hd'
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hh)
  let T : ℤ := (h:ℤ)*k-p^2-p-1
  have hh' : (r:ℤ)+1=(p:ℤ)*h := by exact_mod_cast hh
  have hk' : (t:ℤ)+1=(p:ℤ)*k := by exact_mod_cast hk
  have ht' : (p:ℤ)^4+p^3+p^2+p+1=(r:ℤ)*t := by exact_mod_cast ht
  have hs : (h:ℤ)+k+1=(p:ℤ)*T := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p:ℤ)≠0)
    dsimp [T]
    linear_combination ht' + (t:ℤ)*hh' + ((p:ℤ)*h-1)*hk'
  have he : (p:ℤ)^2+(h:ℤ)^2+p+h+1=T*(p*h-1) := by
    have hT : T = (h:ℤ)*k-p^2-p-1 := rfl
    linear_combination (h:ℤ)*hs+hT
  have hT : T=3 ∨ T=9 := by
    rcases le_total h p with hle|hle
    · exact descent hh0 (by omega : (h:ℤ) ≤ p) he
    · exact descent hp.pos (by omega : (p:ℤ) ≤ h) (T:=T) (by linear_combination he)
  have hg : (r:ℤ)+t=(p:ℤ)^2*T-p-2 := by linear_combination hh'+hk'+(p:ℤ)*hs
  refine ⟨T.toNat,by omega,?_⟩
  have hit : (r:ℤ)^2+(p+2)*r+((p:ℤ)^4+p^3+p^2+p+1)=(T.toNat:ℤ)*p^2*r := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ T)]
    linear_combination (r:ℤ)*hg+ht'
  exact_mod_cast hit

private lemma smooth {n Q : ℕ} (hn : 0<n) (h : ∀ s : ℕ, s.Prime → s ∣ n → s=Q) :
    ∃ i : ℕ, n=Q^i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=1
    · exact ⟨0,by simp [he]⟩
    obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd he
    have hsQ := h s hs hd
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
    have hlt : k < n := by rw [hk]; exact (lt_mul_iff_one_lt_left hkpos).mpr hs.one_lt
    obtain ⟨i,hi⟩ := ih k hlt hkpos (fun t ht hdt => h t ht (dvd_trans hdt
      (by rw [hk]; exact dvd_mul_left _ _)))
    exact ⟨i+1,by rw [hk,hsQ,hi,pow_succ']⟩

private lemma four_prime {s : ℕ} [Fact s.Prime] {x y T : ZMod s}
    (hx : x^2+1=0) (hy : y^4 = -1)
    (h : y^2+(x+2)*y+(x^4+x^3+x^2+x+1)=T*x^2*y) :
    ((T+2)^2-3)^2+4*(T+2)^2=0 := by
  have he : y^2+(T+2+x)*y+1=0 := by
    linear_combination h+(T*y-x^2-x)*hx
  have hne : y ≠ 0 := by intro h0; rw [h0] at he; norm_num at he
  have hu : (T+2+x)^2=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    linear_combination ((T+2+x)*y-y^2-1)*he+hy
  have hh : (T+2)^2-3+2*(T+2)*x=0 := by linear_combination hu-hx
  linear_combination ((T+2)^2-3-2*(T+2)*x)*hh+4*(T+2)^2*hx

private lemma four {p r T Q : ℕ} (hp : 1<p) (op : Odd p) (hr : 1<r)
    (h : r^2+(p+2)*r+(p^4+p^3+p^2+p+1)=T*p^2*r)
    (ht : (T=3 ∧ Q=73) ∨ (T=9 ∧ Q=1801))
    (same : ppd (p^5) 4 = ppd (r^2) 4) : ∃ i : ℕ, p^2+1=2*Q^i := by
  obtain ⟨k,hk,ok⟩ : ∃ k : ℕ, p^2+1=2*k ∧ Odd k := by
    obtain ⟨u,hu⟩ := op
    exact ⟨2*(u^2+u)+1,by rw [hu];ring,⟨u^2+u,rfl⟩⟩
  rw [hk]
  suffices ∃ i : ℕ, k=Q^i by obtain ⟨i,hi⟩ := this; exact ⟨i,by rw [hi]⟩
  apply smooth (by omega)
  intro s hs hd
  have hs2 : s ≠ 2 := by rintro rfl; exact ok.not_two_dvd_nat hd
  let : Fact s.Prime := ⟨hs⟩
  have hz : s ∣ p^2+1 := by rw [hk]; exact dvd_mul_of_dvd_right hd _
  rw [← ZMod.natCast_eq_zero_iff] at hz
  push_cast at hz
  have hh := congrArg (Nat.cast : ℕ → ZMod s) h
  push_cast at hh
  have hy := transfer hs2 (one_lt_pow₀ hr (by decide : (2:ℕ)≠0))
    (one_lt_pow₀ hp (by decide : (5:ℕ)≠0)) (by decide : Odd 5) (.inl rfl)
    same.symm (show (p:ZMod s)^2= -1 by linear_combination hz)
  rw [Nat.cast_pow,← pow_mul] at hy
  have hf := four_prime hz hy hh
  have hdQ : s ∣ 2^3*Q := by
    rw [← ZMod.natCast_eq_zero_iff]
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast at hf ⊢ <;> linear_combination hf
  have hq : Q.Prime := by rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  exact (Nat.prime_dvd_prime_iff_eq hs hq).mp ((hs.dvd_mul.mp hdQ).resolve_left
    (fun h => hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h))))

private lemma transfer_three {x y s : ℕ} (hs : s.Prime) (hs3 : s ≠ 3)
    (hx : 1 < x) (hy : 1 < y) (same : ppd x 3 = ppd y 3)
    (he : (x:ZMod s)^2+x+1=0) : (y:ZMod s)^2+y+1=0 := by
  let : Fact s.Prime := ⟨hs⟩
  have h3 : (x:ZMod s)^3=1 := by linear_combination ((x:ZMod s)-1)*he
  have ho : orderOf (x:ZMod s) = 3 := by
    apply (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr h3)).resolve_left
    intro h
    rw [orderOf_eq_one_iff.mp h] at he
    have hzero : ((3:ℕ):ZMod s)=0 := by push_cast; linear_combination he
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have hm := mem_pow hx hs ho
  rw [same] at hm
  have hy3 := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hy _).mp hm.2.1)
  have hn : (y:ZMod s)-1 ≠ 0 := by
    intro h
    exact hm.2.2 1 (by decide) (by decide) ((ord_dvd hy _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_one, sub_eq_zero.mp h])))
  apply (mul_eq_zero.mp (show ((y:ZMod s)-1)*((y:ZMod s)^2+y+1)=0 by
    linear_combination hy3)).resolve_left hn

private lemma norm {s c d : ℕ} {x : ZMod s} (hx : x^2+x+1=0)
    (hh : (c:ZMod s)*x+d=0) (N : ℕ) (hN : N+c*d=c^2+d^2) : s ∣ N := by
  have he := congrArg (Nat.cast : ℕ → ZMod s) hN
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at he
  linear_combination he+((d:ZMod s)-c-c*x)*hh+(c:ZMod s)^2*hx

private lemma residue {p r T : ℕ} (hp : 3 ≤ p) (hr : 1 < r)
    (h : r^2+(p+2)*r+(p^4+p^3+p^2+p+1)=T*p^2*r)
    (ht : T=3 ∨ T=9)
    (same : ppd (p^5) 3 = ppd (r^2) 3) :
    (T=3 ∧ ((p:ZMod 7)=4 ∨ (p:ZMod 13)=9)) ∨
    (T=9 ∧ ((p:ZMod 7)=2 ∨ (p:ZMod 37)=10)) := by
  obtain ⟨s,hs,_,hs3,hd⟩ := sixth_prime (show 3 ≤ p+1 by omega)
  rw [show (p+1)^2-(p+1)+1=p^2+p+1 by
      rw [show (p+1)^2=p^2+p+(p+1) by ring,Nat.add_sub_cancel],
      ← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  have hv := congrArg (Nat.cast : ℕ → ZMod s) h
  push_cast at hv
  have h5 : ((p^5:ℕ):ZMod s)^2+((p^5:ℕ):ZMod s)+1=0 := by
    push_cast
    linear_combination ((p:ZMod s)^8-p^7+p^5-p^4+p^3-p+1)*hd
  have hf := transfer_three hs hs3 (one_lt_pow₀ (by omega : 1<p) (by decide : (5:ℕ)≠0))
    (one_lt_pow₀ hr (by decide : (2:ℕ)≠0)) same h5
  rw [Nat.cast_pow,←pow_mul] at hf
  have hg : (r:ZMod s)^2+((T+1)*p+(T+2))*r+p+1=0 := by
    linear_combination hv+((T:ZMod s)*r-p^2)*hd
  have hex : ∃ e : ZMod s, (e= -1 ∨ e=1) ∧ (r:ZMod s)^2+e*r+1=0 := by
    let : Fact s.Prime := ⟨hs⟩
    have hm : ((r:ZMod s)^2-r+1)*(r^2+r+1)=0 := by linear_combination hf
    rcases mul_eq_zero.mp hm with hh|hh
    · exact ⟨-1,.inl rfl,by linear_combination hh⟩
    · exact ⟨1,.inr rfl,by linear_combination hh⟩
  obtain ⟨e,he,hh⟩ := hex
  let P : ZMod s := -((T+1)*p+(T+2))+e
  have hl : P*r=p := by dsimp [P];linear_combination hh-hg
  have hw : (p:ZMod s)^2+e*p*P+P^2=0 := by
    linear_combination P^2*hh-(P*r+p+e*P)*hl
  dsimp [P] at hw
  have hn3 : ¬s ∣ 3 := fun h => hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp h)
  have hn7 : s ∣ 7 → s=7 := (Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
  have hn13 : s ∣ 13 → s=13 := (Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
  have hn37 : s ∣ 37 → s=37 := (Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
  rcases ht with rfl|rfl <;> rcases he with rfl|rfl <;> push_cast at hw
  · have hc : ((33:ℕ):ZMod s)*p+((15:ℕ):ZMod s)=0 := by
      push_cast
      linear_combination hw-21*hd
    have hn := norm hd hc (3*3*7*13) (by decide)
    simp only [hs.dvd_mul,hn3,false_or,or_self] at hn
    push_cast at hc
    rcases hn with ha|ha
    · have := hn7 ha
      subst s
      left
      refine ⟨rfl,?_⟩
      left
      exact (by decide : ∀ x : ZMod 7, 33*x+15=0 → x=4) _ hc
    · have := hn13 ha
      subst s
      left
      refine ⟨rfl,?_⟩
      right
      exact (by decide : ∀ x : ZMod 13, 33*x+15=0 → x=9) _ hc
  · have hc : ((15:ℕ):ZMod s)*p+((3:ℕ):ZMod s)=0 := by
      push_cast
      linear_combination hw-13*hd
    have hn := norm hd hc (3*3*3*7) (by decide)
    simp only [hs.dvd_mul,hn3,false_or,or_self] at hn
    push_cast at hc
    have ha := hn
    · have := hn7 ha
      subst s
      left
      refine ⟨rfl,?_⟩
      left
      exact (by decide : ∀ x : ZMod 7, 15*x+3=0 → x=4) _ hc
  · have hc : ((141:ℕ):ZMod s)*p+((33:ℕ):ZMod s)=0 := by
      push_cast
      linear_combination hw-111*hd
    have hn := norm hd hc (3*3*7*7*37) (by decide)
    simp only [hs.dvd_mul,hn3,false_or,or_self] at hn
    push_cast at hc
    rcases hn with ha|ha
    · have := hn7 ha
      subst s
      right
      refine ⟨rfl,?_⟩
      left
      exact (by decide : ∀ x : ZMod 7, 141*x+33=0 → x=2) _ hc
    · have := hn37 ha
      subst s
      right
      refine ⟨rfl,?_⟩
      right
      exact (by decide : ∀ x : ZMod 37, 141*x+33=0 → x=10) _ hc
  · have hc : ((99:ℕ):ZMod s)*p+((9:ℕ):ZMod s)=0 := by
      push_cast
      linear_combination hw-91*hd
    have hn := norm hd hc (3*3*3*3*3*37) (by decide)
    simp only [hs.dvd_mul,hn3,false_or,or_self] at hn
    push_cast at hc
    have ha := hn
    · have := hn37 ha
      subst s
      right
      refine ⟨rfl,?_⟩
      right
      exact (by decide : ∀ x : ZMod 37, 99*x+9=0 → x=10) _ hc

private lemma reduce {n q p : ℕ} {period : ℕ} (i : ℕ) (h : p^2+1=2*q^i)
    (hq : (q:ZMod n)^period=1) :
    (p:ZMod n)^2+1=2*q^(i%period) := by
  have he := congrArg (Nat.cast : ℕ → ZMod n) h
  push_cast at he
  rw [he]
  conv => lhs; rw [← Nat.mod_add_div i period,pow_add,pow_mul,hq,one_pow,mul_one]

private lemma incompatible {p : ℕ} (hp : p.Prime) (i : ℕ)
    (h : p^2+1=2*73^i) (hx : (p:ZMod 7)=4 ∨ (p:ZMod 13)=9) : False := by
  have h5 : (p:ZMod 5) ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hi : 73 ∣ p^2+1 := by
      rw [h]
      have hn : i ≠ 0 := by intro h0; rw [h0] at h; rw [← he] at h; norm_num at h
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hn) _
    rw [← he] at hi; norm_num at hi
  rcases hx with h7|h13
  · have ha := reduce (n:=5) (period:=12) i h (by decide)
    have hb := reduce (n:=7) (period:=12) i h (by decide)
    rw [h7] at hb
    have hh := Nat.mod_lt i (by decide : 0<12)
    generalize i%12=j at ha hb hh
    interval_cases j <;> revert ha hb h5 <;> generalize (p:ZMod 5)=x <;> revert x <;> decide
  · have ha := reduce (n:=13) (period:=4) i h (by decide)
    rw [h13] at ha
    have hh := Nat.mod_lt i (by decide : 0<4)
    generalize i%4=j at ha hh
    interval_cases j <;> revert ha <;> decide

private lemma incompatible' {p : ℕ} (i : ℕ) (h : p^2+1=2*1801^i)
    (hx : (p:ZMod 7)=2 ∨ (p:ZMod 37)=10) : False := by
  rcases hx with h7|h37
  · have ha := reduce (n:=7) (period:=3) i h (by decide)
    rw [h7] at ha
    have hh := Nat.mod_lt i (by decide : 0<3)
    generalize i%3=j at ha hh
    interval_cases j <;> revert ha <;> decide
  · have ha := reduce (n:=37) (period:=18) i h (by decide)
    rw [h37] at ha
    have hh := Nat.mod_lt i (by decide : 0<18)
    generalize i%18=j at ha hh
    interval_cases j <;> revert ha <;> decide

theorem fifth_square {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hd : p ∣ r^2-1) (hv : r ∣ p^5-1)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=6) → ppd (p^5) m = ppd (r^2) m) : False := by
  have hr1 := hr.one_lt
  rw [show r^2-1=(r-1)*(r+1) by
    rw [Nat.sub_mul,one_mul,show r*(r+1)=r^2+r by ring];omega] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact MO134257PrimeBound.fifth hp op hr (by decide) h hv (same 6 (by decide))
  obtain ⟨T,hT,he⟩ := parameter hp op hr orr h hv
  have hp3 : 3 ≤ p := by have := hp.one_lt;obtain ⟨_,_⟩ := op; omega
  rcases residue hp3 hr1 he hT (same 3 (by decide)) with ⟨ht,hh⟩|⟨ht,hh⟩
  · obtain ⟨i,hi⟩ := four hp.one_lt op hr1 he (.inl ⟨ht,rfl⟩) (same 4 (by decide))
    exact incompatible hp i hi hh
  · obtain ⟨i,hi⟩ := four hp.one_lt op hr1 he (.inr ⟨ht,rfl⟩) (same 4 (by decide))
    exact incompatible' i hi hh
end MO134257FiveMinus

namespace MO134257Vieta
open OMA.S_mo_134257 (ppd)

private lemma factor_lt {p r t : ℕ} (hp : 1 < p) (op : Odd p) (hor : Odd r)
    (hlt : p < r) (ht : p^2+p+1 = r*t) : t < p := by
  have hgap : p+2 ≤ r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := hor
    omega
  by_contra! h
  nlinarith [Nat.mul_le_mul hgap h]

/-- Mutual divisibility by the values of Φ₃ forces a fixed quadratic
relation even without primality. -/
theorem descent {p r : ℕ} (op : Odd p) (hor : Odd r) (hlt : p < r)
    (hpr : p ∣ r^2+r+1) (hrp : r ∣ p^2+p+1) :
    p^2+p+r^2+r+1 = 5*p*r := by
  induction p using Nat.strong_induction_on generalizing r with
  | h p ih =>
    by_cases hp : p = 1
    · subst p
      norm_num at hrp
      have he := (Nat.prime_three.eq_one_or_self_of_dvd _ hrp).resolve_left (by omega)
      norm_num [he]
    have hp1 : 1 < p := by
      obtain ⟨u,hu⟩ := op
      omega
    obtain ⟨t,ht⟩ := hrp
    have hlt' := factor_lt hp1 op hor hlt ht
    have ot : Odd t := (Nat.odd_mul.mp (show Odd (r*t) by
      rw [← ht]; exact (op.pow.add_odd op).add_odd (by decide))).2
    have hpt : p ∣ t^2+t+1 := by
      have he := congrArg (Nat.cast : ℕ → ZMod p) ht
      rw [← ZMod.natCast_eq_zero_iff] at hpr ⊢
      push_cast at he hpr ⊢
      rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
      norm_num at he
      linear_combination (t:ZMod p)^2 * hpr +
        ((r:ZMod p)*t+1+t) * he
    have htp : t ∣ p^2+p+1 := by rw [ht]; exact dvd_mul_left _ _
    have hind := ih t hlt' ot op hlt' htp hpt
    have htpos : 0 < t := by obtain ⟨u,hu⟩ := ot; omega
    have he : t+r+1 = 5*p := by
      apply Nat.eq_of_mul_eq_mul_left htpos
      nlinarith
    nlinarith [congrArg (fun z : ℕ => z*r) he]

/-- The Vieta relation for two cubes under support equality. -/
theorem double_cube {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^3-1) (hrp : r ∣ p^3-1) (hlt : p < r)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^3) m = ppd (r^3) m) :
    p^2+p+r^2+r+1 = 5*p*r := by
  have hp1 := hp.one_lt
  rw [show p^3-1=(p-1)*(p^2+p+1) by
    rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]; omega] at hrp
  have hd := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [show r^3-1=(r-1)*(r^2+r+1) by
    rw [Nat.sub_mul,one_mul,show r*(r^2+r+1)=r^3+r^2+r by ring]; omega] at hpr
  rcases hp.dvd_mul.mp hpr with he|he
  · obtain ⟨t,ht⟩ := hd
    have hlt' := factor_lt hp1 op hor hlt ht
    have he' := congrArg (Nat.cast : ℕ → ZMod p) ht
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega),Nat.cast_one,sub_eq_zero] at he
    push_cast at he'
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl,he] at he'
    norm_num at he'
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1,
      Nat.mod_eq_of_lt hlt'] at he'
    rw [← he',mul_one] at ht
    exact (MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<3)
      (by rw [← ht]; ring) same).elim
  · exact descent op hor hlt he hd

end MO134257Vieta

namespace MO134257Pell

private lemma coprime_square {x y z : ℕ} (hc : x.Coprime y)
    (he : x*y = z^2) : ∃ n : ℕ, x = n^2 := by
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) he

private lemma split {x y z : ℕ} (hc : x.Coprime y) (he : x*y = 7*z^2) :
    (∃ n : ℕ, x = 7*n^2) ∨ ((∃ n : ℕ, x = n^2) ∧ (∃ m : ℕ, y = 7*m^2)) := by
  have hd : 7 ∣ x*y := by rw [he]; exact dvd_mul_right _ _
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp hd with ⟨t,ht⟩ | ⟨t,ht⟩
  · have ht' : t.Coprime y := hc.of_dvd_left (by rw [ht]; exact dvd_mul_left _ _)
    have hte : t*y = z^2 := by rw [ht] at he; linarith
    obtain ⟨u,hu⟩ := coprime_square ht' hte
    exact .inl ⟨u, by rw [ht,hu]⟩
  · have ht' : t.Coprime x := hc.symm.of_dvd_left (by rw [ht]; exact dvd_mul_left _ _)
    have hte : t*x = z^2 := by rw [ht] at he; linarith
    obtain ⟨u,hu⟩ := coprime_square ht' hte
    exact .inr ⟨coprime_square ht'.symm (by rw [mul_comm]; exact hte), ⟨u, by rw [ht,hu]⟩⟩

private lemma square_mod_five (n : ℕ) : n^2%5 = 0 ∨ n^2%5 = 1 ∨ n^2%5 = 4 := by
  simp only [Nat.pow_mod n 2 5]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  generalize n%5 = t at *
  interval_cases t <;> decide

private lemma bad {t x y : ℕ} (h : t%5=0 ∨ t%5=2) (hx : t=x^2)
    (hy : 3*t+4=7*y^2) : False := by
  have := square_mod_five x
  have := square_mod_five y
  omega

private lemma not_two {t d : ℕ} (he : t*(3*t+4)=7*d^2) : t%4 ≠ 2 := by
  intro h
  obtain ⟨k,hk⟩ : ∃ k, t = 4*k+2 := ⟨t/4, by omega⟩
  have hd : 48*k^2+64*k+20=7*d^2 := by rw [hk] at he; linarith
  have hs : d^2%16=0 ∨ d^2%16=1 ∨ d^2%16=4 ∨ d^2%16=9 := by
    simp only [Nat.pow_mod d 2 16]
    have hlt := Nat.mod_lt d (by decide : 0 < 16)
    generalize d%16 = u at *
    interval_cases u <;> decide
  omega

private lemma parameter {t d : ℕ} (he : t*(3*t+4)=7*d^2) (hm : t%5=0 ∨ t%5=2) :
    ∃ n, t=7*n^2 := by
  rcases Nat.even_or_odd t with ⟨v,hv⟩ | ho
  · have hn := not_two he
    obtain ⟨u,hu⟩ : ∃ u, t=4*u := ⟨t/4, by omega⟩
    have hd : 4^2 ∣ (7*d)^2 := by
      refine ⟨7*u*(3*u+1), ?_⟩
      rw [hu] at he
      linarith
    have hh : 4 ∣ 7*d := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
    obtain ⟨w,hw⟩ : ∃ w, d=4*w := ⟨d/4, by omega⟩
    have he' : u*(3*u+1)=7*w^2 := by rw [hu,hw] at he; linarith
    have hc : u.Coprime (3*u+1) := by
      rw [add_comm,Nat.coprime_add_mul_right_right]; exact Nat.coprime_one_right _
    rcases split hc he' with ⟨x,hx⟩ | ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    · exact ⟨2*x, by rw [hu,hx]; ring⟩
    · exact (bad (x:=2*x) (y:=2*y) hm (by rw [hu,hx]; ring) (by linarith)).elim
  · have hc : t.Coprime (3*t+4) := by
      rw [add_comm,Nat.coprime_add_mul_right_right]
      exact (Nat.coprime_two_right.mpr ho).pow_right 2
    rcases split hc he with h | ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    · exact h
    · exact (bad hm hx hy).elim

theorem pell {p r : ℕ} (op : Odd p) (orr : Odd r)
    (he : p^2+p+r^2+r+1=5*p*r) (hm : (p%5=1 ∧ r%5=1) ∨ (p%5=3 ∧ r%5=3)) :
    ∃ u : ℕ, p+r=2+14*u^2 := by
  obtain ⟨x,rfl⟩ := op
  obtain ⟨y,rfl⟩ := orr
  obtain ⟨d,hd⟩ : ∃ d, x=y+d ∨ y=x+d := by
    rcases le_total x y with h|h
    · exact ⟨y-x, .inr (by omega)⟩
    · exact ⟨x-y, .inl (by omega)⟩
  have ht : (x+y)*(3*(x+y)+4)=7*d^2 := by
    rcases hd with h | h <;> rw [h] at he ⊢ <;> linarith
  obtain ⟨u,hu⟩ := parameter ht (by omega)
  exact ⟨u, by omega⟩

end MO134257Pell

namespace MO134257Twelve
open OMA.S_mo_134257 MO134257Repunit

private lemma not_power {p k : ℕ} (hp : 1 < p) (op : Odd p) :
    p^4-p^2+1 ≠ 61^k := by
  intro he
  have h4 : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : 1 < p^2 := one_lt_pow₀ hp (by decide)
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj,← mul_two,pow_mul] at he
    have hlo : (p^2-1)^2 < p^4-p^2+1 := by
      zify [h4,h2.le]
      nlinarith
    have hhi : p^4-p^2+1 < (p^2)^2 := by rw [← pow_mul,show 2*2=4 by rfl]; omega
    rw [he] at hlo hhi
    rcases le_or_gt (61^j) (p^2-1) with h|h
    · exact hlo.not_ge (Nat.pow_le_pow_left h 2)
    · exact hhi.not_ge (Nat.pow_le_pow_left (by omega) 2)
  · have hc := congrArg (Nat.cast : ℕ → ZMod 8) he
    rw [Nat.cast_add,Nat.cast_sub h4] at hc
    push_cast at hc
    rw [hj,pow_succ (61:ZMod 8),pow_mul,show (61:ZMod 8)^2=1 by decide,one_pow,one_mul] at hc
    obtain ⟨l,hl⟩ := op
    rw [hl] at hc
    push_cast at hc
    exact (by decide : ∀ z : ZMod 8, (2*z+1)^4-(2*z+1)^2+1 ≠ 61) l hc

theorem twelve_prime {p : ℕ} (hp : 1 < p) (op : Odd p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 61 ∧ 12 ∣ s-1 ∧ s ∣ p^4-p^2+1 ∧ s ∈ ppd (p^3) 4 := by
  have hex : ∃ s : ℕ, s.Prime ∧ s ≠ 61 ∧ s ∣ p^4-p^2+1 := by
    by_contra! h
    apply not_power hp op (k:=(p^4-p^2+1).primeFactorsList.length)
    exact Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun {_} hs hd => by_contra fun hn => h _ hs hn hd)
  obtain ⟨s,hs,hs61,hd⟩ := hex
  have h4 : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hz : (p:ZMod s)^4-p^2+1 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sub h4] at hd
    push_cast at hd
    exact hd
  have hs2 : s ≠ 2 := by
    rintro rfl
    exact (by decide : ∀ z : ZMod 2, z^4-z^2+1 ≠ 0) p hz
  have hs3 : s ≠ 3 := by
    rintro rfl
    exact (by decide : ∀ z : ZMod 3, z^4-z^2+1 ≠ 0) p hz
  have : Fact s.Prime := ⟨hs⟩
  have hz6 : (p:ZMod s)^6 = -1 := by
    linear_combination ((p:ZMod s)^2+1)*hz
  have hm : s ∈ ppd (p^3) 4 := by
    apply mem_pow (one_lt_pow₀ hp (by decide)) hs
    apply order_pow2 hs2 (.inl rfl)
    rw [Nat.cast_pow,← pow_mul]
    exact hz6
  have hn : (p:ZMod s) ≠ 0 := by intro h; simp [h] at hz
  have h12 : orderOf (p:ZMod s) ∣ 12 := by
    rw [orderOf_dvd_iff_pow_eq_one, show 12=6*2 by rfl,pow_mul,hz6]
    norm_num
  have h6 : ¬ orderOf (p:ZMod s) ∣ 6 := by
    intro h
    apply hm.2.2 2 (by decide) (by decide)
    rw [ord_dvd (one_lt_pow₀ hp (by decide)),orderOf_dvd_iff_pow_eq_one,
      Nat.cast_pow,← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  have h4' : ¬ orderOf (p:ZMod s) ∣ 4 := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mp h
    have hd3 : s ∣ 3 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      linear_combination ((p:ZMod s)^2+2)*hz - ((p:ZMod s)^2+1)*h'
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hd3)
  have ho : orderOf (p:ZMod s) = 12 := by
    have hle := Nat.le_of_dvd (by decide) h12
    generalize orderOf (p:ZMod s) = d at h12 h6 h4' hle ⊢
    revert h12 h6 h4'
    interval_cases d <;> decide
  have hdo := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hdo
  exact ⟨s,hs,hs61,hdo,hd,hm⟩

end MO134257Twelve

open OMA.S_mo_134257 (ppd)

namespace MO134257Fifth

lemma size {p r t k : ℕ} (hp : 5 ≤ p) (op : Odd p) (hk : Even k)
    (h : (p^4+p^3+p^2+p+1) = r*t) (hlt : p^5 < r^2) (hkt : k*p ≤ t+1) :
    k^2 ≤ p+3 := by
  have hx : ((p^4+p^3+p^2+p+1))^2 < (p^3+3*p^2)*p^5 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hp

    have he : ((5+z)^3+3*(5+z)^2)*(5+z)^5 =
        ((5+z)^4+(5+z)^3+(5+z)^2+(5+z)+1)^2
        + (15039+37793*z+31687*z^2+13271*z^3+3145*z^4+431*z^5+32*z^6+z^7) := by ring
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  have ht : t^2 < p^3+3*p^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^5)
    calc
      _ ≤ t^2*r^2 := Nat.mul_le_mul_left _ hlt.le
      _ = ((p^4+p^3+p^2+p+1))^2 := by rw [h]; ring
      _ < _ := hx
  have ht2 : t < p^2 := by
    by_contra! he
    have hx' : p+3 ≤ p^2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left he 2, Nat.mul_le_mul_left (p^2) hx']
  have hbound : k^2 < p+5 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^2)
    nlinarith [Nat.pow_le_pow_left hkt 2]
  obtain ⟨z,hz⟩ := op
  obtain ⟨w,hw⟩ := (show Even (k^2) by rw [sq]; exact hk.mul_right k)
  omega

lemma flip {p t k : ℕ} (hd : t ∣ (p^4+p^3+p^2+p+1)) :
    let z := (k : ZMod t)*p
    z^4 + k*z^3 + k^2*z^2 + k^3*z + k^4 = 0 := by

  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  dsimp only
  linear_combination (k:ZMod t)^4 * hd

lemma plus_case {p t k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 2 ≤ k) (ht : t = k*p+1) (hd : t ∣ (p^4+p^3+p^2+p+1)) (hkp : k^2 ≤ p+3) :
    p = 5 ∧ t = 11 := by
  have htk : (k:ZMod t)*p = -1 := by
    have he := (ZMod.natCast_eq_zero_iff (k*p+1) t).mpr (ht ▸ dvd_refl _)
    push_cast at he
    linear_combination he
  let M := (k-1)*(k^2+1)
  have hf : t ∣ M*k+1 := by
    have he := flip (k:=k) hd
    dsimp only at he
    rw [htk] at he
    dsimp [M]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ k by omega)]
    push_cast
    linear_combination he
  have hle : p ≤ M := by
    have hu := Nat.le_of_dvd (by positivity) hf
    exact Nat.le_of_mul_le_mul_right (by nlinarith : p*k ≤ M*k) (by omega)
  have hlt : M < p+t := by
    dsimp [M]
    rw [ht]
    by_cases h : k=2
    · subst k; nlinarith
    have hk3 : 3 ≤ k := by omega
    have hke : k-1+1=k := by omega
    have haux : 4*k+1 < 2*k^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (k+1) hkp,
      congrArg (fun v => v*(k^2+1)) hke]
  have hc : t.Coprime k := by
    apply Nat.coprime_of_dvd'
    intro s _ hs hd'
    rw [ht] at hs
    simpa using Nat.dvd_sub hs (dvd_mul_of_dvd_left hd' p)
  have hdm : t ∣ M-p := by
    apply hc.dvd_of_dvd_mul_right
    rw [Nat.sub_mul]
    have he : (M*k+1)-t = M*k-p*k := by rw [ht,mul_comm k p]; omega
    rw [← he]
    exact Nat.dvd_sub hf (dvd_refl _)
  have hp' : M = p := by
    by_contra h
    have := Nat.le_of_dvd (by omega) hdm
    omega
  dsimp [M] at hp'
  have hdiv : k-1 ∣ p := ⟨k^2+1,hp'.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h
  · rw [show k=2 by omega] at hp' ht
    omega
  · rw [h] at hp'
    nlinarith [Nat.mul_pos hp.pos (show 0 < k^2 by positivity)]

lemma minus_case {p t k : ℕ} (op : Odd p) (hp : 5 ≤ p)
    (hk : 2 ≤ k) (ok : Even k) (ht : t+1 = k*p) (hd : t ∣ (p^4+p^3+p^2+p+1))
    (hkp : k^2 ≤ p+3) : False := by
  have htk : (k:ZMod t)*p = 1 := by
    have he := congrArg (Nat.cast : ℕ → ZMod t) ht
    push_cast at he
    rw [(ZMod.natCast_eq_zero_iff t t).mpr dvd_rfl] at he
    simpa using he.symm
  let M := k*(k^2+k+1)+1
  have hf : t ∣ M*k+1 := by
    have he := flip (k:=k) hd
    dsimp only at he
    rw [htk] at he
    dsimp [M]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination he
  have ht1 : 1 < t := by nlinarith
  by_cases h2 : k=2
  · subst k
    have ht31 := ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd t hf).resolve_left ht1.ne'
    obtain ⟨w,hw⟩ := op
    omega
  have hk4 : 4 ≤ k := by obtain ⟨j,hj⟩ := ok; omega
  have hc : t.Coprime k := by
    apply Nat.coprime_of_dvd'
    intro s _ hs hd'
    have hm : s ∣ t+1 := by rw [ht]; exact dvd_mul_of_dvd_left hd' p
    simpa using Nat.dvd_sub hm hs
  have hdm : t ∣ M+p := by
    apply hc.dvd_of_dvd_mul_right
    rw [show (M+p)*k = M*k+1+t by nlinarith]
    exact dvd_add hf (dvd_refl _)
  have hlt : M+p < 2*t := by
    dsimp [M]
    have haux : 2*k+7 < k^2 := by nlinarith
    have htwo : 2*k-1+1=2*k := by omega
    have h1 := Nat.mul_le_mul_left (2*k-1) hkp
    have h2' := Nat.mul_lt_mul_of_pos_left haux (by omega : 0 < k)
    nlinarith [congrArg (fun u => u*k^2) htwo, congrArg (fun u => u*(p+3)) htwo]
  obtain ⟨j,hj⟩ := hdm
  have hj0 : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < t*j)
  have hjlt : j < 2 := Nat.lt_of_mul_lt_mul_left (a:=t) (by nlinarith)
  rw [show j=1 by omega,mul_one] at hj
  dsimp [M] at hj
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := ok
  rw [hv] at hj ht
  rw [add_mul] at hj ht
  omega

lemma k_even {p t k : ℕ} (op : Odd p) (ot : Odd t) (ht : 1 < t)
    (h : t = k*p+1 ∨ t+1 = k*p) : Even k ∧ 2 ≤ k := by
  have hok : Even k := by
    rcases Nat.even_or_odd k with he|ho
    · exact he
    obtain ⟨u,hu⟩ := ho.mul op
    obtain ⟨v,hv⟩ := ot
    omega
  refine ⟨hok, ?_⟩
  have hk0 : k ≠ 0 := by intro h0; rw [h0,zero_mul] at h; omega
  obtain ⟨u,hu⟩ := hok
  omega

theorem classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hpr : p ∣ r^2-1) (hrp : r ∣ p^5-1) (hlt : p^5 < r^2) :
    r = (p^4+p^3+p^2+p+1) ∨ (p=5 ∧ r=71) := by
  have hpp := hp.two_le
  have hpp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hpr' : p < r := by
    by_contra! he
    exact hlt.not_ge ((Nat.pow_le_pow_left he 2).trans
      (Nat.pow_le_pow_right hp.pos (by decide)))
  have he : p^5-1=(p-1)*(p^4+p^3+p^2+p+1) := by
    rw [Nat.sub_mul,one_mul,show p*(p^4+p^3+p^2+p+1)=p^5+p^4+p^3+p^2+p by ring]

    omega
  rw [he] at hrp
  have hdr := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp5 : 5 ≤ p := by
    by_contra! hp'
    have hp3 : p=3 := by obtain ⟨u,hu⟩ := op; omega
    subst p
    have h11 := hr.dvd_of_dvd_pow (show r ∣ 11^2 from hdr)
    have he11 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp h11
    subst r
    exact (by decide : ¬ (3:ℕ)^5 < 11^2) hlt
  obtain ⟨t,ht⟩ := hdr
  by_cases h1 : t=1
  · rw [h1,mul_one] at ht
    exact Or.inl ht.symm
  have ot : Odd t := by
    have hh : Odd (r*t) := by
      rw [← ht]

      exact (((op.pow.add_odd op.pow).add_odd op.pow).add_odd op).add_odd (by decide)
    exact (Nat.odd_mul.mp hh).2
  have ht1 : 1 < t := by have := ot.pos; omega
  have hdt : t ∣ (p^4+p^3+p^2+p+1) := by rw [ht]; exact dvd_mul_left _ _
  let : Fact p.Prime := ⟨hp⟩
  have htsq : (t:ZMod p)^2=1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
      Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
    have hmt := congrArg (Nat.cast : ℕ → ZMod p) ht

    push_cast at hmt
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at hmt
    norm_num at hmt
    have hmt2 := congrArg (fun z : ZMod p => z^2) hmt
    rw [one_pow,mul_pow,hpr,one_mul] at hmt2
    exact hmt2.symm
  rcases sq_eq_one_iff.mp htsq with h|h
  · have hdiv : p ∣ t-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht1.le,Nat.cast_one,sub_eq_zero]
      exact h
    obtain ⟨k,hk⟩ := hdiv
    have heq : t = k*p+1 := by rw [mul_comm]; omega
    obtain ⟨ok,hk2⟩ := k_even op ot ht1 (Or.inl heq)
    obtain ⟨hp',ht'⟩ := plus_case hp hp5 hk2 heq hdt (size hp5 op ok ht hlt (by omega))
    right
    subst p t
    norm_num at ht
    omega
  · have hdiv : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    obtain ⟨k,hk⟩ := hdiv
    have heq : t+1 = k*p := by rw [mul_comm]; exact hk
    obtain ⟨ok,hk2⟩ := k_even op ot ht1 (Or.inr heq)
    exact (minus_case op hp5 hk2 ok heq hdt (size hp5 op ok ht hlt (by omega))).elim

/-- Under the cross conditions, a smaller fifth power cannot match a square. -/
theorem fifth_square {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (hpr : p ∣ r^2-1) (hrp : r ∣ p^5-1) (hlt : p^5 < r^2) :
    ¬ ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^5) m = ppd (r^2) m := by
  rcases classify hp op hr hpr hrp hlt with h|⟨rfl,rfl⟩
  · apply MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<2)
    rw [h]

    ring
  · intro same
    have h : 13 ∈ ppd (5^5) 4 := by
      refine ⟨by decide,by decide,?_⟩
      intro i hi hi'
      interval_cases i <;> decide
    rw [same 4 (by decide)] at h
    exact (by decide : ¬13 ∣ ((71:ℕ)^2)^4-1) h.2.1

end MO134257Fifth

namespace MO134257Square
open OMA.S_mo_134257 (ppd)

/-- Any odd prime dividing p^a - 1 and exceeding the square root of p^a
forces the exponent to be odd. -/
lemma odd_exp {p r a : ℕ} (hp : 1 < p) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (ha : 0 < a) (hrp : r ∣ p^a-1) (hlt : p^a < r^2) :
    Odd a := by
  rcases Nat.even_or_odd a with ⟨j,hj⟩ | ho
  · have hjp : 0 < j := by omega
    rw [hj, ← two_mul, mul_comm, pow_mul] at hlt hrp
    let w := p^j
    have hw : 1 < w := one_lt_pow₀ hp hjp.ne'
    have hwlt : w < r := by
      by_contra! h
      exact hlt.not_ge (Nat.pow_le_pow_left h 2)
    have hwlt' : w+1 < r := by
      obtain ⟨z,hz⟩ : Odd w := op.pow
      obtain ⟨u,hu⟩ := hor
      omega
    change r ∣ w^2-1 at hrp
    rw [show w^2-1=(w-1)*(w+1) by
      rw [Nat.sub_mul,one_mul,show w*(w+1)=w^2+w by ring]; omega] at hrp
    rcases hr.dvd_mul.mp hrp with h|h
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h).elim
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) hwlt' h).elim
  · exact ho

/-- The factor t inherits the congruence t² = 1 modulo p. -/
lemma small_factor {p r t : ℕ} (hp : p.Prime) (op : Odd p) (ot : Odd t)
    (hpr : p ∣ r^2-1) (hr : 1 < r) (he : (r:ZMod p)*t=1) (hlt : t < p) :
    t=1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.le),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
  have htsq := congrArg (fun z : ZMod p => z^2) he
  rw [one_pow,mul_pow,hpr,one_mul] at htsq
  rcases sq_eq_one_iff.mp htsq with h|h
  · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hp.one_lt] at h
    exact h
  · have hd : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := ot
    omega

lemma cube {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^2-1) (hrp : r ∣ p^3-1) (hlt : p^3 < r^2) :
    r = p^2+p+1 := by
  have hp1 := hp.one_lt
  have hpr' : p < r := by
    by_contra! he
    exact hlt.not_ge ((Nat.pow_le_pow_left he 2).trans
      (Nat.pow_le_pow_right hp.pos (by decide)))
  have hrp' : p+2 ≤ r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := hor
    omega
  rw [show p^3-1=(p-1)*(p^2+p+1) by
    rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]; omega] at hrp
  obtain ⟨t,ht⟩ := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have ot : Odd t := (Nat.odd_mul.mp (show Odd (r*t) by
    rw [← ht]; exact (op.pow.add_odd op).add_odd (by decide))).2
  have hlt' : t < p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul hrp' h]
  have he := congrArg (Nat.cast : ℕ → ZMod p) ht
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
  norm_num at he
  rw [small_factor hp op ot hpr hr.one_lt he.symm hlt',mul_one] at ht
  exact ht.symm

theorem square_seven {p r a : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (ha : 0 < a) (hpr : p ∣ r^2-1) (hrp : r ∣ p^a-1)
    (hlt : p^a < r^2)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^2) m) :
    Odd a ∧ 7 ≤ a := by
  have ho := odd_exp hp.one_lt op hr hor ha hrp hlt
  refine ⟨ho, ?_⟩
  by_contra! h
  obtain ⟨u,hu⟩ := ho
  rcases show a=1 ∨ a=3 ∨ a=5 by omega with rfl|rfl|rfl
  · rw [pow_one] at hrp
    have hp1 := hp.one_lt
    have hr1 := hr.one_lt
    have hu' := Nat.le_of_dvd (by omega) hrp
    have hlt' : r+1 < p := by
      obtain ⟨z,hz⟩ := op
      obtain ⟨v,hv⟩ := hor
      omega
    rw [show r^2-1=(r-1)*(r+1) by
      rw [Nat.sub_mul,one_mul,show r*(r+1)=r^2+r by ring]; omega] at hpr
    rcases hp.dvd_mul.mp hpr with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hlt' h
  · have he := cube hp op hr hor hpr hrp hlt
    exact MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<2)
      (by rw [he]; ring) same
  · exact MO134257Fifth.fifth_square hp op hr hor hpr hrp hlt same

end MO134257Square

namespace MO134257TwoThree
open OMA.S_mo_134257 (ppd)

/-- Classify all cross-divisible pairs of a square and a cube. -/
theorem classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^3-1) (hrp : r ∣ p^2-1) : p = r^2+r+1 := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hgap : r+2 ≤ p := by
    rw [show p^2-1=(p-1)*(p+1) by
      rw [Nat.sub_mul,one_mul,show p*(p+1)=p^2+p by ring]; omega] at hrp
    have hne : p ≠ r := by
      intro h
      subst p
      have hx : r ∣ r^3 := dvd_pow_self r (by decide)
      have hy := Nat.dvd_sub hx hpr
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hr1.le)] at hy
      exact hr.not_dvd_one hy
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := hor
    rcases hr.dvd_mul.mp hrp with h|h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega
  rw [show r^3-1=(r-1)*(r^2+r+1) by
    rw [Nat.sub_mul,one_mul,show r*(r^2+r+1)=r^3+r^2+r by ring]; omega] at hpr
  obtain ⟨t,ht⟩ := (hp.dvd_mul.mp hpr).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have ot : Odd t := (Nat.odd_mul.mp (show Odd (p*t) by
    rw [← ht]; exact (hor.pow.add_odd hor).add_odd (by decide))).2
  have hlt : t < r := by
    by_contra! h
    nlinarith [Nat.mul_le_mul hgap h]
  have he := congrArg (Nat.cast : ℕ → ZMod r) ht
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff r r).mpr dvd_rfl] at he
  norm_num at he
  rw [MO134257Square.small_factor hr hor ot hrp hp.one_lt he.symm hlt,mul_one] at ht
  exact ht.symm

theorem two_three {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^3-1) (hrp : r ∣ p^2-1) (hlt : p^2 < r^3) : False := by
  rw [classify hp op hr hor hpr hrp] at hlt
  exact hlt.not_ge ((Nat.pow_le_pow_right hr.pos (by decide : 3 ≤ 2*2)).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _))

theorem two_three_support {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (hpr : p ∣ r^3-1) (hrp : r ∣ p^2-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^2) m = ppd (r^3) m) : False := by
  have he := classify hp op hr hor hpr hrp
  exact MO134257Repunit.prime_repunit hr hp hor op (by decide : (0:ℕ)<2)
    (by rw [he]; ring) (fun m hm => (same m hm).symm)

end MO134257TwoThree

namespace MO134257FourThree
open OMA.S_mo_134257

private lemma size {p r t : ℕ} (hp : 3 ≤ p) (op : Odd p) (ht : Even t)
    (he : p^2+1 = r*t) (hlt : p^4 < r^3) : t^3 < p^2 := by
  have hlt' : t^3 < p^2+4 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^4)
    calc
      _ ≤ t^3*r^3 := Nat.mul_le_mul_left _ hlt.le
      _ = (p^2+1)^3 := by rw [he]; ring
      _ < (p^2+4)*p^4 := by
        have h4 : 4 ≤ p^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_right (p^2) h4]
  have ht8 : 8 ∣ t^3 := pow_dvd_pow_of_dvd ht.two_dvd 3
  have hp8 : p^2 % 8 = 1 := by
    obtain ⟨k,hk⟩ := op
    have h : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases h with h|h|h|h <;> rw [h]
  omega

private lemma second_factor {p r t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ht : 1 < t) (htp : t^3 < p^2) (he : p^2+1 = r*t)
    (hpr : p ∣ r^3-1) : p ∣ t^2+t+1 := by
  have htlt : t < p := by
    by_contra! h
    exact htp.not_ge ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hrt : (r:ZMod p)*t = 1 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast at hc
    rw [ZMod.natCast_self,zero_pow (by decide),zero_add] at hc
    exact hc.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
    Nat.cast_one,Nat.cast_pow,sub_eq_zero] at hpr
  have ht3 := congrArg (fun z : ZMod p => z^3) hrt
  rw [mul_pow,hpr,one_mul,one_pow] at ht3
  have hd : p ∣ (t-1)*(t^2+t+1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_sub ht.le]
    push_cast
    linear_combination ht3
  exact (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private lemma flip {p r t h : ℕ} (he : p^2+1 = r*t) (hh : t^2+t+1 = p*h) :
    t ∣ h^2+1 := by
  have hp2 : (p:ZMod t)^2+1 = 0 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod t) he
    push_cast at hc
    rwa [ZMod.natCast_self,mul_zero] at hc
  have hph : (1:ZMod t) = p*h := by
    have hc := congrArg (Nat.cast : ℕ → ZMod t) hh
    push_cast at hc
    simpa only [ZMod.natCast_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using hc
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  linear_combination (h:ZMod t)^2 * hp2 + (1+(p:ZMod t)*h)*hph

private lemma small_flip {p t h : ℕ} (ht : 4 ≤ t) (htp : t^3 < p^2)
    (hh : t^2+t+1 = p*h) (hd : t ∣ h^2+1) : t = h^2+1 := by
  have hpos : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hh)
  have hle : h^2 < t+3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t^3)
    calc
      _ < h^2*p^2 := Nat.mul_lt_mul_of_pos_left htp (by positivity)
      _ = (t^2+t+1)^2 := by rw [hh]; ring
      _ < (t+3)*t^3 := by
        have h2 : 2*t+1 < t^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_right (t^2) ht]
  obtain ⟨v,hv⟩ := hd
  have hv2 : v < 2 := Nat.lt_of_mul_lt_mul_left (a:=t) (by omega)
  interval_cases v
  · omega
  · simpa using hv.symm

theorem classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hpr : p ∣ r^3-1) (hrp : r ∣ p^4-1) (hlt : p^4 < r^3) :
    p = 37 ∧ r = 137 := by
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨i,hi⟩ := op; omega
  have hlt' : p < r := by
    by_contra! h
    exact hlt.not_ge ((Nat.pow_le_pow_left h 3).trans (Nat.pow_le_pow_right hp.pos (by decide)))
  have hlt2 : p+1 < r := by
    obtain ⟨i,hi⟩ := op
    obtain ⟨j,hj⟩ := orr
    omega
  have hf : p^4-1 = (p-1)*((p+1)*(p^2+1)) := by
    zify [hp1.le,Nat.one_le_pow 4 p hp.pos]
    ring
  rw [hf] at hrp
  have hd := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨t,he⟩ := (hr.dvd_mul.mp hd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) hlt2)
  have hev : Even (r*t) := by rw [← he]; exact op.pow.add_odd (by decide)
  have het : Even t := (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr orr)
  have ht : 1 < t := by
    have hpos : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he)
    obtain ⟨k,hk⟩ := het
    omega
  have htp := size hp3 op het he hlt
  have hdiv := second_factor hp hr ht htp he hpr
  by_cases ht2 : t = 2
  · subst t
    have hp7 := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hdiv).resolve_left hp1.ne'
    subst p
    have hr25 : r = 25 := by omega
    subst r
    exact (by decide : ¬ Nat.Prime 25) hr |>.elim
  obtain ⟨h,hh⟩ := hdiv
  have ht4 : 4 ≤ t := by obtain ⟨k,hk⟩ := het; omega
  have hte := small_flip ht4 htp hh (flip he hh)
  have hd3 : h ∣ 3 := by
    rw [hte] at hh
    have hc := congrArg (Nat.cast : ℕ → ZMod h) hh
    push_cast at hc
    rw [ZMod.natCast_self] at hc
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination hc
  have hh3 := (Nat.prime_three.eq_one_or_self_of_dvd h hd3).resolve_left
    (by intro hh1; rw [hh1] at hte; omega)
  subst h
  have ht10 : t = 10 := by omega
  subst t
  have hp37 : p=37 := by omega
  subst p
  exact ⟨rfl,by omega⟩

theorem fourth_cube {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hpr : p ∣ r^3-1) (hrp : r ∣ p^4-1) (hlt : p^4 < r^3) :
    ppd (p^4) 4 ≠ ppd (r^3) 4 := by
  obtain ⟨rfl,rfl⟩ := classify hp op hr orr hpr hrp hlt
  intro same
  have hm : 5 ∈ ppd (137^3) 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro i hi hi'
    interval_cases i <;> decide
  rw [← same] at hm
  exact hm.2.2 1 (by decide) (by decide) (by decide)

end MO134257FourThree

namespace MO134257Gap
open OMA.S_mo_134257
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9f0ca6b3f642456d932df19048899356316b5697/reductions/mo-134257.R1.lean (via LTS Wiki)
private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma ppd_order {q n s : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private lemma order_two_pow {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ x ^ (2 ^ (k + 1)) = 1 ∧ x ^ (2 ^ k) ≠ 1 := by
  constructor
  · intro h
    obtain ⟨full, short⟩ := (orderOf_eq_iff (by positivity)).mp h
    exact ⟨full, short _ (by simp [pow_succ]) (by positivity)⟩
  · rintro ⟨full, short⟩
    exact orderOf_eq_prime_pow (p := 2) short full

private lemma four_factors {q s : ℕ} (hq : Odd q) :
    s ∈ ppd q 4 ↔ s ∈ ((q ^ 2 + 1) / 2).primeFactors := by
  have ⟨hh, ho⟩ := half_spec hq
  rw [ppd_order hq.pos (by decide), Nat.mem_primeFactors_of_ne_zero ho.pos.ne']
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have criterion : orderOf (q : ZMod s) = 4 ↔
      (q : ZMod s) ^ 4 = 1 ∧ (q : ZMod s) ^ 2 ≠ 1 := order_two_pow _ 1
  rw [criterion]
  by_cases h2 : s = 2
  · subst s
    have hq1 : (q : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hq
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hq1, ho.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm h2)⟩
    have hf : s ∣ (q ^ 2 + 1) / 2 ↔ s ∣ q ^ 2 + 1 := by
      conv_rhs => rw [← hh]
      rw [hs.dvd_mul, or_iff_right (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))]
    rw [hf, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨h4, hsq⟩
      exact (sq_eq_one_iff.mp (by simpa only [← pow_mul] using h4)).resolve_left hsq
    · intro h
      have hf' : (q : ZMod s) ^ 4 = ((q : ZMod s) ^ 2) ^ 2 := by rw [← pow_mul]
      exact ⟨by rw [hf', h]; norm_num, h ▸ ZMod.neg_one_ne_one⟩

private lemma supported_dvd {A x t : ℕ} (hA : Odd A) (ht : Odd t)
    (hdiv : A ∣ x ^ t + 1) (cover : ∀ s ∈ A.primeFactors, s ∣ x + 1) :
    A ∣ (x + 1) * t := by
  apply (Nat.factorization_le_iff_dvd hA.pos.ne' (mul_ne_zero (Nat.succ_ne_zero x) ht.pos.ne')).mp
  intro s
  by_cases hm : s ∈ A.primeFactors
  · have hs := Nat.prime_of_mem_primeFactors hm
    have : Fact s.Prime := ⟨hs⟩
    have hsodd : Odd s := hs.odd_of_ne_two (fun e => hA.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hm))
    have hx : ¬s ∣ x := fun hd => hs.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (cover s hm))
    have hval := padicValNat.pow_add_pow (x := x) (y := 1) hsodd (cover s hm) hx ht
    have hle := (Nat.factorization_le_iff_dvd hA.pos.ne' (by positivity)).mpr hdiv s
    rw [Nat.factorization_mul (by omega : x + 1 ≠ 0) ht.pos.ne', Finsupp.add_apply]
    simp only [one_pow] at hval
    simpa only [Nat.factorization_def _ hs, hval] using hle
  · have hz : A.factorization s = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hm
    simp [hz]

private lemma growth {x n : ℕ} (hx : 6 ≤ x) (hn : 2 ≤ n) :
    2 * (x + 1) * n ≤ x ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right x hx]
  | succ n hn ih =>
    have hstep : 2 * (x + 1) ≤ 2 * (x + 1) * n :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [pow_succ, Nat.mul_succ]
    nlinarith [Nat.mul_le_mul_left (x ^ n) (show 2 ≤ x by omega)]

/-- The least common multiple of the orders at the odd primes dividing the
quadratic factor of an odd power base is four times its exponent. -/
theorem period_pow {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n) :
    (((r ^ n) ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  let A := ((r ^ n) ^ 2 + 1) / 2
  let L := A.primeFactors.lcm (fun s => orderOf (r : ZMod s))
  change L = 4 * n
  have ⟨hA, hodd⟩ := half_spec (hr.pow (n := n))
  change 2 * A = (r ^ n) ^ 2 + 1 at hA
  change Odd A at hodd
  have hbase : 3 ≤ r ^ n := hr3.trans (le_self_pow (by omega) hn.ne')
  have hlarge : 1 < A := by nlinarith [Nat.mul_le_mul hbase hbase]
  have hpow (s : ℕ) (hs : s ∈ A.primeFactors) :
      (r : ZMod s) ^ (4 * n) = 1 ∧ (r : ZMod s) ^ (2 * n) ≠ 1 := by
    have horder := ((ppd_order (pow_pos hr.pos n) (by decide : 0 < 4)).mp
      ((four_factors (hr.pow (n := n))).mpr hs)).2
    rw [Nat.cast_pow] at horder
    have htest := (order_two_pow ((r : ZMod s) ^ n) 1).mp horder
    simpa only [← pow_mul, Nat.mul_comm n, Nat.reducePow, Nat.reduceAdd] using htest
  have hfull : L ∣ 4 * n :=
    Finset.lcm_dvd fun s hs => orderOf_dvd_iff_pow_eq_one.mpr (hpow s hs).1
  have hlocal {s : ℕ} (hs : s ∈ A.primeFactors) : (r : ZMod s) ^ L = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hs)
  -- An even quotient would make r^(2*n) equal to one at a primitive prime.
  obtain ⟨t, ht⟩ := hfull
  have hot : Odd t := by
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd hlarge.ne'
    have hm := hs.mem_primeFactors hd hodd.pos.ne'
    have he : 2 * n = L * j := by rw [hj, Nat.mul_add] at ht; omega
    exact (hpow s hm).2 (by rw [he, pow_mul, hlocal hm, one_pow])
  have h4 : 4 ∣ L := by
    have hc : Nat.Coprime 4 t := (Nat.prime_two.coprime_iff_not_dvd.mpr hot.not_two_dvd_nat).pow_left 2
    exact hc.dvd_of_dvd_mul_right (ht ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4
  have hnt : n = d * t := by rw [hd, Nat.mul_assoc] at ht; omega
  have hdpos : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hnt; omega
  let x := r ^ (2 * d)
  have hx : 6 ≤ x := by
    have hd1 : r ≤ r ^ d := le_self_pow (by omega) hdpos.ne'
    change 6 ≤ r ^ (2 * d)
    rw [Nat.mul_comm, pow_mul]
    nlinarith [Nat.mul_le_mul (hr3.trans hd1) (hr3.trans hd1)]
  have hbig : 2 * A = x ^ t + 1 := by
    rw [hA, hnt]
    simp only [x, ← pow_mul]
    ring_nf
  have ha : A ∣ x ^ t + 1 := hbig ▸ dvd_mul_left A 2
  -- Since t is odd and r^(4*d) is one locally, every prime of A divides x+1.
  have hcover (s : ℕ) (hs : s ∈ A.primeFactors) : s ∣ x + 1 := by
    have htop := (Nat.dvd_of_mem_primeFactors hs).trans ha
    have hp : (r : ZMod s) ^ (4 * d) = 1 := hd ▸ hlocal hs
    obtain ⟨u, hu⟩ := hot
    have he : (2 * d) * t = (4 * d) * u + 2 * d := by rw [hu]; ring
    rw [← ZMod.natCast_eq_zero_iff] at htop ⊢
    dsimp only [x] at htop ⊢
    push_cast at htop ⊢
    rwa [← pow_mul, he, pow_add, pow_mul (r : ZMod s) (4 * d) u, hp, one_pow, one_mul] at htop
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x) hot.pos) (supported_dvd hodd hot ha hcover)
  -- Lifting the exponent bounds A by (x+1)*t. Exponential growth forces t=1.
  have ht1 : t = 1 := by
    by_contra h
    have hgrowth := growth hx (show 2 ≤ t by have := hot.pos; omega)
    nlinarith
  simpa [ht1] using ht.symm

/-- Agreement at index four recovers the exponent of the partner from the
first prime power and the partner base alone. -/
theorem period_of_agreement {q r n : ℕ} (hq : Odd q) (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n)
    (same : ppd q 4 = ppd (r ^ n) 4) :
    ((q ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  have hs : ((q ^ 2 + 1) / 2).primeFactors = (((r ^ n) ^ 2 + 1) / 2).primeFactors := by
    ext s
    rw [← four_factors hq, ← four_factors hr.pow, same]
  rw [hs]
  exact period_pow hr hr3 hn

/-- A singleton at index four rules out every nontrivial odd factor of the exponent. -/
lemma singleton_four_no_odd_factor {r b s t : ℕ} (hr : r.Prime) (hor : Odd r)
    (hb : 0 < b) (ht : 1 < t) (hot : Odd t) (htb : t ∣ b) (he : ppd (r^b) 4 = {s}) :
    False := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    have ho := hor.not_two_dvd_nat
    omega
  obtain ⟨d, rfl⟩ := htb
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by simp [hz] at hb
  have hlt : d < t*d := by nlinarith
  have hdper := period_pow hor hr3 hd
  have hne : (ppd (r^d) 4).Nonempty := by
    by_contra hn
    have hem : (((r^d)^2 + 1)/2).primeFactors = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      exact hn ⟨z, (four_factors hor.pow).mpr hz⟩
    rw [hem, Finset.lcm_empty] at hdper
    omega
  have hsub : ppd (r^d) 4 ⊆ ppd (r^(t*d)) 4 := by
    intro z hz
    obtain ⟨hzp, hzo⟩ := (ppd_order (pow_pos hr.pos d) (by decide : 0 < 4)).mp hz
    have hcop : Nat.Coprime (orderOf ((r^d : ℕ) : ZMod z)) t := by
      rw [hzo]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hot.not_two_dvd_nat).pow_left 2
    apply (ppd_order (pow_pos hr.pos (t*d)) (by decide : 0 < 4)).mpr
    refine ⟨hzp, ?_⟩
    rw [Nat.mul_comm t d, pow_mul, Nat.cast_pow, hcop.orderOf_pow, hzo]
  have heq : ppd (r^d) 4 = ppd (r^(t*d)) 4 := by
    refine Set.Subset.antisymm hsub ?_
    obtain ⟨z, hz⟩ := hne
    have hz' := hsub hz
    rw [he, Set.mem_singleton_iff] at hz'
    rw [he, ← hz']
    exact Set.singleton_subset_iff.mpr hz
  have hper := period_of_agreement hor.pow hor hr3 hb heq
  omega

lemma safe_two {r b s ℓ : ℕ} (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hℓ : ℓ.Prime) (hoℓ : Odd ℓ) (hℓb : ℓ ∣ b) (he : ppd (r^b) 4 = {s}) : False :=
  singleton_four_no_odd_factor hr hor hb hℓ.one_lt hoℓ hℓb he

lemma safe_witness {r b ℓ : ℕ} (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hℓ : ℓ.Prime) (hoℓ : Odd ℓ) (hℓb : ℓ ∣ b) :
    ∃ s : ℕ, s ∈ ppd (r^b) 4 ∧ ℓ ∣ s-1 ∧ 4*ℓ ≤ s-1 := by
  let T := (((r^b)^2 + 1) / 2).primeFactors
  let o (s : ℕ) := orderOf (r : ZMod s)
  have hr3 : 3 ≤ r := by have := hr.two_le; have := hor.not_two_dvd_nat; omega
  have hperiod : T.lcm o = 4*b := period_pow hor hr3 hb
  have hd : ℓ ∣ T.lcm o := by
    rw [hperiod]
    exact dvd_mul_of_dvd_right hℓb 4
  obtain ⟨s, hs, hℓo⟩ := (hℓ.prime.dvd_finsetProd_iff o).mp (hd.trans (T.lcm_dvd_prod o))
  have hppd : s ∈ ppd (r^b) 4 := (four_factors hor.pow).mpr hs
  have hsp := hppd.1
  have : Fact s.Prime := ⟨hsp⟩
  have hfour := ((ppd_order (pow_pos hr.pos b) (by decide : 0 < 4)).mp hppd).2
  rw [Nat.cast_pow] at hfour
  have hnz : (r : ZMod s) ≠ 0 := by
    intro hz
    simp [hz, zero_pow hb.ne', orderOf_zero] at hfour
  have hs1 : o s ∣ s-1 := ZMod.orderOf_dvd_card_sub_one hnz
  have h4 : 4 ∣ o s := by
    rw [← hfour]
    exact orderOf_pow_dvd b
  have hcop : Nat.Coprime 4 ℓ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hoℓ.not_two_dvd_nat).pow_left 2
  exact ⟨s, hppd, hℓo.trans hs1, Nat.le_of_dvd (Nat.sub_pos_of_lt hsp.one_lt)
    ((hcop.mul_dvd_of_dvd_of_dvd h4 hℓo).trans hs1)⟩

lemma safe_order {p r b : ℕ} (hp : p.Prime) (hr : r.Prime) (he : p=2*r+1)
    (hd : p ∣ r^b-1) : r ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  have hr2 := hr.two_le
  have hn : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr.pos (by omega)
  have hord (k : ℕ) : p ∣ r^k-1 ↔ orderOf (r : ZMod p) ∣ k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow k r hr.pos),
      Nat.cast_one, Nat.cast_pow, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  have hd' := (hord b).mp hd
  have hd2 : orderOf (r : ZMod p) ∣ 2*r := by
    rw [show 2*r = p-1 by omega]
    exact ZMod.orderOf_dvd_card_sub_one hn
  by_contra h
  have hc := (hr.coprime_iff_not_dvd.mpr (fun he' => h (he'.trans hd'))).symm
  have he2 := (hord 2).mpr (hc.dvd_of_dvd_mul_right hd2)
  rw [show r^2-1 = (r-1)*(r+1) by
    rw [Nat.sub_mul, one_mul, show r*(r+1)=r^2+r by ring]; omega] at he2
  rcases hp.dvd_mul.mp he2 with hm|hm
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hm
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hm

lemma gap_arithmetic {k m n l : ℕ} (hl : l.Prime) (ol : Odd l)
    (hm : 0 < m) (hn : 0 < n) (he : 2*(m*n*l+(m+n)) = k^2*l + 2*k) :
    2*l < k^2 := by
  have hpos := hl.pos
  have hsum : k < m+n := by
    by_contra! h
    have hc : 2*(m*n) < k^2 := by
      nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_pos hm hm]
    have hg := Nat.mul_lt_mul_of_pos_right hc hpos
    nlinarith
  have hd : l ∣ 2*((m+n)-k) := by
    have he' : 2*(m+n)+2*m*n*l = k^2*l+2*k := by linarith
    rw [Nat.mul_sub, show 2*(m+n)-2*k = k^2*l-2*m*n*l by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hn2 : ¬ l ∣ 2 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
    exact ol.not_two_dvd_nat (by rw [h2])
  have hd' := (hl.dvd_mul.mp hd).resolve_left hn2
  have hub := Nat.le_of_dvd (Nat.sub_pos_of_lt hsum) hd'
  have hmn : l ≤ m*n := by
    have hk : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      rw [hk0] at he
      simp at he
      omega
    have haux : m+n ≤ m*n+1 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn)
      nlinarith
    omega
  by_contra! hf
  nlinarith [Nat.mul_le_mul_right l (hf.trans (Nat.mul_le_mul_left 2 hmn))]

lemma split_gap {x s l k : ℕ} (hl : l.Prime) (ol : Odd l) (ox : Odd x)
    (hx : x = k*l+1) (hs : 1 < s) (hs1 : l ∣ s-1)
    (hd : s ∣ (x^2+1)/2) (hneq : (x^2+1)/2 ≠ s) :
    2*l < k^2 := by
  have hx2 : 2*((x^2+1)/2) = x^2+1 := by
    obtain ⟨j,hj⟩ : Odd (x^2) := ox.pow
    omega
  obtain ⟨t,ht⟩ := hd
  have ht1 : 1 < t := by
    have hpos : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < s*t)
    by_contra! h
    rw [show t = 1 by omega, mul_one] at ht
    contradiction
  have hlpos := hl.pos
  obtain ⟨m,hm⟩ := hs1
  have hs2 : s = m*l+1 := by rw [mul_comm]; omega
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < l*m)
  have ht2 : l ∣ t-1 := by
    have he : 2*(t-1) = k^2*l^2+2*k*l-2*m*l*t := by
      rw [ht,hs2,hx] at hx2
      have he' : 2*t+2*m*l*t = k^2*l^2+2*k*l+2 := by linarith
      rw [Nat.mul_sub]
      omega
    have hc : l ∣ 2*(t-1) := by
      rw [he,show k^2*l^2+2*k*l=(k^2*l+2*k)*l by ring,
        show 2*m*l*t = 2*m*t*l by ring]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have hn2 : ¬ l ∣ 2 := by
      intro h
      have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
      exact ol.not_two_dvd_nat (by rw [h2])
    exact (hl.dvd_mul.mp hc).resolve_left hn2
  obtain ⟨n,hn⟩ := ht2
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < l*n)
  have ht3 : t = n*l+1 := by rw [mul_comm]; omega
  apply gap_arithmetic hl ol hm0 hn0
  apply Nat.eq_of_mul_eq_mul_left hlpos
  rw [ht,hs2,ht3,hx] at hx2
  linarith

/-- If agreement holds at four, any odd prime l dividing both the
exponent b and x-1 is limited by the size of its cofactor k. -/
theorem common_factor_bound {x r b l k : ℕ} (ox : Odd x)
    (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hl : l.Prime) (ol : Odd l) (hb' : l ∣ b) (hx : x = k*l+1)
    (same : ppd x 4 = ppd (r^b) 4) : 2*l < k^2 := by
  obtain ⟨s,hs,hd,_⟩ := safe_witness hr hor hb hl ol hb'
  have hs' : s ∈ ppd x 4 := same.symm ▸ hs
  apply split_gap hl ol ox hx hs.1.one_lt hd (Nat.dvd_of_mem_primeFactors ((four_factors ox).mp hs'))
  intro he
  apply safe_two hr hor hb hl ol hb' (s := s)
  rw [← same]
  ext t
  rw [four_factors ox, he, hs.1.primeFactors]
  simp

/-- For p = 2r+1 prime with r an odd prime, index four always distinguishes
p and r^b when p divides r^b - 1. -/
theorem safe_prime {p r b : ℕ} (hp : p.Prime) (hr : r.Prime) (hor : Odd r)
    (hb : 0 < b) (he : p = 2*r+1) (hd : p ∣ r^b-1) :
    ppd p 4 ≠ ppd (r^b) 4 := by
  intro same
  have hop : Odd p := ⟨r,he⟩
  have h := common_factor_bound hop hr hor hb hr hor (safe_order hp hr he hd) he same
  have := hr.two_le
  omega

end MO134257Gap

namespace MO134257Cofactor
open OMA.S_mo_134257 MO134257Repunit MO134257Gap

lemma three_mod' {p c d : ℕ} (hp : 1 < p) (hn : ¬ 3 ∣ p) (op : Odd p)
    (hr : (p^2+p+1).Prime) (ht : (p+1)^2+1=5^c*13^d) :
    (c+d)%4 = 0 ∨ (c+d)%4 = 3 := by
  have h3 : p % 3 = 2 := by
    have h3p : p % 3 ≠ 0 := by
      exact fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have h3r : p % 3 ≠ 1 := by
      intro hp1
      have hd : 3 ∣ p^2+p+1 := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, Nat.add_mod (p^2) p, Nat.pow_mod, hp1])
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      nlinarith
    omega
  have hmod : 2^c % 3 = 1 := by
    have H := congrArg (· % 3) ht
    rw [Nat.add_mod, Nat.pow_mod, Nat.add_mod p 1, h3, Nat.mul_mod, Nat.pow_mod 5, Nat.pow_mod 13] at H
    norm_num at H
    exact H.symm
  have hev : Even c := by
    rcases Nat.even_or_odd c with h|⟨k,hk⟩
    · exact h
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hmod
    norm_num at hmod
  have h16 : ((13:ZMod 16) ^ (c+d)) = 1 ∨ ((13:ZMod 16) ^ (c+d)) = 5 := by
    have He : (5:ZMod 16)^c = 13^c := by
      obtain ⟨k,hk⟩ := hev
      rw [hk, ← two_mul, pow_mul, pow_mul, show (5:ZMod 16)^2 = 13^2 by decide]
    have ht' := congrArg (Nat.cast : ℕ → ZMod 16) ht
    push_cast at ht'
    rw [He, ← pow_add] at ht'
    rw [← ht']
    obtain ⟨k,hk⟩ := op
    rw [hk]
    push_cast
    exact (by decide : ∀ z : ZMod 16, (2*z+1+1)^2+1=1 ∨ (2*z+1+1)^2+1=5) k
  have hq : (13 : ZMod 16)^(c+d) = 13^((c+d)%4) := by
    conv => lhs; rw [← Nat.mod_add_div (c+d) 4, pow_add, pow_mul, show (13:ZMod 16)^4=1 by decide,
      one_pow, mul_one]
  rw [hq] at h16
  have hle : (c+d)%4 < 4 := Nat.mod_lt _ (by decide)
  generalize (c+d)%4 = m at *
  interval_cases m <;> revert h16 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem rep_three' {p b : ℕ} (hp : 1 < p) (h3p : 3 ∣ p → ∃ e : ℕ, p=3^e) (op : Odd p) (hr : (p^2+p+1).Prime)
    (hb : 0 < b) (h4 : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4)
    (h8 : ppd (p^3) 8 = ppd ((p^2+p+1)^b) 8) : False := by
  obtain ⟨c,d,ht⟩ := three_smooth hp op hb h4
  have hor : Odd (p^2+p+1) := (op.pow.add_odd op).add_odd (by decide)
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hr.one_lt (by decide : (2:ℕ) ≠ 0)) hor.pow
  have he : ((p^2+p+1 : ℕ) : ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hd
  have hq : ((p^3:ℕ) : ZMod s)^4 = -1 := by
    let : Fact s.Prime := ⟨hs⟩
    exact transfer hs2 (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0))
      (one_lt_pow₀ hr.one_lt hb.ne') (three_odd hp op hb h4) (Or.inr rfl) h8 he
  push_cast at hq he
  by_cases hdiv : 3 ∣ p
  · obtain ⟨e,rfl⟩ := h3p hdiv
    have hoe : Odd e := by
      rcases Nat.even_or_odd e with ⟨j,hj⟩|ho
      · exfalso
        rw [hj, ← two_mul, Nat.mul_comm, pow_mul] at hp hr
        have hj1 : 1 < (3:ℕ)^j := by
          by_contra! h
          exact hp.not_ge (by simpa using Nat.pow_le_pow_left h 2)
        let t := 3^j
        have ht1 : t < t^2 := by dsimp [t]; nlinarith
        have hf : (t^2)^2+t^2+1 = (t^2-t+1)*(t^2+t+1) := by
          rw [Nat.add_mul, Nat.sub_mul]
          have hle : t*(t^2+t+1) ≤ t^2*(t^2+t+1) := Nat.mul_le_mul_right _ ht1.le
          have H : (t^2)^2+t^2+1+t*(t^2+t+1) = t^2*(t^2+t+1)+1*(t^2+t+1) := by ring
          omega
        have hu := hr.eq_one_or_self_of_dvd _ (show t^2-t+1 ∣ (t^2)^2+t^2+1 from ⟨_,hf⟩)
        change t^2-t+1 = 1 ∨ t^2-t+1 = (t^2)^2+t^2+1 at hu
        omega
      · exact ho
    push_cast at hq he
    have hq' : ((3:ZMod s)^24)^e = 1 := by
      rw [pow_right_comm, show 24 = 3*4*2 by rfl, pow_mul, pow_mul, hq]
      norm_num
    rcases three_candidates hs hs2 hq he with rfl|rfl
    · rw [show (3:ZMod 97)^24 = -1 by decide, hoe.neg_one_pow] at hq'
      exact (by decide : (-1:ZMod 97) ≠ 1) hq'
    · rw [show (3:ZMod 193)^24 = -1 by decide, hoe.neg_one_pow] at hq'
      exact (by decide : (-1:ZMod 193) ≠ 1) hq'
  have hc := three_mod' hp hdiv op hr ht
  rcases three_candidates hs hs2 hq he with rfl|rfl
  · exact three_test (j:=24) (x:=22) hq he ht hc (by decide) (by decide) (by decide) (by decide)
  · exact three_test (j:=48) (x:=112) hq he ht hc (by decide) (by decide) (by decide) (by decide)

/-- No prime repunit r = (p^a - 1) / (p - 1) can be a partner base,
for any positive power of r. -/
theorem power_repunit {p r a b : ℕ} (hp : 1 < p) (h3p : 3 ∣ p → ∃ e : ℕ, p=3^e) (hr : r.Prime)
    (op : Odd p) (ho : Odd r) (hb : 0 < b) (hh : p^a+r=p*r+1) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  intro he
  have hp1 := hp
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := op; omega
  have hx : p^a-1=(p-1)*r := by rw [Nat.sub_mul,one_mul]; omega
  have h2 : ¬ 2 ∣ a := by
    intro h
    have hd := Nat.pow_sub_one_dvd_pow_sub_one p h
    rw [hx,show p^2-1=(p-1)*(p+1) by
      rw [Nat.sub_mul,one_mul,show p*(p+1)=p^2+p by ring]; omega] at hd
    have h2 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hh2 := (hr.eq_one_or_self_of_dvd _ h2).resolve_left (by omega)
    obtain ⟨j,hj⟩ := op
    obtain ⟨k,hk⟩ := ho
    omega
  by_cases h3 : 3 ∣ a
  · have hd := Nat.pow_sub_one_dvd_pow_sub_one p h3
    have heq : p^3-1=(p-1)*(p^2+p+1) := by
      rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]
      omega
    rw [hx,heq] at hd
    have h3d := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hr3 := (hr.eq_one_or_self_of_dvd _ h3d).resolve_left (by omega)
    subst r
    have hq : p^a=p^3 := by nlinarith
    rw [hq] at he
    exact rep_three' hp h3p op hr hb (he 4 (by decide)) (he 8 (by decide))
  · exact rep_six hp3 hr.one_lt hb h2 h3 hh (he 6 (by decide))

lemma transfer_exponent {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (_ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ppd (p^a) 4 = ppd (r^b) 4) (hg : k^2 ≤ 2*r) : p ∣ r^k-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ r ∣ b := fun hd => hg.not_gt (common_factor_bound op.pow hr orr hb hr orr hd he same)
  have hdb := (ord_dvd hr.one_lt b).mp h
  have hc := (hr.coprime_iff_not_dvd.mpr (fun he' => hn (he'.trans hdb))).symm
  have hnz : (r:ZMod p) ≠ 0 := by
    intro hz
    rw [orderOf_dvd_iff_pow_eq_one,hz,zero_pow hb.ne'] at hdb
    exact zero_ne_one hdb
  have hpa : p-1 ∣ k*r := by
    have hd := Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd a)
    rwa [pow_one, he, Nat.add_sub_cancel] at hd
  exact (ord_dvd hr.one_lt k).mpr
    (hc.dvd_of_dvd_mul_right ((ZMod.orderOf_dvd_card_sub_one hnz).trans hpa))

lemma even_cofactor {p r a k : ℕ} (op : Odd p) (orr : Odd r) (he : p^a = k*r+1) :
    Even k := by
  have hodd : Odd (p^a) := op.pow
  obtain ⟨t,ht⟩ := hodd
  have heven : Even (k*r) := ⟨t,by omega⟩
  exact (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr orr)

lemma cofactor_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ppd (p^a) 4 = ppd (r^b) 4) (hg : k^2 ≤ 2*r) : p ∣ k^k-1 := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right
    (by have := one_lt_pow₀ hp.one_lt ha.ne'; omega : 0 < k*r)
  have hd := transfer_exponent hp hr op orr ha hb he h same hg
  rw [ord_dvd hr.one_lt, orderOf_dvd_iff_pow_eq_one] at hd
  have he' := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at he'
  rw [ZMod.natCast_self,zero_pow ha.ne'] at he'
  have he1 : (k:ZMod p)*r = -1 := by linear_combination -he'
  have hpow := congrArg (fun t : ZMod p => t^k) he1
  simp only [mul_pow, hd, mul_one, (even_cofactor op orr he).neg_pow, one_pow] at hpow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow k k hk),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero]
  exact hpow

/-- Agreement forces a to be the *first* exponent giving 1 modulo k. -/
theorem exact_order {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    orderOf (p:ZMod k) = a := by
  let d := orderOf (p:ZMod k)
  have hd : d ∣ a := (ord_dvd hp.one_lt a).mp (by rw [he,Nat.add_sub_cancel]; exact dvd_mul_right _ _)
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  have hkl : k ∣ p^d-1 := (ord_dvd hp.one_lt d).mpr dvd_rfl
  have hx1 := one_lt_pow₀ hp.one_lt hdp.ne'
  have hkle := Nat.le_of_dvd (Nat.sub_pos_of_lt hx1) hkl
  change d = a
  by_contra hn
  obtain ⟨t,ht⟩ := hd
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hsq : (p^d)^2 ≤ p^a := by
    rw [← pow_mul,ht]
    exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ ht2)
  have hlarge : p^d-1 < r := by
    by_contra! h
    have hlow : k*r ≤ (p^d-1)^2 := by rw [sq]; exact Nat.mul_le_mul hkle h
    rw [show p^d = (p^d-1)+1 by omega] at hsq
    have hpos : 0 < p^d-1 := Nat.sub_pos_of_lt hx1
    nlinarith only [hpos, hlow, hsq, he]
  have hrc := (hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hx1) hlarge)).symm
  have hdiv := Nat.pow_sub_one_dvd_pow_sub_one p (show d ∣ a from ⟨t,ht⟩)
  rw [he, Nat.add_sub_cancel] at hdiv
  have hk := Nat.dvd_antisymm hkl (hrc.dvd_of_dvd_mul_right hdiv)
  have ht3 : 3 ∣ p^d → ∃ e : ℕ, p^d = 3^e := by
    intro h
    have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    exact ⟨d, by rw [hp3]⟩
  have he' : (p^d)^t + r = p^d*r + 1 := by
    rw [← pow_mul, ← ht,he]
    have hh : p^d = k+1 := by rw [hk, Nat.sub_add_cancel hx1.le]
    rw [hh]; ring
  apply power_repunit hx1 ht3 hr op.pow orr hb he'
  rw [← pow_mul, ← ht]
  exact same

theorem exponent_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    a ∣ k.totient ∧ a ≤ k/2 := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right
    (by have := one_lt_pow₀ hp.one_lt ha.ne'; omega : 0 < k*r)
  have hc : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hz : p ∣ k*r+1 := he ▸ dvd_pow_self _ ha.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd r)).mpr hz)
  have hd : a ∣ k.totient := by
    rw [← exact_order hp hr op orr ha hb he same, ← ord_dvd hp.one_lt]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp (Nat.ModEq.pow_totient hc).symm
  refine ⟨hd,(Nat.le_of_dvd (Nat.totient_pos.mpr hk) hd).trans ?_⟩
  have even_phi (j : ℕ) (hj : Even j) (hj0 : 0 < j) : 2*j.totient ≤ j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨i,hi⟩ := hj
      rw [hi, ← two_mul] at hj0 ⊢
      rcases Nat.even_or_odd i with h|h
      · rw [Nat.totient_two_mul_of_even h]
        exact Nat.mul_le_mul_left 2 (ih i (by omega) h (by omega))
      · rw [Nat.totient_two_mul_of_odd h]
        exact Nat.mul_le_mul_left 2 (Nat.totient_le _)
  have := even_phi k (even_cofactor op orr he) hk
  omega

/-- In the nonprime case the base is below k. -/
lemma base_lt_cofactor {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 2 ≤ a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    p < k := by
  by_contra! hh
  have hpa := Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd a)
  rw [pow_one,he,Nat.add_sub_cancel] at hpa
  have hsq := Nat.pow_le_pow_right hp.pos ha
  have hpr : p-1 < r := by
    by_contra! h
    have := Nat.mul_le_mul hh h
    rw [Nat.mul_sub, mul_one] at this
    have hle : p ≤ p*p := Nat.le_mul_of_pos_left _ hp.pos
    rw [sq] at hsq
    have := hp.two_le
    omega
  have hp' := hp.one_lt
  have hrc := (hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp') hpr)).symm
  have hdiv := hrc.dvd_of_dvd_mul_right hpa
  have hk : 0 < k := Nat.pos_of_mul_pos_right (by nlinarith : 0 < k*r)
  have hlow := Nat.le_of_dvd hk hdiv
  have hne : k ≠ p := fun heq => (Nat.not_even_iff_odd.mpr op)
    (heq ▸ even_cofactor op orr he)
  have heq : k = p-1 := by omega
  have hdiv' : k ∣ p^1-1 := by rw [heq, pow_one]
  rw [ord_dvd hp.one_lt, exact_order hp hr op orr (by omega) hb he same] at hdiv'
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv'
  omega

/-- For any odd prime power satisfying the three support equalities, once
k ≥ 6 the power itself is strictly below k^(k/2). -/
theorem uniform_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m)
    (hk : 6 ≤ k) : p^a < k^(k/2) := by
  by_cases ha2 : 2 ≤ a
  · have hpk := base_lt_cofactor hp hr op orr ha2 hb he same
    have hab := (exponent_bound hp hr op orr ha hb he same).2
    exact (Nat.pow_lt_pow_left hpk ha.ne').trans_le (Nat.pow_le_pow_right (by omega) hab)
  have ha1 : a = 1 := by omega
  subst a
  rw [pow_one] at he ⊢
  by_cases hg : k^2 ≤ 2*r
  · have hd := cofactor_bound hp hr op orr (by decide : 0 < 1) hb
      (by rwa [pow_one] : p^1=k*r+1) h (same 4 (by decide)) hg
    have hev := even_cofactor op orr (by rwa [pow_one] : p^1=k*r+1)
    have he2 : (k/2)*2 = k := Nat.div_mul_cancel hev.two_dvd
    let t := k^(k/2)
    have ht : 1 < t := one_lt_pow₀ (by omega : 1 < k) (by omega : k/2 ≠ 0)
    have hf : k^k-1 = (t-1)*(t+1) := by
      have hsq : t^2 = k^k := by dsimp [t]; rw [← pow_mul, he2]
      rw [← hsq, Nat.sub_mul, one_mul, show t*(t+1)=t^2+t by ring]
      omega
    rw [hf] at hd
    change p < t
    rcases hp.dvd_mul.mp hd with hm|hm
    · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hm
      omega
    · obtain ⟨u,hu⟩ := hm
      have hu1 : 2 ≤ u := by
        by_contra! hlt
        interval_cases u
        · omega
        · rw [mul_one,he] at hu
          have hkr : k^(k/2-1) = r := by
            apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k/2)]
            change k^(k/2)+1 = k*r+1 at hu
            omega
          exact orr.not_two_dvd_nat (hkr ▸ hev.two_dvd.trans
            (dvd_pow_self _ (by omega : k/2-1 ≠ 0)))
      have hle := Nat.mul_le_mul_left p hu1
      have := hp.two_le
      omega
  · have hlt := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hg) (by omega : 0 < k)
    have hr' := hr.two_le
    have hlt' : p < k^3 := by nlinarith
    exact hlt'.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
end MO134257Cofactor

namespace MO134257Cyclo
open Polynomial OMA.S_mo_134257 MO134257Repunit

private lemma cyclo_aux {K : Type*} [Field K] {z : K}
    (hz : z^2 = -1) (ht : (2 : K) ≠ 0) {n : ℕ} (ho : Odd n) :
    (eval z (cyclotomic n K))^2 = (if n = 1 then -2 else 1) * z^n.totient := by
  have hnz : z ≠ 0 := by rintro rfl; simp at hz
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f (d : ℕ) := (eval z (cyclotomic d K))^2
    let g (d : ℕ) := (if d = 1 then (-2:K) else 1) * z^d.totient
    have hself := n.mem_divisors_self ho.pos.ne'
    have hsmall : (n.divisors.erase n).prod f = (n.divisors.erase n).prod g := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hmem
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd ho.pos hdvd) hne) (ho.of_dvd_nat hdvd)
    have hprod : n.divisors.prod f = n.divisors.prod g := by
      have hsq : (z^n)^2 = -1 := by rw [pow_right_comm, hz, ho.neg_one_pow]
      dsimp only [f,g]
      rw [Finset.prod_pow, ← Polynomial.eval_prod,
        prod_cyclotomic_eq_X_pow_sub_one ho.pos, eval_sub, eval_pow, eval_X, eval_one,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient,
        Finset.prod_ite_eq' _ 1 (fun _ => (-2:K)), if_pos (Nat.one_mem_divisors.mpr ho.pos.ne')]
      linear_combination hsq
    rw [← Finset.prod_erase_mul _ f hself, ← Finset.prod_erase_mul _ g hself,
      hsmall] at hprod
    have hne : (n.divisors.erase n).prod g ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun d _ => mul_ne_zero ?_ (pow_ne_zero _ hnz)
      split_ifs
      · exact neg_ne_zero.mpr ht
      · exact one_ne_zero
    exact mul_left_cancel₀ hne hprod

theorem cyclo_square {K : Type*} [Field K] {z : K}
    (hz : z^2 = -1) (ht : (2 : K) ≠ 0) {a : ℕ} (ha : 1 < a) (oa : Odd a) :
    (eval z (cyclotomic a K))^2 = z^a.totient := by
  rw [cyclo_aux hz ht oa, if_neg (ne_of_gt ha), one_mul]

theorem odd_cyclo_dvd {p r a b : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (h4 : 4 ∣ a.totient * b)
    (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 := by
  intro same
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hp.one_lt op
  have : Fact s.Prime := ⟨hs⟩
  have ht : (2:ZMod s) ≠ 0 := by
    intro hc
    have hd2 : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by push_cast; exact hc)
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp hd2)
  have hz : (p:ZMod s)^2 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
    linear_combination hd
  have hx : ((p^a:ℕ):ZMod s)^2 = -1 := by
    rw [Nat.cast_pow, pow_right_comm, hz, oa.neg_one_pow]
  have hm : s ∈ ppd (r^b) 4 := by
    rw [← same]
    exact mem_pow (one_lt_pow₀ hp.one_lt oa.pos.ne') hs (order_pow2 hs2 (.inl rfl) hx)
  have hc : eval (p:ZMod s) (cyclotomic a (ZMod s)) = r := by
    have he := eval_intCast_map (Int.castRingHom (ZMod s)) (cyclotomic a ℤ) (p:ℤ)
    simpa only [map_cyclotomic_int, Int.cast_id, hr, Int.coe_castRingHom,
      Int.cast_natCast] using he
  have hsq := cyclo_square hz ht ha oa
  rw [hc] at hsq
  have h1 : ((r^b:ℕ):ZMod s)^2 = 1 := by
    rw [Nat.cast_pow, pow_right_comm, hsq, ← pow_mul]
    obtain ⟨k,hk⟩ := h4
    rw [hk, pow_mul, show 4=2*2 by rfl, pow_mul, hz]
    norm_num
  have hpos : 0 < (r^b)^2 := by
    by_contra! h
    have he := congrArg (Nat.cast : ℕ → ZMod s) (Nat.eq_zero_of_le_zero h)
    rw [Nat.cast_pow, h1, Nat.cast_zero] at he
    exact one_ne_zero he
  apply hm.2.2 2 (by decide) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, Nat.cast_pow, h1, sub_self]

theorem odd_cyclo {p r a b : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (h4 : 4 ∣ a.totient) (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 :=
  odd_cyclo_dvd hp op ha oa (dvd_mul_of_dvd_left h4 b) hr

theorem odd_cyclo_square {p r a : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^2) 4 := by
  have ha2 : 2 < a := by obtain ⟨k,hk⟩ := oa; omega
  exact odd_cyclo_dvd hp op ha oa (Nat.mul_dvd_mul (Nat.totient_even ha2).two_dvd
    (dvd_refl 2)) hr

theorem four_dvd_totient {a : ℕ} (ha : 1 < a) (oa : Odd a) (hna : ¬ IsPrimePow a) :
    4 ∣ a.totient := by
  obtain ⟨u,hu,v,hv,huv⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le ha).mp hna
  obtain ⟨hup,hua,_⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp,hva,_⟩ := Nat.mem_primeFactors.mp hv
  have hc := (Nat.coprime_primes hup hvp).mpr huv
  apply dvd_trans _ (Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hua hva))
  rw [Nat.totient_mul hc, Nat.totient_prime hup, Nat.totient_prime hvp]
  have he {n : ℕ} (hn : n ∣ a) : 2 ∣ n-1 := by
    obtain ⟨k,hk⟩ := oa.of_dvd_nat hn
    omega
  exact Nat.mul_dvd_mul (he hua) (he hva)

/-- At an odd index, a cyclotomic prime partner is ruled out by the three
support equalities alone, without the cross-divisibility hypotheses. -/
theorem odd_cyclo_partner {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (orr : Odd r) (oa : Odd a) (hb : 0 < b)
    (hc : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  intro same
  have ha : 1 < a := by
    by_contra! h
    rw [show a = 1 by have := oa.pos; omega, cyclotomic_one, eval_sub, eval_X, eval_one] at hc
    obtain ⟨i,hi⟩ := op
    obtain ⟨j,hj⟩ := orr
    omega
  by_cases hn : IsPrimePow a
  · obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff a).mp hn
    obtain _|k := k
    · omega
    have : Fact q.Prime := ⟨hq⟩
    have he := congrArg (eval (p:ℤ)) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ q k)
    rw [eval_mul, hc, eval_sub, eval_pow, eval_X, eval_one, eval_sub, eval_pow, eval_X, eval_one] at he
    have hrep : (p^(q^k))^q+r = (p^(q^k))*r+1 := by
      rw [← pow_mul, ← pow_succ]
      zify
      linarith only [he]
    have h3p (h : 3 ∣ p^(q^k)) : ∃ e : ℕ, p^(q^k) = 3^e := by
      have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      exact ⟨q^k,by rw [he']⟩
    apply MO134257Cofactor.power_repunit
      (one_lt_pow₀ hp.one_lt (pow_pos hq.pos k).ne') h3p hr op.pow orr hb hrep
    rw [← pow_mul, ← pow_succ]
    exact same
  · exact odd_cyclo hp op ha oa (four_dvd_totient ha oa hn) hc (same 4 (.inl rfl))

end MO134257Cyclo

namespace MO134257CycloEven
open Polynomial OMA.S_mo_134257 MO134257Repunit

private lemma cyclo_ne {K : Type*} [Field K] {z : K} {n : ℕ} (h : z^n ≠ 1) :
    eval z (cyclotomic n K) ≠ 0 := by
  have hd := eval_dvd (cyclotomic.dvd_X_pow_sub_one n K) (x := z)
  rw [eval_sub,eval_pow,eval_X,eval_one] at hd
  intro he
  rw [he,zero_dvd_iff,sub_eq_zero] at hd
  exact h hd

private lemma pow_ne_dvd {K : Type*} [Field K] {z : K} {d n : ℕ}
    (h : z^n ≠ 1) (hd : d ∣ n) : z^d ≠ 1 := by
  obtain ⟨t,rfl⟩ := hd
  intro he
  rw [pow_mul,he,one_pow] at h
  exact h rfl

private lemma reciprocal_sq {K : Type*} [Field K] {z w : K}
    (hw : w = z ∨ w*z=1) (hw0 : w ≠ 0) {n : ℕ} (h : z^n ≠ 1) :
    (eval w (cyclotomic n K))^2 * z^n.totient =
    (eval z (cyclotomic n K))^2 * w^n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; rw [he,pow_zero] at h; exact h rfl)
    let f (d : ℕ) := (eval w (cyclotomic d K))^2 * z^d.totient
    let g (d : ℕ) := (eval z (cyclotomic d K))^2 * w^d.totient
    have hself := n.mem_divisors_self hn.ne'
    have hsmall : (n.divisors.erase n).prod f = (n.divisors.erase n).prod g := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hmem
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne) (pow_ne_dvd h hdvd)
    have hprod : n.divisors.prod f = n.divisors.prod g := by
      dsimp only [f,g]
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow,
        ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn, eval_sub, eval_pow, eval_X,
        eval_one, Nat.sum_totient]
      rcases hw with rfl | he
      · rfl
      have he' : w^n*z^n=1 := by rw [← mul_pow,he,one_pow]
      linear_combination (w^n-z^n)*he'
    rw [← Finset.prod_erase_mul _ f hself, ← Finset.prod_erase_mul _ g hself,
      hsmall] at hprod
    have hne : (n.divisors.erase n).prod g ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro d hd
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
      exact mul_ne_zero (pow_ne_zero _ (cyclo_ne (pow_ne_dvd h hdiv))) (pow_ne_zero _ hw0)
    exact mul_left_cancel₀ hne hprod

theorem eigen_sq {K : Type*} [Field K] {z : K} {q n : ℕ} (hq : q.Prime)
    (hd : q ∣ n) (hz : z^q = z ∨ z^q*z = 1) (hz0 : z ≠ 0) (hn : z^n ≠ 1) :
    (eval z (cyclotomic n K))^2 = z^n.totient := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    obtain ⟨d,hd⟩ := hd
    rw [hd,mul_comm] at hn ⊢
    by_cases hqd : q ∣ d
    · have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
      have hlt : d < n := by rw [hd]; exact (lt_mul_iff_one_lt_left hd0).mpr hq.one_lt
      have hh : (z^q)^q = z^q ∨ (z^q)^q*z^q = 1 := by
        rcases hz with he|he
        · exact Or.inl (congrArg (· ^ q) he)
        · right; rw [← mul_pow,he,one_pow]
      rw [← cyclotomic_expand_eq_cyclotomic hq hqd,expand_eval]
      have htt : (d*q).totient = q*d.totient := by
        rw [mul_comm d q,Nat.totient_mul_of_prime_of_dvd hq hqd]
      rw [htt,pow_mul]
      exact ih d hlt hqd hh (pow_ne_zero _ hz0) (by rw [← pow_mul,mul_comm q]; exact hn)
    · have hdne : z^d ≠ 1 := pow_ne_dvd hn (dvd_mul_right _ _)
      have he := reciprocal_sq hz (pow_ne_zero _ hz0) hdne
      rw [← expand_eval,cyclotomic_expand_eq_cyclotomic_mul hq hqd,eval_mul,mul_pow] at he
      have htt : (d*q).totient = (q-1)*d.totient := by
        rw [mul_comm d q,Nat.totient_mul_of_prime_of_not_dvd hq hqd]
      apply mul_right_cancel₀ (show (eval z (cyclotomic d K))^2*z^d.totient ≠ 0 from
        mul_ne_zero (pow_ne_zero _ (cyclo_ne hdne)) (pow_ne_zero _ hz0))
      rw [← mul_assoc,he,htt,← pow_mul,show q*d.totient=(q-1)*d.totient+d.totient by
        rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq.pos)],pow_add]
      ring

/-- Necessary congruence at any simultaneous primitive divisor. -/
theorem order_test {p r a b m s q : ℕ} (hp : 1 < p) (hr : 1 < r)
    (ha : 0 < a) (hb : 0 < b) (hm : 1 < m)
    (hx : s ∈ ppd (p^a) m) (hy : s ∈ ppd (r^b) m)
    (hc : eval (p:ℤ) (cyclotomic a ℤ) = r)
    (hq : q.Prime) (hqa : q ∣ a)
    (he : q ≡ 1 [MOD orderOf (p:ZMod s)] ∨ orderOf (p:ZMod s) ∣ q+1)
    (k : ℕ) : m ∣ 2*k ↔ orderOf (p:ZMod s) ∣ a.totient*b*k := by
  have : Fact s.Prime := ⟨hx.1⟩
  have hpx := one_lt_pow₀ hp ha.ne'
  have hry := one_lt_pow₀ hr hb.ne'
  have hyo : orderOf ((r^b:ℕ):ZMod s) = m := by
    have hd := (ord_dvd hry m).mp hy.2.1
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < m)
    exact le_antisymm (Nat.le_of_dvd (by omega) hd) (le_of_not_gt fun h =>
      hy.2.2 _ hpos h ((ord_dvd hry _).mpr dvd_rfl))
  have hp0 : (p:ZMod s) ≠ 0 := by
    have h1 := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hpx _).mp hx.2.1)
    intro h
    rw [Nat.cast_pow,h,zero_pow ha.ne',zero_pow (by omega : m ≠ 0)] at h1
    exact zero_ne_one h1
  have hn : (p:ZMod s)^a ≠ 1 := by
    intro h
    apply hx.2.2 1 (by decide) hm
    rw [ord_dvd hpx, orderOf_dvd_iff_pow_eq_one,pow_one,Nat.cast_pow,h]
  have hz : (p:ZMod s)^q=p ∨ (p:ZMod s)^q*p=1 := by
    rcases he with h|h
    · left
      simpa using pow_eq_pow_of_modEq h (pow_orderOf_eq_one (p:ZMod s))
    · right
      rw [← pow_succ]
      exact orderOf_dvd_iff_pow_eq_one.mp h
  have hsq := eigen_sq hq hqa hz hp0 hn
  have hrc : eval (p:ZMod s) (cyclotomic a (ZMod s)) = r := by
    have hei := eval_intCast_map (Int.castRingHom (ZMod s)) (cyclotomic a ℤ) (p:ℤ)
    simpa only [map_cyclotomic_int, Int.cast_id, hc, Int.coe_castRingHom,
      Int.cast_natCast] using hei
  rw [hrc] at hsq
  rw [← hyo,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,Nat.cast_pow,
    pow_mul,pow_right_comm (r:ZMod s) b 2,hsq,pow_mul,pow_mul]

private lemma strip_two {R : Type*} [CommRing R] (p : R) (k u : ℕ) :
    eval p (cyclotomic (2^k*(u*2)) R) = eval (p^(2^k)) (cyclotomic (u*2) R) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hd : 2 ∣ 2^k*(u*2) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [show 2^(k+1)*(u*2)=2^k*(u*2)*2 by ring,← cyclotomic_expand_eq_cyclotomic
      Nat.prime_two hd, expand_eval, ih,← pow_mul,← pow_succ']

/-- Suppose a is even and its odd part u has a prime factor q equal to ±1
modulo eight. Primitive support agreement at four then forces
v₂(φ(u)) + v₂(b) = 2. No primality assumptions on the bases are needed. -/
theorem even_cyclo_condition {p r b k u q : ℕ} (hp : 1 < p) (op : Odd p)
    (hr : 1 < r) (hb : 0 < b) (ou : Odd u)
    (hq : q.Prime) (hqu : q ∣ u) (he : q % 8 = 1 ∨ q % 8 = 7)
    (hc : eval (p:ℤ) (cyclotomic (2^k*(u*2)) ℤ) = r)
    (same : ppd (p^(2^k*(u*2))) 4 = ppd (r^b) 4) :
    4 ∣ u.totient*b ∧ ¬ 8 ∣ u.totient*b := by
  let Q := p^(2^k)
  have hQ := one_lt_pow₀ hp (by positivity : 2^k ≠ (0:ℕ))
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor (p:=Q^2)
    (one_lt_pow₀ hQ (by decide)) op.pow.pow
  have : Fact s.Prime := ⟨hs⟩
  have hz : (Q:ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hd
  have hz8 : orderOf (Q:ZMod s) = 8 := order_pow2 hs2 (Or.inr rfl) hz
  have hQx : ((Q^(u*2):ℕ):ZMod s)^2 = -1 := by
    rw [Nat.cast_pow,← pow_mul,show u*2*2=4*u by ring,pow_mul,hz,ou.neg_one_pow]
  have hm : s ∈ ppd (Q^(u*2)) 4 := mem_pow (one_lt_pow₀ hQ
    (by have := ou.pos; omega)) hs (order_pow2 hs2 (.inl rfl) hQx)
  rw [pow_mul] at same
  rw [strip_two,← Nat.cast_pow] at hc
  have he' : q ≡ 1 [MOD orderOf (Q:ZMod s)] ∨ orderOf (Q:ZMod s) ∣ q+1 := by
    rw [hz8]
    rcases he with h|h
    · exact Or.inl h
    · right; omega
  have ht := order_test hQ hr (by have := ou.pos; omega) hb (by decide) hm
    (same ▸ hm) hc hq (dvd_mul_of_dvd_left hqu _) he'
  rw [hz8,mul_comm u 2,Nat.totient_two_mul_of_odd ou] at ht
  have ht1 := ht 1
  have ht2 := ht 2
  omega

/-- Any prime factor equal to one modulo eight rules out the partner. -/
theorem even_cyclo_one {p r b k u q : ℕ} (hp : 1 < p) (op : Odd p)
    (hr : 1 < r) (hb : 0 < b) (ou : Odd u)
    (hq : q.Prime) (hqu : q ∣ u) (he : q % 8 = 1)
    (hc : eval (p:ℤ) (cyclotomic (2^k*(u*2)) ℤ) = r) :
    ppd (p^(2^k*(u*2))) 4 ≠ ppd (r^b) 4 := by
  intro same
  apply (even_cyclo_condition hp op hr hb ou hq hqu (.inl he) hc same).2
  apply dvd_mul_of_dvd_left
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hqu)
  rw [Nat.totient_prime hq]
  omega

/-- If three does not divide a, support inclusion at index three requires
three to divide neither φ(a) nor b. -/
theorem three_cyclo_condition {p r b a : ℕ} (hp : 1 < p) (hr : 1 < r) (ha : 1 < a)
    (hb : 0 < b) (h3 : ¬ 3 ∣ a) (hc : eval (p:ℤ) (cyclotomic a ℤ) = r)
    (same : ppd (p^a) 3 ⊆ ppd (r^b) 3) : ¬ 3 ∣ a.totient*b := by
  obtain ⟨s,hs,_,hs3,hd⟩ := sixth_prime (p:=p+1) (by omega)
  have : Fact s.Prime := ⟨hs⟩
  have hle : p+1 ≤ (p+1)^2 := by nlinarith
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hle] at hd
  push_cast at hd
  have hco : orderOf (p:ZMod s) = 3 := by
    have hd3 : orderOf (p:ZMod s) ∣ 3 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      linear_combination ((p:ZMod s)-1)*hd
    apply (Nat.prime_three.eq_one_or_self_of_dvd _ hd3).resolve_left
    intro h
    have h1 : (p:ZMod s) = 1 := by simpa [h] using pow_orderOf_eq_one (p:ZMod s)
    have h0 : ((3:ℕ):ZMod s) = 0 := by push_cast; rw [h1] at hd; linear_combination hd
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hcop : (orderOf (p:ZMod s)).Coprime a := by
    rw [hco,Nat.prime_three.coprime_iff_not_dvd]
    exact h3
  have hm : s ∈ ppd (p^a) 3 := mem_pow (one_lt_pow₀ hp (by omega)) hs
    (by rw [Nat.cast_pow,hcop.orderOf_pow,hco])
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha.ne'
  have he : q ≡ 1 [MOD orderOf (p:ZMod s)] ∨ orderOf (p:ZMod s) ∣ q+1 := by
    rw [hco]
    have hnq : ¬ 3 ∣ q := fun h => h3 (h.trans hqa)
    unfold Nat.ModEq
    omega
  have ht := order_test hp hr (by omega) hb (by decide) hm (same hm) hc hq hqa he 1
  rw [hco] at ht
  omega

end MO134257CycloEven

namespace MO134257CycloBound
open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma product_lower (S : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - ∑ d ∈ S, x^d ≤ ∏ d ∈ S, (1-x^d) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have hs : 0 ≤ ∑ d ∈ S, x^d := sum_nonneg (fun _ _ => by positivity)
    have hb : 0 ≤ 1-x^a := sub_nonneg.mpr (pow_le_one₀ hx hx1)
    nlinarith [mul_nonneg (pow_nonneg hx a) hs, mul_le_mul_of_nonneg_left ih hb]

lemma product_half (n : ℕ) {q : ℝ} (hq : 3 ≤ q) :
    1/2 ≤ ∏ d ∈ n.divisors, (1-(q⁻¹)^d) := by
  have hq0 : 0 < q := by linarith
  have hx : 0 < q⁻¹ := by positivity
  have h3 : q⁻¹ ≤ 1/3 := by rw [inv_eq_one_div]; gcongr
  have hx1 : q⁻¹ < 1 := by linarith
  have hsub : n.divisors ⊆ Ico 1 (n+1) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))⟩
  have hs : ∑ d ∈ n.divisors, (q⁻¹)^d ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ d ∈ Ico 1 (n+1), (q⁻¹)^d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (q⁻¹)^1/(1-q⁻¹) := geom_sum_Ico_le_of_lt_one hx.le hx1
      _ ≤ _ := by rw [pow_one,div_le_iff₀ (by linarith : 0 < 1-q⁻¹)]; linarith
  exact le_trans (by linarith : (1:ℝ)/2 ≤ 1 - ∑ d ∈ n.divisors, (q⁻¹)^d)
    (product_lower _ _ hx.le hx1.le)

theorem eval_bound {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 3 ≤ q) :
    eval q (cyclotomic n ℝ) ≤ 2*q^n.totient := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let f (i : ℕ) := eval q (cyclotomic i ℝ) / q^i.totient
  let g (i : ℕ) := 1 - (q⁻¹)^i
  have hf (i : ℕ) (_ : 0 < i) : 0 < f i :=
    div_pos (cyclotomic_pos' i hq1) (by positivity)
  have hg (i : ℕ) (hi : 0 < i) : 0 < g i := by
    dsimp [g]
    rw [inv_pow]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 hi.ne'))
  have hprod : ∀ i : ℕ, 0 < i → ∏ d ∈ i.divisors, f d = g i := by
    intro i hi
    dsimp [f,g]
    rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hi,
      eval_sub, eval_pow, eval_X, eval_one, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, inv_pow]
    field_simp
  have hm := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (fun i hi => (hf i hi).ne') (fun i hi => (hg i hi).ne')).mp hprod n hn
  have hbound : f n ≤ 2 := by
    rw [← hm, Nat.prod_divisorsAntidiagonal' (fun j i => g i ^ μ j)]
    calc
      _ ≤ ∏ d ∈ n.divisors, (g d)⁻¹ := by
        apply Finset.prod_le_prod
        · intro d hd
          exact (zpow_pos (hg d (Nat.pos_of_mem_divisors hd)) _).le
        · intro d hd
          have hg0 := hg d (Nat.pos_of_mem_divisors hd)
          have hg1 : g d ≤ 1 := sub_le_self _ (by positivity)
          have hu : 1 ≤ (g d)⁻¹ := (one_le_inv₀ hg0).mpr hg1
          rcases moebius_eq_or (n/d) with h|h|h
          · rw [h,zpow_zero]; exact hu
          · rw [h,zpow_one]; exact hg1.trans hu
          · rw [h,zpow_neg_one]
      _ ≤ 2 := by
        rw [Finset.prod_inv_distrib]
        have hg2 : 1/2 ≤ ∏ d ∈ n.divisors, g d := product_half n hq
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < ∏ d ∈ n.divisors, g d)]
        linarith
  exact (div_le_iff₀ (by positivity : 0 < q^n.totient)).mp hbound

lemma large_prime_order {p a r : ℕ} (hp : 1 < p) (ha : 0 < a)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^2) : orderOf (p : ZMod r) = a := by
  have hd := (MO134257Repunit.ord_dvd hp a).mp hrp
  let d := orderOf (p:ZMod r)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  by_contra h
  have hdle : d*2 ≤ a := by
    obtain ⟨c,hc⟩ := hd
    change a=d*c at hc
    have h2 : 2 ≤ c := by
      by_contra! he
      interval_cases c
      · rw [mul_zero] at hc; omega
      · rw [mul_one] at hc; exact h hc.symm
    rw [hc]
    exact Nat.mul_le_mul_left _ h2
  have he' : r ∣ p^d-1 := (MO134257Repunit.ord_dvd hp d).mpr dvd_rfl
  have hpd := one_lt_pow₀ hp hdpos.ne'
  have hle := Nat.le_of_dvd (by omega) he'
  apply hlt.not_ge
  calc
    _ ≤ (p^d)^2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ p^a := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hdle

lemma cyclo_cast {K : Type*} [CommRing K] (p a : ℕ) :
    eval (p:K) (cyclotomic a K) = ((eval (p:ℤ) (cyclotomic a ℤ) : ℤ) : K) := by
  simpa using cyclotomic.eval_apply (p:ℤ) a (Int.castRingHom K)

lemma large_prime_factor {p a r : ℕ} (hp : 1 < p) (ha : 0 < a) (hr : r.Prime)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^2) :
    ∃ t : ℕ, 0 < t ∧ eval (p : ℤ) (cyclotomic a ℤ) = (r:ℤ)*t := by
  let : Fact r.Prime := ⟨hr⟩
  have hroot := IsPrimitiveRoot.iff_orderOf.mpr (large_prime_order hp ha hrp hlt)
  have he : eval (p:ZMod r) (cyclotomic a (ZMod r)) = 0 := hroot.isRoot_cyclotomic ha
  rw [cyclo_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨u,hu⟩ := he
  have hh := cyclotomic_pos' a (show (1:ℤ)<p by exact_mod_cast hp)
  rw [hu] at hh
  have hru : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hu0 : 0 < u := pos_of_mul_pos_right hh hru.le
  exact ⟨u.toNat, by omega, by rw [Int.toNat_of_nonneg hu0.le,hu]⟩

lemma cyclo_odd {p a r t : ℕ} (op : Odd p) (oa : Odd a) (ha : 1 < a)
    (he : eval (p : ℤ) (cyclotomic a ℤ) = (r:ℤ)*t) : Odd t := by
  have hona : (a : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact oa.not_two_dvd_nat
  let : NeZero (a:ZMod 2) := ⟨hona⟩
  rcases Nat.even_or_odd t with het|hot
  · exfalso
    have ht : (t:ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr het.two_dvd
    have hroot : IsRoot (cyclotomic a (ZMod 2)) (p:ZMod 2) := by
      rw [IsRoot.def, cyclo_cast, he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ht, mul_zero]
    have hp1 : (p:ZMod 2)=1 := by
      obtain ⟨k,hk⟩ := op
      rw [hk,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl]
      simp
    have heq := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
    rw [hp1, orderOf_one] at heq
    omega
  · exact hot

lemma cyclo_small {p a r t : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (oa : Odd a) (ha : 1 < a) (hpr : p ∣ r^2-1) (hlt : p^a < r^2)
    (ht : 0 < t) (he : eval (p:ℤ) (cyclotomic a ℤ) = (r:ℤ)*t)
    (hdeg : 2*a.totient ≤ a+1) : t = 1 := by
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hB := eval_bound (by omega : 0 < a) (by exact_mod_cast hp3 : (3:ℝ) ≤ p)
  rw [cyclo_cast, he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hB
  have hb : r*t ≤ 2*p^a.totient := by exact_mod_cast hB
  have hsq : t^2 < 4*p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r^2)
    calc
      r^2*t^2 = (r*t)^2 := by ring
      _ ≤ (2*p^a.totient)^2 := Nat.pow_le_pow_left hb 2
      _ = 4*p^(2*a.totient) := by rw [mul_comm 2 a.totient, pow_mul]; ring
      _ ≤ 4*p^(a+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hdeg)
      _ < r^2*(4*p) := by rw [pow_succ]; nlinarith [Nat.mul_lt_mul_of_pos_right hlt hp.pos]
  have ot := cyclo_odd op oa ha he
  let : Fact p.Prime := ⟨hp⟩
  have hrt : (r:ZMod p)*t = 1 := by
    have hc := cyclo_cast (K:=ZMod p) p a
    rw [he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl, ← coeff_zero_eq_eval_zero,
      cyclotomic_coeff_zero _ ha] at hc
    exact hc.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
  have htsq := congrArg (fun z : ZMod p => z^2) hrt
  rw [one_pow,mul_pow,hpr,one_mul] at htsq
  have hsmall : t+1 < 2*p := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]
  have ha' (v : ℕ) (hv : v < 2*p) (hev : Even v) (hd : p ∣ v) : v = 0 := by
    obtain ⟨j,hj⟩ := hd
    have hj' : j < 2 := Nat.lt_of_mul_lt_mul_left (a:=p) (by nlinarith)
    interval_cases j
    · simpa using hj
    · rw [mul_one] at hj
      exact (op.not_two_dvd_nat (hj ▸ hev.two_dvd)).elim
  rcases sq_eq_one_iff.mp htsq with h|h
  · have hd : p ∣ t-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht,Nat.cast_one,sub_eq_zero]
      exact h
    have hev : Even (t-1) := by obtain ⟨j,hj⟩ := ot; exact ⟨j,by omega⟩
    have := ha' (t-1) (by omega) hev hd
    omega
  · have hd : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := ha' (t+1) hsmall (ot.add_odd (by decide)) hd
    omega

open OMA.S_mo_134257 (ppd)

theorem totient_obstruction {p a r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (oa : Odd a) (ha : 1 < a) (hpr : p ∣ r^2-1) (hrp : r ∣ p^a-1) (hlt : p^a < r^2)
    (same : ppd (p^a) 4 = ppd (r^2) 4) : a+1 < 2*a.totient := by
  by_contra! hdeg
  obtain ⟨t,ht,he⟩ := large_prime_factor hp.one_lt (by omega) hr hrp hlt
  rw [cyclo_small hp op hr oa ha hpr hlt ht he hdeg, Nat.cast_one, mul_one] at he
  exact MO134257Cyclo.odd_cyclo_square hp op ha oa he same

/-- For every odd exponent a > 1, the opposite prime has a uniform
bound independent of the exponent b and the ordering of the powers. -/
theorem odd_partner_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (oa : Odd a) (ha : 1 < a) (hb : 0 < b) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    3*r ≤ 2*p^a.totient := by
  let : Fact r.Prime := ⟨hr⟩
  let d := orderOf (p : ZMod r)
  have hd : d ∣ a := (MO134257Repunit.ord_dvd hp.one_lt a).mp hrp
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd oa.pos
  have hroot : IsPrimitiveRoot (p:ZMod r) d := IsPrimitiveRoot.orderOf _
  have he : eval (p:ZMod r) (cyclotomic d (ZMod r)) = 0 := hroot.isRoot_cyclotomic hdpos
  rw [cyclo_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨u,hu⟩ := he
  have hh := cyclotomic_pos' d (show (1:ℤ)<p by exact_mod_cast hp.one_lt)
  rw [hu] at hh
  have hru : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hu0 : 0 < u := pos_of_mul_pos_right hh hru.le
  let t := u.toNat
  have ht : 0 < t := by dsimp [t]; omega
  have heval : eval (p:ℤ) (cyclotomic d ℤ) = (r:ℤ)*t := by
    dsimp [t]
    rw [Int.toNat_of_nonneg hu0.le,hu]
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hB := eval_bound hdpos (by exact_mod_cast hp3 : (3:ℝ) ≤ p)
  rw [cyclo_cast, heval, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hB
  have hbound : r*t ≤ 2*p^d.totient := by exact_mod_cast hB
  by_cases heq : d = a
  · rw [heq] at heval hbound
    have ho := cyclo_odd op oa ha heval
    have ht1 : t ≠ 1 := by
      intro h
      rw [h, Nat.cast_one, mul_one] at heval
      exact MO134257Cyclo.odd_cyclo_partner hp hr op orr oa hb heval same
    have ht3 : 3 ≤ t := by obtain ⟨v,hv⟩ := ho; omega
    exact le_trans (by rw [mul_comm 3 r]; exact Nat.mul_le_mul_left r ht3) hbound
  · obtain ⟨e,hde⟩ := hd
    have oe : Odd e := (Nat.odd_mul.mp (hde ▸ oa : Odd (d*e))).2
    have he1 : e ≠ 1 := fun h => heq (by rw [h,mul_one] at hde; exact hde.symm)
    have he2 : 2 < e := by obtain ⟨v,hv⟩ := oe; omega
    have hφ : d.totient+1 ≤ a.totient := by
      rw [hde]
      apply le_trans _ (Nat.totient_super_multiplicative d e)
      have hp' := Nat.totient_pos.mpr hdpos
      have he' := Nat.totient_pos.mpr (by omega : 0 < e)
      have h2 : 2 ≤ e.totient := by obtain ⟨k,hk⟩ := Nat.totient_even he2; omega
      nlinarith
    calc
      3*r ≤ p*(r*t) := Nat.mul_le_mul hp3 (Nat.le_mul_of_pos_right _ ht)
      _ ≤ p*(2*p^d.totient) := Nat.mul_le_mul_left p hbound
      _ = 2*p^(d.totient+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hφ)

/-- Consequently, an odd smaller exponent a > 1 requires a < b φ(a). -/
theorem odd_exponent_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (oa : Odd a) (ha : 1 < a) (hb : 0 < b)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^b)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    a < b*a.totient := by
  have h := odd_partner_bound hp op hr orr oa ha hb hrp same
  have hle : r ≤ p^a.totient := by omega
  by_contra! hge
  apply hlt.not_ge
  calc
    r^b ≤ (p^a.totient)^b := Nat.pow_le_pow_left hle b
    _ ≤ p^a := by rw [← pow_mul, mul_comm a.totient b]; exact Nat.pow_le_pow_right hp.pos hge

end MO134257CycloBound

namespace MO134257SixCube
open OMA.S_mo_134257 MO134257Repunit

private lemma six_ident {s : ℕ} [Fact s.Prime] {z : ZMod s}
    (hz : z^4 = -1) (hr : (z^2+z+1)^6 = -1) : s ∣ 198 := by
  let u := z-z^3
  have hu : u^2 = 2 := by
    dsimp [u]
    linear_combination (z^2-2)*hz
  have he : z^2+z+1 = z*(1+u) := by
    dsimp [u]
    linear_combination hz
  have he' : (1+u)^6 = 99+70*u := by
    linear_combination (u^4+6*u^3+17*u^2+32*u+49)*hu
  rw [he,mul_pow,show 6 = 4+2 by rfl,pow_add,hz,he'] at hr
  have hh : z^2*(99+70*u) = 1 := by linear_combination -hr
  have hv : 99+70*u = -z^2 := by
    linear_combination (99+70*u)*hz - z^2*hh
  have hi : (99+70*u)^2 = -1 := by rw [hv,neg_sq,← pow_mul,hz]
  have h198 : (198:ZMod s)*(99+70*u) = 0 := by linear_combination hi - 4900*hu
  have hn : 99+70*u ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    exact zero_ne_one hh
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (mul_eq_zero.mp h198).resolve_right hn

private lemma six_partner {P r : ℕ} (hp : 1 < P) (hr : r.Prime)
    (hd : r ∣ P^6-1) (hlt : P^2 < r) : r = P^2+P+1 := by
  have h6 : 1 ≤ P^6 := Nat.one_le_pow _ _ (by omega)
  have h2 : P ≤ P^2 := by nlinarith
  have h1 : 1 ≤ P := hp.le
  have hf : P^6-1 = (P-1)*((P+1)*((P^2-P+1)*(P^2+P+1))) := by
    zify [h6,h2,h1]
    ring
  rw [hf] at hd
  have hp1 : P+1 ≤ P^2 := by nlinarith
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨t,ht⟩ := hd
  have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left (a:=r) (by omega)
  interval_cases t
  · omega
  · simpa using ht.symm

theorem six_cube {P r b : ℕ} (hp : 1 < P) (op : Odd P) (hr : r.Prime)
    (hb : b ≤ 3) (hd : r ∣ P^6-1) (hlt : P^6 < r^b)
    (same : ppd (P^6) 4 = ppd (r^b) 4) : False := by
  have hr2 : P^2 < r := by
    by_contra! he
    apply hlt.not_ge
    calc
      _ ≤ r^3 := Nat.pow_le_pow_right hr.pos hb
      _ ≤ (P^2)^3 := Nat.pow_le_pow_left he _
      _ = P^6 := by ring
  have hrp := six_partner hp hr hd hr2
  have hb3 : b = 3 := by
    by_contra hh
    have hr3 : r ≤ P^3 := by nlinarith [Nat.mul_le_mul_left P (show P+1 ≤ P^2 by nlinarith)]
    apply hlt.not_ge
    calc
      _ ≤ r^2 := Nat.pow_le_pow_right hr.pos (by omega)
      _ ≤ (P^3)^2 := Nat.pow_le_pow_left hr3 _
      _ = P^6 := by ring
  subst b
  obtain ⟨s,hs,hs2,hds⟩ := odd_prime_divisor (p:=P^2)
    (one_lt_pow₀ hp (by decide)) op.pow
  have : Fact s.Prime := ⟨hs⟩
  have hz : (P:ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hds
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hds
  have hx : ((P^6:ℕ):ZMod s)^2 = -1 := by
    rw [Nat.cast_pow,← pow_mul,show 6*2=4*3 by rfl,pow_mul,hz]
    norm_num
  have hm : s ∈ ppd (P^6) 4 := mem_pow (one_lt_pow₀ hp
    (by decide)) hs (order_pow2 hs2 (.inl rfl) hx)
  rw [same] at hm
  have hry := one_lt_pow₀ hr.one_lt (by decide : (3:ℕ) ≠ 0)
  have hy : ((r^3:ℕ):ZMod s)^2 = -1 := by
    have hh := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hry _).mp hm.2.1)
    rw [show 4 = 2*2 by rfl,pow_mul] at hh
    apply (sq_eq_one_iff.mp hh).resolve_left
    intro he
    exact hm.2.2 2 (by decide) (by decide)
      ((ord_dvd hry _).mpr (orderOf_dvd_iff_pow_eq_one.mpr he))
  rw [Nat.cast_pow,← pow_mul,hrp] at hy
  push_cast at hy
  have h198 := six_ident hz hy
  have hn : (P:ZMod s) ≠ 0 := by intro h; simp [h] at hz
  have ho := ZMod.orderOf_dvd_card_sub_one hn
  rw [order_pow2 hs2 (.inr rfl) hz] at ho
  change s ∣ 2*(3^2*11) at h198
  rcases hs.dvd_mul.mp h198 with h2|h
  · exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h2)
  rcases hs.dvd_mul.mp h with h3|h11
  · have := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp (hs.dvd_of_dvd_pow h3)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 11)).mp h11
    omega

theorem six_dvd {p r a b : ℕ} (hp : 1 < p) (op : Odd p) (hr : r.Prime)
    (ha : 0 < a) (h6 : 6 ∣ a) (hb : b ≤ 3) (hd : r ∣ p^a-1) (hlt : p^a < r^b) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 := by
  obtain ⟨e,rfl⟩ := h6
  rw [mul_comm 6 e,pow_mul] at hd hlt ⊢
  exact six_cube (one_lt_pow₀ hp (by omega)) op.pow hr hb hd hlt

end MO134257SixCube

namespace MO134257Cube
open Polynomial OMA.S_mo_134257 MO134257Repunit MO134257CycloBound

private lemma support_three {p a d : ℕ} (hp : 1 < p) (ha : 0 < a) (hd : d ∣ a)
    (h3 : ¬ 3 ∣ a) : ppd (p^d) 3 ⊆ ppd (p^a) 3 := by
  have hdpos := Nat.pos_of_dvd_of_pos hd ha
  have hpd := one_lt_pow₀ hp hdpos.ne'
  intro s hs
  have ho : orderOf ((p^d:ℕ):ZMod s) = 3 := by
    have hdiv := (ord_dvd hpd _).mp hs.2.1
    have hpos := Nat.pos_of_dvd_of_pos hdiv (by decide)
    exact le_antisymm (Nat.le_of_dvd (by decide) hdiv) (le_of_not_gt fun h =>
      hs.2.2 _ hpos h ((ord_dvd hpd _).mpr dvd_rfl))
  apply mem_pow (one_lt_pow₀ hp ha.ne') hs.1
  obtain ⟨e,rfl⟩ := hd
  have hcop : (orderOf ((p^d:ℕ):ZMod s)).Coprime e := by
    rw [ho,Nat.prime_three.coprime_iff_not_dvd]
    exact fun h => h3 (dvd_mul_of_dvd_right h d)
  rw [pow_mul,Nat.cast_pow,hcop.orderOf_pow,ho]

theorem partner_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (ha : 0 < a) (hb : 0 < b) (hrp : r ∣ p^a-1) (h3a : ¬ 3 ∣ a) (h3b : 3 ∣ b)
    (same : ppd (p^a) 3 ⊆ ppd (r^b) 3) :
    r ≤ p^(orderOf (p:ZMod r)).totient := by
  let : Fact r.Prime := ⟨hr⟩
  let d := orderOf (p:ZMod r)
  have hd : d ∣ a := (ord_dvd hp.one_lt a).mp hrp
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  change r ≤ p^d.totient
  by_cases hd1 : d = 1
  · have hpr : r ∣ p^d-1 := (ord_dvd hp.one_lt d).mpr dvd_rfl
    rw [hd1,pow_one] at hpr
    rw [hd1,Nat.totient_one,pow_one]
    have := hp.one_lt
    have := Nat.le_of_dvd (by omega) hpr
    omega
  have hroot : IsPrimitiveRoot (p:ZMod r) d := IsPrimitiveRoot.orderOf _
  have he : eval (p:ZMod r) (cyclotomic d (ZMod r)) = 0 := hroot.isRoot_cyclotomic hdpos
  rw [cyclo_cast,ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨t,ht⟩ := he
  have hh := cyclotomic_pos' d (show (1:ℤ) < p by exact_mod_cast hp.one_lt)
  rw [ht] at hh
  have ht0 : 0 < t := pos_of_mul_pos_right hh (Int.natCast_nonneg _)
  have ht2 : 2 ≤ t := by
    by_contra! h
    rw [show t = 1 by omega,mul_one] at ht
    exact MO134257CycloEven.three_cyclo_condition hp.one_lt hr.one_lt (by omega) hb
      (fun h => h3a (h.trans hd)) ht ((support_three hp.one_lt ha hd h3a).trans same)
      (dvd_mul_of_dvd_right h3b _)
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := op; omega
  have hB := eval_bound hdpos (by exact_mod_cast hp3 : (3:ℝ) ≤ p)
  rw [cyclo_cast,ht,Int.cast_mul,Int.cast_natCast] at hB
  have hle : (2:ℝ)*r ≤ 2*p^d.totient := by
    rw [mul_comm 2 (r:ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht2 : (2:ℝ) ≤ t)
      (by positivity : 0 ≤ (r:ℝ))) hB
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hle : 2*r ≤ 2*p^d.totient) (by decide)

theorem three_exponent_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (ha : 0 < a) (hb : 0 < b) (hrp : r ∣ p^a-1) (h3a : ¬ 3 ∣ a) (h3b : 3 ∣ b)
    (hlt : p^a < r^b) (same : ppd (p^a) 3 ⊆ ppd (r^b) 3) :
    a < b*a.totient := by
  have hd := (ord_dvd hp.one_lt a).mp hrp
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr ha) (Nat.totient_dvd_of_dvd hd)
  have hle := (partner_bound hp op hr ha hb hrp h3a h3b same).trans (Nat.pow_le_pow_right hp.pos hφ)
  by_contra! hge
  apply hlt.not_ge
  calc
    r^b ≤ (p^a.totient)^b := Nat.pow_le_pow_left hle b
    _ ≤ p^a := by rw [← pow_mul,mul_comm a.totient b]; exact Nat.pow_le_pow_right hp.pos hge

/-- The larger cube case, using only the supports at 3, 4, 6, and 8. -/
theorem cube_exponent_bound {p a r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (ha : 0 < a) (hrp : r ∣ p^a-1) (hlt : p^a < r^3)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^3) m) :
    a < 3*a.totient := by
  by_cases h3 : 3 ∣ a
  · rcases Nat.even_or_odd a with he|ho
    · have h6 : 6 ∣ a := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd he.two_dvd h3
      exact (MO134257SixCube.six_dvd hp.one_lt op hr ha h6 (by decide) hrp hlt
        (same 4 (by decide))).elim
    · have := Nat.le_of_dvd ha h3
      exact odd_exponent_bound hp op hr orr ho (by omega) (by decide) hrp hlt
        (fun m hm => same m (.inr hm))
  · exact three_exponent_bound hp op hr ha (by decide) hrp h3 dvd_rfl hlt
      (same 3 (.inl rfl)).subset

end MO134257Cube

namespace MO134257Cubes
open OMA.S_mo_134257 MO134257Repunit

set_option maxHeartbeats 4000000 in
lemma eliminate {s : ℕ} (x y : ZMod s)
    (he : x^2+x+y^2+y+1 = 5*x*y)
    (hf : x^4-x^2+1 = 0) (hy : y^6+1 = 0) :
    s ∣ 494950950 ∧ -19122*x^3+7866*x^2+18912*x-20520 = 0 := by
  let A := 421*x^3 - 226*x^2 + 666
  let B := 3669*x^3 - 3283*x^2 - 2662*x + 3298
  have hlin : A+B*y = 0 := by
    dsimp [A,B]
    linear_combination hy -
      (y^4+(5*x-1)*y^3+(24*x^2-11*x)*y^2+(115*x^3-83*x^2+7*x+1)*y+
      (551*x^4-543*x^3+105*x^2+9*x-1))*he -
      ((-551*x^2-8*x-664)+(2640*x-3298)*y)*hf
  have hg : -19122*x^3+7866*x^2+18912*x-20520 = 0 := by
    linear_combination (A+B*(5*x-1-y))*hlin + B^2*he -
      (13461561*x^4-2905848*x^3-18347292*x^2+6054572*x+9144412)*hf
  refine ⟨?_,hg⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination (89432*x^3+96132*x^2-349*x-60381)*hg +
    (1710118704*x^2+1134763992*x-744067170)*hf

lemma restriction {s : ℕ} (hs : s.Prime) (h61 : s ≠ 61) (h12 : 12 ∣ s-1)
    (hd : s ∣ 494950950) : s=13 ∨ s=73 := by
  rw [show (494950950:ℕ) = 2*3*3*5*5*13*19*61*73 by decide] at hd
  simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 61),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 73)] at hd
  omega

lemma sixth_minus {s r : ℕ} (hs : s.Prime) (hr : 1 < r)
    (hm : s ∈ ppd (r^3) 4) : (r : ZMod s)^6 + 1 = 0 := by
  let : Fact s.Prime := ⟨hs⟩
  have hr3 : 1 < r^3 := one_lt_pow₀ hr (by decide)
  have hfull := (ord_dvd hr3 4).mp hm.2.1
  have hne := mt (ord_dvd (s:=s) hr3 2).mpr (hm.2.2 2 (by decide) (by decide))
  rw [orderOf_dvd_iff_pow_eq_one,Nat.cast_pow, ← pow_mul] at hfull hne
  rw [← eq_neg_iff_add_eq_zero]
  exact (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hfull : ((r:ZMod s)^6)^2 = 1)).resolve_left hne

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
lemma pin {p r u s : ℕ} (he : p^2+p+r^2+r+1 = 5*p*r) (hpell : p+r=2+14*u^2)
    (hs : s.Prime) (h61 : s ≠ 61) (h12 : 12 ∣ s-1)
    (hd : s ∣ p^4-p^2+1) (hy : (r:ZMod s)^6+1 = 0) :
    (p:ZMod 73)=70 ∧ (r:ZMod 73)=27 := by
  have hx : p^2 ≤ p^4 := by rw [show 4=2*2 by rfl,pow_mul]; nlinarith
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hx, Nat.cast_pow,
    Nat.cast_pow,Nat.cast_one] at hd
  have hv := congrArg (Nat.cast : ℕ → ZMod s) he
  have hu := congrArg (Nat.cast : ℕ → ZMod s) hpell
  push_cast at hv hu
  obtain ⟨hdv,hg⟩ := eliminate _ _ hv hd hy
  rcases restriction hs h61 h12 hdv with rfl|rfl
  · have h2 : (p:ZMod 13) = 2 := (by decide : ∀ x : ZMod 13, x^4-x^2+1=0 →
        -19122*x^3+7866*x^2+18912*x-20520=0 → x=2) _ hd hg
    rw [h2] at hv hu
    have h5 : (r:ZMod 13) = 5 := (by decide : ∀ y : ZMod 13,
      2^2+2+y^2+y+1=5*2*y → y^6+1=0 → y=5) _ hv hy
    rw [h5] at hu
    exact ((by decide : ∀ z : ZMod 13, 2+5 ≠ 2+14*z^2) _ hu).elim
  · have h2 : (p:ZMod 73) = 24 ∨ (p:ZMod 73) = 70 := (by decide : ∀ x : ZMod 73,
      x^4-x^2+1=0 → -19122*x^3+7866*x^2+18912*x-20520=0 → x=24 ∨ x=70) _ hd hg
    rcases h2 with h|h
    · rw [h] at hv hu
      have h24 : (r:ZMod 73) = 24 := (by decide : ∀ y : ZMod 73,
        24^2+24+y^2+y+1=5*24*y → y^6+1=0 → y=24) _ hv hy
      rw [h24] at hu
      exact ((by decide : ∀ z : ZMod 73, 24+24 ≠ 2+14*z^2) _ hu).elim
    · rw [h] at hv
      exact ⟨h,(by decide : ∀ y : ZMod 73, 70^2+70+y^2+y+1=5*70*y → y^6+1=0 → y=27)
        _ hv hy⟩

lemma fifth_test {p r : ℕ} (hp : 1 < p) (hr : 1 < r)
    (he : p^2+p+r^2+r+1=5*p*r) (h4 : ppd (p^3) 4 = ppd (r^3) 4) :
    (p%5=1 ∧ r%5=1) ∨ (p%5=3 ∧ r%5=3) := by
  have hs : Nat.Prime 5 := by decide
  have test (q : ℕ) (hq : 1 < q) : 5 ∈ ppd (q^3) 4 ↔ (q:ZMod 5)^6+1=0 := by
    constructor
    · exact sixth_minus hs hq
    · intro h
      have heq : ((q^3:ℕ):ZMod 5)^2 = -1 := by
        rw [Nat.cast_pow, ← pow_mul]
        exact eq_neg_iff_add_eq_zero.mpr h
      let : Fact (Nat.Prime 5) := ⟨hs⟩
      exact mem_pow (one_lt_pow₀ hq (by decide : (3:ℕ) ≠ 0)) hs
        (order_pow2 (by decide : (5:ℕ) ≠ 2) (Or.inl rfl) heq)
  have hv := congrArg (Nat.cast : ℕ → ZMod 5) he
  push_cast at hv
  have hm : (p:ZMod 5)^6+1=0 ↔ (r:ZMod 5)^6+1=0 := by
    rw [← test p hp, ← test r hr, h4]
  have hcheck : ∀ x y : ZMod 5, x^2+x+y^2+y+1=5*x*y →
      (x^6+1=0 ↔ y^6+1=0) → (x.val=1 ∧ y.val=1) ∨ (x.val=3 ∧ y.val=3) := by decide
  simpa only [ZMod.val_natCast] using hcheck _ _ hv hm

lemma cube_residues {p r : ℕ} (hp : 1 < p) (op : Odd p) (hr : 1 < r) (orr : Odd r)
    (he : p^2+p+r^2+r+1=5*p*r) (h4 : ppd (p^3) 4 = ppd (r^3) 4) :
    (p:ZMod 73)=70 ∧ (r:ZMod 73)=27 := by
  obtain ⟨u,hu⟩ := MO134257Pell.pell op orr he (fifth_test hp hr he h4)
  obtain ⟨s,hs,h61,h12,hd,hm⟩ := MO134257Twelve.twelve_prime hp op
  rw [h4] at hm
  exact pin he hu hs h61 h12 hd (sixth_minus hs hr hm)

/-- Two odd prime cubes never agree under the crossing conditions. -/
theorem cubes {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hpr : p ∣ r^3-1) (hrp : r ∣ p^3-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^3) m = ppd (r^3) m) : False := by
  have he : p^2+p+r^2+r+1 = 5*p*r := by
    rcases lt_trichotomy p r with h|h|h
    · exact MO134257Vieta.double_cube hp op hr orr hpr hrp h same
    · subst r
      have hz : p ∣ (p^3-1)+1 := by
        rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
        exact dvd_pow_self p (by decide)
      exact (hp.not_dvd_one ((Nat.dvd_add_iff_right hpr).mpr hz)).elim
    · have e := MO134257Vieta.double_cube hr orr hp op hrp hpr h
        (fun m hm => (same m hm).symm)
      linarith
  have h4 := same 4 (by decide)
  have h := (cube_residues hp.one_lt op hr.one_lt orr he h4).1
  have h' := (cube_residues hr.one_lt orr hp.one_lt op (by linarith) h4.symm).2
  exact (by decide : (70:ZMod 73) ≠ 27) (h.symm.trans h')

theorem larger_cube {p r a : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (ha : 0 < a) (hpr : p ∣ r^3-1) (hrp : r ∣ p^a-1) (hlt : p^a < r^3)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^3) m) :
    5 ≤ a ∧ ¬ 6 ∣ a ∧ a < 3*a.totient := by
  refine ⟨?_,fun h6 => MO134257SixCube.six_dvd hp.one_lt op hr ha h6 (by decide)
    hrp hlt (same 4 (by decide)),
    MO134257Cube.cube_exponent_bound hp op hr orr ha hrp hlt same⟩
  by_contra! h
  interval_cases a
  · rw [pow_one] at hrp same
    have hr2 : r ∣ p^2-1 := hrp.trans (by
      simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
    have he := MO134257TwoThree.classify hp op hr orr hpr hr2
    apply MO134257Repunit.prime_repunit hr hp orr op (by decide : 0 < (1:ℕ))
      (a:=3) (by rw [he]; ring)
    rw [pow_one]
    exact fun m hm => (same m (.inr hm)).symm
  · exact MO134257TwoThree.two_three hp op hr orr hpr hrp hlt
  · exact cubes hp op hr orr hpr hrp (fun m hm => same m (.inr hm))
  · exact MO134257FourThree.fourth_cube hp op hr orr hpr hrp hlt (same 4 (by decide))

end MO134257Cubes

namespace MO134257Vieta34
open OMA.S_mo_134257 (ppd)

/-- Alternately replace the larger variable by its complementary divisor.
The only equal pair is (1,1). -/
theorem descent {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hpr : p ∣ r^2+1) (hrp : r ∣ p^2+p+1) : p^2+p+1+r^2 = 4*p*r := by
  generalize heq : p+r = n
  induction n using Nat.strong_induction_on generalizing p r with
  | h n ih =>
    rcases lt_trichotomy p r with h|h|h
    · obtain ⟨t,ht⟩ := hrp
      have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      have htr : t < r := by
        by_contra! hu
        nlinarith [Nat.mul_le_mul_left r hu,
          Nat.pow_le_pow_left (show p+1 ≤ r by omega) 2]
      have hpt : p ∣ t^2+1 := by
        have he := congrArg (Nat.cast : ℕ → ZMod p) ht
        rw [← ZMod.natCast_eq_zero_iff] at hpr ⊢
        push_cast at he hpr ⊢
        rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
        norm_num at he
        linear_combination (t:ZMod p)^2 * hpr + ((r:ZMod p)*t+1) * he
      have htp : t ∣ p^2+p+1 := by rw [ht]; exact dvd_mul_left _ _
      have hind := ih (p+t) (by omega) hp htpos hpt htp rfl
      have he : t+r = 4*p := by
        apply Nat.eq_of_mul_eq_mul_left htpos
        nlinarith
      nlinarith [congrArg (fun z : ℕ => z*r) he]
    · subst r
      have h1 : p ∣ 1 := by
        simpa using Nat.dvd_sub hpr (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))
      norm_num [Nat.eq_one_of_dvd_one h1]
    · obtain ⟨t,ht⟩ := hpr
      have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      have htp : t < p := by
        by_contra! hu
        nlinarith [Nat.mul_le_mul_left p hu,
          Nat.pow_le_pow_left (show r+1 ≤ p by omega) 2]
      have hrt : r ∣ t^2+t+1 := by
        have he := congrArg (Nat.cast : ℕ → ZMod r) ht
        rw [← ZMod.natCast_eq_zero_iff] at hrp ⊢
        push_cast at he hrp ⊢
        rw [(ZMod.natCast_eq_zero_iff r r).mpr dvd_rfl] at he
        norm_num at he
        linear_combination (t:ZMod r)^2 * hrp + ((p:ZMod r)*t+1+t) * he
      have htr : t ∣ r^2+1 := by rw [ht]; exact dvd_mul_left _ _
      have hind := ih (t+r) (by omega) htpos hr htr hrt rfl
      have he : t+p+1 = 4*r := by
        apply Nat.eq_of_mul_eq_mul_left htpos
        nlinarith
      nlinarith [congrArg (fun z : ℕ => z*p) he]

theorem double {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^4-1) (hrp : r ∣ p^3-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^3) m = ppd (r^4) m) :
    p^2+p+1+r^2 = 4*p*r := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  rw [show r^4-1=(r^2-1)*(r^2+1) by
    rw [Nat.sub_mul,one_mul,show r^2*(r^2+1)=r^4+r^2 by ring]; omega] at hpr
  rcases hp.dvd_mul.mp hpr with he|he
  · have h := MO134257TwoThree.classify hr hor hp op hrp he
    exact (MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<4)
      (by rw [h]; ring) same).elim
  rw [show p^3-1=(p-1)*(p^2+p+1) by
    rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]; omega] at hrp
  rcases hr.dvd_mul.mp hrp with h|h
  · have hgap : r+1 ≤ p := by have := Nat.le_of_dvd (by omega) h; omega
    obtain ⟨t,ht⟩ := he
    have hlt : t < r := by
      by_contra! hu
      nlinarith [Nat.mul_le_mul hgap hu]
    have he' := congrArg (Nat.cast : ℕ → ZMod r) ht
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at h
    push_cast at he'
    rw [(ZMod.natCast_eq_zero_iff r r).mpr dvd_rfl,h] at he'
    norm_num at he'
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr1,
      Nat.mod_eq_of_lt hlt] at he'
    rw [← he',mul_one] at ht
    have hv : Even p := by rw [← ht]; exact (hor.pow.add_odd (by decide))
    exact (Nat.not_even_iff_odd.mpr op hv).elim
  · exact descent hp.pos hr.pos he h

end MO134257Vieta34

namespace MO134257ThreeFour
open OMA.S_mo_134257 MO134257Repunit

set_option maxHeartbeats 1500000 in
lemma isolate {s : ℕ} (x y : ZMod s) (hs : s.Prime) (hs2 : s ≠ 2)
    (he : x^2+x+1+y^2=4*x*y) (hx : x^2+1=0) (hy : y^8+1=0) :
    s=17 ∨ s=1009 := by
  have hf : y^4+(4*y-1)^2=0 := by
    linear_combination (y^2+(4*y-1)*x)*(he-hx) + (4*y-1)^2*hx
  have hd : s ∣ 34306 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination
      (128*y^7-2064*y^6-1032*y^5-385*y^4-128*y^3-32*y^2-127)*hf +
      (-128*y^3+2064*y^2-1016*y+34433)*hy
  rw [show (34306:ℕ)=2*17*1009 by decide] at hd
  simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1009)] at hd
  tauto

lemma avoid_two {p r : ℕ} (hp : 1 < p) (hr : 1 < r)
    (same : ppd (p^3) 4 = ppd (r^4) 4) : (p:ZMod 5) ≠ 2 := by
  intro h
  have hs : Nat.Prime 5 := by decide
  have heq : ((p^3:ℕ):ZMod 5)^2 = -1 := by
    rw [Nat.cast_pow,h]
    decide
  have hn : ∀ z : ZMod 5, (z^4)^2 ≠ -1 := by decide
  let : Fact (Nat.Prime 5) := ⟨hs⟩
  have hm : 5 ∈ ppd (p^3) 4 := mem_pow (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0)) hs
    (order_pow2 (by decide : (5:ℕ) ≠ 2) (Or.inl rfl) heq)
  rw [same] at hm
  have hr4 : 1 < r^4 := one_lt_pow₀ hr (by decide)
  have hu := (ord_dvd hr4 4).mp hm.2.1
  have hl := mt (ord_dvd (s:=5) hr4 2).mpr (hm.2.2 2 (by decide) (by decide))
  rw [orderOf_dvd_iff_pow_eq_one,Nat.cast_pow] at hu hl
  exact hn r ((sq_eq_one_iff.mp (by rw [← pow_mul];exact hu :
    (((r:ZMod 5)^4)^2)^2=1)).resolve_left hl)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 16000000 in
theorem three_four {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hpr : p ∣ r^4-1) (hrp : r ∣ p^3-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^3) m = ppd (r^4) m) : False := by
  let good17 (p r : ZMod 17) : Prop :=
    (p=1 ∧ (r=1 ∨ r=3)) ∨ (p=10 ∧ r=3) ∨ (p=2 ∧ (r=1 ∨ r=7)) ∨
    (p=8 ∧ (r=7 ∨ r=8)) ∨ (p=6 ∧ (r=8 ∨ r=16))

  let good (p r : ZMod 5) (u v : ZMod 1009) : Prop :=
    (p=1 ∧ r=1 ∧ u=700 ∧ v=635) ∨ (p=1 ∧ r=3 ∧ u=635 ∧ v=700) ∨
    (p=0 ∧ r=3 ∧ u=849 ∧ v=375) ∨ (p=0 ∧ r=2 ∧ u=375 ∧ v=849) ∨
    (p=2 ∧ r=2 ∧ u=469 ∧ v=1008) ∨ (p=2 ∧ r=1 ∧ u=1008 ∧ v=469)

  let U (p r : ZMod 1009) := 6*p-1+298*(r-2*p)
  let V (p r : ZMod 1009) := 6*p-1-298*(r-2*p)
  let valid (p r : ℕ) : Prop :=
    good17 p r ∧ good p r ((U p r)^84) ((V p r)^84)

  have move_p {p r t : ℕ} (h : valid p r) (ht : t+p+1 = 4*r) : valid t r := by
    have hc (n : ℕ) : (t:ZMod n) = 4*r-1-p := by
      have e := congrArg (Nat.cast : ℕ → ZMod n) ht
      push_cast at e
      linear_combination e
    unfold valid at *
    rw [hc 17,hc 5,hc 1009]
    have hU (x y : ZMod 1009) : U (4*y-1-x) y = (7-4*149)*V x y := by
      unfold U V
      have m : (1009 : ZMod 1009) = 0 := by decide
      linear_combination (352*x-176*y)*m
    have hV (x y : ZMod 1009) : V (4*y-1-x) y = (7+4*149)*U x y := by
      unfold U V
      have m : (1009 : ZMod 1009) = 0 := by decide
      linear_combination (352*x-176*y)*m
    rw [hU,hV,mul_pow, mul_pow (7+4*149:ZMod 1009)]
    constructor
    · revert h
      exact fun h => (by unfold good17; decide : ∀ x y : ZMod 17,
        good17 x y → good17 (4*y-1-x) y) _ _ h.1
    · suffices ∀ x y : ZMod 5, ∀ u v : ZMod 1009, good x y u v →
          good (4*y-1-x) y ((7-4*149)^84*v) ((7+4*149)^84*u) from this _ _ _ _ h.2
      rintro x y u v (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> unfold good <;> decide

  have move_r {p r t : ℕ} (h : valid p r) (ht : t+r = 4*p) : valid p t := by
    have hc (n : ℕ) : (t:ZMod n) = 4*p-r := by
      have e := congrArg (Nat.cast : ℕ → ZMod n) ht
      push_cast at e
      linear_combination e
    unfold valid at *
    rw [hc 17,hc 5,hc 1009]
    have hU (x y : ZMod 1009) : U x (4*x-y) = V x y := by unfold U V; ring
    have hV (x y : ZMod 1009) : V x (4*x-y) = U x y := by unfold U V; ring
    rw [hU,hV]
    constructor
    · revert h
      exact fun h => (by unfold good17; decide : ∀ x y : ZMod 17,
        good17 x y → good17 x (4*x-y)) _ _ h.1
    · suffices ∀ x y : ZMod 5, ∀ u v : ZMod 1009, good x y u v →
          good x (4*x-y) v u from this _ _ _ _ h.2
      rintro x y u v (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> unfold good <;> decide

  have orbit {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
      (he : p^2+p+1+r^2=4*p*r) : valid p r := by
    generalize hs : p+r=n
    induction n using Nat.strong_induction_on generalizing p r with
    | h n ih =>
      rcases lt_trichotomy p r with h|h|h
      · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show r ≤ 4*p by
          by_contra! h'; nlinarith [Nat.mul_lt_mul_of_pos_right h' hr])
        have hte : r*t=p^2+p+1 := by nlinarith [congrArg (· * r) ht]
        have hlt : t<r := by
          by_contra! h'
          nlinarith [Nat.mul_le_mul_left r h', Nat.pow_le_pow_left h 2]
        have ht0 : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < r*t)
        apply move_r (ih (p+t) (by omega) hp ht0 (by nlinarith [congrArg (· * t) ht]) rfl)
        omega
      · subst r
        have hh : p=1 := by nlinarith
        subst p
        unfold valid good17 good U V
        decide
      · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ 4*r by
          by_contra! h'; nlinarith [Nat.mul_le_mul_right p (show 4*r ≤ p by omega)])
        have hte : p*t=r^2+1 := by nlinarith [congrArg (· * p) ht]
        have hlt : t<p := by
          by_contra! h'
          nlinarith [Nat.mul_le_mul_left p h', Nat.pow_le_pow_left h 2]
        have ht0 : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < p*t)
        apply move_p (ih (t+r) (by omega) ht0 hr (by nlinarith [congrArg (· * t) ht]) rfl)
        omega

  have test1009 (x y : ZMod 1009) (hx : x^2+1=0) (he : x^2+x+1+y^2=4*x*y) :
      (U x y)^84=469 ∨ (U x y)^84=1008 := by
    have hr : x=469 ∨ x=540 := (by decide : ∀ z : ZMod 1009, z^2+1=0 → z=469 ∨ z=540) _ hx
    rcases hr with rfl|rfl
    · have hy : y=62 ∨ y=805 := (by decide : ∀ z : ZMod 1009,
        469^2+469+1+z^2=4*469*z → z=62 ∨ z=805) _ he
      rcases hy with rfl|rfl <;> unfold U <;> decide
    · exact ((by decide : ∀ z : ZMod 1009, 540^2+540+1+z^2 ≠ 4*540*z) y he).elim

  have he := MO134257Vieta34.double hp op hr orr hpr hrp same
  have ⟨h17, h1009⟩ := orbit hp.pos hr.pos he
  have h4 := same 4 (by decide)
  have h2 := avoid_two hp.one_lt hr.one_lt h4
  obtain ⟨s,hs,hs2,hf⟩ := odd_prime_divisor hp.one_lt op
  have hv := congrArg (Nat.cast : ℕ → ZMod s) he
  push_cast at hv
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf
  have hy : (r:ZMod s)^8+1=0 := by
    let : Fact s.Prime := ⟨hs⟩
    have heq : ((p^3:ℕ):ZMod s)^2 = -1 := by
      rw [Nat.cast_pow,pow_right_comm, (eq_neg_iff_add_eq_zero.mpr hf)]
      norm_num
    have hm : s ∈ ppd (p^3) 4 := mem_pow (one_lt_pow₀ hp.one_lt (by decide : (3:ℕ) ≠ 0))
      hs (order_pow2 hs2 (Or.inl rfl) heq)
    rw [h4] at hm
    have hr4 : 1 < r^4 := one_lt_pow₀ hr.one_lt (by decide)
    have hu := (ord_dvd hr4 4).mp hm.2.1
    have hl := mt (ord_dvd (s:=s) hr4 2).mpr (hm.2.2 2 (by decide) (by decide))
    rw [orderOf_dvd_iff_pow_eq_one,Nat.cast_pow, ← pow_mul] at hu hl
    rw [← eq_neg_iff_add_eq_zero]
    exact (sq_eq_one_iff.mp (by rw [← pow_mul];exact hu : ((r:ZMod s)^8)^2=1)).resolve_left hl
  rcases isolate _ _ hs hs2 hv hf hy with rfl|rfl
  · exact (by unfold good17; decide : ∀ x y : ZMod 17, good17 x y → x^2+1 ≠ 0)
      _ _ h17 hf
  · have h := test1009 _ _ hf hv
    suffices ∀ x y : ZMod 5, ∀ u v : ZMod 1009, good x y u v → x ≠ 2 →
        (u=469 ∨ u=1008) → False from this _ _ _ _ h1009 h2 h
    rintro x y u v (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> decide

end MO134257ThreeFour

namespace MO134257DoubleFourth
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

private lemma shift {p r t w : ZMod 61} (ht : p^2+1 = r*t)
    (hs : t+r=3*p) (hw : w^2=t+p-2) : ∃ u : ZMod 61, u^2=p+r-2 := by
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  have h : w^2*(p+r-2) = 5*(p-1)^2 := by
    rw [hw]
    linear_combination -ht + (p-2)*hs
  by_cases hz : w=0
  · rw [hz] at hw h
    have h0 : 5*(p-1)^2=0 := by simpa using h.symm
    have hp : p=1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (mul_eq_zero.mp h0 |>.resolve_left
      (by decide : (5:ZMod 61) ≠ 0)))
    refine ⟨1, ?_⟩
    linear_combination -hs - hw - 5*hp
  · refine ⟨26*(p-1)/w, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ hz), mul_pow,
      show (26:ZMod 61)^2=5 by decide, ← h, mul_comm]

theorem descent {p r : ℕ} (hp : 0 < p) (hlt : p < r)
    (hpr : p ∣ r^2+1) (hrp : r ∣ p^2+1) :
    p^2+r^2+1=3*p*r ∧ ∃ u : ZMod 61, u^2=(p:ZMod 61)+r-2 := by
  induction p using Nat.strong_induction_on generalizing r with
  | h p ih =>
    by_cases hp1 : p=1
    · subst p
      norm_num at hrp
      have he := (Nat.prime_two.eq_one_or_self_of_dvd _ hrp).resolve_left (by omega)
      subst r
      exact ⟨by decide,1,by decide⟩
    obtain ⟨t,ht⟩ := hrp
    have htpos : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
    have hlt' : t < p := by
      by_contra! h
      nlinarith [Nat.mul_le_mul (show p+1 ≤ r by omega) h, show 2 ≤ p by omega]
    have hpt : p ∣ t^2+1 := by
      have he := congrArg (Nat.cast : ℕ → ZMod p) ht
      rw [← ZMod.natCast_eq_zero_iff] at hpr ⊢
      push_cast at he hpr ⊢
      rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
      norm_num at he
      linear_combination (t:ZMod p)^2*hpr + ((r:ZMod p)*t+1)*he
    have htp : t ∣ p^2+1 := by rw [ht]; exact dvd_mul_left _ _
    obtain ⟨hi,w,hw⟩ := ih t hlt' htpos hlt' htp hpt
    have hs : t+r=3*p := by
      apply Nat.eq_of_mul_eq_mul_left htpos
      nlinarith
    refine ⟨by nlinarith [congrArg (fun z : ℕ => z*r) hs], ?_⟩
    exact shift (by simpa using congrArg (Nat.cast : ℕ → ZMod 61) ht)
      (by simpa using congrArg (Nat.cast : ℕ → ZMod 61) hs) hw

private lemma large_factor {p : ℕ} (hp : 3 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 3 ∧ s ≠ 7 ∧ s ∣ p^4+p^2+1 := by
  by_cases h : 7 ∣ p^2-p+1
  · obtain ⟨s,hs,_,h3,hd⟩ := sixth_prime (show 3 ≤ p+1 by omega)
    rw [show (p+1)^2-(p+1)+1=p^2+p+1 by
      rw [show (p+1)^2=p^2+p+(p+1) by ring, Nat.add_sub_cancel]] at hd
    refine ⟨s,hs,h3,?_,?_⟩
    · rintro rfl
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_sub (show p ≤ p^2 by nlinarith), Nat.cast_pow, Nat.cast_one] at h
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, Nat.cast_pow,
        Nat.cast_one] at hd
      exact (by decide : ∀ x : ZMod 7, x^2-x+1=0 → x^2+x+1≠0) _ h hd
    · rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      push_cast at hd ⊢
      linear_combination ((p:ZMod s)^2-p+1)*hd
  · obtain ⟨s,hs,_,h3,hd⟩ := sixth_prime hp
    refine ⟨s,hs,h3,fun h7 => h (h7 ▸ hd),?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub (show p ≤ p^2 by nlinarith),
      Nat.cast_pow, Nat.cast_one] at hd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination ((p:ZMod s)^2+p+1)*hd

private lemma relation {s : ℕ} {p r : ZMod s}
    (hv : p^2+r^2+1=3*p*r) (hf : p^4+p^2+1=0) :
    r^8+11*r^6+66*r^4-16*r^2+1=0 := by
  have h : (21*r^3-3*r)*p=8*r^4+8*r^2-1 := by
    linear_combination hf - (p^2+1+3*p*r-r^2+9*r^2-1)*hv
  linear_combination (21*r^3-3*r)^2*hv -
    ((21*r^3-3*r)*p+(8*r^4+8*r^2-1)-3*r*(21*r^3-3*r))*h

private lemma resultant {s : ℕ} {p r : ZMod s}
    (hv : p^2+r^2+1=3*p*r) (hf : p^4+p^2+1=0) (hg : r^8+r^4+1=0) : s ∣ 841617 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h := relation hv hf
  linear_combination (4778*r^6-11310*r^4+2049*r^2-11635)*h +
    (-4778*r^6-41248*r^4-188209*r^2+853252)*hg

private lemma disjoint {s : ℕ} {p r : ZMod s}
    (hv : p^2+r^2+1=3*p*r) (hf : p^4+p^2+1=0) (hg : r^4+r^2+1=0) : s ∣ 189 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h := relation hv hf
  linear_combination (3*r^2+1)*h + (-3*r^6-31*r^4-175*r^2+188)*hg

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private lemma exclude61 : ∀ p : ZMod 61, p^4+p^2+1=0 → ∀ r : ZMod 61,
    p^2+r^2+1=3*p*r → r^8+r^4+1=0 → ∀ u : ZMod 61, u^2 ≠ p+r-2 := by decide

private lemma transfer_three {x y s : ℕ} (hs : s.Prime) (hs3 : s ≠ 3)
    (hx : 1 < x) (hy : 1 < y) (same : ppd x 3 = ppd y 3)
    (he : (x:ZMod s)^2+x+1=0) : (y:ZMod s)^2+y+1=0 := by
  let : Fact s.Prime := ⟨hs⟩
  have h3 : (x:ZMod s)^3=1 := by linear_combination ((x:ZMod s)-1)*he
  have ho : orderOf (x:ZMod s) = 3 := by
    apply (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr h3)).resolve_left
    intro h
    rw [orderOf_eq_one_iff.mp h] at he
    have hzero : ((3:ℕ):ZMod s)=0 := by push_cast; linear_combination he
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have hm := mem_pow hx hs ho
  rw [same] at hm
  have hy3 := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hy _).mp hm.2.1)
  have hn : (y:ZMod s)-1 ≠ 0 := by
    intro h
    exact hm.2.2 1 (by decide) (by decide) ((ord_dvd hy _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_one, sub_eq_zero.mp h])))
  apply (mul_eq_zero.mp (show ((y:ZMod s)-1)*((y:ZMod s)^2+y+1)=0 by
    linear_combination hy3)).resolve_left hn

private lemma forced {p r : ℕ} (hp : 3 ≤ p) (hr : 1 < r)
    (hv : p^2+r^2+1=3*p*r) (hw : ∃ u : ZMod 61, u^2=(p:ZMod 61)+r-2)
    (same : ppd (p^4) 3 = ppd (r^4) 3) : (p:ZMod 73)^4+p^2+1=0 := by
  obtain ⟨s,hs,hs3,hs7,hd⟩ := large_factor hp
  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  have hvc := congrArg (Nat.cast : ℕ → ZMod s) hv
  push_cast at hvc
  have ht : ((p^4:ℕ):ZMod s)^2+((p^4:ℕ):ZMod s)+1=0 := by
    push_cast
    linear_combination ((p:ZMod s)^4-p^2+1)*hd
  have ht' := transfer_three hs hs3 (one_lt_pow₀ (by omega : 1 < p) (by decide))
    (one_lt_pow₀ hr (by decide)) same ht
  rw [Nat.cast_pow, ← pow_mul] at ht'
  have hc := resultant hvc hd ht'
  rw [show 841617=3^3*(7*(61*73)) by decide] at hc
  rcases hs.dvd_mul.mp hc with h|h
  · exact (hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp (hs.dvd_of_dvd_pow h))).elim
  rcases hs.dvd_mul.mp h with h|h
  · exact (hs7 ((Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 7)).mp h)).elim
  rcases hs.dvd_mul.mp h with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 61)).mp h
    subst s
    obtain ⟨u,hu⟩ := hw
    exact (exclude61 _ hd _ hvc ht' u hu).elim
  · have he := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 73)).mp h
    subst s
    exact hd

theorem mutual_fourth {p r : ℕ} (hp : 3 ≤ p) (hlt : p < r)
    (hpr : p ∣ r^2+1) (hrp : r ∣ p^2+1) :
    ppd (p^4) 3 ≠ ppd (r^4) 3 := by
  intro same
  obtain ⟨hv,hw⟩ := descent (by omega) hlt hpr hrp
  have hf := forced hp (by omega) hv hw same
  have hg := forced (by omega : 3 ≤ r) (by omega) (by nlinarith : r^2+p^2+1=3*r*p)
    (by simpa only [add_comm (p:ZMod 61) (r:ZMod 61)] using hw) same.symm
  have hvc := congrArg (Nat.cast : ℕ → ZMod 73) hv
  push_cast at hvc
  exact (show ¬73 ∣ 189 by decide) (disjoint hvc hf hg)

private lemma roots {x s : ℕ} (hx : 1 < x) (hs : s.Prime) (hd : s ∣ x^4-1) :
    (x:ZMod s)^2=1 ∨ s ∣ x^2+1 := by
  let : Fact s.Prime := ⟨hs⟩
  have h := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hx _).mp hd)
  rw [show 4=2*2 by rfl, pow_mul] at h
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  rcases sq_eq_one_iff.mp h with h|h
  · exact .inl h
  · exact .inr (by rw [h,neg_add_cancel])

private lemma small_root {x s : ℕ} (hx : x < s)
    [Fact s.Prime] (he : (x:ZMod s)^2=1) : x=1 ∨ x+1=s := by
  rcases sq_eq_one_iff.mp he with h|h
  · have hp := (Fact.out : s.Prime).one_lt
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hp] at h
    exact .inl h
  · have hd : s ∣ x+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hd
    exact .inr (by omega)

theorem double_fourth_lt {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hpr : p ∣ r^4-1) (hrp : r ∣ p^4-1) (hlt : p < r) :
    ppd (p^4) 3 ≠ ppd (r^4) 3 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hg : p+2 ≤ r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    omega
  have hd : r ∣ p^2+1 := by
    rcases roots hp1 hr hrp with h|h
    · have := small_root hlt h
      omega
    · exact h
  rcases roots hr.one_lt hp hpr with h|h
  · obtain ⟨t,ht⟩ := hd
    have hlt' : t < p := by
      by_contra! hge
      nlinarith [Nat.mul_le_mul hg hge]
    have he := congrArg (Nat.cast : ℕ → ZMod p) ht
    push_cast at he
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
    norm_num at he
    have ht2 : (t:ZMod p)^2=1 := by
      have hh := congrArg (fun z : ZMod p => z^2) he
      simp only [mul_pow,h,one_mul,one_pow] at hh
      exact hh.symm
    rcases small_root hlt' ht2 with ht1|ht1
    · rw [ht1,mul_one] at ht
      obtain ⟨u,hu⟩ := op.pow (n:=2)
      obtain ⟨v,hv⟩ := orr
      omega
    have he3 : p=3 := by nlinarith [Nat.mul_le_mul hg (show p ≤ t+1 by omega)]
    have hr5 : r=5 := by
      rw [he3,show t=2 by omega] at ht
      nlinarith
    rw [he3,hr5]
    intro same
    have h13 := transfer_three (by decide : Nat.Prime 13) (by decide)
      (by decide : 1 < 3^4) (by decide : 1 < 5^4) same (by decide)
    exact (by decide : ((5^4:ℕ):ZMod 13)^2+((5^4:ℕ):ZMod 13)+1≠0) h13
  · exact mutual_fourth hp3 hlt h hd

/-- Any two admissible fourth powers differ already at index three. -/
theorem double_fourth {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hpr : p ∣ r^4-1) (hrp : r ∣ p^4-1) :
    ppd (p^4) 3 ≠ ppd (r^4) 3 := by
  rcases lt_trichotomy p r with h|h|h
  · exact double_fourth_lt hp op hr orr hpr hrp h
  · subst r
    have he := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hp.one_lt _).mp hpr)
    let : Fact p.Prime := ⟨hp⟩
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl, zero_pow (by decide)] at he
    exact (zero_ne_one he).elim
  · exact Ne.symm (double_fourth_lt hr orr hp op hrp hpr h)

end MO134257DoubleFourth

namespace MO134257Small
open OMA.S_mo_134257 (ppd)
open MO134257Repunit

private lemma roots {x s : ℕ} (hx : 1 < x) (hs : s.Prime) (hd : s ∣ x^4-1) :
    (x:ZMod s)^2=1 ∨ s ∣ x^2+1 := by
  let : Fact s.Prime := ⟨hs⟩
  have h := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hx _).mp hd)
  rw [show 4=2*2 by rfl, pow_mul] at h
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  rcases sq_eq_one_iff.mp h with h|h
  · exact .inl h
  · exact .inr (by rw [h,neg_add_cancel])

private lemma small_root {x s : ℕ} (hx : x < s)
    [Fact s.Prime] (he : (x:ZMod s)^2=1) : x=1 ∨ x+1=s := by
  rcases sq_eq_one_iff.mp he with h|h
  · have hp := (Fact.out : s.Prime).one_lt
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hp] at h
    exact .inl h
  · have hd : s ∣ x+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hd
    exact .inr (by omega)

private lemma classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hpr : p ∣ r^2-1) (hrp : r ∣ p^4-1) : p = 3 ∧ r = 5 := by
  have hpr' := hpr
  rw [show r^2-1=(r-1)*(r+1) by
    rw [Nat.sub_mul,one_mul,show r*(r+1)=r^2+r by ring]; omega] at hpr'
  have hr1 := hr.one_lt
  have hlt : p < r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    rcases hp.dvd_mul.mp hpr' with h|h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h
      have hn : p ≠ r := by
        rintro rfl
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h)
      omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hg : p+2 ≤ r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    omega
  have hd : r ∣ p^2+1 := by
    rcases roots hp1 hr hrp with h|h
    · have := small_root hlt h
      omega
    · exact h
  have h := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hr.one_lt _).mp hpr)
  obtain ⟨t,ht⟩ := hd
  have hlt' : t < p := by
    by_contra! hge
    nlinarith [Nat.mul_le_mul hg hge]
  have he := congrArg (Nat.cast : ℕ → ZMod p) ht
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
  norm_num at he
  have ht2 : (t:ZMod p)^2=1 := by
    have hh := congrArg (fun z : ZMod p => z^2) he
    simp only [mul_pow,h,one_mul,one_pow] at hh
    exact hh.symm
  rcases small_root hlt' ht2 with ht1|ht1
  · rw [ht1,mul_one] at ht
    obtain ⟨u,hu⟩ := op.pow (n:=2)
    obtain ⟨v,hv⟩ := orr
    omega
  have he3 : p=3 := by nlinarith [Nat.mul_le_mul hg (show p ≤ t+1 by omega)]
  have hr5 : r=5 := by
    rw [he3,show t=2 by omega] at ht
    nlinarith
  exact ⟨he3,hr5⟩

theorem ordered {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r)
    (ha : 0 < a) (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1) (hlt : p^a < r^b)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    5 ≤ max a b := by
  have sx : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m :=
    fun m hm => same m (.inr hm)
  have hx := one_lt_pow₀ hp.one_lt ha.ne'
  have hrx := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hrp
  by_contra! h
  have hb2 : 2 ≤ b := by
    by_contra! hb'
    rw [show b = 1 by omega,pow_one] at hlt
    omega
  have hb4 : b ≤ 4 := by omega
  interval_cases b
  · have := (MO134257Square.square_seven hp op hr orr ha hpr hrp hlt sx).2
    omega
  · have := (MO134257Cubes.larger_cube hp op hr orr ha hpr hrp hlt same).1
    omega
  · have ha4 : a ≤ 4 := by omega
    interval_cases a
    · have hd := hrp.trans (Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
      obtain ⟨rfl,rfl⟩ := classify hr orr hp op hd hpr
      exact (by decide : ¬ 3 ∣ 5^1-1) hrp
    · obtain ⟨rfl,rfl⟩ := classify hr orr hp op hrp hpr
      have hm : 17 ∈ ppd (3^4) 4 := by
        refine ⟨by decide, by decide, ?_⟩
        intro i hi hi'
        interval_cases i <;> decide
      rw [← sx 4 (by decide)] at hm
      exact (by decide : ¬ 17 ∣ (5^2)^4-1) hm.2.1
    · exact MO134257ThreeFour.three_four hp op hr orr hpr hrp sx
    · exact MO134257DoubleFourth.double_fourth hp op hr orr hpr hrp (same 3 (by decide))

/-- Any counterexample must involve an exponent of at least five.
Both base primes are unrestricted in size. -/
theorem max_exponent {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r)
    (ha : 0 < a) (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    5 ≤ max a b := by
  have hne : p^a ≠ r^b := by
    intro he
    rw [he] at hrp
    have hd : r ∣ (r^b-1)+1 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hr.pos)]
      exact dvd_pow_self r hb.ne'
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hrp).mpr hd)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ordered hp hr op orr ha hb hpr hrp h same
  · rw [max_comm]
    exact ordered hr hp orr op hb ha hrp hpr h (fun m hm => (same m hm).symm)

end MO134257Small

namespace MO134257Bounds
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

theorem two_six {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hpr : p ∣ r^6-1) (hrp : r ∣ p^2-1) :
    ppd (p^2) 4 ≠ ppd (r^6) 4 := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hgap : r+2 ≤ p := by
    rw [show p^2-1=(p-1)*(p+1) by
      rw [Nat.sub_mul,one_mul,show p*(p+1)=p^2+p by ring]; omega] at hrp
    have hne : p ≠ r := by
      intro h
      subst p
      have hx : r ∣ r^6 := dvd_pow_self r (by decide)
      have hy := Nat.dvd_sub hx hpr
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hr1.le)] at hy
      exact hr.not_dvd_one hy
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    rcases hr.dvd_mul.mp hrp with h|h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega
  have he : p=r^2+r+1 ∨ p+r=r^2+1 := by
    have hg : r^6-1=(r^3-1)*(r+1)*(r^2+1-r) := by
      have ht : r^2+1-r+r=r^2+1 := Nat.sub_add_cancel (by nlinarith)
      have hz : (r+1)*(r^2+1-r)=r^3+1 := by
        nlinarith [congrArg (fun t : ℕ => (r+1)*t) ht]
      rw [mul_assoc,hz,Nat.sub_mul,one_mul,show r^3*(r^3+1)=r^6+r^3 by ring]
      have := Nat.one_le_pow 6 r hr.pos
      omega
    rw [hg] at hpr
    rcases hp.dvd_mul.mp hpr with h|h
    · have hd := (hp.dvd_mul.mp h).resolve_right
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      exact .inl (MO134257TwoThree.classify hp op hr orr hd hrp)
    obtain ⟨t,ht⟩ := h
    have hh : p*t+r=r^2+1 := by rw [← ht];exact Nat.sub_add_cancel (by nlinarith)
    have hot : Odd t := by
      obtain ⟨u,hu⟩ := orr.pow (n:=2)
      obtain ⟨v,hv⟩ := orr
      apply (Nat.odd_mul.mp (show Odd (p*t) from ⟨u-v,by omega⟩)).2
    have hlt : t < r := by
      by_contra! h
      nlinarith [Nat.mul_le_mul hgap h]
    have hz := congrArg (Nat.cast : ℕ → ZMod r) hh
    push_cast at hz
    rw [(ZMod.natCast_eq_zero_iff r r).mpr dvd_rfl] at hz
    norm_num at hz
    rw [MO134257Square.small_factor hr orr hot hrp hp1 hz hlt,mul_one] at hh
    exact .inr hh
  intro same
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hr1 (by decide : (2:ℕ) ≠ 0)) orr.pow
  let : Fact s.Prime := ⟨hs⟩
  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  have hy : (r:ZMod s)^4 = -1 := by
    rw [show 4=2*2 by rfl,pow_mul]
    linear_combination hd
  rw [show 6 = 2*3 by rfl,pow_mul r] at same
  have hx := transfer hs2 (one_lt_pow₀ hp1 (by decide : (2:ℕ)≠0))
    (one_lt_pow₀ (one_lt_pow₀ hr1 (by decide : (2:ℕ)≠0)) (by decide : (3:ℕ)≠0))
    (by decide : Odd 3) (.inl rfl) same
    (show ((r^2:ℕ):ZMod s)^2 = -1 by rw [Nat.cast_pow,←pow_mul];exact hy)
  rw [Nat.cast_pow,←pow_mul] at hx
  rcases he with h|h
  · rw [h] at hx
    push_cast at hx
    exact MO134257Prime.bezout hs2 hy hx
  · have hz := congrArg (Nat.cast : ℕ → ZMod s) h
    push_cast at hz
    have ht : (p:ZMod s)=(-r)^2+(-r)+1 := by linear_combination hz
    rw [ht] at hx
    exact MO134257Prime.bezout hs2 (by rw [show (-(r:ZMod s))^4 = r^4 by ring, hy]) hx

private theorem low {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r)
    (ha : 0 < a) (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m)
    (hle : a ≤ 2) : 7 ≤ b := by
  have hm := MO134257Small.max_exponent hp hr op orr ha hb hpr hrp
    (fun m h => same m (by omega))
  interval_cases a
  · rw [pow_one] at hrp same
    exact (MO134257PrimeBound.seven hp op hr orr hb hrp hpr (fun m h => same m (by omega))).1
  · by_contra! h
    have hb' : b=5 ∨ b=6 := by omega
    rcases hb' with rfl|rfl
    · exact MO134257FiveMinus.fifth_square hr orr hp op hrp hpr
        (fun m h => (same m (by omega)).symm)
    · exact two_six hp op hr orr hpr hrp (same 4 (by decide))

/-- A possible counterexample has exponent sum at least eight, with
both exponents at least three whenever the larger is below seven. -/
theorem bounds {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r)
    (ha : 0 < a) (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, (m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    5 ≤ max a b ∧ 8 ≤ a+b ∧ (min a b ≤ 2 → 7 ≤ max a b) := by
  have hm := MO134257Small.max_exponent hp hr op orr ha hb hpr hrp
    (fun m h => same m (by omega))
  have h := low hp hr op orr ha hb hpr hrp same
  have h' := low hr hp orr op hb ha hrp hpr (fun m h => (same m h).symm)
  omega
end MO134257Bounds

/- Evaluation and the two expansions around the base primes. -/
namespace SupportAux
open OMA.S_mo_134257 (ppd)

lemma eval_congr (Q : List (ℤ × ℕ × ℕ)) (s x y x' y' : ℕ)
    (hx : (x:ZMod s) = x') (hy : (y:ZMod s) = y') :
    (((Q.map (fun c => c.1*(x:ℤ)^c.2.1*(y:ℤ)^c.2.2)).sum : ℤ) : ZMod s) =
    (((Q.map (fun c => c.1*(x':ℤ)^c.2.1*(y':ℤ)^c.2.2)).sum : ℤ) : ZMod s) := by
  induction Q with
  | nil => rfl
  | cons a Q ih =>
    simp only [List.map_cons, List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,hx,hy,ih]

lemma choose_nonzero {p a r b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ha : 0 < a) (hd : p ∣ r^b-1)
    (V : List (List (ℤ × ℕ × ℕ))) :
    let E (Q : List (ℤ × ℕ × ℕ)) (x y : ℤ) :=
      (Q.map (fun c => c.1*x^c.2.1*y^c.2.2)).sum
    ( (∃ Q ∈ V, (E Q 0 1).natAbs = 1) ∨
      ∀ t : ℕ, t=23 ∨ t=47 ∨ t=59 → ∀ i j : ℕ, 0 < i → i < t → 0 < j → j < t →
        ∃ Q ∈ V, ¬ (t:ℤ) ∣ E Q i j ) →
    ∃ Q ∈ V, E Q ((p^a : ℕ) : ℤ) ((r^b : ℕ) : ℤ) ≠ 0 := by
  intro E h
  have lift (t i j : ℕ) (hx : ((p^a : ℕ):ZMod t) = i)
      (hy : ((r^b : ℕ):ZMod t) = j)
      (hit : ∃ Q ∈ V, ¬ (t:ℤ) ∣ E Q i j) :
      ∃ Q ∈ V, E Q ((p^a : ℕ) : ℤ) ((r^b : ℕ) : ℤ) ≠ 0 := by
    obtain ⟨Q,hQ,h⟩ := hit
    refine ⟨Q,hQ, fun hz => h ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he : (((E Q ((p^a : ℕ):ℤ) ((r^b : ℕ):ℤ)) : ℤ):ZMod t)
        = (E Q i j : ZMod t) := eval_congr _ _ _ _ _ _ hx hy
    rw [← he,hz,Int.cast_zero]
  rcases h with ⟨Q,hQ,h1⟩|h
  · apply lift p 0 1
    · rw [Nat.cast_zero,ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self _ ha.ne'
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
        sub_eq_zero] at hd
      exact hd
    · refine ⟨Q,hQ,?_⟩
      rw [Nat.cast_zero,Nat.cast_one,← Int.natAbs_dvd_natAbs, h1, Int.natAbs_natCast]
      exact hp.not_dvd_one
  · obtain ⟨t,ht,hpt,hrt⟩ : ∃ t : ℕ, (t=23 ∨ t=47 ∨ t=59) ∧ t ≠ p ∧ t ≠ r := by
      by_cases ha : 23 = p ∨ 23 = r
      · by_cases hb : 47 = p ∨ 47 = r
        · exact ⟨59,by omega⟩
        · exact ⟨47,by omega⟩
      · exact ⟨23,by omega⟩
    have ht' : t.Prime := by rcases ht with rfl|rfl|rfl <;> decide
    have hpos {l : ℕ} (h : l.Prime) (hneq : t ≠ l) (e : ℕ) : 0 < l^e%t := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hneq ((Nat.prime_dvd_prime_iff_eq ht' h).mp
        (ht'.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he)))
    exact lift t (p^a%t) (r^b%t) (by rw [ZMod.natCast_mod]) (by rw [ZMod.natCast_mod])
      (h t ht _ _ (hpos hp hpt _) (Nat.mod_lt _ ht'.pos) (hpos hr hrt _) (Nat.mod_lt _ ht'.pos))

lemma fee_terms {q k h e : ℕ} {x y : ℤ} {T : List (ℤ × ℕ × ℕ)}
    (hx : (q:ℤ) ∣ x) (hy : (q:ℤ)^e ∣ y)
    (ht : ∀ c ∈ T, k ≤ c.2.1+h*c.2.2) :
    (q:ℤ)^(sInf (Set.range (fun j : ℕ => k-h*j+e*j))) ∣
    (T.map (fun c => c.1*x^c.2.1*y^c.2.2)).sum := by
  apply List.dvd_sum
  intro v hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  have h0 := ht c hc
  have hs : sInf (Set.range (fun j : ℕ => k-h*j+e*j)) ≤ c.2.1+e*c.2.2 :=
    (Nat.sInf_le (show k-h*c.2.2+e*c.2.2 ∈ Set.range (fun j : ℕ => k-h*j+e*j)
      from ⟨c.2.2,rfl⟩)).trans (by omega)
  apply dvd_trans (pow_dvd_pow (q:ℤ) hs)
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx _) _)
    (pow_dvd_pow_of_dvd hy _)

end SupportAux

/- Products of exact-order primes and their assigned powers. -/
namespace SupportAux
open OMA.S_mo_134257 (ppd)

lemma exclusive {x m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : s ∈ ppd x m) (k : s ∈ ppd x n) : m = n := by
  rcases lt_trichotomy m n with hlt|e|hgt
  · exact (k.2.2 _ hm hlt h.2.1).elim
  · exact e
  · exact (h.2.2 _ hn hgt k.2.1).elim

lemma filter_order {x m s : ℕ} (hx : 1 < x) (hm : 0 < m) :
    s ∈ (x^m-1).primeFactors.filter (fun q => ∀ i ∈ Finset.Ico 1 m, ¬ q ∣ x^i-1) ↔
    s ∈ ppd x m := by
  have hn := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hm.ne')
  simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hn, Finset.mem_Ico,
    ppd, Set.mem_ofPred_eq]
  tauto

lemma forbidden {q a s : ℕ} (hq : q.Prime) (ha : 0 < a)
    {m : ℕ} (hm : 0 < m) (h : s ∈ ppd (q^a) m) : q ≠ s := by
  rintro rfl
  have hd : q ∣ (q^a)^m :=
    (dvd_pow_self q ha.ne').trans (dvd_pow_self _ hm.ne')
  have hl : 1 ≤ (q^a)^m := Nat.one_le_pow _ _ (pow_pos hq.pos _)
  conv at hd => rhs; rw [← Nat.sub_add_cancel hl]
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right h.2.1).mpr hd)

lemma total_dvd {p r a b d e : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (ha : 0 < a) (hb : 0 < b) (S : ℕ → Finset ℕ) (w : ℕ → ℕ)
    {z : ℤ} (hpz : (p:ℤ)^d ∣ z) (hrz : (r:ℤ)^e ∣ z)
    (h : ∀ m ∈ Finset.Icc 3 10, ∀ s ∈ S m,
      s ∈ ppd (p^a) m ∧ s ∈ ppd (r^b) m ∧ (s:ℤ)^(w m) ∣ z) :
    p^d*r^e*(∏ m ∈ Finset.Icc 3 10, (∏ s ∈ S m, s)^(w m)) ∣ z.natAbs := by
  let I := Finset.Icc (3:ℕ) 10
  have hp' (m : ℕ) (hm : m ∈ I) : 0 < m := by
    have := (Finset.mem_Icc.mp hm).1
    omega
  let U (m : ℕ) := ∏ s ∈ S m, (s:ℤ)
  have cover (m : ℕ) (hm : m ∈ I) : (U m)^(w m) ∣ z := by
    unfold U
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro s hs t ht hst
      change IsCoprime ((s:ℤ)^w m) ((t:ℤ)^w m)
      exact ((Nat.coprime_primes (h m hm s hs).1.1 (h m hm t ht).1.1).mpr hst).isCoprime.pow
    · exact fun s hs => (h m hm s hs).2.2
  have joint : ∏ m ∈ I, U m ^ w m ∣ z := by
    apply Finset.prod_dvd_of_coprime _ cover
    intro m hm n hn hmn
    change IsCoprime (U m ^ w m) (U n ^ w n)
    apply IsCoprime.pow
    apply IsCoprime.prod_left
    intro s hs
    apply IsCoprime.prod_right
    intro t ht
    have u := (h m hm s hs).1
    have v := (h n hn t ht).1
    apply Nat.Coprime.isCoprime
    rw [Nat.coprime_primes u.1 v.1]
    rintro rfl
    exact hmn (exclusive (hp' m hm) (hp' n hn) u v)
  have a0 : IsCoprime ((p:ℤ)^d) ((r:ℤ)^e) :=
    ((Nat.coprime_primes hp hr).mpr hne).isCoprime.pow
  have separate : IsCoprime ((p:ℤ)^d*(r:ℤ)^e) (∏ m ∈ I, U m ^ w m) := by
    apply IsCoprime.prod_right
    intro m hm
    apply IsCoprime.mul_left <;> apply IsCoprime.pow <;> apply IsCoprime.prod_right
    · intro s hs
      have u := (h m hm s hs).1
      exact ((Nat.coprime_primes hp u.1).mpr (forbidden hp ha (hp' m hm) u)).isCoprime
    · intro s hs
      have u := (h m hm s hs).2.1
      exact ((Nat.coprime_primes hr u.1).mpr (forbidden hr hb (hp' m hm) u)).isCoprime
  have hd : ((p^d*r^e*(∏ m ∈ I, (∏ s ∈ S m, s)^w m) : ℕ):ℤ) ∣ z := by
    simp only [Nat.cast_mul, Nat.cast_pow,Nat.cast_prod]
    exact separate.mul_dvd (a0.mul_dvd hpz hrz) joint
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

lemma polynomial_contact {s k : ℕ} {v a b : ℤ} (ha : (s:ℤ) ∣ a) (hb : (s:ℤ) ∣ b)
    (f : ℕ → ℤ)
    (eq : v = ∑ i ∈ Finset.range (k+1), a^i * b^(k-i) * f i) :
    (s:ℤ)^k ∣ v := by
  rw [eq]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply dvd_mul_of_dvd_left
  conv => lhs; rw [← Nat.add_sub_of_le (show i ≤ k by omega),pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd ha i) (pow_dvd_pow_of_dvd hb (k-i))

end SupportAux

namespace SupportAux
open OMA.S_mo_134257 (ppd)
open Polynomial

lemma exact_cyclotomic {s x m : ℕ} (hx : 1 < x) (hm : 0 < m) (h : s ∈ ppd x m) :
    (s:ℤ) ∣ (cyclotomic m ℤ).eval (x:ℤ) := by
  have hsp : Fact s.Prime := ⟨h.1⟩
  have ord (k : ℕ) : s ∣ x^k-1 ↔ orderOf (x:ZMod s) ∣ k := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hx.le),
      Nat.cast_pow,Nat.cast_one,sub_eq_zero,orderOf_dvd_iff_pow_eq_one]
  have dd := (ord _).mp h.2.1
  have eq : orderOf (x:ZMod s) = m := by
    exact (Nat.le_of_dvd hm dd).eq_or_lt.resolve_right
      (fun hl => h.2.2 _ (Nat.pos_of_dvd_of_pos dd hm) hl ((ord _).mpr dvd_rfl))
  have root : IsPrimitiveRoot (x:ZMod s) m := by
    constructor
    · rw [← eq,pow_orderOf_eq_one]
    · intro k hk
      rw [← eq,orderOf_dvd_iff_pow_eq_one]
      exact hk
  have hroot := root.isRoot_cyclotomic hm
  have hcast : (x:ZMod s) = Int.castRingHom (ZMod s) (x:ℤ) := by simp
  rw [IsRoot.def,← map_cyclotomic_int m (ZMod s),eval_map,hcast,eval₂_hom,
    Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hroot
  exact hroot

end SupportAux

/- Archimedean size of a nonzero auxiliary polynomial. -/
namespace SupportAux
open OMA.S_mo_134257 (ppd)

lemma size {x y U V D N : ℕ} (Q : List (ℤ × ℕ × ℕ))
    (terms : ∀ c ∈ Q, (2^D*(x^c.2.1*y^c.2.2))*y^U*(x*y)^V ≤ N) :
    ((2^D*((Q.map (fun c : ℤ × ℕ × ℕ => c.1*(x:ℤ)^c.2.1*(y:ℤ)^c.2.2)).sum).natAbs)*y^U)*(x*y)^V
      ≤ (Q.map (fun c : ℤ × ℕ × ℕ => c.1.natAbs)).sum*N := by
  induction Q with
  | nil => simp
  | cons c Q ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)))).trans ?_
    simp only [Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ (ih (fun d hd => terms d (List.mem_cons_of_mem c hd)))
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast]
    apply le_trans _ (Nat.mul_le_mul_left _ (terms c (List.mem_cons_self ..)))
    apply le_of_eq
    ring

lemma explicit {x y : ℕ} (hx : 1 < x) (hxy : x < y) (U V : ℕ) :
    ((y:ℤ)-x)^U*((x:ℤ)*y-1)^V ≠ 0 ∧
    (((y:ℤ)-x)^U*((x:ℤ)*y-1)^V).natAbs ≤ y^U*(x*y)^V := by
  have h : 1 < x*y := by nlinarith
  have hv : (x:ℤ)*y-1 = ((x*y-1 : ℕ):ℤ) := by
    rw [Nat.cast_sub h.le,Nat.cast_one,Nat.cast_mul]
  rw [← Nat.cast_sub hxy.le,hv]
  constructor
  · have := Nat.sub_pos_of_lt hxy
    have := Nat.sub_pos_of_lt h
    positivity
  · rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le ..) _)
      (Nat.pow_le_pow_left (Nat.sub_le ..) _)

lemma contradiction {x y U V D N : ℕ} (hx : 1 < x) (hxy : x < y)
    (Q : List (ℤ × ℕ × ℕ)) (norm : (Q.map (fun c : ℤ × ℕ × ℕ => c.1.natAbs)).sum < 2^D)
    (terms : ∀ c ∈ Q, (2^D*(x^c.2.1*y^c.2.2))*y^U*(x*y)^V ≤ N)
    (hn : 0 < N) :
    let z := (Q.map (fun c : ℤ × ℕ × ℕ => c.1*(x:ℤ)^c.2.1*(y:ℤ)^c.2.2)).sum
    z ≠ 0 → N ∣ (z*(((y:ℤ)-x)^U*((x:ℤ)*y-1)^V)).natAbs → False := by
  intro z hnz hd
  obtain ⟨he,he'⟩ := explicit hx hxy U V
  have small := lt_of_le_of_lt (size Q terms) (Nat.mul_lt_mul_of_pos_right norm hn)
  have large := Nat.mul_le_mul_left (2^D)
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hnz he)) hd)
  rw [Int.natAbs_mul,← Nat.mul_assoc] at large
  apply (not_le.mpr small)
  rw [Nat.mul_assoc (2^D*_) (y^U) ((x*y)^V)]
  exact large.trans (Nat.mul_le_mul_left _ he')

end SupportAux

/- Combining one row of polynomial identities with its numerical bound. -/
namespace SupportAux
open OMA.S_mo_134257 (ppd)

set_option maxHeartbeats 2200000 in
lemma apply_chart {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ha : 0 < a) (hb : 0 < b) (hne : p ≠ r) (hxy : p^a < r^b)
    (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, 3 ≤ m → m ≤ 10 → ppd (p^a) m = ppd (r^b) m)
    (w : ℕ → ℕ) (region : ℕ → ℕ → Prop) (D U V ky By kx Bx : ℕ) :
    let x := p^a
    let y := r^b
    let E (Q : List (ℤ × ℕ × ℕ)) (x y : ℤ) :=
      (Q.map (fun c : ℤ × ℕ × ℕ => c.1*x^c.2.1*y^c.2.2)).sum
    let F (m : ℕ) (x : ℤ) := (Polynomial.cyclotomic m ℤ).eval x
    let S (n m : ℕ) := (n^m-1).primeFactors.filter
      (fun q => ∀ i ∈ Finset.Ico 1 m, ¬ q ∣ n^i-1)
    let fx := sInf (Set.range (fun j : ℕ => kx-Bx*j+a*j))
    let fy := sInf (Set.range (fun j : ℕ => ky-By*j+b*j))
    (∃ L : List (List (ℤ × ℕ × ℕ)),
        ((∃ Q ∈ L, (E Q 0 1).natAbs = 1) ∨
          ∀ t : ℕ, t=23 ∨ t=47 ∨ t=59 → ∀ i j : ℕ, 0 < i → i < t → 0 < j → j < t →
            ∃ Q ∈ L, ¬ (t:ℤ) ∣ E Q i j) ∧
        ∀ Q ∈ L,
          (Q.map (fun c : ℤ × ℕ × ℕ => c.1.natAbs)).sum < 2^D ∧
          (∀ c ∈ Q, region c.2.1 c.2.2) ∧
          (∃ T : List (ℤ × ℕ × ℕ), (∀ c ∈ T, ky ≤ c.2.1+By*c.2.2) ∧
            ∀ x y : ℤ, E Q x y = E T (x-1) y) ∧
          (∃ T : List (ℤ × ℕ × ℕ), (∀ c ∈ T, kx ≤ c.2.1+Bx*c.2.2) ∧
            ∀ x y : ℤ, E Q x y = E T (y-1) x) ∧
          ∀ m ∈ Finset.Icc 3 10,
            ∃ T : ℕ → List (ℤ × ℕ × ℕ), ∀ x y : ℤ,
              E Q x y * ((y-x)^U * (x*y-1)^V) =
              ∑ i ∈ Finset.range (w m+1), (F m x)^i * (F m y)^(w m-i) * E (T i) x y) →
    (∀ i j : ℕ, region i j →
        (2^D*(x^i*y^j))*y^U*(x*y)^V ≤
        p^fx*r^fy*(∏ m ∈ Finset.Icc 3 10,
          (max (∏ s ∈ S x m, s) (∏ s ∈ S y m, s))^(w m))) → False := by
  intro x y E F S fx fy cert lower
  obtain ⟨L,sep,ok⟩ := cert
  obtain ⟨Q,hQ,hne0⟩ := choose_nonzero hp hr ha hpr L sep
  obtain ⟨norm,reg,⟨Ty,hy1,hy2⟩,⟨Tx,hx1,hx2⟩,identities⟩ := ok Q hQ
  have hx : 1 < x := Nat.one_lt_pow ha.ne' hp.one_lt
  have hy : 1 < y := Nat.one_lt_pow hb.ne' hr.one_lt
  have hp0 : (p:ℤ) ∣ (y:ℤ)-1 := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub hy.le,Int.natCast_dvd_natCast]
    exact hpr
  have hr0 : (r:ℤ) ∣ (x:ℤ)-1 := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub hx.le,Int.natCast_dvd_natCast]
    exact hrp
  have hp1 : (p:ℤ)^a ∣ (x:ℤ) := by unfold x; rw [Nat.cast_pow]
  have hr1 : (r:ℤ)^b ∣ (y:ℤ) := by unfold y; rw [Nat.cast_pow]
  let z := E Q x y * (((y:ℤ)-x)^U * ((x:ℤ)*y-1)^V)
  have hpz : (p:ℤ)^fx ∣ z := by
    apply dvd_mul_of_dvd_left
    rw [hx2]
    exact fee_terms hp0 hp1 hx1
  have hrz : (r:ℤ)^fy ∣ z := by
    apply dvd_mul_of_dvd_left
    rw [hy2]
    exact fee_terms hr0 hr1 hy1
  have cyclo {n m s : ℕ} (hn : 1 < n) (hm : 3 ≤ m) (hm' : m ≤ 10)
      (h : s ∈ ppd n m) : (s:ℤ) ∣ F m n := by
    exact exact_cyclotomic hn (by omega) h
  have eq (m : ℕ) (hm : m ∈ Finset.Icc 3 10) : S x m = S y m := by
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hm
    ext s
    unfold S
    rw [filter_order hx (by omega : 0 < m),filter_order hy (by omega : 0 < m)]
    exact Iff.of_eq (congrArg (fun a : Set ℕ => s ∈ a) (same m u v))
  have joint : ∀ m ∈ Finset.Icc 3 10, ∀ s ∈ S x m,
      s ∈ ppd (p^a) m ∧ s ∈ ppd (r^b) m ∧ (s:ℤ)^(w m) ∣ z := by
    intro m hm s hs
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hm
    have sx := (filter_order hx (by omega : 0 < m)).mp hs
    rw [eq m hm] at hs
    have sy := (filter_order hy (by omega : 0 < m)).mp hs
    obtain ⟨T,hT⟩ := identities m hm
    exact ⟨sx,sy,polynomial_contact (cyclo hx u v sx) (cyclo hy u v sy)
      (fun i => E (T i) x y) (hT x y)⟩
  have div := total_dvd hp hr hne ha hb (S x) w hpz hrz joint
  have simp₀ : (∏ m ∈ Finset.Icc 3 10,
      (max (∏ s ∈ S x m, s) (∏ s ∈ S y m, s))^(w m)) =
      ∏ m ∈ Finset.Icc 3 10, (∏ s ∈ S x m, s)^(w m) := by
    apply Finset.prod_congr rfl
    intro m hm
    rw [eq m hm,max_self]
  have hnz : z ≠ 0 := mul_ne_zero hne0 (explicit hx hxy U V).1
  have pos := Nat.pos_of_dvd_of_pos div (Int.natAbs_pos.mpr hnz)
  rw [simp₀] at lower
  exact contradiction (U:=U) (V:=V) hx hxy Q norm
    (fun c hc => lower c.2.1 c.2.2 (reg c hc)) pos hne0 div

end SupportAux

open OMA.S_mo_134257 (ppd)
open SupportAux

lemma bounded_case (finite : H1) {r p c f : ℕ}
    (hr : r.Prime) (orr : Odd r) (hp : p.Prime) (op : Odd p)
    (hc : 5 ≤ c) (hf : 0 < f) (hfc : f ≤ c)
    (hy : r^c < 2^120) (hx : p^f < 2^120) (hd : p ∣ r^c-1) (hd' : r ∣ p^f-1)
    (same : ∀ m : ℕ, 3 ≤ m → m ≤ 10 → ppd (r^c) m = ppd (p^f) m) : False := by
  have h3 : 3 ≤ r := by
    obtain ⟨u,hu⟩ := orr
    have := hr.two_le
    omega
  have h24 : r < 2^24 := by
    by_contra! h
    have : 2^120 ≤ r^c := calc
      _ = (2^24)^5 := by decide
      _ ≤ r^5 := Nat.pow_le_pow_left h 5
      _ ≤ r^c := Nat.pow_le_pow_right hr.pos hc
    exact (not_le.mpr hy) this
  have h75 : c ≤ 75 := by
    by_contra! h
    have : 2^120 ≤ r^c := calc
      _ ≤ 3^76 := by decide
      _ ≤ r^76 := Nat.pow_le_pow_left h3 _
      _ ≤ r^c := Nat.pow_le_pow_right hr.pos h
    exact (not_le.mpr hy) this
  have hcpos : 1 < r^c := Nat.one_lt_pow (by omega) hr.one_lt
  obtain ⟨s,_,_,m,hm,hm',hs⟩ :=
    finite r c hr orr h24 hc h75 hy p (hp.mem_primeFactors hd (by omega)) op f hf hfc hx hd'
  rw [same m hm hm'] at hs
  tauto

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma ordered (finite : H1) (cert : H2) (lower : H3)
    {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r)
    (ha : 0 < a) (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1)
    (hxy : p^a < r^b)
    (same : ∀ m : ℕ, 3 ≤ m → m ≤ 10 → ppd (p^a) m = ppd (r^b) m) : False := by
  have hx := Nat.one_lt_pow ha.ne' hp.one_lt
  have hy := hx.trans hxy
  have hb2 : 2 ≤ b := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hrp
    by_contra! h0
    rw [show b=1 by omega,pow_one] at hxy
    omega
  have hne : p ≠ r := by
    intro eq
    rw [eq] at hpr
    have h : r ∣ (r^b-1)+1 := by
      rw [Nat.sub_add_cancel hy.le]; exact dvd_pow_self _ hb.ne'
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hpr).mpr h)
  obtain ⟨h5,h8,h7⟩ := MO134257Bounds.bounds hp hr op orr ha hb hpr hrp
    (fun m h => same m (by omega) (by omega))
  by_cases hbig : 2^120 ≤ r^b
  · let x := p^a
    let y := r^b
    let t : ℕ := if 6 ≤ b then 0
      else if b=2 then (if x^100 ≤ y^66 then 1 else 2)
      else if b=3 then (if x^100 ≤ y^74 then 3 else 4)
      else if b=4 then (if x^100 ≤ y^86 then 5 else 6)
      else if x^100 ≤ y^89 then 7 else 8
    have ht : t ≤ 8 := by unfold t; split_ifs <;> decide
    have A := cert t ht
    have B := lower p r a b hp hr op orr ha hb2 h5 h8 h7 hxy hbig
    exact SupportAux.apply_chart hp hr ha hb hne hxy hpr hrp same _ _ _ _ _ _ _ _ _ A B
  · have hy' := lt_of_not_ge hbig
    have hx' := hxy.trans hy'
    rcases le_total a b with h|h
    · exact bounded_case finite hr orr hp op (by omega) ha h hy' hx' hpr hrp
        (fun m h0 h1 => (same m h0 h1).symm)
    · exact bounded_case finite hp op hr orr (by omega) hb h hx' hy' hrp hpr same

theorem main : H1 → H2 → H3 → OMA.R_mo_134257_R1.H2 := by
  intro finite cert lower q hq _hn oq r hrmem orr ord L b factors _period hlt hd
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hrq := (Nat.mem_primeFactors.mp hrmem).2.1
  obtain ⟨p,a,hp0,ha,hpa⟩ := hq
  have hp := Nat.prime_iff.mpr hp0
  have op : Odd p := by
    rw [← Nat.not_even_iff_odd]
    intro he
    apply oq.not_two_dvd_nat
    rw [← hpa]
    exact (even_iff_two_dvd.mp he).trans (dvd_pow_self p ha.ne')
  have hpr : p ∣ r^b-1 := by
    rw [← hpa,hp.pow_minFac ha.ne'] at hd
    exact hd
  have hrp : r ∣ p^a-1 := by rw [hpa]; exact hrq
  have hxy : p^a < r^b := by rw [hpa]; exact hlt
  have hx := Nat.one_lt_pow ha.ne' hp.one_lt
  have hy := hx.trans hxy
  have hb : 0 < b := by
    by_contra! hu
    rw [show b=0 by omega,pow_zero] at hy
    omega
  by_contra! fail
  have same (m : ℕ) (h3 : 3 ≤ m) (h10 : m ≤ 10) : ppd (p^a) m = ppd (r^b) m := by
    ext s
    rw [← filter_order hx (by omega : 0 < m),← filter_order hy (by omega : 0 < m)]
    rw [hpa]
    exact Iff.of_eq (congrArg (fun a : Finset ℕ => s ∈ a)
      (fail m (Finset.mem_Icc.mpr ⟨h3,h10⟩)))
  exact ordered finite cert lower hp hr op orr ha hb hpr hrp hxy same


end OMA.R_mo_134257_R1_H2_R2
