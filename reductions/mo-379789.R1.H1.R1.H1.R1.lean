import OMAReductions.R_mo_379789_R1_H1_R1

/-!
# Removing a prime power by a fundamental Pell unit

Source: https://mathoverflow.net/questions/379789
Credit: @para1lel

Let the remaining product be A = d s² with d squarefree. Split the missing
power as c U² with c = p or p² and U a power of p. The square condition
amounts to c U² − d Z² = 1. The least positive coordinate V of this conic
divides every U by reflection, so is itself a power of p if one U is.
Moreover 2cV² − 1 is the fundamental Pell coordinate for cd. Thus only
the fundamental unit needs to be tested at each of the two parities.

The argument applies to any remaining product and prime. It does not
assume an exponent cutoff.
-/

namespace OMA.R_mo_379789_R1_H1_R1_H1_R1

set_option maxHeartbeats 900000 in
/-- Descend along any smaller Pell unit, retaining the linear relation. -/
lemma descend {c d u z x y : ℕ} (hc : 1 < c) (hd : 0 < d)
    (hu : c * u^2 = d * z^2 + 1) (hx : x^2 = c * d * y^2 + 1)
    (lo : 1 < x) (hi : x + 1 < 2 * c * u^2) :
    ∃ t w : ℕ, c * t^2 = d * w^2 + 1 ∧ t < u ∧ t + d * y * z = x * u := by
  have h₁ : (c : ℤ) * u^2 = d * (z : ℤ)^2 + 1 := by exact_mod_cast hu
  have h₂ : (x : ℤ)^2 = (c : ℤ) * d * (y : ℤ)^2 + 1 := by exact_mod_cast hx
  have h₃ : 1 < (x : ℤ) := by exact_mod_cast lo
  have h₄ : (x : ℤ) + 1 < 2 * c * (u : ℤ)^2 := by exact_mod_cast hi
  have h₅ : 0 < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
  have h₆ : 0 < (u : ℤ) := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    omega
  have hp : 0 < (x : ℤ) * u - d * (y : ℤ) * z := by
    have e : (c : ℤ) * ((x : ℤ) * u)^2 - c * ((d : ℤ) * y * z)^2 =
        c * (u : ℤ)^2 + ((x : ℤ)^2 - 1) := by
      linear_combination (↑d * (↑z : ℤ)^2) * h₂ + ((↑x : ℤ)^2 - 1) * h₁
    have q : (c : ℤ) * ((d : ℤ) * y * z)^2 < c * ((x : ℤ) * u)^2 := by
      have : 0 < (c : ℤ) * (u : ℤ)^2 := by positivity
      nlinarith only [e, this, h₃]
    exact sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp
      ((mul_lt_mul_iff_right₀ h₅).mp q))
  have hl : (x : ℤ) * u - d * (y : ℤ) * z < u := by
    have e : (c : ℤ) * ((d : ℤ) * y * z)^2 - c * (((x : ℤ) - 1) * u)^2 =
        (x - 1 : ℤ) * (2 * c * (u : ℤ)^2 - (x + 1)) := by
      linear_combination -(↑d * (↑z : ℤ)^2) * h₂ - ((↑x : ℤ)^2 - 1) * h₁
    have q : (c : ℤ) * (((x : ℤ) - 1) * u)^2 < c * ((d : ℤ) * y * z)^2 :=
      sub_pos.mp (e.symm ▸ mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄))
    have j := (sq_lt_sq₀ (mul_nonneg (sub_nonneg.mpr h₃.le) h₆.le) (by positivity)).mp
      ((mul_lt_mul_iff_right₀ h₅).mp q)
    linarith only [j]
  let t := ((x : ℤ) * u - d * (y : ℤ) * z).toNat
  let r := (x : ℤ) * z - c * (y : ℤ) * u
  have ht : (t : ℤ) = (x : ℤ) * u - d * (y : ℤ) * z := Int.toNat_of_nonneg hp.le
  refine ⟨t, r.natAbs, ?_, by omega, ?_⟩
  · have e : (c : ℤ) * (t : ℤ)^2 = d * (r.natAbs : ℤ)^2 + 1 := by
      rw [ht, Int.natCast_natAbs, sq_abs]
      dsimp [r]
      linear_combination ((↑x : ℤ)^2 - ↑c * ↑d * (↑y : ℤ)^2) * h₁ + h₂
    exact_mod_cast e
  · exact_mod_cast (sub_eq_iff_eq_add.mp ht.symm).symm

/-- Every positive point on the conic gives a Pell unit. -/
lemma conic_unit {c d v w : ℕ} (hc : 1 < c) (hv : c * v^2 = d * w^2 + 1) :
    ∃ x : ℕ, x + 1 = 2 * c * v^2 ∧ 1 < x ∧ x^2 = c * d * (2 * v * w)^2 + 1 := by
  have vp : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have lo : 1 < c * v^2 :=
    hc.trans_le (Nat.le_mul_of_pos_right _ (pow_pos vp 2))
  have dbl : 2 * c * v^2 = 2 * (c * v^2) := by ring
  refine ⟨2*c*v^2 - 1, by omega, by omega, ?_⟩
  have eq : (2 * c * v^2 - 1 : ℕ) = 2 * (d * w^2) + 1 := by omega
  rw [eq]
  calc
    _ = 4 * (d * w^2) * (d * w^2 + 1) + 1 := by ring
    _ = _ := by rw [← hv]; ring

/-- The least point generates the fundamental unit. Reflecting larger
points through it descends in the same residue class up to sign. -/
lemma conic_min {c d u z : ℕ} (hc : 1 < c) (hd : 0 < d)
    (hu : c * u^2 = d * z^2 + 1) :
    ∃ v w x : ℕ, v ∣ u ∧ c * v^2 = d * w^2 + 1 ∧ x + 1 = 2 * c * v^2 ∧
      1 < x ∧ x^2 = c * d * (2 * v * w)^2 + 1 ∧
      ∀ C D : ℕ, 1 < C → C^2 = c * d * D^2 + 1 → x ≤ C := by
  classical
  have existsV : ∃ v w : ℕ, c * v^2 = d * w^2 + 1 := ⟨u,z,hu⟩
  let v := Nat.find existsV
  obtain ⟨w, hw⟩ : ∃ w : ℕ, c * v^2 = d * w^2 + 1 := Nat.find_spec existsV
  have least {t r : ℕ} (h : c * t^2 = d * r^2 + 1) : v ≤ t :=
    Nat.find_min' existsV ⟨r,h⟩
  obtain ⟨x, hx, lo, eq⟩ := conic_unit hc hw
  refine ⟨v,w,x,?_,hw,hx,lo,eq,?_⟩
  · induction u using Nat.strong_induction_on generalizing z with
    | h u ih =>
      rcases (least hu).eq_or_lt with e | lt
      · exact e ▸ dvd_refl _
      have hi : x + 1 < 2 * c * u^2 := by
        rw [hx]
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by omega)
      obtain ⟨t,r,ht,small,linear⟩ := descend hc hd hu eq lo hi
      have hdiv : v ∣ x * u := by
        rw [← linear]
        exact dvd_add (ih t small ht) (by exact ⟨d*2*w*z, by ring⟩)
      have hsum : v ∣ x * u + u := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, hx]
        exact ⟨2*c*v*u, by ring⟩
      exact (Nat.dvd_add_right hdiv).mp hsum
  · intro C D hC hD
    by_contra! bad
    obtain ⟨t,r,ht,small,_⟩ := descend hc hd hw hD hC (by omega)
    exact small.not_ge (least ht)

/-- Exact test for one base, at one prescribed parity. The exponent in
the last equality is read directly from the least Pell coordinate. -/
lemma pell_criterion {A p c : ℕ} (hA : 0 < A) (hp : p.Prime) (hc : 1 < c) :
    (∃ e y : ℕ, A * (c * (p ^ e)^2 - 1) = y^2) ↔
    ∃ d s X Y : ℕ, s^2 * d = A ∧ Squarefree d ∧ 1 < X ∧
      X^2 = c*d*Y^2 + 1 ∧ (∀ C D : ℕ, 1 < C → C^2 = c*d*D^2 + 1 → X ≤ C) ∧
      X+1 = 2*c*(p ^ (((X+1)/(2*c)).sqrt.factorization p))^2 := by
  constructor
  · rintro ⟨e,y,h⟩
    obtain ⟨d,s,hd,hs,hdA,sf⟩ := Nat.sq_mul_squarefree_of_pos hA
    rw [← hdA, mul_assoc] at h
    have sy : s ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,h.symm⟩
    obtain ⟨b,rfl⟩ := sy
    rw [mul_pow] at h
    replace h := Nat.mul_left_cancel (pow_pos hs 2) h
    have db : d ∣ b := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_,h.symm⟩
    obtain ⟨z,rfl⟩ := db
    rw [mul_pow, sq d, mul_assoc] at h
    replace h := Nat.mul_left_cancel hd h
    have pu : 0 < c * (p^e)^2 := by have := hp.pos; positivity
    obtain ⟨v,w,X,hv,_,eq,lo,un,minimal⟩ :=
      conic_min hc hd (show c * (p^e)^2 = d*z^2 + 1 by omega)
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
    refine ⟨d,s,X,2*p^k*w,hdA,sf,lo,un,minimal,?_⟩
    rw [eq, Nat.mul_div_cancel_left _ (by omega), sq (p^k), Nat.sqrt_eq, hp.factorization_pow]
    simp [sq]
  · rintro ⟨d,s,X,Y,hdA,_,lo,un,_,eq⟩
    let e := ((X+1)/(2*c)).sqrt.factorization p
    let v := p^e
    have pos : 0 < v := pow_pos hp.pos e
    have E : X+1 = 2*c*v^2 := eq
    have E' : c*v^2 - 1 + 1 = c*v^2 :=
      Nat.sub_add_cancel (Nat.mul_pos (by omega) (pow_pos pos 2))
    have Z : (2*v)^2 * (c*v^2 - 1) = d*Y^2 := by
      apply Nat.mul_left_cancel (show 0 < c by omega)
      apply Nat.add_right_cancel (m := 1)
      calc
        _ = 2*c*v^2 * (2*(c*v^2 - 1)) + 1 := by ring
        _ = (X+1) * (X-1) + 1 := by
          have : 2 * (c*v^2 - 1) = X - 1 := by rw [mul_assoc] at E; omega
          rw [this, E]
        _ = X^2 := by
          have : (X : ℕ) = X - 1 + 1 := by omega
          nth_rw 1 3 [this]
          ring
        _ = _ := by rw [un]; ring
    have g : (2*v)^2 * (A * (c*v^2 - 1)) = (s*d*Y)^2 := by
      rw [mul_left_comm, Z, ← hdA]
      ring
    obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (show (2*v)^2 ∣ (s*d*Y)^2 from ⟨_,g.symm⟩)
    rw [hy,mul_pow (2*v) y] at g
    exact ⟨e,y,Nat.mul_left_cancel (show 0 < (2*v)^2 by positivity) g⟩

/-- An odd exponent does not change the 2-adic valuation at an odd base. -/
lemma odd_factor {p e : ℕ} (hp : Odd p) (he : Odd e) :
    ∃ t : ℕ, p^e - 1 = (p-1)*(2*t+1) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨k,rfl⟩ := he
  suffices ∃ t : ℕ, (2*a+1)^(2*k+1) = 2*a*(2*t+1) + 1 by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,by rw [ht]; simp⟩
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*(2*a+1)^2 + 2*a^2 + 3*a + 1, ?_⟩
    rw [show 2*k.succ+1 = 2*k+1+2 by omega, pow_add, ht]
    ring

set_option maxHeartbeats 1800000 in
/-- Evaluate the total 2-adic valuation when every odd base has odd exponent. -/
lemma valuations_odd {n : ℕ} (hn : n ∈ [15,16,19,21,23,25])
    (x : Fin n → ℕ) (hx : ∀ k, 0 < x k)
    (odd : ∀ k : Fin n, k.val ≠ 0 → Odd (x k)) :
    (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)).factorization 2 % 2 = 1 := by
  have pos (k : Fin n) : Nat.nth Nat.Prime k ^ x k - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (one_lt_pow₀ (Nat.prime_nth_prime k.val).one_lt (hx k).ne')).ne'
  rw [Nat.factorization_prod (fun k _ => pos k), Finsupp.finsetSum_apply]
  let P : List ℕ :=
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
     97,101,103,107,109,113,127,131,137,139,149,151,157,163]
  have bound : n ≤ 25 := by simp at hn; omega
  have repl (k : Fin n) :
      (Nat.nth Nat.Prime k ^ x k - 1).factorization 2 = (P[k.val]! - 1).factorization 2 := by
    have pk : Nat.nth Nat.Prime k = P[k.val]! := OMA.R_mo_379789_R1.prime_at _ (by omega)
    by_cases hk : k.val = 0
    · rw [pk,hk]
      have d : 2 ∣ 2 ^ x k := dvd_pow_self _ (hx k).ne'
      have q := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (hx k).ne'
      exact (Nat.factorization_eq_zero_of_not_dvd
        (by omega : ¬2 ∣ 2^x k - 1)).trans (Nat.factorization_eq_zero_of_lt (by decide : 1 < 2)).symm
    · have pr := Nat.prime_nth_prime k.val
      have po : Odd (Nat.nth Nat.Prime k) := pr.odd_of_ne_two (by
        have h : Nat.nth Nat.Prime 0 = 2 := OMA.R_mo_379789_R1.prime_at _ (by decide)
        exact fun e => hk (Nat.nth_injective (Nat.infinite_setOfPred_prime) (e.trans h.symm)))
      obtain ⟨t,ht⟩ := odd_factor po (odd k hk)
      rw [ht, Nat.factorization_mul (by have := pr.one_lt; omega) (by omega),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*t+1), pk]
      simp
  simp_rw [repl]
  rw [Fin.sum_univ_eq_sum_range (fun i => (P[i]! - 1).factorization 2)]
  suffices ∀ m : Fin 26, m.val ∈ [15,16,19,21,23,25] →
      (∑ i ∈ Finset.range m.val, (P[i]! - 1).factorization 2) % 2 = 1 from
    this ⟨n, by omega⟩ hn
  dsimp only [P]
  decide +kernel

lemma even_needed {n : ℕ} (hn : n ∈ [15,16,19,21,23,25])
    (x : Fin n → ℕ) (y : ℕ) (hx : ∀ k, 0 < x k)
    (hy : (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2) :
    ∃ i : Fin n, i.val ≠ 0 ∧ ∃ e : ℕ, x i = 2 + e * 2 := by
  by_contra! bad
  have odd (k : Fin n) (hk : k.val ≠ 0) : Odd (x k) := by
    have h := bad k hk (x k / 2 - 1)
    have := hx k
    rw [Nat.odd_iff]
    omega
  have q := valuations_odd hn x hx odd
  rw [hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at q
  omega

/-- Substitute the Pell test at any chosen coordinate. The dummy exponent
at that coordinate is fixed to one and omitted from the product. -/
lemma remove_one {n : ℕ} (i : Fin n) {j : ℕ} (hj : 0 < j) :
    (∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2 ∧
      ∃ e : ℕ, x i = j + e * 2) ↔
    ∃ (x : Fin n → ℕ), (∀ k, 0 < x k) ∧ x i = 1 ∧
      let p := Nat.nth Nat.Prime i
      let c := p^j
      let A := ∏ k ∈ Finset.univ.erase i, (Nat.nth Nat.Prime k ^ x k - 1)
      ∃ d s X Y : ℕ, s^2 * d = A ∧ Squarefree d ∧ 1 < X ∧
        X^2 = c*d*Y^2 + 1 ∧ (∀ C D : ℕ, 1 < C → C^2 = c*d*D^2 + 1 → X ≤ C) ∧
        X+1 = 2*c*(p ^ (((X+1)/(2*c)).sqrt.factorization p))^2 := by
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime _
  have hc := one_lt_pow₀ hp.one_lt hj.ne'
  let A (x : Fin n → ℕ) := ∏ k ∈ Finset.univ.erase i, (Nat.nth Nat.Prime k ^ x k - 1)
  have pos {x : Fin n → ℕ} (hx : ∀ k, 0 < x k) : 0 < A x :=
    Finset.prod_pos fun k _ => Nat.sub_pos_of_lt
      (one_lt_pow₀ (Nat.prime_nth_prime k.val).one_lt (hx k).ne')
  have erase_update (x : Fin n → ℕ) (v : ℕ) : A (Function.update x i v) = A x := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  constructor
  · rintro ⟨x,y,hx,hy,e,he⟩
    have h : ∀ k, 0 < Function.update x i 1 k := by
      intro k
      by_cases hk : k = i
      · simp [hk]
      · simpa [hk] using hx k
    refine ⟨_,h,Function.update_self ..,(pell_criterion (pos h) hp hc).mp ⟨e,y,?_⟩⟩
    rw [erase_update]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he, pow_add, pow_mul] at hy
    exact hy
  · rintro ⟨x,hx,_,h⟩
    obtain ⟨e,y,hy⟩ := (pell_criterion (pos hx) hp hc).mpr h
    refine ⟨Function.update x i (j+e*2),y,?_,?_,e,Function.update_self ..⟩
    · intro k
      by_cases hk : k = i
      · simp [hk]; omega
      · simpa [hk] using hx k
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
          pow_add, pow_mul]
      change A (Function.update x i (j+e*2)) * (p^j * (p^e)^2 - 1) = y^2
      rwa [erase_update]

/-- At these six lengths the valuation at two forces an even exponent
on an odd base. Only one parity of Pell units is needed at that base. -/
def H1 : Prop := ∀ n : ℕ, n ∈ [15,16,19,21,23,25] →
  ∃ (i : Fin n), i.val ≠ 0 ∧
    ∃ (x : Fin n → ℕ), (∀ k, 0 < x k) ∧ x i = 1 ∧
      let p := Nat.nth Nat.Prime i
      let c := p^2
      let A := ∏ k ∈ Finset.univ.erase i, (Nat.nth Nat.Prime k ^ x k - 1)
      ∃ d s X Y : ℕ, s^2 * d = A ∧ Squarefree d ∧ 1 < X ∧
        X^2 = c*d*Y^2 + 1 ∧ (∀ C D : ℕ, 1 < C → C^2 = c*d*D^2 + 1 → X ≤ C) ∧
        X+1 = 2*c*(p ^ (((X+1)/(2*c)).sqrt.factorization p))^2

/-- In the complementary lengths use base 47, testing both parities. -/
def H2 : Prop := ∀ n : ℕ, (hn : n ∈ [17,18,20,22,24]) →
  let i : Fin n := ⟨14, by simp at hn; omega⟩
  ∃ j : ℕ, (j = 1 ∨ j = 2) ∧
    ∃ (x : Fin n → ℕ), (∀ k, 0 < x k) ∧ x i = 1 ∧
      let p := Nat.nth Nat.Prime i
      let c := p^j
      let A := ∏ k ∈ Finset.univ.erase i, (Nat.nth Nat.Prime k ^ x k - 1)
      ∃ d s X Y : ℕ, s^2 * d = A ∧ Squarefree d ∧ 1 < X ∧
        X^2 = c*d*Y^2 + 1 ∧ (∀ C D : ℕ, 1 < C → C^2 = c*d*D^2 + 1 → X ≤ C) ∧
        X+1 = 2*c*(p ^ (((X+1)/(2*c)).sqrt.factorization p))^2

theorem main : H1 → H2 → OMA.R_mo_379789_R1_H1_R1.H1 := by
  intro h₁ h₂ n lo hi
  by_cases hn : n ∈ [15,16,19,21,23,25]
  · obtain ⟨i,_,h⟩ := h₁ n hn
    obtain ⟨x,y,hx,hy,_⟩ := (remove_one i (by decide : 0 < 2)).mpr h
    exact ⟨x,y,hx,hy⟩
  · have hm : n ∈ [17,18,20,22,24] := by simp at hn ⊢; omega
    obtain ⟨j,hj,h⟩ := h₂ n hm
    obtain ⟨x,y,hx,hy,_⟩ := (remove_one (n:=n) ⟨14,by omega⟩ (show 0 < j by omega)).mpr h
    exact ⟨x,y,hx,hy⟩

/-- The two searches are exact, including the parity restriction in H1. -/
theorem converse (h : OMA.R_mo_379789_R1_H1_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn
    have b : 15 ≤ n ∧ n ≤ 25 := by simp at hn; omega
    obtain ⟨x,y,hx,hy⟩ := h n b.1 b.2
    obtain ⟨i,hi,he⟩ := even_needed hn x y hx hy
    exact ⟨i,hi,(remove_one i (by decide : 0 < 2)).mp ⟨x,y,hx,hy,he⟩⟩
  · intro n hn
    have b : 15 ≤ n ∧ n ≤ 25 := by simp at hn; omega
    obtain ⟨x,y,hx,hy⟩ := h n b.1 b.2
    let i : Fin n := ⟨14,by omega⟩
    have hj : ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ ∃ e : ℕ, x i = j + e * 2 := by
      have := hx i
      exact ⟨(x i - 1) % 2 + 1, by omega, (x i - 1)/2, by omega⟩
    obtain ⟨j,hj,he⟩ := hj
    exact ⟨j,hj,(remove_one i (show 0 < j by omega)).mp ⟨x,y,hx,hy,he⟩⟩

end OMA.R_mo_379789_R1_H1_R1_H1_R1
