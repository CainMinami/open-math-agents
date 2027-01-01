import OMAStatements.S_oeis_a332201

-- Reduction oeis-a332201.R2 of A332201: Sum of three cubes problem: a(n) = integer x with the least possible absolute value such that n = x^3 + y^3 + z^3 with |x| >= |y| 
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a332201_R2

/-!
A dyadic reduction for three cubes

It suffices to consider positive inputs at least 114. Strip any cube factor
that leaves an admissible quotient. The only possible exception is 27,
since dividing by 27 can uncover a forbidden residue. Also dispose of
every input passing the divisor and square test with a coordinate of
absolute value at most n.

Write q = 2^k. On odd residues modulo q^3, an explicit power inverts
cubing. Test this power on n - y^3 - z^3 for pairs in a narrow strip.
If its centered value x is small, the sum is n modulo q^3. As soon as
16n < q^3, either this gives the required equality or there is a shift
by exactly one modulus. In the latter case the three coordinates have
the same sign. Their absolute values lie in (4q/9, 3q/4]. Taking the sum
and difference of the last two produces a short divisor and a square.

The two outstanding estimates concern blocks of exponents [K, 2K).
The first permits shifted hits. The second is an upper bound only for
the positive, balanced configurations that can account for those shifts.
The choice of one eighth is a common comparison threshold.
-/

/-- In arbitrarily late blocks, at least one eighth of the exponents
have a small centered residue for some pair in the strip. -/
def H1 : Prop :=
  ∀ n : ℤ, 114 ≤ n → n % 9 ≠ 4 → n % 9 ≠ 5 →
    (∀ a b : ℤ, 2 ≤ a → n = a ^ 3 * b → a = 3 ∧ (b % 9 = 4 ∨ b % 9 = 5)) →
    (∀ z d t : ℤ, |z| ≤ n → d ∣ n - z ^ 3 → 4 * ((n - z ^ 3) / d) - d ^ 2 ≠ 3 * t ^ 2) →
    ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ ∃ S : Finset ℕ, S ⊆ Finset.Ico K (2 * K) ∧
      K ≤ 8 * S.card ∧ ∀ k ∈ S,
      let q := (2 : ℤ) ^ k
      ∃ y z : ℤ, 4 * |y| ≤ 3 * q ∧ 4 * |z| ≤ 3 * q ∧ n * |y - z| ^ 3 ≤ q ^ 3 ∧
        let u := n - y ^ 3 - z ^ 3
        let r := u ^ ((1 + 2 ^ (6 * k + 1)) / 3 : ℕ) % (q ^ 3)
        u % 2 = 1 ∧ 4 * min r (q ^ 3 - r) ≤ 3 * q

/-- Eventually, fewer than one eighth of the exponents in each block
have the indicated square at either shifted value. -/
def H2 : Prop :=
  ∀ n : ℤ, 114 ≤ n → n % 9 ≠ 4 → n % 9 ≠ 5 →
    (∀ a b : ℤ, 2 ≤ a → n = a ^ 3 * b → a = 3 ∧ (b % 9 = 4 ∨ b % 9 = 5)) →
    (∀ z d t : ℤ, |z| ≤ n → d ∣ n - z ^ 3 → 4 * ((n - z ^ 3) / d) - d ^ 2 ≠ 3 * t ^ 2) →
    ∃ L : ℕ, ∀ K : ℕ, L ≤ K → ∀ S : Finset ℕ, S ⊆ Finset.Ico K (2 * K) →
      (∀ k ∈ S,
      let q := (2 : ℤ) ^ k
      ∃ a d t s : ℤ, 4 * q < 9 * a ∧ 4 * a ≤ 3 * q ∧ (s = 1 ∨ s = -1) ∧
        8 * q < 9 * (d - |t|) ∧ 2 * (d + |t|) ≤ 3 * q ∧ n * |t| ^ 3 ≤ q ^ 3 ∧
        let m := q ^ 3 + s * n - a ^ 3
        d ∣ m ∧ 4 * (m / d) - d ^ 2 = 3 * t ^ 2) → 8 * S.card < K

lemma negate {n : ℤ} (h : ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n) :
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = -n := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨-x,-y,-z, by ring⟩

lemma scale (a : ℤ) {m : ℤ} (h : ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = m) :
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = a ^ 3 * m := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨a*x,a*y,a*z, by ring⟩

lemma pow_reduce (a k : ℤ) (b : ℕ) : a ^ b % k = (a % k) ^ b % k :=
  ((Int.mod_modEq a k).pow b).symm

lemma cube_res (a : ℤ) : a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have h₀ : 0 ≤ a % 9 := by omega
  have h₁ : a % 9 < 9 := by omega
  rw [pow_reduce]
  interval_cases a % 9 <;> decide

/-- Cube factors prime to three preserve admissibility in both sign classes. -/
lemma pass (a m : ℤ) (ha : a % 3 ≠ 0) (h4 : a ^ 3 * m % 9 ≠ 4)
    (h5 : a ^ 3 * m % 9 ≠ 5) : m % 9 ≠ 4 ∧ m % 9 ≠ 5 := by
  have hm : a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
    rcases cube_res a with h|h|h
    · have h3 : a ^ 3 % 3 = 0 := by omega
      rw [pow_reduce] at h3
      have : a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h'|h' <;> rw [h'] at h3 <;> contradiction
    · exact Or.inl h
    · exact Or.inr h
  rw [Int.mul_emod] at h4 h5
  constructor <;> intro e <;> rcases hm with h|h <;>
    rw [h,e] at h4 h5 <;> first | exact h4 (by decide) | exact h5 (by decide)

/-- Parity of the two numerators follows from the square test modulo four. -/
lemma pair_square (n z d t : ℤ) (hr : d ∣ n - z ^ 3)
    (hs : 4 * ((n - z ^ 3) / d) - d ^ 2 = 3 * t ^ 2) :
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
  have parity : (d + t) % 2 = 0 := by
    have e : (d ^ 2 + 3 * t ^ 2) % 4 = 0 := by omega
    rw [Int.add_emod, Int.mul_emod, pow_reduce d, pow_reduce t] at e
    have : 0 ≤ d % 4 := by omega
    have : d % 4 < 4 := by omega
    have : 0 ≤ t % 4 := by omega
    have : t % 4 < 4 := by omega
    interval_cases hd : d % 4 <;> interval_cases ht : t % 4 <;> norm_num at e <;> omega
  let x := (d + t) / 2
  let y := (d - t) / 2
  have hx : d + t = 2 * x := by unfold x; omega
  have hy : d - t = 2 * y := by unfold y; omega
  have eq : d * (d ^ 2 + 3 * t ^ 2) = 4 * (n - z ^ 3) := by
    rw [show d ^ 2 + 3 * t ^ 2 = 4 * ((n - z ^ 3) / d) by omega, mul_left_comm,
      Int.mul_ediv_cancel' hr]
  have he : d = x + y := by omega
  have ht : t = x - y := by omega
  rw [he,ht] at eq
  exact ⟨x,y,z,by linarith only [eq]⟩

-- Large triples from H. Mishima's tables matb0100 and matb0101,
-- A. Booker (33), A. Booker and A. Sutherland (42), and S. Huisman (74).
set_option maxHeartbeats 1600000 in
lemma small (n : ℤ) (h₀ : 0 ≤ n) (h₁ : n < 114)
    (h4 : n % 9 ≠ 4) (h5 : n % 9 ≠ 5) :
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
  interval_cases n
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨-1, 1, 1, by decide⟩
  · exact ⟨0, 1, 1, by decide⟩
  · exact ⟨1, 1, 1, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-1, -1, 2, by decide⟩
  · exact ⟨-1, 0, 2, by decide⟩
  · exact ⟨-2, 2, 2, by decide⟩
  · exact ⟨0, 1, 2, by decide⟩
  · exact ⟨1, 1, 2, by decide⟩
  · exact ⟨-2, -2, 3, by decide⟩
  · exact ⟨-11, 7, 10, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-1, 2, 2, by decide⟩
  · exact ⟨0, 2, 2, by decide⟩
  · exact ⟨1, 2, 2, by decide⟩
  · exact ⟨-2, -1, 3, by decide⟩
  · exact ⟨-2, 0, 3, by decide⟩
  · exact ⟨-2, 1, 3, by decide⟩
  · exact ⟨-14, -11, 16, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨2, 2, 2, by decide⟩
  · exact ⟨-1, -1, 3, by decide⟩
  · exact ⟨-1, 0, 3, by decide⟩
  · exact ⟨-3, 3, 3, by decide⟩
  · exact ⟨0, 1, 3, by decide⟩
  · exact ⟨1, 1, 3, by decide⟩
  · exact ⟨-283059965, -2218888517, 2220422932, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨8866128975287528, -8778405442862239, -2736111468807040, by decide⟩
  · exact ⟨-1, 2, 3, by decide⟩
  · exact ⟨0, 2, 3, by decide⟩
  · exact ⟨1, 2, 3, by decide⟩
  · exact ⟨-3, 0, 4, by decide⟩
  · exact ⟨-3, 1, 4, by decide⟩
  · exact ⟨117367, 134476, -159380, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-80538738812075974, 80435758145817515, 12602123297335631, by decide⟩
  · exact ⟨2, 2, 3, by decide⟩
  · exact ⟨-7, -5, 8, by decide⟩
  · exact ⟨-3, 2, 4, by decide⟩
  · exact ⟨-2, 3, 3, by decide⟩
  · exact ⟨-8, 6, 7, by decide⟩
  · exact ⟨-2, -2, 4, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨602, 659, -796, by decide⟩
  · exact ⟨23961292454, 60702901317, -61922712865, by decide⟩
  · exact ⟨-1, 3, 3, by decide⟩
  · exact ⟨0, 3, 3, by decide⟩
  · exact ⟨1, 3, 3, by decide⟩
  · exact ⟨-2, 0, 4, by decide⟩
  · exact ⟨-2, 1, 4, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-4, -1, 5, by decide⟩
  · exact ⟨-4, 0, 5, by decide⟩
  · exact ⟨2, 3, 3, by decide⟩
  · exact ⟨-1, 0, 4, by decide⟩
  · exact ⟨-4, 4, 4, by decide⟩
  · exact ⟨0, 1, 4, by decide⟩
  · exact ⟨1, 1, 4, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-4, 2, 5, by decide⟩
  · exact ⟨-21, 11, 20, by decide⟩
  · exact ⟨-1, 2, 4, by decide⟩
  · exact ⟨0, 2, 4, by decide⟩
  · exact ⟨1, 2, 4, by decide⟩
  · exact ⟨-284650292555885, 66229832190556, 283450105697727, by decide⟩
  · exact ⟨4381159, 435203083, -435203231, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-55, 26, 53, by decide⟩
  · exact ⟨-33, -19, 35, by decide⟩
  · exact ⟨2, 2, 4, by decide⟩
  · exact ⟨3, 3, 3, by decide⟩
  · exact ⟨-11, -11, 14, by decide⟩
  · exact ⟨-2, 3, 4, by decide⟩
  · exact ⟨-8241191, -41531726, 41639611, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-1972, -4126, 4271, by decide⟩
  · exact ⟨-4, 3, 5, by decide⟩
  · exact ⟨-7, 6, 6, by decide⟩
  · exact ⟨-1, 3, 4, by decide⟩
  · exact ⟨0, 3, 4, by decide⟩
  · exact ⟨1, 3, 4, by decide⟩
  · exact ⟨-5, -5, 7, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-22, 14, 20, by decide⟩
  · exact ⟨-3, -1, 5, by decide⟩
  · exact ⟨-3, 0, 5, by decide⟩
  · exact ⟨2, 3, 4, by decide⟩
  · exact ⟨-6, -3, 7, by decide⟩
  · exact ⟨-3, 4, 4, by decide⟩
  · exact ⟨118, 229, -239, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim
  · exact ⟨-7, -4, 8, by decide⟩
  · exact ⟨-3, 2, 5, by decide⟩
  · exact ⟨-48, -28, 51, by decide⟩
  · exact ⟨-948, -1165, 1345, by decide⟩
  · exact ⟨-2, -2, 5, by decide⟩
  · exact ⟨109938919, 16540290030, -16540291649, by decide⟩
  · exact ⟨-296, -881, 892, by decide⟩
  · exact (h4 (by decide)).elim
  · exact (h5 (by decide)).elim

/-- Strong descent, including the case of a cube factor divisible by 27. -/
lemma reduce (h : ∀ n : ℤ, 114 ≤ n → n % 9 ≠ 4 → n % 9 ≠ 5 →
    (∀ a b : ℤ, 2 ≤ a → n = a ^ 3 * b → a = 3 ∧ (b % 9 = 4 ∨ b % 9 = 5)) →
    ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n) :
    ∀ n : ℤ, n % 9 ≠ 4 → n % 9 ≠ 5 → ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
  have pos : ∀ n : ℤ, 0 ≤ n → n % 9 ≠ 4 → n % 9 ≠ 5 →
      ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
    intro n
    induction n using WellFounded.induction (measure Int.toNat).wf with
    | h n ih =>
      intro hn h4 h5
      by_cases hlt : n < 114
      · exact small n hn hlt h4 h5
      have lift : ∀ a b : ℤ, 2 ≤ a → n = a ^ 3 * b → b % 9 ≠ 4 → b % 9 ≠ 5 →
          ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
        intro a b ha he hb4 hb5
        have hpow : 1 < a ^ 3 := one_lt_pow₀ (by omega) (by decide)
        have hb : 0 < b := pos_of_mul_pos_right (by rw [← he]; omega : 0 < a ^ 3 * b) (by omega)
        have hbn : b < n := by nlinarith
        have hsmall : (measure Int.toNat).rel b n := by change b.toNat < n.toNat; omega
        rw [he]
        exact scale a (ih b hsmall (by omega) hb4 hb5)
      by_contra hno
      apply hno
      apply h n (by omega) h4 h5
      intro a b ha he
      have hb : b % 9 = 4 ∨ b % 9 = 5 := by
        by_contra! hn'
        exact hno (lift a b ha he hn'.1 hn'.2)
      refine ⟨?_,hb⟩
      by_cases h3 : a % 3 = 0
      · by_contra hne
        have eq : n = (a / 3) ^ 3 * (27 * b) := by
          rw [he]
          conv => lhs; rw [show a = 3 * (a / 3) by omega]
          ring
        exact hno (lift _ _ (by omega) eq (by omega) (by omega))
      · rw [he] at h4 h5
        have := pass a b h3 h4 h5
        omega
  intro n h4 h5
  rcases le_total 0 n with hn|hn
  · exact pos n hn h4 h5
  · simpa only [neg_neg] using negate (pos (-n) (by omega) (by omega) (by omega))

lemma box_bound {x q : ℤ} (hx : 4 * |x| ≤ 3 * q) :
    64 * |x ^ 3| ≤ 27 * q ^ 3 := by
  have p := pow_le_pow_left₀ (show 0 ≤ 4 * |x| by positivity) hx 3
  rw [abs_pow]
  linarith only [p]

lemma balanced {x y z q n : ℤ} (hq : 0 < q) (hn : 16 * n < q ^ 3)
    (_hx : 4 * |x| ≤ 3 * q) (hy : 4 * |y| ≤ 3 * q) (hz : 4 * |z| ≤ 3 * q)
    (he : q ^ 3 - n ≤ x ^ 3 + y ^ 3 + z ^ 3) : 4 * q < 9 * x := by
  have hu := box_bound hy
  have hv := box_bound hz
  by_contra! e
  have b : (9 * x) ^ 3 ≤ (4 * q) ^ 3 := by
    by_cases h : 0 ≤ x
    · exact pow_le_pow_left₀ (by omega) e 3
    · have hneg : 0 < (-(9 * x)) ^ 3 := pow_pos (by omega) _
      have hpos : 0 < (4 * q) ^ 3 := by positivity
      linarith only [hneg,hpos]
  have hq3 : 0 < q ^ 3 := by positivity
  linarith only [le_abs_self (y ^ 3), le_abs_self (z ^ 3), hu,hv,he,hn,b,hq3]

/-- A short congruence can miss the target only by one modulus. -/
lemma unwrap (n q x y z : ℤ) (hn : 0 ≤ n) (hq : 0 < q) (hs : 16 * n < q ^ 3)
    (hx : 4 * |x| ≤ 3 * q) (hy : 4 * |y| ≤ 3 * q) (hz : 4 * |z| ≤ 3 * q)
    (strip : n * |y - z| ^ 3 ≤ q ^ 3)
    (hc : q ^ 3 ∣ x ^ 3 + y ^ 3 + z ^ 3 - n) :
    x ^ 3 + y ^ 3 + z ^ 3 = n ∨
    ∃ a b c : ℤ, n * |b - c| ^ 3 ≤ q ^ 3 ∧ 4 * q < 9 * a ∧ 4 * q < 9 * b ∧ 4 * q < 9 * c ∧
      4 * a ≤ 3 * q ∧ 4 * b ≤ 3 * q ∧ 4 * c ≤ 3 * q ∧
      |a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3| = n := by
  obtain ⟨j,hj⟩ := hc
  have bx := box_bound hx
  have by' := box_bound hy
  have bz := box_bound hz
  have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by
    by_contra! h
    have hpos : 0 < q ^ 3 := by positivity
    have h1 := abs_le.mp (le_refl |x ^ 3|)
    have h2 := abs_le.mp (le_refl |y ^ 3|)
    have h3 := abs_le.mp (le_refl |z ^ 3|)
    rcases (show j ≤ -2 ∨ 2 ≤ j by omega) with h'|h'
    · have ht := mul_le_mul_of_nonneg_left h' hpos.le
      omega
    · have ht := mul_le_mul_of_nonneg_left h' hpos.le
      omega
  have handle : ∀ a b c : ℤ, 4 * |a| ≤ 3 * q → 4 * |b| ≤ 3 * q → 4 * |c| ≤ 3 * q →
      |a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3| = n →
      4 * q < 9 * a ∧ 4 * q < 9 * b ∧ 4 * q < 9 * c ∧
      4 * a ≤ 3 * q ∧ 4 * b ≤ 3 * q ∧ 4 * c ≤ 3 * q ∧
      |a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3| = n := by
    intro a b c ha hb hc' he
    have h1 := le_abs_self a
    have h2 := le_abs_self b
    have h3 := le_abs_self c
    have h4 := neg_le_abs (a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3)
    exact ⟨balanced hq hs ha hb hc' (by omega), balanced hq hs hb hc' ha (by omega),
      balanced hq hs hc' ha hb (by omega), by omega, by omega, by omega, he⟩
  rcases hj' with rfl|rfl|rfl
  · right
    refine ⟨-x,-y,-z,?_,handle _ _ _ (by simpa) (by simpa) (by simpa) ?_⟩
    · rwa [show -y - -z = -(y - z) by ring, abs_neg]
    simp only [Odd.neg_pow (by decide : Odd 3)]
    rw [mul_neg_one] at hj
    rw [show -x ^ 3 + -y ^ 3 + -z ^ 3 - q ^ 3 = -n by omega, abs_neg, abs_of_nonneg hn]
  · left
    rw [mul_zero] at hj
    omega
  · right
    rw [mul_one] at hj
    exact ⟨x,y,z,strip,handle _ _ _ hx hy hz (by rw [show x ^ 3 + y ^ 3 + z ^ 3 - q ^ 3 = n by omega, abs_of_nonneg hn])⟩

/-- Squaring gains at least one bit of divisibility. -/
lemma lift_odd (u : ℤ) (hu : u % 2 = 1) (m : ℕ) :
    (2 : ℤ) ^ (m + 1) ∣ u ^ (2 ^ m) - 1 := by
  induction m with
  | zero =>
    norm_num
    exact Int.dvd_of_emod_eq_zero (by omega)
  | succ m ih =>
    have hu' : u ^ (2 ^ m) % 2 = 1 := by rw [pow_reduce,hu,one_pow]; decide
    have h2 : (2 : ℤ) ∣ u ^ (2 ^ m) + 1 := Int.dvd_of_emod_eq_zero (by omega)
    rw [pow_succ (2 : ℤ), pow_succ (2 : ℕ), pow_mul]
    rw [show (u ^ (2 ^ m)) ^ 2 - 1 = (u ^ (2 ^ m) - 1) * (u ^ (2 ^ m) + 1) by ring]
    exact mul_dvd_mul ih h2

lemma triple_exp (k : ℕ) : ((1 + 2 ^ (6 * k + 1)) / 3) * 3 = 1 + 2 ^ (6 * k + 1) := by
  have h : (2 : ℕ) ^ (6 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul]
    have h' : (2 : ℕ) ^ 6 ≡ 1 [MOD 3] := by decide
    have := (h'.pow k).mul_right 2
    rw [one_pow, one_mul] at this
    exact this
  omega

lemma dyadic_inverse (u : ℤ) (hu : u % 2 = 1) (k : ℕ) :
    (u ^ ((1 + 2 ^ (6 * k + 1)) / 3)) ^ 3 ≡ u [ZMOD ((2 : ℤ) ^ k) ^ 3] := by
  rw [← pow_mul u, triple_exp, pow_add, pow_one]
  have hd : ((2 : ℤ) ^ k) ^ 3 ∣ (2 : ℤ) ^ (6 * k + 1 + 1) := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have e : (1 : ℤ) ≡ u ^ (2 ^ (6 * k + 1)) [ZMOD ((2 : ℤ) ^ k) ^ 3] :=
    Int.modEq_iff_dvd.mpr (hd.trans (lift_odd u hu _))
  simpa using e.symm.mul_left u

/-- Use d = b + c and t = b - c on the shifted surface. -/
lemma shifted_square (n q a b c : ℤ)
    (hs : n * |b - c| ^ 3 ≤ q ^ 3)
    (ha : 4 * q < 9 * a) (hb : 4 * q < 9 * b) (hc : 4 * q < 9 * c)
    (ha' : 4 * a ≤ 3 * q) (hb' : 4 * b ≤ 3 * q) (hc' : 4 * c ≤ 3 * q)
    (he : |a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3| = n) :
    ∃ a d t s : ℤ, 4 * q < 9 * a ∧ 4 * a ≤ 3 * q ∧ (s = 1 ∨ s = -1) ∧
      8 * q < 9 * (d - |t|) ∧ 2 * (d + |t|) ≤ 3 * q ∧ n * |t| ^ 3 ≤ q ^ 3 ∧
      let m := q ^ 3 + s * n - a ^ 3
      d ∣ m ∧ 4 * (m / d) - d ^ 2 = 3 * t ^ 2 := by
  obtain ⟨s,hsg,hm⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      q ^ 3 + s * n - a ^ 3 = b ^ 3 + c ^ 3 := by
    rcases le_total 0 (a ^ 3 + b ^ 3 + c ^ 3 - q ^ 3) with hp|hp
    · rw [abs_of_nonneg hp] at he
      exact ⟨1, Or.inl rfl, by rw [one_mul]; omega⟩
    · rw [abs_of_nonpos hp] at he
      exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; omega⟩
  have hd : b + c ≠ 0 := by omega
  refine ⟨a,b+c,b-c,s,ha,ha',hsg,?_,?_,hs,?_⟩
  · rw [abs_eq_max_neg]
    omega
  · rw [abs_eq_max_neg]
    omega
  dsimp only
  rw [hm, show b ^ 3 + c ^ 3 = (b + c) * (b ^ 2 - b * c + c ^ 2) by ring]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [Int.mul_ediv_cancel_left _ hd]
  ring

/-- Decode the centered residue and classify any inexact hit. -/
lemma from_root (n : ℤ) (k : ℕ) (hn : 0 ≤ n) (hk : 16 * n < ((2 : ℤ) ^ k) ^ 3)
    (hit : let q := (2 : ℤ) ^ k
    ∃ y z : ℤ, 4 * |y| ≤ 3 * q ∧ 4 * |z| ≤ 3 * q ∧ n * |y - z| ^ 3 ≤ q ^ 3 ∧
      let u := n - y ^ 3 - z ^ 3
      let r := u ^ ((1 + 2 ^ (6 * k + 1)) / 3 : ℕ) % (q ^ 3)
      u % 2 = 1 ∧ 4 * min r (q ^ 3 - r) ≤ 3 * q) :
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n) ∨
    let q := (2 : ℤ) ^ k
    ∃ a d t s : ℤ, 4 * q < 9 * a ∧ 4 * a ≤ 3 * q ∧ (s = 1 ∨ s = -1) ∧
      8 * q < 9 * (d - |t|) ∧ 2 * (d + |t|) ≤ 3 * q ∧ n * |t| ^ 3 ≤ q ^ 3 ∧
      let m := q ^ 3 + s * n - a ^ 3
      d ∣ m ∧ 4 * (m / d) - d ^ 2 = 3 * t ^ 2 := by
  let q := (2 : ℤ) ^ k
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨y,z,hy,hz,hstrip,hu,hr⟩ := hit
  let u := n - y ^ 3 - z ^ 3
  let v := u ^ ((1 + 2 ^ (6 * k + 1)) / 3 : ℕ)
  let r := v % (q ^ 3)
  change 4 * min r (q ^ 3 - r) ≤ 3 * q at hr
  have r0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have r1 : r < q ^ 3 := Int.emod_lt_of_pos _ (by positivity)
  obtain ⟨x,hx,hv⟩ : ∃ x : ℤ, 4 * |x| ≤ 3 * q ∧ x ≡ v [ZMOD q ^ 3] := by
    rcases le_total r (q ^ 3 - r) with h|h
    · rw [min_eq_left h] at hr
      exact ⟨r,by rwa [abs_of_nonneg r0], Int.mod_modEq _ _⟩
    · rw [min_eq_right h] at hr
      refine ⟨r - q ^ 3, ?_, ?_⟩
      · rw [abs_of_neg (by omega : r - q ^ 3 < 0)]
        omega
      · refine Int.ModEq.trans ?_ (Int.mod_modEq _ _)
        apply Int.modEq_iff_dvd.mpr
        rw [show v % q ^ 3 - (r - q ^ 3) = q ^ 3 by unfold r; ring]
  have res : x ^ 3 ≡ u [ZMOD q ^ 3] := (hv.pow 3).trans (dyadic_inverse u hu k)
  have hd : q ^ 3 ∣ x ^ 3 + y ^ 3 + z ^ 3 - n := by
    rw [show x ^ 3 + y ^ 3 + z ^ 3 - n = x ^ 3 - u by unfold u; ring]
    exact Int.modEq_iff_dvd.mp res.symm
  rcases unwrap n q x y z hn hq hk hx hy hz hstrip hd with e|e
  · exact Or.inl ⟨x,y,z,e⟩
  · obtain ⟨a,b,c,hs,ha,hb,hc,ha',hb',hc',he⟩ := e
    exact Or.inr (shifted_square n q a b c hs ha hb hc ha' hb' hc' he)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332201.main := by
  intro h1 h2
  apply reduce
  intro n hn h4 h5 hred
  by_contra hno
  have hearly : (∀ z d t : ℤ, |z| ≤ n → d ∣ n - z ^ 3 → 4 * ((n - z ^ 3) / d) - d ^ 2 ≠ 3 * t ^ 2) := by
    intro z d t _ hd ht
    exact hno (pair_square n z d t hd ht)
  obtain ⟨L,hL⟩ := h2 n hn h4 h5 hred hearly
  obtain ⟨K,hK,S,hS,hcard,hall⟩ := h1 n hn h4 h5 hred hearly (max L (16 * n).toNat)
  apply (not_lt_of_ge hcard)
  apply hL K (by omega) S hS
  intro k hks
  have hbound := (Finset.mem_Ico.mp (hS hks)).1
  have hk : 16 * n < ((2 : ℤ) ^ k) ^ 3 := by
    rw [← pow_mul]
    have hpow : (k * 3 : ℕ) < 2 ^ (k * 3) := Nat.lt_two_pow_self
    have hp : (k : ℤ) * 3 < (2 : ℤ) ^ (k * 3) := by exact_mod_cast hpow
    omega
  exact (from_root n k (by omega) hk (hall k hks)).resolve_left hno

end OMA.R_oeis_a332201_R2
