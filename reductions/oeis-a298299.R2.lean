import OMAStatements.S_oeis_a298299

-- Reduction oeis-a298299.R2 of A298299: a(n) is the smallest b > 0 such that b^(2n) + 1 has all prime divisors p == 1 (mod 2n).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298299_R2

/- The lower-index argument of @PengbiaoXuEPFL in R1 motivates the order
calculation below. If the q-part of 2n is missing from p-1, the index n/q
already detects p. A complementary factor then lets us test only primes
up to b^(n/q). This gives the exact local_test for every positive n.

For b = 2nt let V t collect these small primes, with no residue condition.
On a fixed sample A sieved only by size, put m = 2n and D = 4m². Consider

    D^(-|V t|) times the product over p in V t of (1 + w(p) z),

where w(p) is m-1 on residue 1 modulo m and -1 elsewhere. A bad prime
makes this vanish at z = 1. We use only the coefficients through degree
2K. On a failed candidate the truncated sum is zero for |V t| ≤ 2K
and at most 1/(4 D^K) otherwise.

H1 supplies mass from inputs with at most K factors. H2 bounds the loss
from each of the first 2K signed sums on the same sample. The choice of
large K precedes the choice of large X. Both estimates remain open. -/

lemma product_one {M z : ℕ} (hz : 0 < z)
    (hs : ∀ p : ℕ, p.Prime → p ∣ z → M ∣ p - 1) : z ≡ 1 [MOD M] := by
  induction z using Nat.recOnMul with
  | zero => omega
  | one => rfl
  | prime p hp => exact ((Nat.modEq_iff_dvd' hp.one_le).mpr (hs p hp (dvd_refl _))).symm
  | mul a b ia ib =>
    have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hz.ne')
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hz.ne')
    simpa using (ia ha (fun p hp hd => hs p hp (dvd_mul_of_dvd_left hd b))).mul
      (ib hb (fun p hp hd => hs p hp (dvd_mul_of_dvd_right hd a)))

-- If p > x, the complementary factor contains only primes at most x.
lemma small_prime_test {M x : ℕ} (hx : M ∣ x ^ 2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x ^ 2 + 1 → p ≤ x → M ∣ p - 1)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ x ^ 2 + 1) : M ∣ p - 1 := by
  by_cases h : p ≤ x
  · exact hs p hp hd h
  obtain ⟨z, hz⟩ := hd
  have hzpos : 0 < z := Nat.pos_of_ne_zero fun e => by simp [e] at hz
  have hzp : z ≤ x := by
    by_contra! h'
    have hh := Nat.mul_le_mul (show x + 1 ≤ p by omega) (show x + 1 ≤ z by omega)
    have hx0 : x ≠ 0 := by
      intro eq
      subst x
      have h2 := hp.two_le
      nlinarith
    nlinarith [Nat.pos_of_ne_zero hx0]
  have hz1 : z ≡ 1 [MOD M] := by
    apply product_one hzpos
    intro r hr hrd
    exact hs r hr (hrd.trans ⟨p, hz.trans (Nat.mul_comm p z)⟩)
      ((Nat.le_of_dvd hzpos hrd).trans hzp)
  have hv : x^2 + 1 ≡ 1 [MOD M] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hx).add_right 1)
  apply (Nat.modEq_iff_dvd' hp.one_le).mp
  rw [hz] at hv
  simpa using hv.symm.trans (hz1.mul_left p)

-- A missing power of q forces q to divide the quotient by the order of b².
lemma missing_power {n b p q k : ℕ} (hn : 0 < n) (hb : Even b) (hp : p.Prime)
    (hd : p ∣ b ^ (2 * n) + 1) (hq : q.Prime) (hk : q ^ k ∣ 2 * n)
    (hmiss : ¬q ^ k ∣ p - 1) :
    q ≠ 2 ∧ q ∣ n ∧ p ∣ (b ^ (n / q)) ^ 2 + 1 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have hpow : 2 ∣ b ^ (2 * n) := dvd_pow (even_iff_two_dvd.mp hb) (by omega)
    omega
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (b : ZMod p) ^ 2
  have ha : a ^ n = -1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    rw [pow_mul] at hd
    exact add_eq_zero_iff_eq_neg.mp hd
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at ha
    exact one_ne_zero (neg_eq_zero.mp ha.symm)
  have n1 : (-1 : ZMod p) ≠ 1 := by
    intro he
    have h : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    exact hp2 ((Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h)).antisymm hp.two_le)
  have ht : orderOf a ∣ 2 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, ha]
    norm_num
  obtain ⟨c,hc⟩ := ht
  have hqc : q ∣ c := by
    by_contra hnq
    rw [hc] at hk
    have hcp := (hq.coprime_iff_not_dvd.mpr hnq).pow_left k
    exact hmiss ((hcp.dvd_of_dvd_mul_right hk).trans (ZMod.orderOf_dvd_card_sub_one ha0))
  obtain ⟨s,hs⟩ := hqc
  have hqs : q * (orderOf a * s) = 2 * n := by rw [hc,hs]; ring
  have hnord : ¬orderOf a ∣ n := fun hdv => n1 (ha.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdv))
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hnord ⟨s, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hqs.symm⟩
  have hqn : q ∣ n := (hq.dvd_mul.mp ⟨_,hqs.symm⟩).resolve_left
    (fun h2 => hq2 ((Nat.le_of_dvd (by decide) h2).antisymm hq.two_le))
  refine ⟨hq2,hqn,?_⟩
  have hs' : orderOf a ∣ n / q * 2 := by
    refine ⟨s, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
    rw [hqs, ← Nat.mul_assoc, Nat.mul_div_cancel' hqn, Nat.mul_comm]
  have he : (a ^ (n / q)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hs'
  have hlow := (sq_eq_one_iff.mp he).resolve_left (fun eq =>
    hnord ((orderOf_dvd_iff_pow_eq_one.mpr eq).trans (Nat.div_dvd_of_dvd hqn)))
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact add_eq_zero_iff_eq_neg.mpr hlow

lemma local_power {n q k b : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hk : q ^ k ∣ n) (hb : q ∣ b) : q ^ k ∣ (b ^ (n / q)) ^ 2 := by
  cases k with
  | zero => simp
  | succ j =>
    rw [pow_succ'] at hk
    have hl := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos)
      (Nat.dvd_div_of_mul_dvd hk)
    have hj : j < q ^ j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq.two_le j)
    exact (pow_dvd_pow_of_dvd hb (j+1)).trans
      ((pow_dvd_pow b (by omega : j + 1 ≤ n / q)).trans (dvd_pow (dvd_refl _) (by decide)))

-- The radical condition also suffices for all the divisibility inputs above.
lemma local_test {n b : ℕ} (hn : 0 < n) :
    (∀ p : ℕ, p.Prime → p ∣ b ^ (2 * n) + 1 → p % (2 * n) = 1) ↔
    (∀ q : ℕ, q.Prime → q ∣ 2 * n → q ∣ b) ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ∀ p : ℕ, p.Prime →
      p ∣ (b ^ (n / q)) ^ 2 + 1 → p ≤ b ^ (n / q) →
      ∀ k : ℕ, q ^ k ∣ n → q ^ k ∣ p - 1 := by
  have h1 : 1 % (2*n) = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro H
    have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ b ^ (2*n) + 1) : 2*n ∣ p - 1 :=
      (Nat.modEq_iff_dvd' hp.one_le).mp (h1.trans (H p hp hd).symm)
    constructor
    · intro q hq hqn
      have htot := product_one (by positivity : 0 < b ^ (2*n) + 1) hall
      have he := (Nat.modEq_iff_dvd' (show 1 ≤ b ^ (2*n) + 1 by omega)).mp htot.symm
      rw [Nat.add_sub_cancel] at he
      exact hq.dvd_of_dvd_pow (hqn.trans he)
    · intro q hq h2 hqn p hp hd _ k hk
      have hd' := (hq.odd_of_ne_two h2).nat_add_dvd_pow_add_pow ((b ^ (n/q)) ^ 2) 1
      rw [one_pow, ← pow_mul (b ^ (n/q)) 2 q, ← pow_mul b (n/q) (2*q),
        Nat.mul_comm 2 q, ← Nat.mul_assoc,
        Nat.div_mul_cancel hqn, Nat.mul_comm n 2] at hd'
      exact (hk.trans (dvd_mul_left n 2)).trans (hall p hp (hd.trans hd'))
  · rintro ⟨hb,hs⟩ p hp hd
    have he : Even b := even_iff_two_dvd.mpr (hb 2 Nat.prime_two (dvd_mul_right 2 n))
    suffices 2*n ∣ p - 1 from
      Eq.trans ((Nat.modEq_iff_dvd' hp.one_le).mpr this).symm h1
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q k hq hk
    by_contra hmiss
    obtain ⟨h2, hqn, hl⟩ := missing_power hn he hp hd hq hk hmiss
    have hcp : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.le_of_dvd (by decide) h).antisymm hq.two_le))
    have hkn := (hcp.pow_left k).dvd_of_dvd_mul_left hk
    have hu := local_power hn hq hqn hkn (hb q hq (dvd_mul_of_dvd_right hqn 2))
    exact hmiss (small_prime_test hu (fun r hr dr lr => hs q hq h2 hqn r hr dr lr k hkn) hp hl)

open Finset

-- Finite expansion and a bound that does not require any sign assumption.
lemma expand_upto {s : Finset ℕ} {J : ℕ} (w : ℕ → ℚ) (hs : s.card ≤ J) :
    (∑ j ∈ range (J+1), ∑ u ∈ s.powersetCard j, ∏ p ∈ u, w p) =
      ∏ p ∈ s, (1 + w p) := by
  rw [prod_one_add, sum_powerset]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hs)) ?_
  intro j _ hj
  have h : s.card < j := by simp only [mem_range] at hj; omega
  rw [powersetCard_eq_empty.mpr h, sum_empty]

lemma bound_upto {s : Finset ℕ} {m : ℚ} (w : ℕ → ℚ)
    (hw : ∀ p ∈ s, 1 + |w p| ≤ m) (J : ℕ) :
    (∑ j ∈ range (J+1), ∑ u ∈ s.powersetCard j, ∏ p ∈ u, w p) ≤ m ^ s.card := by
  calc
    _ ≤ ∑ j ∈ range (J+1), ∑ u ∈ s.powersetCard j, ∏ p ∈ u, |w p| := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro u _
      rw [← Finset.abs_prod]
      exact le_abs_self _
    _ ≤ ∑ j ∈ range (max J s.card+1), ∑ u ∈ s.powersetCard j, ∏ p ∈ u, |w p| := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_
      intro j _ _
      exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ p ∈ s, (1 + |w p|) := expand_upto (fun p => |w p|) (le_max_right _ _)
    _ ≤ ∏ _p ∈ s, m := prod_le_prod (fun p _ => by positivity) hw
    _ = m ^ s.card := by simp

lemma tail_scale {m : ℚ} (hm : 2 ≤ m) {K r : ℕ} (hK : 0 < K) (hr : 2*K ≤ r) :
    m^r / (4*m^2)^r ≤ 1 / (4 * (4*m^2)^K) := by
  have hpos : 0 < m := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha : 4 * (4*m^2)^K ≤ (4*m)^(2*K) := by
    have h4 : (4:ℚ) ≤ 4^K := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 4) hK
    calc
      _ ≤ 4^K * (4*m^2)^K := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (4*m)^(2*K) := by rw [← mul_pow, pow_mul]; ring_nf
  have hb := ha.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 4*m) hr)
  calc
    _ ≤ m^r * (4*m)^r := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1 * (4*m^2)^r := by rw [← mul_pow, one_mul]; ring_nf

lemma bad_bound {s : Finset ℕ} {m : ℚ} (hm : 2 ≤ m) {K : ℕ} (hK : 0 < K)
    (w : ℕ → ℚ) (hw : ∀ p ∈ s, 1 + |w p| ≤ m) (bad : ∃ p ∈ s, w p = -1) :
    (∑ j ∈ range (2*K+1), ∑ u ∈ s.powersetCard j, ∏ p ∈ u, w p) / (4*m^2)^s.card
    ≤ 1 / (4 * (4*m^2)^K) := by
  have hpos : 0 < m := by linarith
  by_cases hr : s.card ≤ 2*K
  · obtain ⟨p,hp,e⟩ := bad
    rw [expand_upto w hr, prod_eq_zero hp (by simp [e] : 1+w p = 0), zero_div]
    positivity
  · exact (div_le_div_of_nonneg_right (bound_upto w hw _) (by positivity)).trans
      (tail_scale hm hK (by omega))

lemma majority_mass {A : Finset ℕ} {V : ℕ → Finset ℕ} {D : ℚ} (hD : 1 ≤ D)
    {K : ℕ} (small : A.card < 2 * (A.filter fun t => (V t).card ≤ K).card) :
    (A.card : ℚ) / (4 * D^K) < (∑ t ∈ A, 1 / D^(V t).card) / 2 := by
  let B := A.filter fun t => (V t).card ≤ K
  have hpos : 0 < D := by linarith
  have hlt : (A.card : ℚ) < 2 * (B.card : ℚ) := by exact_mod_cast small
  have hsum : (B.card : ℚ) / D^K ≤ ∑ t ∈ A, 1 / D^(V t).card := by
    calc
      _ = ∑ _t ∈ B, 1 / D^K := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ B, 1 / D^(V t).card := by
        apply sum_le_sum
        intro t ht
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hD (mem_filter.mp ht).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hsum (by norm_num : (0:ℚ) ≤ 2))
  field_simp
  linarith

lemma low_moments {K : ℕ} (hK : 0 < K) (f : ℕ → ℚ)
    (hl : ∀ j ∈ range (2*K), -f 0 ≤ 8 * (K:ℚ) * f (j+1)) :
    3 * f 0 / 4 ≤ ∑ j ∈ range (2*K+1), f j := by
  have h := sum_le_sum hl
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
  push_cast at h
  rw [sum_range_succ']
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < K)
  linarith

-- The low coefficients preserve at least three quarters of the constant term.
lemma select_candidate {A : Finset ℕ} {V : ℕ → Finset ℕ} {m : ℚ} (hm : 2 ≤ m)
    {K : ℕ} (hK : 0 < K) (w : ℕ → ℚ) (hw : ∀ p, 1 + |w p| ≤ m)
    (small : A.card < 2 * (A.filter fun t => (V t).card ≤ K).card)
    (hl : ∀ j ∈ range (2*K), -(∑ t ∈ A, 1 / (4*m^2)^(V t).card) ≤
      8 * (K:ℚ) * ∑ t ∈ A, (∑ u ∈ (V t).powersetCard (j+1), ∏ p ∈ u, w p) /
        (4*m^2)^(V t).card) :
    ∃ t ∈ A, ∀ p ∈ V t, w p ≠ -1 := by
  by_contra! h
  let D := 4*m^2
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  let f := fun j => ∑ t ∈ A, (∑ u ∈ (V t).powersetCard j, ∏ p ∈ u, w p) / D^(V t).card
  have hf : f 0 = ∑ t ∈ A, 1 / D^(V t).card := by simp [f]
  have hmass : (A.card : ℚ) / (4 * D^K) < f 0 / 2 := by
    rw [hf]
    exact majority_mass hD small
  have hb := low_moments hK f (fun j hj => by rw [hf]; exact hl j hj)
  have hupper : (∑ j ∈ range (2*K+1), f j) ≤ (A.card : ℚ) / (4 * D^K) := by
    dsimp only [f]
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ A, 1 / (4 * D^K) := by
        apply sum_le_sum
        intro t ht
        rw [← Finset.sum_div]
        exact bad_bound hm hK w (fun p _ => hw p) (h t ht)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hzero : 0 ≤ (A.card : ℚ) / (4 * D^K) := by
    have hpos : 0 < D := by linarith
    positivity
  linarith

-- A size estimate with no residue condition on the primes.
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let V := fun t : ℕ => (n.primeFactors.erase 2).biUnion fun q =>
      let u := (2*n*t)^(n/q)
      (u^2+1).primeFactors.filter fun p => p ≤ u
    let A := (Icc 1 X).filter fun t => ∀ p ∈ V t, X < p^(K^2)
    A.card < 2 * (A.filter fun t => (V t).card ≤ K).card

-- For fixed K, only tuple sizes 1 through 2K enter these weighted sums.
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
    ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
    let V := fun t : ℕ => (n.primeFactors.erase 2).biUnion fun q =>
      let u := (2*n*t)^(n/q)
      (u^2+1).primeFactors.filter fun p => p ≤ u
    let A := (Icc 1 X).filter fun t => ∀ p ∈ V t, X < p^(K^2)
    let m : ℚ := 2 * n
    let w := fun p : ℕ => if p % (2*n) = 1 then m - 1 else -1
    ∀ j ∈ range (2*K), -(∑ t ∈ A, 1 / (4*m^2)^(V t).card) ≤
      8 * (K:ℚ) * ∑ t ∈ A, (∑ u ∈ (V t).powersetCard (j+1), ∏ p ∈ u, w p) /
        (4*m^2)^(V t).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298299.main := by
  intro h1 h2 n hn
  obtain ⟨K₀, hf⟩ := h1 n hn
  obtain ⟨K, hK, hg⟩ := h2 n hn (K₀ + 1)
  obtain ⟨X₀, hX⟩ := hf K (by omega)
  obtain ⟨X, hx, hl⟩ := hg X₀
  let V := fun t : ℕ => (n.primeFactors.erase 2).biUnion fun q =>
    let u := (2*n*t)^(n/q)
    (u^2+1).primeFactors.filter fun p => p ≤ u
  let A := (Icc 1 X).filter fun t => ∀ p ∈ V t, X < p^(K^2)
  let m : ℚ := 2 * n
  let w := fun p : ℕ => if p % (2*n) = 1 then m - 1 else -1
  have hm : 2 ≤ m := by
    have : (1:ℚ) ≤ n := by exact_mod_cast hn
    dsimp [m]
    linarith
  have hw (p : ℕ) : 1 + |w p| ≤ m := by
    dsimp [w]
    split
    · rw [abs_of_nonneg (by linarith : 0 ≤ m - 1)]
      linarith
    · norm_num
      linarith
  obtain ⟨t, ht, good⟩ := select_candidate (A := A) (V := V) (K := K)
    hm (by omega) w hw (hX X hx) hl
  have htpos : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
  refine ⟨2*n*t, by positivity, (local_test hn).mpr ⟨?_,?_⟩⟩
  · intro q _ hq
    exact dvd_mul_of_dvd_left hq t
  · intro q hq h2q hqn p hp hd hle k hk
    have hmem : p ∈ V t := by
      refine mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨h2q, Nat.mem_primeFactors.mpr
        ⟨hq,hqn,by omega⟩⟩, mem_filter.mpr ⟨?_,hle⟩⟩
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,by positivity⟩
    have he : p % (2*n) = 1 := by
      by_contra h
      exact good p hmem (by simp [w,h])
    have hh : 1 ≡ p [MOD 2*n] := (Nat.mod_eq_of_lt (by omega : 1 < 2*n)).trans he.symm
    exact (hk.trans (dvd_mul_left n 2)).trans ((Nat.modEq_iff_dvd' hp.one_le).mp hh)

end OMA.R_oeis_a298299_R2
