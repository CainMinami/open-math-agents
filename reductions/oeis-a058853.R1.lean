import OMAStatements.S_oeis_a058853

-- Reduction oeis-a058853.R1 (OEIS A058853: density 42/43 of the primes q for which x^43 = 2 is
-- solvable mod q, and Jianing Song's general form for a prime p and an integer a that is not a
-- p-th power: density 1 - 1/p over all primes, and 1/p over the primes q ≡ 1 (mod p)).
-- Credit: @PaulClark4AWC
--
-- The statement is reduced to two classical density theorems: the prime number theorem in
-- arithmetic progressions (H1) and the Kummer/Chebotarev density for odd p (H2).
--
-- What is proved here, with no gaps:
-- * every prime q ≢ 1 (mod p) is a term, for every integer a: gcd(p, q - 1) = 1, so with
--   p * u = t * (q - 1) + 1 the residue x = a^u satisfies x^p = a^(t(q-1)+1) = a in ZMod q;
-- * the counting identity #{q ≤ N : term} = #{q ≤ N} - #{q ≤ N, q ≡ 1} + #{q ≤ N, q ≡ 1, term}
--   and the limit algebra 1 - 1/(p-1) + (1/p)(1/(p-1)) = 1 - 1/p: so the third conjunct gives the
--   second, and for p = 43, a = 2 (2 is not a 43rd power) the first, 42/43;
-- * the whole quadratic case p = 2 of the third conjunct from H1: for an odd prime q ∤ 4|a|,
--   x^2 ≡ a (mod q) is solvable iff J(a | q) = 1, and J(a | q) depends only on q mod 4|a|; a
--   non-square a has an odd b with J(a | b) = -1 (built by the Chinese remainder theorem and
--   quadratic reciprocity), so multiplication by b swaps the residues with symbol 1 and -1 and
--   exactly half of the φ(4|a|) classes are good; summing H1 over those classes gives 1/2.
-- What is left:
--   H1: primes q ≡ r (mod m), r coprime to m, have density 1/φ(m) (PNT in progressions);
--   H2: for odd p and a not a p-th power, among the primes q ≡ 1 (mod p) those with a p-th root
--       of a mod q have density 1/p (Chebotarev in Q(ζ_p, a^(1/p)), of degree p(p-1)).

namespace OMA.R_oeis_a058853_R1

open OMA.S_oeis_a058853 Filter Topology
open scoped NumberTheorySymbols

/-- The prime number theorem in arithmetic progressions: for `m ≥ 1` and `r` coprime to `m`, the
primes `q ≡ r (mod m)` have density `1 / φ(m)` among all primes. -/
def H1 : Prop :=
  ∀ m r : ℕ, 0 < m → Nat.Coprime r m →
    density (fun _ => True) (fun q => q ≡ r [MOD m]) (1 / (Nat.totient m : ℝ))

/-- The Kummer case, odd `p` (Chebotarev in `ℚ(ζ_p, a^(1/p))`): among the primes `q ≡ 1 (mod p)`,
those modulo which `a` is a `p`-th power have density `1 / p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a : ℤ), p.Prime → p ≠ 2 → (¬ ∃ z : ℤ, z ^ p = a) →
    density (fun q => q ≡ 1 [MOD p]) (fun q => hasRoot p a q) (1 / (p : ℝ))

/-- In `ZMod q` (`q` prime), `y ^ (t * (q - 1) + 1) = y` for every `y`. -/
theorem pow_fermat {q : ℕ} [Fact q.Prime] (y : ZMod q) (t : ℕ) : y ^ (t * (q - 1) + 1) = y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
    have : (t + 1) * (q - 1) + 1 = t * (q - 1) + q := by
      have : q - 1 + 1 = q := Nat.sub_add_cancel hq
      nlinarith [this]
    rw [this, pow_add, ZMod.pow_card, ← pow_succ, ih]

/-- If `p` is coprime to `q - 1` (`q` prime, `p ≥ 1`), then `x ^ p ≡ a (mod q)` is solvable for
every integer `a`: take `x = a ^ u` with `p * u ≡ 1 (mod q - 1)`. -/
theorem hasRoot_of_coprime {p q : ℕ} (hp : 1 ≤ p) (hq : q.Prime) (hc : Nat.Coprime p (q - 1))
    (a : ℤ) : hasRoot p a q = true := by
  have : Fact q.Prime := ⟨hq⟩
  -- an exponent `u` and a multiplier `t` with `p * u = t * (q - 1) + 1`
  obtain ⟨u, t, hut⟩ : ∃ u t : ℕ, p * u = t * (q - 1) + 1 := by
    by_cases h1 : 1 < q - 1
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
      refine ⟨m, p * m / (q - 1), ?_⟩
      have := Nat.div_add_mod (p * m) (q - 1)
      rw [hm] at this
      linarith [this, mul_comm (q - 1) (p * m / (q - 1))]
    · have : q - 1 = 1 := by have := hq.two_le; omega
      exact ⟨1, p - 1, by rw [this]; omega⟩
  set x : ZMod q := (a : ZMod q) ^ u with hx
  have hxp : x ^ p = (a : ZMod q) := by
    rw [hx, ← pow_mul, mul_comm, hut, pow_fermat]
  unfold hasRoot
  rw [List.any_eq_true]
  refine ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), ?_⟩
  rw [decide_eq_true_iff, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, hxp]

/-- A prime `q` with `q ≢ 1 (mod p)` has `q - 1` coprime to the prime `p`. -/
theorem coprime_of_not_modEq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : ¬ q ≡ 1 [MOD p]) :
    Nat.Coprime p (q - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  exact h ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hd).symm

/-- So for a prime `p`, every prime `q ≢ 1 (mod p)` is a term (the `p`-th power map is onto). -/
theorem hasRoot_of_not_modEq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : ¬ q ≡ 1 [MOD p])
    (a : ℤ) : hasRoot p a q = true :=
  hasRoot_of_coprime hp.one_lt.le hq (coprime_of_not_modEq hp hq h) a

open Classical in
/-- The ratio in `density`, spelled out. -/
theorem density_iff (base sel : ℕ → Prop) (v : ℝ) :
    density base sel v ↔ Tendsto (fun N : ℕ =>
      ((((Finset.range (N + 1)).filter fun q => q.Prime ∧ base q).filter sel).card : ℝ) /
        ((Finset.range (N + 1)).filter fun q => q.Prime ∧ base q).card) atTop (𝓝 v) := Iff.rfl

/-- The counting identity behind the density: if every element of `P` outside `g` lies in `f`,
then `#(P ∩ f) = #P - #(P ∩ g) + #(P ∩ g ∩ f)`. -/
theorem card_split (P A : Finset ℕ) (f g : ℕ → Prop) (i1 i2 : DecidablePred f) [DecidablePred g]
    (hA : ∀ q, q ∈ A ↔ q ∈ P ∧ g q) (hroot : ∀ q ∈ P, ¬ g q → f q) :
    ((@Finset.filter _ f i1 P).card : ℝ) = (P.card : ℝ) - (A.card : ℝ) +
      ((@Finset.filter _ f i2 A).card : ℝ) := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  have hS1 : (P.filter f).filter g = A.filter f := by
    ext q; simp only [Finset.mem_filter, hA]; tauto
  have hS2 : (P.filter f).filter (fun q => ¬ g q) = P.filter (fun q => ¬ g q) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hroot q h1 h2⟩, h2⟩
  have hA' : P.filter g = A := by
    ext q; simp only [Finset.mem_filter, hA]
  have e1 := Finset.card_filter_add_card_filter_not (s := P.filter f) g
  have e2 := Finset.card_filter_add_card_filter_not (s := P) g
  rw [hS1, hS2] at e1
  rw [hA'] at e2
  have e1' : ((P.filter f).card : ℝ) =
      ((A.filter f).card : ℝ) + ((P.filter (fun q => ¬ g q)).card : ℝ) := by
    exact_mod_cast e1.symm
  have e2' : (P.card : ℝ) = (A.card : ℝ) + ((P.filter (fun q => ¬ g q)).card : ℝ) := by
    exact_mod_cast e2.symm
  linarith

/-- The real algebra: `S/P = 1 - A/P + (B/A)(A/P)` when `S = P - A + B` and `0 ≤ B ≤ A`. -/
theorem ratio_identity (P X A S B : ℝ) (hP : P ≠ 0) (hX : X = A) (hS : S = P - A + B)
    (hB0 : 0 ≤ B) (hBA : B ≤ A) : 1 - X / P + (B / A) * (X / P) = S / P := by
  subst hX hS
  by_cases hA0 : X = 0
  · have : B = 0 := by linarith
    simp [hA0, this, div_self hP]
  · field_simp

/-- The two density hypotheses at a prime `p` give the density `1 - 1/p` over all primes. -/
theorem density_total {p : ℕ} (hp : p.Prime) (a : ℤ)
    (hA : density (fun _ => True) (fun q => q ≡ 1 [MOD p]) (1 / ((p : ℝ) - 1)))
    (hB : density (fun q => q ≡ 1 [MOD p]) (fun q => hasRoot p a q) (1 / (p : ℝ))) :
    density (fun _ => True) (fun q => hasRoot p a q) (1 - 1 / (p : ℝ)) := by
  rw [density_iff] at hA hB ⊢
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hA |>.add (hB.mul hA)
  have hval : (1 : ℝ) - 1 / ((p : ℝ) - 1) + 1 / (p : ℝ) * (1 / ((p : ℝ) - 1)) =
      1 - 1 / (p : ℝ) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  apply ratio_identity
  · refine Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨2, ?_⟩).ne'
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, trivial⟩
  · norm_cast; congr 1; ext q; simp only [Finset.mem_filter]; tauto
  · refine card_split _ _ (fun q => hasRoot p a q = true) (fun q => q ≡ 1 [MOD p]) _ _ ?_ ?_
    · intro q; simp only [Finset.mem_filter]; tauto
    · intro q hq hg
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      exact hasRoot_of_not_modEq hp hq.2.1 hg a
  · positivity
  · norm_cast
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact hx.1

/-- Case of an odd prime `ℓ` with odd exponent in `|a|`. -/
theorem witnessA (a : ℤ) (ℓ k C : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : Odd k) (hC : ¬ ℓ ∣ C)
    (hn : a.natAbs = ℓ ^ k * C) : ∃ b : ℕ, Odd b ∧ J(a | b) = -1 := by
  have := Fact.mk hℓ
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ) (by rw [ZMod.ringChar_zmod_n]; exact hℓ2)
  have hg : J((x.val : ℤ) | ℓ) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using hx
  have hco : Nat.Coprime (8 * C) ℓ := by
    refine Nat.Coprime.mul_left ?_ ?_
    · have h2 : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr (Ne.symm hℓ2)
      simpa using Nat.Coprime.pow_left 3 h2
    · exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hC)
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco 1 x.val
  have hC0 : C ≠ 0 := by rintro rfl; exact hC (dvd_zero ℓ)
  have hb8 : b % 8 = 1 := by
    have : b ≡ 1 [MOD 8] := Nat.ModEq.of_mul_right C hb1
    exact this
  have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
  have hb4C : b % (4 * C) = 1 := by
    have h8 : b ≡ 1 [MOD 4 * C * 2] := by rw [show 4 * C * 2 = 8 * C by ring]; exact hb1
    have : b ≡ 1 [MOD 4 * C] := Nat.ModEq.of_mul_right 2 h8
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hJC : J((C : ℤ) | b) = 1 := by
    rw [jacobiSym.mod_right' C hbodd, hb4C, jacobiSym.one_right]
  have hJℓ : J((ℓ : ℤ) | b) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hℓ.odd_of_ne_two hℓ2) (by omega)]
    rw [← hg]
    apply jacobiSym.mod_left'
    have := hb2
    unfold Nat.ModEq at this
    exact_mod_cast this
  have hpos : J(((a.natAbs : ℕ) : ℤ) | b) = -1 := by
    rw [hn]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hJℓ, hJC, hk.neg_one_pow]; norm_num
  refine ⟨b, hbodd, ?_⟩
  rcases Int.natAbs_eq a with h | h
  · rw [h]; exact hpos
  · rw [h, jacobiSym.neg _ hbodd, hpos, ZMod.χ₄_nat_eq_if_mod_four]
    have : b % 2 ≠ 0 := by omega
    have h4 : b % 4 = 1 := by omega
    simp [this, h4]

/-- Case `|a| = t^2` or `|a| = 2 t^2` (`t = 2^j t_o`, `t_o` odd). -/
theorem witnessB (a : ℤ) (j s u : ℕ) (hto : Odd s) (hu : u = 1 ∨ u = 2)
    (hn : a.natAbs = (2 ^ j * s) ^ 2 * u) (hns : ¬ ∃ z : ℤ, z ^ 2 = a) :
    ∃ b : ℕ, Odd b ∧ J(a | b) = -1 := by
  -- residue mod 8 to aim for
  have key : ∀ c : ℕ, c % 2 = 1 → c < 8 → ∃ b : ℕ, b % 8 = c ∧ Nat.Coprime (2 ^ j * s) b := by
    intro c hc hc8
    have hco : Nat.Coprime 8 s := by
      have h2 : Nat.Coprime 2 s := Nat.coprime_two_left.mpr hto
      simpa using Nat.Coprime.pow_left 3 h2
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco c 1
    refine ⟨b, ?_, ?_⟩
    · have : b % 8 = c % 8 := hb1
      rw [this]; exact Nat.mod_eq_of_lt hc8
    · have hbodd : b % 2 = 1 := by
        have : b % 8 = c % 8 := hb1
        omega
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hbodd))
      · have : Nat.gcd b s = Nat.gcd 1 s := Nat.ModEq.gcd_eq hb2
        rw [Nat.coprime_comm, Nat.Coprime, this, Nat.gcd_one_left]
  have hsq : ∀ b : ℕ, Nat.Coprime (2 ^ j * s) b → J((((2 ^ j * s) ^ 2 : ℕ) : ℤ) | b) = 1 := by
    intro b hb
    rw [show ((((2 ^ j * s) ^ 2 : ℕ) : ℤ)) = (((2 ^ j * s : ℕ) : ℤ)) ^ 2 by push_cast; ring]
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact hb
  rcases Int.natAbs_eq a with h | h <;> rcases hu with rfl | rfl
  · exact absurd ⟨((2 ^ j * s : ℕ) : ℤ), by rw [h, hn]; push_cast; ring⟩ hns
  · obtain ⟨b, hb8, hcop⟩ := key 3 rfl (by norm_num)
    have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
    refine ⟨b, hbodd, ?_⟩
    rw [h, hn, Nat.cast_mul, jacobiSym.mul_left, hsq b hcop, one_mul]
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, jacobiSym.at_two hbodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : b % 2 ≠ 0 := by omega
    simp [this, hb8]
  · obtain ⟨b, hb8, hcop⟩ := key 3 rfl (by norm_num)
    have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
    refine ⟨b, hbodd, ?_⟩
    rw [h, hn, mul_one, jacobiSym.neg _ hbodd, hsq b hcop, mul_one, ZMod.χ₄_nat_eq_if_mod_four]
    have : b % 2 ≠ 0 := by omega
    have h4 : b % 4 = 3 := by omega
    simp [this, h4]
  · obtain ⟨b, hb8, hcop⟩ := key 5 rfl (by norm_num)
    have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
    refine ⟨b, hbodd, ?_⟩
    rw [h, hn, Nat.cast_mul, mul_comm, ← neg_mul, jacobiSym.mul_left, hsq b hcop, mul_one]
    rw [show -((2 : ℕ) : ℤ) = -2 by norm_num, jacobiSym.at_neg_two hbodd,
      ZMod.χ₈'_nat_eq_if_mod_eight]
    have : b % 2 ≠ 0 := by omega
    simp [this, hb8]

/-- A non-square integer `a` has an odd `b` with `J(a | b) = -1`. -/
theorem exists_jacobi_neg (a : ℤ) (hns : ¬ ∃ z : ℤ, z ^ 2 = a) :
    ∃ b : ℕ, Odd b ∧ J(a | b) = -1 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hns ⟨0, by norm_num⟩
  have hn0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  obtain ⟨u, t, htu, hsf⟩ := Nat.sq_mul_squarefree m
  have hmu : m = t ^ 2 * u := htu.symm
  have huodd : Odd u := by rw [hmu] at hm; exact Nat.Odd.of_mul_right hm
  have htodd : Odd t := by
    rw [hmu] at hm
    have := Nat.Odd.of_mul_left hm
    rw [sq] at this
    exact (Nat.odd_mul.mp this).1
  by_cases hu1 : u = 1
  · subst hu1
    rcases Nat.even_or_odd e with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact witnessB a i t 1 htodd (Or.inl rfl) (by rw [hnm, hmu, hi]; ring) hns
    · exact witnessB a i t 2 htodd (Or.inr rfl) (by rw [hnm, hmu, hi]; ring) hns
  · obtain ⟨ℓ, hℓ, hℓu, hℓ2⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ u ∧ ℓ ≠ 2 := by
      refine ⟨u.minFac, Nat.minFac_prime hu1, Nat.minFac_dvd u, ?_⟩
      intro h2
      have := Nat.minFac_dvd u
      rw [h2] at this
      exact (Nat.not_even_iff_odd.mpr huodd) (even_iff_two_dvd.mpr this)
    obtain ⟨c, hc⟩ := hℓu
    have hℓc : ¬ ℓ ∣ c := by
      intro h
      have := hsf ℓ (by rw [hc]; exact mul_dvd_mul_left _ h)
      exact hℓ.one_lt.ne' (Nat.isUnit_iff.mp this)
    have ht0 : t ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr htodd) ⟨0, rfl⟩
    obtain ⟨i, t', ht', ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 ℓ hℓ.one_lt.ne'
    refine witnessA a ℓ (2 * i + 1) (2 ^ e * c * t' ^ 2) hℓ hℓ2 ⟨i, rfl⟩ ?_ ?_
    · intro h
      rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
        · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h))
        · exact hℓc h
      · exact ht' (hℓ.dvd_of_dvd_pow h)
    · rw [hnm, hmu, hc, ht]; ring

/-- Residues `r < 4|a|` coprime to `4|a|` with `J(a | r) = v`. -/
theorem half_residues (a : ℤ) (hns : ¬ ∃ z : ℤ, z ^ 2 = a) :
    2 * ((Finset.range (4 * a.natAbs)).filter
      (fun r => Nat.Coprime r (4 * a.natAbs) ∧ J(a | r) = 1)).card = Nat.totient (4 * a.natAbs) := by
  set M := 4 * a.natAbs with hM
  have ha0 : a ≠ 0 := by rintro rfl; exact hns ⟨0, by norm_num⟩
  have hM0 : 0 < M := by have := Int.natAbs_pos.mpr ha0; omega
  obtain ⟨b, hbodd, hb⟩ := exists_jacobi_neg a hns
  -- an odd residue coprime to `M` is coprime to `a`, so its symbol is `±1`
  have hodd_of : ∀ r, Nat.Coprime r M → Odd r := by
    intro r hr
    have : Nat.Coprime r 2 := Nat.Coprime.coprime_dvd_right (by rw [hM]; exact Dvd.intro (2 * a.natAbs) (by ring)) hr
    exact Nat.coprime_two_right.mp this
  have hgcd_of : ∀ r, Nat.Coprime r M → a.gcd r = 1 := by
    intro r hr
    have : Nat.Coprime r a.natAbs := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 4 rfl) hr
    rw [Int.gcd, Int.natAbs_natCast]; exact Nat.Coprime.symm this
  have hbM : Nat.Coprime b M := by
    have hb0 : b ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hbodd) ⟨0, rfl⟩
    have : NeZero b := ⟨hb0⟩
    have hg : a.gcd b = 1 := by
      by_contra h
      have := jacobiSym.eq_zero_iff_not_coprime.mpr h
      rw [hb] at this; norm_num at this
    have h1 : Nat.Coprime b a.natAbs := by rw [Int.gcd, Int.natAbs_natCast] at hg; exact Nat.Coprime.symm hg
    have h2 : Nat.Coprime b 4 := by
      have : Nat.Coprime b 2 := Nat.coprime_two_right.mpr hbodd
      simpa using Nat.Coprime.pow_right 2 this
    exact Nat.Coprime.mul_right h2 h1
  -- multiplication by `b` swaps the two classes
  have hJmul : ∀ r, Nat.Coprime r M → J(a | (b * r) % M) = - J(a | r) := by
    intro r hr
    have hro := hodd_of r hr
    rw [hM, ← jacobiSym.mod_right a (hbodd.mul hro), jacobiSym.mul_right' a
      (Odd.pos hbodd).ne' (Odd.pos hro).ne', hb]
    ring
  have hcop : ∀ r, Nat.Coprime r M → Nat.Coprime ((b * r) % M) M := by
    intro r hr
    have : Nat.Coprime (b * r) M := Nat.Coprime.mul_left hbM hr
    show Nat.gcd ((b * r) % M) M = 1
    rw [← Nat.gcd_rec]; exact Nat.Coprime.symm this
  have hinj : ∀ r₁ < M, ∀ r₂ < M, (b * r₁) % M = (b * r₂) % M → r₁ = r₂ := by
    intro r₁ h₁ r₂ h₂ h
    have : r₁ ≡ r₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hbM) h
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at this
  set R1 := (Finset.range M).filter (fun r => Nat.Coprime r M ∧ J(a | r) = 1)
  set R2 := (Finset.range M).filter (fun r => Nat.Coprime r M ∧ J(a | r) = -1)
  have le12 : R1.card ≤ R2.card := by
    refine Finset.card_le_card_of_injOn (fun r => (b * r) % M) ?_ ?_
    · intro r hr
      simp only [R1, R2, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr ⊢
      exact ⟨Nat.mod_lt _ hM0, hcop r hr.2.1, by rw [hJmul r hr.2.1, hr.2.2]⟩
    · intro r₁ h₁ r₂ h₂ h
      simp only [R1, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at h₁ h₂
      exact hinj r₁ h₁.1 r₂ h₂.1 h
  have le21 : R2.card ≤ R1.card := by
    refine Finset.card_le_card_of_injOn (fun r => (b * r) % M) ?_ ?_
    · intro r hr
      simp only [R1, R2, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr ⊢
      exact ⟨Nat.mod_lt _ hM0, hcop r hr.2.1, by rw [hJmul r hr.2.1, hr.2.2]; norm_num⟩
    · intro r₁ h₁ r₂ h₂ h
      simp only [R2, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at h₁ h₂
      exact hinj r₁ h₁.1 r₂ h₂.1 h
  have hsum : R1.card + R2.card = Nat.totient M := by
    rw [Nat.totient_eq_card_coprime]
    have e := Finset.card_filter_add_card_filter_not
      (s := (Finset.range M).filter (fun r => M.Coprime r)) (fun r => J(a | r) = 1)
    rw [← e]
    congr 1
    · congr 1; ext r; simp only [R1, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, Nat.Coprime.symm h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, Nat.Coprime.symm h2, h3⟩
    · congr 1; ext r; simp only [R2, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, Nat.Coprime.symm h2⟩, by rw [h3]; norm_num⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, Nat.Coprime.symm h2, ?_⟩
        rcases jacobiSym.eq_one_or_neg_one (hgcd_of r (Nat.Coprime.symm h2)) with h | h
        · exact absurd h h3
        · exact h
  omega


/-- For a prime `q` not dividing `a`, `x^2 ≡ a (mod q)` is solvable iff `a` is a square in `ZMod q`. -/
theorem hasRoot_iff_isSquare (p q : ℕ) (hq : q.Prime) (a : ℤ) :
    hasRoot p a q = true ↔ ∃ y : ZMod q, y ^ p = (a : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  unfold hasRoot
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, -, hx⟩
    rw [decide_eq_true_iff, ← ZMod.intCast_eq_intCast_iff] at hx
    exact ⟨x, by push_cast at hx; exact hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨y.val, List.mem_range.mpr (ZMod.val_lt y), ?_⟩
    rw [decide_eq_true_iff, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hy]

/-- For an odd prime `q` not dividing `a`: a root of `x^2 = a` mod `q` exists iff `J(a | q) = 1`. -/
theorem hasRoot_two_iff (q : ℕ) (hq : q.Prime) (a : ℤ) (hqa : ¬ (q : ℤ) ∣ a) :
    hasRoot 2 a q = true ↔ J(a | q) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [hasRoot_iff_isSquare 2 q hq a, ← jacobiSym.legendreSym.to_jacobiSym,
    legendreSym.eq_one_iff q (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy, sq]⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [hy, sq]⟩

/-- The limit algebra for the quadratic case. -/
theorem ratio_limit {ι : Type*} (R : Finset ι) (S O P : ℕ → ℕ) (C : ι → ℕ → ℕ) (K : ℕ) (c : ℝ)
    (hC : ∀ r ∈ R, Tendsto (fun N => (C r N : ℝ) / P N) atTop (𝓝 c))
    (hOP : ∀ N, 2 ≤ N → O N + 1 = P N)
    (hlo : ∀ N, ∑ r ∈ R, C r N ≤ S N) (hhi : ∀ N, S N ≤ ∑ r ∈ R, C r N + K)
    (hP : Tendsto (fun N => (P N : ℝ)) atTop atTop)
    (hc : (R.card : ℝ) * c = 1 / 2) :
    Tendsto (fun N => (S N : ℝ) / O N) atTop (𝓝 (1 / 2)) := by
  have hsum : Tendsto (fun N => ∑ r ∈ R, (C r N : ℝ) / P N) atTop (𝓝 (1 / 2)) := by
    have := tendsto_finsetSum R hC
    rwa [Finset.sum_const, nsmul_eq_mul, hc] at this
  have hK : Tendsto (fun N => (K : ℝ) / P N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have hSP : Tendsto (fun N => (S N : ℝ) / P N) atTop (𝓝 (1 / 2)) := by
    have hup := hsum.add hK
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_
    · filter_upwards [hP.eventually_gt_atTop 0] with N hN
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlo N) hN.le
    · filter_upwards [hP.eventually_gt_atTop 0] with N hN
      rw [← Finset.sum_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hhi N) hN.le
  have hPO : Tendsto (fun N => (P N : ℝ) / O N) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N => ((P N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
    have h1 : Tendsto (fun N => 1 / (1 - ((P N : ℝ))⁻¹)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
    rw [sub_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 1, eventually_ge_atTop 2] with N hN hN2
    have hO : (O N : ℝ) = P N - 1 := by
      have := hOP N hN2
      have : (O N : ℝ) + 1 = P N := by exact_mod_cast this
      linarith
    rw [hO]
    have hP0 : (P N : ℝ) ≠ 0 := by linarith
    have hP1 : (P N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have := hSP.mul hPO
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 1] with N hN
  have hP0 : (P N : ℝ) ≠ 0 := by linarith
  field_simp

/-- The odd primes up to `N` are all primes up to `N` but `2`. -/
theorem card_odd_primes (N : ℕ) (hN : 2 ≤ N)
    (i1 : DecidablePred fun q : ℕ => q.Prime ∧ q ≡ 1 [MOD 2])
    (i2 : DecidablePred fun q : ℕ => q.Prime ∧ True) :
    (@Finset.filter ℕ _ i1 (Finset.range (N + 1))).card + 1 =
      (@Finset.filter ℕ _ i2 (Finset.range (N + 1))).card := by
  have h2 : 2 ∈ @Finset.filter ℕ _ i2 (Finset.range (N + 1)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, trivial⟩
  have : @Finset.filter ℕ _ i1 (Finset.range (N + 1)) =
      (@Finset.filter ℕ _ i2 (Finset.range (N + 1))).erase 2 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, hp, h2⟩
      refine ⟨?_, h1, hp, trivial⟩
      rintro rfl
      exact absurd h2 (by simp [Nat.ModEq])
    · rintro ⟨h2, h1, hp, -⟩
      exact ⟨h1, hp, Nat.odd_iff.mp (hp.odd_of_ne_two h2)⟩
  rw [this, Finset.card_erase_add_one h2]

/-- Counting the primes in the residue classes of `R`, class by class. -/
theorem sum_fiber (M : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r < M) (N : ℕ)
    (iP : DecidablePred fun q : ℕ => q.Prime ∧ True)
    (iC : ∀ r : ℕ, DecidablePred fun q : ℕ => q ≡ r [MOD M]) :
    ∑ r ∈ R, (@Finset.filter ℕ (fun q => q ≡ r [MOD M]) (iC r)
      (@Finset.filter ℕ _ iP (Finset.range (N + 1)))).card =
      ((Finset.range (N + 1)).filter fun q => q.Prime ∧ q % M ∈ R).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q % M) (t := R)
    (s := (Finset.range (N + 1)).filter fun q => q.Prime ∧ q % M ∈ R)
    (by intro q hq; simp only [Finset.coe_filter, Finset.mem_coe] at hq ⊢
        exact hq.2.2)]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  ext q
  simp only [Finset.mem_filter]
  have hrM := hR r hr
  constructor
  · rintro ⟨⟨h1, hp, -⟩, hq⟩
    have : q % M = r := by unfold Nat.ModEq at hq; rw [hq, Nat.mod_eq_of_lt hrM]
    exact ⟨⟨h1, hp, this ▸ hr⟩, this⟩
  · rintro ⟨⟨h1, hp, -⟩, hq⟩
    refine ⟨⟨h1, hp, trivial⟩, ?_⟩
    unfold Nat.ModEq; rw [hq, Nat.mod_eq_of_lt hrM]

/-- The quadratic case of the relative density, from primes in progressions. -/
theorem density_quadratic
    (hPNT : ∀ m r : ℕ, 0 < m → Nat.Coprime r m →
      density (fun _ => True) (fun q => q ≡ r [MOD m]) (1 / (Nat.totient m : ℝ)))
    (a : ℤ) (hns : ¬ ∃ z : ℤ, z ^ 2 = a) :
    density (fun q => q ≡ 1 [MOD 2]) (fun q => hasRoot 2 a q) (1 / 2) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hns ⟨0, by norm_num⟩
  have hhalf := half_residues a hns
  set M := 4 * a.natAbs with hM
  have hM0 : 0 < M := by have := Int.natAbs_pos.mpr ha0; omega
  set R1 := (Finset.range M).filter (fun r => Nat.Coprime r M ∧ J(a | r) = 1) with hR1
  have hRlt : ∀ r ∈ R1, r < M := fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hRcop : ∀ r ∈ R1, Nat.Coprime r M := fun r hr => (Finset.mem_filter.mp hr).2.1
  have h2M : 2 ∣ M := Dvd.intro (2 * a.natAbs) (by rw [hM]; ring)
  have haM : a.natAbs ∣ M := Dvd.intro_left 4 rfl
  -- membership in the good classes
  have hmem1 : ∀ q, q.Prime → q % M ∈ R1 → q ≡ 1 [MOD 2] ∧ hasRoot 2 a q = true := by
    intro q hq hr
    obtain ⟨-, hcop, hJ⟩ := Finset.mem_filter.mp hr
    have hqM : Nat.Coprime q M := by
      have : Nat.gcd M q = Nat.gcd (q % M) M := Nat.gcd_rec M q
      rw [Nat.Coprime, Nat.gcd_comm, this]; exact hcop
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp
      (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right h2M hqM))
    refine ⟨hq2, ?_⟩
    have hqodd : Odd q := Nat.odd_iff.mpr hq2
    have hqa : ¬ (q : ℤ) ∣ a := by
      intro h
      have h1 : q ∣ M := dvd_trans (Int.natCast_dvd.mp h) haM
      have := Nat.Coprime.eq_one_of_dvd hqM h1
      exact hq.one_lt.ne' this
    rw [hasRoot_two_iff q hq a hqa, jacobiSym.mod_right a hqodd]
    exact hJ
  have hmem2 : ∀ q, q.Prime → ¬ q ∣ M → q ≡ 1 [MOD 2] → hasRoot 2 a q = true → q % M ∈ R1 := by
    intro q hq hqM h1 hroot
    have hcop : Nat.Coprime q M := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqM
    have hqodd : Odd q := Nat.odd_iff.mpr h1
    have hqa : ¬ (q : ℤ) ∣ a := fun h => hqM (dvd_trans (Int.natCast_dvd.mp h) haM)
    rw [hasRoot_two_iff q hq a hqa] at hroot
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM0), ?_, ?_⟩
    · have : Nat.gcd M q = Nat.gcd (q % M) M := Nat.gcd_rec M q
      rw [Nat.Coprime, ← this, Nat.gcd_comm]; exact hcop
    · rw [← jacobiSym.mod_right a hqodd]; exact hroot
  have hC := fun r (hr : r ∈ R1) => (density_iff _ _ _).mp (hPNT M r hM0 (hRcop r hr))
  rw [density_iff]
  refine ratio_limit R1 _ _ _ _ (M + 1) _ hC ?_ ?_ ?_ ?_ ?_
  · intro N hN
    exact card_odd_primes N hN _ _
  · intro N
    refine (sum_fiber M R1 hRlt N _ _).le.trans ?_
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    obtain ⟨h1, h2⟩ := hmem1 q hq.2.1 hq.2.2
    exact ⟨⟨hq.1, hq.2.1, h1⟩, h2⟩
  · intro N
    refine le_trans ?_ (Nat.add_le_add_right (sum_fiber M R1 hRlt N _ _).ge _)
    calc _ ≤ (((Finset.range (N + 1)).filter fun q => q.Prime ∧ q % M ∈ R1) ∪
            Finset.range (M + 1)).card := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_filter] at hq
          rw [Finset.mem_union]
          by_cases hqM : q ∣ M
          · right; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hM0 hqM))
          · left
            simp only [Finset.mem_filter]
            exact ⟨hq.1.1, hq.1.2.1, hmem2 q hq.1.2.1 hqM hq.1.2.2 hq.2⟩
      _ ≤ _ := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_range]
  · have : Tendsto (fun N : ℕ => ((Nat.primeCounting N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    refine this.congr (fun N => ?_)
    congr 1
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    congr 1; ext q; simp only [Finset.mem_filter]; tauto
  · have hφ : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.mpr hM0
    have : ((2 * R1.card : ℕ) : ℝ) = (Nat.totient M : ℝ) := by exact_mod_cast hhalf
    push_cast at this
    field_simp
    linarith

/-- `2` is not a `43`rd power of an integer. -/
theorem not_pow43 : ¬ ∃ z : ℤ, z ^ 43 = 2 := by
  rintro ⟨z, hz⟩
  rcases le_or_gt (|z|) 1 with h | h
  · have : |z ^ 43| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg z) h
    rw [hz] at this; norm_num at this
  · have h2 : (2 : ℤ) ≤ |z| := by omega
    have : (2 : ℤ) ^ 43 ≤ |z ^ 43| := by rw [abs_pow]; exact pow_le_pow_left₀ (by norm_num) h2 43
    rw [hz] at this; norm_num at this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058853.main := by
  intro h1 h2
  -- primes in the progression `1 mod p`, for every prime `p`
  have hA : ∀ p : ℕ, p.Prime →
      density (fun _ => True) (fun q => q ≡ 1 [MOD p]) (1 / ((p : ℝ) - 1)) := by
    intro p hp
    have := h1 p 1 hp.pos (Nat.coprime_one_left p)
    rwa [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at this
  -- the relative density, for every prime exponent
  have hC : ∀ (p : ℕ) (a : ℤ), p.Prime → (¬ ∃ z : ℤ, z ^ p = a) →
      density (fun q => q ≡ 1 [MOD p]) (fun q => hasRoot p a q) (1 / (p : ℝ)) := by
    intro p a hp ha
    by_cases hp2 : p = 2
    · subst hp2
      have := density_quadratic h1 a ha
      convert this using 2
      norm_num
    · exact h2 p a hp hp2 ha
  refine ⟨?_, fun p a hp ha => ⟨density_total hp a (hA p hp) (hC p a hp ha), hC p a hp ha⟩⟩
  have := density_total (by norm_num : (43 : ℕ).Prime) 2 (hA 43 (by norm_num))
    (hC 43 2 (by norm_num) not_pow43)
  convert this using 2
  norm_num

end OMA.R_oeis_a058853_R1
