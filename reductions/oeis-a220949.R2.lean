import OMAStatements.S_oeis_a220949

-- Reduction oeis-a220949.R2 of A220949: Least prime p such that sum_{k=0}^n (2k+1)*x^(n-k) is irreducible modulo p.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a220949_R2

open Polynomial Finset OMA.S_oeis_a220949

/- A root in degree d is detected by a common factor with X^(p^d) - X.
   Exclude hits through 2n/7 and simultaneous hits at d and n-d.
   A reducible polynomial left over must have exactly three factors.
   Their degrees are distinct and lie between 2n/7 and 3n/7.
   The two estimates below count primes, so multiplicities of roots
   and orderings of triples do not enter the final comparison. -/

/-- Lower bound for primes passing two low-degree tests. The first two
    premises after positivity remove families with explicit witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ¬ (¬ 2 ∣ n+1 ∧ ∀ d : ℕ, 0 < d → d < n → ¬ (n+1 ∣ 2^d-1)) →
    ¬ (∃ p r : ℕ, p.Prime ∧ 2 < p ∧ 0 < r ∧ p^r = 2*n+3 ∧
      ∀ d : ℕ, 0 < d → d < n → ¬ (2*n+1 ∣ p^d-1 ∨ 2*n+1 ∣ p^d+1)) →
    ∃ S : Finset ℕ, Nat.primeCounting (n^2+22) / (3*n) < S.card ∧
      ∀ p ∈ S, p.Prime ∧ p ≤ n^2+22 ∧
        let f := (P n).map (Int.castRingHom (ZMod p))
        ∀ d : ℕ, 0 < d → 2*d ≤ n → ¬ IsCoprime f (X ^ p ^ d - X) →
          2*n < 7*d ∧ IsCoprime f (X ^ p ^ (n-d) - X)

/-- Upper bound for primes with three distinct extension degrees in
    (2n/7,3n/7), omitting n/3 and ruling out roots through degree 3n/14. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≤ n^2+22 ∧
      let f := (P n).map (Int.castRingHom (ZMod p))
      (∀ d : ℕ, 0 < d → 14*d ≤ 3*n → IsCoprime f (X ^ p ^ d - X)) ∧
      ∃ a b c : ℕ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ d : ℕ, d = a ∨ d = b ∨ d = c →
          2*n < 7*d ∧ 7*d < 3*n ∧ 3*d ≠ n ∧ ¬ IsCoprime f (X ^ p ^ d - X)) →
    S.card ≤ Nat.primeCounting (n^2+22) / (3*n)

lemma p_succ (n : ℕ) : P (n+1) = P n * X + C (2 * (↑n : ℤ) + 3) := by
  unfold P
  rw [sum_range_succ, sum_mul]
  congr 1
  · refine sum_congr rfl ?_
    intro k hk
    rw [show n+1-k = n-k+1 by have := mem_range.mp hk; omega, pow_succ, mul_assoc]
  · simp
    ring

lemma sparse (n : ℕ) :
    (X-1)^2 * P n =
    (X+1)*(X^(n+1)-1) - C (2 * ((n : ℤ)+1)) * (X-1) := by
  induction n with
  | zero => norm_num [P]; ring
  | succ n ih =>
    rw [p_succ, mul_add, ← mul_assoc, ih, pow_succ X (n+1)]
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]
    ring

lemma at_one (n : ℕ) : (P n).eval 1 = ((n : ℤ)+1)^2 := by
  induction n with
  | zero => norm_num [P]
  | succ n ih => rw [p_succ, eval_add, eval_mul, eval_X, eval_C, ih]; push_cast; ring

lemma monic_degree (n : ℕ) : (P n).Monic ∧ (P n).natDegree = n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [p_succ]
    have hdeg : (P n * X).natDegree = n + 1 := by rw [natDegree_mul_X ih.1.ne_zero, ih.2]
    refine ⟨(ih.1.mul monic_X).add_of_left ?_, by rw [natDegree_add_C, hdeg]⟩
    exact degree_lt_degree (by rw [natDegree_C, hdeg]; omega)

lemma sparse_value {K : Type} [Field K] (n : ℕ) (z : K) :
    (z - 1)^2 * aeval z (P n) =
    (z + 1)*(z^(n+1) - 1) - 2*((n : K)+1)*(z - 1) := by
  have h := congrArg (aeval z) (sparse n)
  simpa only [map_mul, map_add, map_pow, map_sub, map_one, aeval_X, aeval_C,
    map_natCast, map_ofNat, map_intCast, Int.cast_natCast, Int.cast_ofNat, Int.cast_add,
    Int.cast_mul, Int.cast_one] using h

/-- For p^r = 2n+3 the p^r power map sends t to t² on the
    (2n+1)-st roots of unity. This produces a root of P n. -/
lemma fractional_root {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (h2 : (2 : K) ≠ 0) (he : p^r = 2*n+3) (hr : 0 < r)
    {t : K} (ht : t^(2*n+1) = 1) (ht0 : t ≠ 0) (hta : t - 1 ≠ 0) (htb : t + 1 ≠ 0) :
    aeval (((t-1)/(t+1))^2) (P n) = 0 := by
  let z := (t-1)/(t+1)
  have hz : z ≠ 0 := div_ne_zero hta htb
  have ht2 : t ^ (p^r) = t^2 := by
    rw [he, show 2*n+3 = 2*n+1+2 by omega, pow_add, ht, one_mul]
  have ht2p : t^2+1 ≠ 0 := by
    have h := pow_ne_zero (p^r) htb
    rwa [add_pow_char_pow _ _ p, ht2, one_pow] at h
  have hf : z ^ (p^r) = (t^2-1)/(t^2+1) := by
    unfold z
    rw [div_pow, sub_pow_char_pow _ _ r (p := p), add_pow_char_pow _ _ p, ht2, one_pow]
  have hh : (z^2+1)*(z^2)^(n+1) = 2 := by
    apply mul_right_cancel₀ hz
    rw [mul_assoc, ← pow_mul, ← pow_succ, show 2*(n+1)+1 = p^r by omega, hf]
    unfold z
    field_simp
    ring
  have hone : z^2 - 1 ≠ 0 := by
    intro h
    have ha : (t-1)^2 = (t+1)^2 := by
      rw [sub_eq_zero, show z = (t-1)/(t+1) from rfl, div_pow] at h
      exact (div_eq_one_iff_eq (pow_ne_zero _ htb)).mp h
    apply mul_ne_zero (pow_ne_zero 2 h2) ht0
    linear_combination -ha
  have hK : (2 : K)*((n : K)+1) = -1 := by
    have hh' : ((p^r : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow hr.ne']
    rw [he] at hh'
    push_cast at hh'
    linear_combination hh'
  apply (mul_eq_zero.mp (show (z^2-1)^2 * aeval (z^2) (P n) = 0 from ?_)).resolve_left
    (pow_ne_zero _ hone)
  rw [sparse_value, hK]
  linear_combination hh

/-- The transformation identifies t with its inverse. -/
lemma fractional_period {p d : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (h2 : (2 : K) ≠ 0) {t : K} (htb : t+1 ≠ 0)
    (h : (((t-1)/(t+1))^2)^(p^d) = ((t-1)/(t+1))^2) :
    t^(p^d) = t ∨ t^(p^d)*t = 1 := by
  have hdp : t^(p^d)+1 ≠ 0 := by
    have h' := pow_ne_zero (p^d) htb
    rwa [add_pow_char_pow _ _ p, one_pow] at h'
  rw [← pow_mul, mul_comm 2, pow_mul, div_pow, sub_pow_char_pow _ _ d (p := p),
    add_pow_char_pow _ _ p, one_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · left
    field_simp at h
    apply mul_left_cancel₀ h2
    linear_combination h
  · right
    field_simp at h
    apply mul_left_cancel₀ h2
    linear_combination h

lemma irred_of_long_orbit {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    {x : K} (hx : aeval x (P n) = 0)
    (hperiod : ∀ d : ℕ, 0 < d → d < n → x^(p^d) ≠ x) :
    Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  have hm := (monic_degree n).1.map (Int.castRingHom (ZMod p))
  have he := (monic_degree n).1.natDegree_map (Int.castRingHom (ZMod p))
  rw [(monic_degree n).2] at he
  have hx' : aeval x ((P n).map (Int.castRingHom (ZMod p))) = 0 := by
    change aeval x ((P n).map (algebraMap ℤ (ZMod p))) = 0
    rw [aeval_map_algebraMap, hx]
  have hint : IsIntegral (ZMod p) x := ⟨_, hm, hx'⟩
  have hi := minpoly.irreducible hint
  let d := (minpoly (ZMod p) x).natDegree
  have hdiv : minpoly (ZMod p) x ∣ X ^ (Nat.card (ZMod p)) ^ d - X :=
    hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  rw [Nat.card_eq_fintype_card, ZMod.card] at hdiv
  have fix : x^(p^d) = x := by
    obtain ⟨f, hf⟩ := hdiv
    have ha := congrArg (aeval x) hf
    simpa only [map_sub, map_pow, aeval_X, map_mul, minpoly.aeval, zero_mul, sub_eq_zero] using ha
  have hle : n ≤ d := le_of_not_gt fun hd => hperiod d hi.natDegree_pos hd fix
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd (ZMod p) x hx') (he.le.trans hle)]
  exact hi

lemma prime_power_case {n p r : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p)
    (hr : 0 < r) (he : p^r = 2*n + 3)
    (hord : ∀ d : ℕ, 0 < d → d < n →
      ¬ (2*n+1 ∣ p^d-1 ∨ 2*n+1 ∣ p^d+1)) :
    Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h2 : (2 : K) ≠ 0 := by
    have h2' : ((2 : ℕ) : K) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide) hp2) ((CharP.cast_eq_zero_iff K p 2).mp h)
    simpa using h2'
  have hq : NeZero ((↑(2*n+1) : K)) := by
    constructor
    intro h
    have h' : ((p^r : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow hr.ne']
    rw [he, show 2*n+3 = (2*n+1)+2 by omega, Nat.cast_add, h, zero_add] at h'
    exact h2 (by simpa using h')
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2*n+1)
  have ht0 := ht.ne_zero (by omega)
  have hta : t - 1 ≠ 0 := sub_ne_zero.mpr (ht.ne_one (by omega))
  have htb : t + 1 ≠ 0 := by
    intro h
    have h2t : t^2 = 1 := by rw [eq_neg_of_add_eq_zero_left h]; ring
    have := (ht.pow_eq_one_iff_dvd 2).mp h2t
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) this
  apply irred_of_long_orbit (fractional_root h2 he hr ht.pow_eq_one ht0 hta htb)
  intro d hd hdn hfix
  apply hord d hd hdn
  rcases fractional_period h2 htb hfix with h | h
  · left
    apply (ht.pow_eq_one_iff_dvd _).mp
    apply mul_right_cancel₀ ht0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow d p hp.pos), h]
  · right
    apply (ht.pow_eq_one_iff_dvd _).mp
    rw [pow_succ, h]

-- For the binary cyclotomic case see also Jack D'Aurizio at
-- https://math.stackexchange.com/questions/421011
-- The argument here uses the same minimal polynomial bound as the odd case.
lemma binary_case {n : ℕ} (hn : 0 < n) (hodd : ¬2 ∣ n+1)
    (hord : ∀ d : ℕ, 0 < d → d < n → ¬(n+1 ∣ 2^d-1)) :
    Irreducible ((P n).map (Int.castRingHom (ZMod 2))) := by
  let K := AlgebraicClosure (ZMod 2)
  have hq : NeZero (↑(n+1) : K) :=
    ⟨fun h => hodd ((CharP.cast_eq_zero_iff K 2 _).mp h)⟩
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (n+1)
  have ht0 := ht.ne_zero (by omega)
  have hta : t - 1 ≠ 0 := sub_ne_zero.mpr (ht.ne_one (by omega))
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hx : aeval t (P n) = 0 := by
    apply (mul_eq_zero.mp (show (t-1)^2 * aeval t (P n) = 0 from ?_)).resolve_left
      (pow_ne_zero _ hta)
    refine (sparse_value n t).trans ?_
    rw [ht.pow_eq_one, h2]
    ring
  apply irred_of_long_orbit (p := 2) hx
  intro d hd hdn hfix
  apply hord d hd hdn
  apply (ht.pow_eq_one_iff_dvd _).mp
  apply mul_right_cancel₀ ht0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide)), hfix]

lemma small_factor {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (hn : 0 < f.natDegree)
    (h : ¬ Irreducible f) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ g ∣ f ∧ g.natDegree ≤ f.natDegree / 2 := by
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hm.ne_zero (not_isUnit_of_natDegree_pos f hn)] at h
  push Not at h
  obtain ⟨a, ha, hd, hav⟩ := h
  obtain ⟨g, hm', hi, hg⟩ := exists_monic_irreducible_factor a
    (not_isUnit_of_natDegree_pos a (mem_Ioc.mp hd).1)
  exact ⟨g, hm', hi, hg.trans hav, (natDegree_le_of_dvd hg ha.ne_zero).trans (mem_Ioc.mp hd).2⟩

lemma noncoprime_of_degree_dvd {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} {d : ℕ}
    (hi : Irreducible g) (hg : g ∣ f) (hd : g.natDegree ∣ d) :
    ¬ IsCoprime f (X ^ p ^ d - X) := by
  have he := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [Nat.card_eq_fintype_card, ZMod.card] at he
  exact fun hc => hi.not_isUnit (hc.isUnit_of_dvd' hg he)

lemma three_factors {K : Type} [Field K] {f : K[X]} (hm : f.Monic)
    (hn : 0 < f.natDegree)
    (hrough : ∀ {g : K[X]}, Irreducible g → g ∣ f → 2 * f.natDegree < 7 * g.natDegree)
    (hpair : ∀ {g t : K[X]}, Irreducible g → Irreducible t → f ≠ g * t)
    (h : ¬ Irreducible f) :
    ∃ a b c : K[X], Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      a ∣ f ∧ b ∣ f ∧ c ∣ f ∧ f.natDegree = a.natDegree + b.natDegree + c.natDegree := by
  obtain ⟨a, ham, hai, ha, hl⟩ := small_factor hm hn h
  have da := hrough hai ha
  obtain ⟨t, ht⟩ := ha
  have htm := ham.of_mul_monic_left (ht ▸ hm : (a * t).Monic)
  have he : f.natDegree = a.natDegree + t.natDegree := by
    rw [ht, natDegree_mul ham.ne_zero htm.ne_zero]
  have hti : ¬ Irreducible t := fun hi => hpair hai hi ht
  have htd : t ∣ f := ht.symm ▸ (dvd_mul_left t a)
  obtain ⟨b, hbm, hbi, hb, hlb⟩ := small_factor htm (by omega) hti
  have hbf := hb.trans htd
  have db := hrough hbi hbf
  obtain ⟨c, hc⟩ := hb
  have hcm := hbm.of_mul_monic_left (hc ▸ htm : (b * c).Monic)
  have he' : t.natDegree = b.natDegree + c.natDegree := by
    rw [hc, natDegree_mul hbm.ne_zero hcm.ne_zero]
  have hcf : c ∣ f := dvd_trans (show c ∣ t by rw [hc]; exact dvd_mul_left _ _) htd
  refine ⟨a, b, c, hai, hbi, ?_, by rw [ht]; exact dvd_mul_right _ _, hbf, hcf, by omega⟩
  by_contra hci
  obtain ⟨g, _, hi, hg, hle⟩ := small_factor hcm (by omega) hci
  have := hrough hi (hg.trans hcf)
  omega

/-- Complementary hits exclude two factors. In a triple, equal degrees
    a,a would produce a hit at 2a complementary to the third degree.
    A degree n/3 would itself give complementary hits at n/3 and 2n/3. -/
lemma triple_test {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (he : f.natDegree = n) (hn : 0 < n)
    (hf : ∀ d : ℕ, 0 < d → 2*d ≤ n → ¬ IsCoprime f (X ^ p ^ d - X) →
      2*n < 7*d ∧ IsCoprime f (X ^ p ^ (n-d) - X))
    (h : ¬ Irreducible f) :
    (∀ d : ℕ, 0 < d → 14*d ≤ 3*n → IsCoprime f (X ^ p ^ d - X)) ∧
    ∃ a b c : ℕ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ d : ℕ, d = a ∨ d = b ∨ d = c →
        2*n < 7*d ∧ 7*d < 3*n ∧ 3*d ≠ n ∧ ¬ IsCoprime f (X ^ p ^ d - X) := by
  constructor
  · intro d hd hle
    by_contra h'
    have := (hf d hd (by omega) h').1
    omega
  have hrough : ∀ {g : (ZMod p)[X]}, Irreducible g → g ∣ f → 2*f.natDegree < 7*g.natDegree := by
    intro g hi hg
    by_contra! hle
    have := (hf _ hi.natDegree_pos (by omega) (noncoprime_of_degree_dvd hi hg (dvd_refl _))).1
    omega
  have hpair : ∀ {a b : (ZMod p)[X]}, Irreducible a → Irreducible b → f ≠ a*b := by
    intro a b ha hb hmul
    have hd : n = a.natDegree + b.natDegree := by
      rw [← he, hmul, natDegree_mul ha.ne_zero hb.ne_zero]
    have haf : a ∣ f := by rw [hmul]; exact dvd_mul_right _ _
    have hbf : b ∣ f := by rw [hmul]; exact dvd_mul_left _ _
    rcases le_total a.natDegree b.natDegree with hab | hab
    · have hc := (hf _ ha.natDegree_pos (by omega) (noncoprime_of_degree_dvd ha haf (dvd_refl _))).2
      rw [show n-a.natDegree = b.natDegree by omega] at hc
      exact noncoprime_of_degree_dvd hb hbf (dvd_refl _) hc
    · have hc := (hf _ hb.natDegree_pos (by omega) (noncoprime_of_degree_dvd hb hbf (dvd_refl _))).2
      rw [show n-b.natDegree = a.natDegree by omega] at hc
      exact noncoprime_of_degree_dvd ha haf (dvd_refl _) hc
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hs⟩ := three_factors hm (he.symm ▸ hn) hrough hpair h
  have da := hrough ha ha'
  have db := hrough hb hb'
  have dc := hrough hc hc'
  have aux : ∀ {g : (ZMod p)[X]}, Irreducible g → g ∣ f → 7*g.natDegree < 3*n →
      2*n < 7*g.natDegree ∧ 7*g.natDegree < 3*n ∧ 3*g.natDegree ≠ n ∧
      ¬ IsCoprime f (X ^ p ^ g.natDegree - X) := by
    intro g hi hg hl
    have hg' := noncoprime_of_degree_dvd hi hg (dvd_refl _)
    have ht := hf _ hi.natDegree_pos (by omega) hg'
    refine ⟨ht.1, hl, ?_, hg'⟩
    intro heq
    exact noncoprime_of_degree_dvd hi hg (show g.natDegree ∣ n-g.natDegree from ⟨2, by omega⟩) ht.2
  refine ⟨a.natDegree, b.natDegree, c.natDegree, ?_, ?_, ?_, ?_⟩
  · intro hab
    exact noncoprime_of_degree_dvd ha ha' (show a.natDegree ∣ n-c.natDegree from ⟨2, by omega⟩)
      (hf _ hc.natDegree_pos (by omega) (noncoprime_of_degree_dvd hc hc' (dvd_refl _))).2
  · intro hac
    exact noncoprime_of_degree_dvd ha ha' (show a.natDegree ∣ n-b.natDegree from ⟨2, by omega⟩)
      (hf _ hb.natDegree_pos (by omega) (noncoprime_of_degree_dvd hb hb' (dvd_refl _))).2
  · intro hbc
    exact noncoprime_of_degree_dvd hb hb' (show b.natDegree ∣ n-a.natDegree from ⟨2, by omega⟩)
      (hf _ ha.natDegree_pos (by omega) (noncoprime_of_degree_dvd ha ha' (dvd_refl _))).2
  · intro d hd
    rcases hd with rfl | rfl | rfl
    · exact aux ha ha' (by omega)
    · exact aux hb hb' (by omega)
    · exact aux hc hc' (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220949.main := by
  intro h₁ h₂ n hn
  by_cases hb : ¬ 2 ∣ n+1 ∧ ∀ d : ℕ, 0 < d → d < n → ¬ (n+1 ∣ 2^d-1)
  · exact ⟨2, Nat.prime_two, by omega, binary_case hn hb.1 hb.2⟩
  by_cases hc : ∃ p r : ℕ, p.Prime ∧ 2 < p ∧ 0 < r ∧ p^r = 2*n+3 ∧
      ∀ d : ℕ, 0 < d → d < n → ¬ (2*n+1 ∣ p^d-1 ∨ 2*n+1 ∣ p^d+1)
  · obtain ⟨p,r,hp,hp2,hr,he,ho⟩ := hc
    have hle := Nat.le_self_pow hr.ne' p
    rw [he] at hle
    exact ⟨p, hp, by nlinarith [sq_nonneg ((n : ℤ)-1)], prime_power_case hn hp hp2 hr he ho⟩
  obtain ⟨S,hs,ht⟩ := h₁ n hn hb hc
  by_contra h
  apply (not_le_of_gt hs) (h₂ n hn S ?_)
  intro p hmem
  obtain ⟨hp,hbnd,hf⟩ := ht p hmem
  have : Fact p.Prime := ⟨hp⟩
  have hm := (monic_degree n).1
  have he := (hm.natDegree_map (Int.castRingHom (ZMod p))).trans (monic_degree n).2
  exact ⟨hp, hbnd, triple_test (hm.map _) he hn hf (fun hi => h ⟨p,hp,hbnd,hi⟩)⟩

end OMA.R_oeis_a220949_R2
