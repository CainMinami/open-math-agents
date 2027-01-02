import OMAReductions.R_Erdos1057_erdos_1057_variants_pomerance_R1

-- Reduction Erdos1057.erdos_1057.variants.pomerance.R1.H2.R2 of step Erdos1057.erdos_1057.variants.pomerance.R1.H2
-- Credit: @MonMothma1ABY

/-!
Two prime estimates sufficient for the sharp lower bound of Pomerance.

References and credit
* C. Pomerance, Two methods in elementary analytic number theory (1989), §5.
* A. Granville with Claude, The number of Carmichael numbers up to x,
  https://arxiv.org/abs/2612.25606v2, Theorem 1.3 and §2 (auxiliary primes
  and exceptional characters).
* The lemmas choose_lower, lcm_log_bound and product_carmichael are from
  @lastguru-net's reduction Erdos1057.erdos_1057.variants.pomerance.R1.H2.R1
  (https://github.com/lefttosolve2/open-math-agents/pull/171428, Apache-2.0).
  That file credits the finite Korselt argument to the project's
  Erdos1057.erdos_1057.variants.harman_lower_bound.R3 (Apache-2.0).

Write y = exp v. The first input concerns primes up to y^(a v / log v)
with y-smooth predecessor. The allowed loss in their logarithmic count
is (1+δ) a v. The second input concerns ordinary sums over primes.
Both inputs remain hypotheses.

We extract a single dyadic interval, so no prime in it divides the
predecessor of any other prime there. We use two small reserves.
First take auxiliary primes which damp all exceptional primitive
characters simultaneously, before fixing the final modulus. Then
select smooth-predecessor primes for all the remaining characters.
At each step the weighted mean gives a fresh prime decreasing the
total by a fixed factor. The union of the reserves has a subset in
every unit class by character orthogonality. Hence any choice of n
free primes can be corrected, and deleting the reserve from the set
of prime factors recovers the choice. There is no hypothesis about
the distribution of products of subsets.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1_H2_R2

open Finset Filter Real
open scoped Classical

/-- Prime predecessors with small prime factors. The parameter a need only
run through an unbounded set of fixed constants. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ A : ℝ, 1 ≤ A → ∃ a : ℝ, A ≤ a ∧ ∀ᶠ v : ℝ in atTop,
    let B := a * v ^ 2 / log v
    let P := (Nat.primesLE ⌊exp B⌋₊).filter
      (fun p : ℕ => ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ exp v)
    exp (B - (1+δ)*a*v) ≤ (P.card : ℝ)

/-- A uniform one-sided character sum estimate on an ordinary interval of primes. -/
def H2 : Prop :=
  ∀ᶠ b : ℝ in atTop,
    let V := (Nat.primesLE ⌊exp b⌋₊).filter (fun p : ℕ => exp b / 2 < (p:ℝ))
    ∀ m : ℕ, 0 < m → log m ≤ 2 * exp (b/100) →
      ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
        ∑ p ∈ V, (χ p).re ≤ exp (3*b/4)

/- Expand the generating product over all subsets of the reserve. -/
lemma expand_char {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ZMod m) (R : Finset ℕ) :
    χ a * ∏ p ∈ R, (1 + χ p) =
      ∑ T ∈ R.powerset, χ (a * ((∏ p ∈ T, p : ℕ) : ZMod m)) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply sum_congr rfl
  intro T _
  rw [map_mul, Nat.cast_prod, map_prod]

/- At each stage choose a fresh point minimizing the remaining weighted sum. -/
lemma select_weight {I : Type*} (A : Finset I) (P : Finset ℕ) (b : I → ℕ → ℝ)
    (h0 : ∀ i p, 0 ≤ b i p) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (r : ℕ) (hsize : 8 * r < P.card)
    (hmean : ∀ i ∈ A, ∑ p ∈ P, b i p ≤ (3/4 : ℝ) * P.card) :
    ∃ R ⊆ P, R.card = r ∧
      ∑ i ∈ A, w i * ∏ p ∈ R, b i p ≤ (7/8 : ℝ)^r * ∑ i ∈ A, w i := by
  classical
  induction r with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ r ih =>
    obtain ⟨R, hR, hr, hm⟩ := ih (by omega)
    let D := P \ R
    have hd : D.card = P.card - r := by rw [show D = P \ R from rfl, card_sdiff_of_subset hR, hr]
    have hp : D.Nonempty := card_pos.mp (by omega)
    have hs : 6 * (P.card : ℝ) ≤ 7 * (D.card : ℝ) := by
      exact_mod_cast (show 6 * P.card ≤ 7 * D.card by omega)
    let v (i : I) := w i * ∏ q ∈ R, b i q
    have v0 (i : I) : 0 ≤ v i := mul_nonneg (hw i) (prod_nonneg (fun _ _ => h0 i _))
    let f (p : ℕ) := ∑ i ∈ A, v i * b i p
    obtain ⟨p, hpd, hpmin⟩ := exists_min_image D f hp
    have bound : f p ≤ 7/8 * ∑ i ∈ A, v i := by
      apply (mul_le_mul_iff_right₀ (show 0 < (D.card : ℝ) by exact_mod_cast card_pos.mpr hp)).mp
      calc
        _ = ∑ _q ∈ D, f p := by simp [nsmul_eq_mul]
        _ ≤ ∑ q ∈ D, f q := sum_le_sum hpmin
        _ = ∑ i ∈ A, v i * ∑ q ∈ D, b i q := by
          unfold f
          rw [sum_comm]
          simp_rw [mul_sum]
        _ ≤ ∑ i ∈ A, v i * ((D.card : ℝ) * (7/8)) := by
          apply sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (v0 i)
          have H : ∑ q ∈ D, b i q ≤ ∑ q ∈ P, b i q :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => h0 i j)
          linarith only [H, hmean i hi, hs]
        _ = _ := by rw [← sum_mul]; ring
    obtain ⟨hpP,hpR⟩ := mem_sdiff.mp hpd
    refine ⟨insert p R, insert_subset hpP hR, by rw [card_insert_of_notMem hpR, hr], ?_⟩
    calc
      _ = f p := by
        apply sum_congr rfl
        intro i _
        rw [prod_insert hpR]
        dsimp [v]
        ring
      _ ≤ _ := bound.trans (by rw [pow_succ']; exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 7/8)).trans_eq (mul_assoc _ _ _).symm)

/- If every subset misses the required class, the principal term must be cancelled. -/
lemma cover_units {m : ℕ} [NeZero m] (R : Finset ℕ)
    (units : ∀ p ∈ R, IsUnit (p : ZMod m))
    (hm : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
      ∏ p ∈ R, ‖1 + χ p‖ / 2 < 1)
    (a : ZMod m) (ha : IsUnit a) :
    ∃ T ⊆ R, a * ((∏ p ∈ T, p : ℕ) : ZMod m) = 1 := by
  classical
  by_contra! missing
  let f (χ : DirichletCharacter ℂ m) := χ a * ∏ p ∈ R, (1 + χ p)
  let D := (univ : Finset (DirichletCharacter ℂ m)).erase 1
  have hsum : ∑ χ, f χ = 0 := by
    unfold f
    simp_rw [expand_char]
    rw [sum_comm]
    exact sum_eq_zero fun T hT => DirichletCharacter.sum_characters_eq_zero ℂ
      (missing T (mem_powerset.mp hT))
  have main : f 1 = (2:ℂ)^R.card := by
    unfold f
    rw [MulChar.one_apply ha, one_mul, ← prod_const]
    exact prod_congr rfl fun p hp => by rw [MulChar.one_apply (units p hp), one_add_one_eq_two]
  have neg : ∑ χ ∈ D, f χ = -(2:ℂ)^R.card := by
    apply eq_neg_of_add_eq_zero_left
    rw [← main, sum_erase_add _ _ (mem_univ _), hsum]
  have bound : (2:ℝ)^R.card ≤ ∑ χ ∈ D, ∏ p ∈ R, ‖1 + χ p‖ := by
    calc
      _ = ‖∑ χ ∈ D, f χ‖ := by rw [neg, norm_neg, norm_pow]; norm_num
      _ ≤ ∑ χ ∈ D, ‖f χ‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro χ hχ
        unfold f
        rw [norm_mul, norm_prod]
        exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one a)
  simp_rw [prod_div_distrib, prod_const] at hm
  rw [← Finset.sum_div] at hm
  exact (not_lt_of_ge bound) ((div_lt_one (by positivity)).mp hm)

open DirichletCharacter

lemma contraction {m : ℕ} (χ : DirichletCharacter ℂ m) (P : Finset ℕ)
    (h : ∑ p ∈ P, (χ p).re ≤ (P.card : ℝ) / 8) :
    ∑ p ∈ P, ‖1 + χ p‖ / 2 ≤ 3/4 * (P.card : ℝ) := by
  have one (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖1 + z‖ / 2 ≤ 17/24 + z.re/3 := by
    have h : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    nlinarith [sq_nonneg (‖1 + z‖ - 3/2), pow_le_pow_left₀ (norm_nonneg z) hz 2]
  calc
    _ ≤ ∑ p ∈ P, (17/24 + (χ p).re/3) := sum_le_sum fun p _ => one _ (χ.norm_le_one p)
    _ ≤ _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div]; linarith

lemma decays {r : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (h : N ≤ exp ((r:ℝ) / 8 - 2)) : (7/8:ℝ)^r * N < 1/2 := by
  calc
    _ ≤ exp (-1/8) ^ r * exp ((r:ℝ) / 8 - 2) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-1/8)]) _) h hN (by positivity)
    _ = exp (-2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ < 1/2 := by rw [exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) (by linarith [add_one_le_exp 2])

lemma prim_inj {m : ℕ} :
    Function.Injective (fun χ : DirichletCharacter ℂ m =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ d : ℕ, DirichletCharacter ℂ d)) := by
  intro χ ψ eq
  have aux (d e : ℕ) (a : DirichletCharacter ℂ d) (b : DirichletCharacter ℂ e)
      (hd : d ∣ m) (he : e ∣ m)
      (h : (⟨d,a⟩ : Σ l : ℕ, DirichletCharacter ℂ l) = ⟨e,b⟩) :
      changeLevel hd a = changeLevel he b := by
    cases h
    rfl
  exact χ.changeLevel_primitiveCharacter.symm.trans ((aux _ _ _ _ χ.conductor_dvd_level
      ψ.conductor_dvd_level eq).trans ψ.changeLevel_primitiveCharacter)

lemma prim_eval {m p : ℕ} (χ : DirichletCharacter ℂ m) (hp : p.Coprime m) :
    χ.primitiveCharacter p = χ p := by
  simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hp)

/- Bound the size of an exceptional family by a second moment over the whole interval. -/
set_option maxHeartbeats 800000 in
lemma few_large {I : Type*} (A : Finset I) (f : I → ℕ → ℂ)
    (P V : Finset ℕ) (hP : P ⊆ V) (hp : 0 < P.card)
    (big : ∀ i ∈ A, (P.card:ℝ)/8 < ∑ p ∈ P, (f i p).re)
    (hn : ∀ i ∈ A, ∀ p ∈ V, ‖f i p‖ ≤ 1)
    (off : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∑ p ∈ V, (f i p * star (f j p)).re ≤ (P.card:ℝ) / 128) :
    (A.card:ℝ) ≤ 128 * V.card := by
  classical
  let g (p : ℕ) := ∑ i ∈ A, f i p
  let a : ℝ := A.card
  let n : ℝ := P.card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hn0 : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ P.card from hp)
  have H : a * (n/8) ≤ ∑ p ∈ P, (g p).re := by
    unfold g
    simp_rw [Complex.re_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, n/8 := by simp [a, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => (big i hi).le
  have lower : (a * (n/8))^2 ≤ n * ∑ p ∈ V, ‖g p‖^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun p => (g p).re)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    refine (pow_le_pow_left₀ (mul_nonneg ha (by linarith : 0 ≤ n/8)) H 2).trans (hcs.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (sum_le_sum (s := P) (g := fun p => ‖g p‖^2) (fun p _ => by
      nlinarith [Complex.sq_norm_sub_sq_re (g p), sq_nonneg (g p).im])).trans
        (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => sq_nonneg _))
  have iden (z : ℂ) : (z * star z).re = ‖z‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  have upper : (∑ p ∈ V, ‖g p‖^2) ≤ a * ((V.card:ℝ) + a * (n/128)) := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ A, ∑ p ∈ V, (f i p * star (f j p)).re := by
        simp_rw [← iden, g, star_sum, sum_mul, mul_sum, Complex.re_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ _i ∈ A, ((V.card:ℝ) + a * (n/128)) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ j ∈ A, ((if j = i then (V.card:ℝ) else 0) + n/128) := by
            apply sum_le_sum
            intro j hj
            split_ifs with h
            · subst j
              simp_rw [iden]
              have bound : ∑ p ∈ V, ‖f i p‖^2 ≤ ∑ _p ∈ V, (1:ℝ) :=
                sum_le_sum fun p h => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hn i hi p h) 2
              simp at bound
              linarith
            · simpa using off i hi j hj (Ne.symm h)
          _ = _ := by rw [sum_add_distrib]; simp [hi, nsmul_eq_mul, a]
      _ = _ := by simp [nsmul_eq_mul, a]; ring
  have hh := lower.trans (mul_le_mul_of_nonneg_left upper (by linarith))
  change a ≤ 128 * (V.card:ℝ)
  by_cases e : a = 0
  · rw [e]; positivity
  have pos := lt_of_le_of_ne ha (Ne.symm e)
  have le : n * a * (n * a) ≤ n * a * (128 * (V.card:ℝ)) := by linarith only [hh]
  exact (le_mul_of_one_le_left ha hn0).trans ((mul_le_mul_iff_right₀ (mul_pos (by linarith : 0 < n) pos)).mp le)

/- Match the prime cutoff exactly by continuity and keep the smoothness cutoff below exp u by a fixed power. -/
lemma adjust (h : H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ w : ℝ, 1 ≤ w ∧ w+5 ≤ (1+ε)*a ∧ ∃ c : ℝ, c < 1 ∧ ∀ᶠ u : ℝ in atTop,
    let B := a * u ^ 2 / log u
    let P := (Nat.primesLE ⌊exp B⌋₊).filter
      (fun p : ℕ => ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ exp (c*u))
    exp (B - (w+1)*u) ≤ (P.card : ℝ) := by
  let A := max 1 (12/ε)
  have hA : 1 ≤ A := le_max_left _ _
  obtain ⟨a,ha,supply⟩ := h (ε/4) (by linarith) (A+1/2) (by linarith)
  let d := a-1/2
  have dp : 0 < d := by dsimp [d]; linarith
  have da : d < a := by dsimp [d]; linarith
  have ap : 0 < a := by linarith
  let c := √(d/a)
  have cp : 0 < c := by dsimp [c]; positivity
  have sq : c^2 = d/a := Real.sq_sqrt (by positivity)
  have cl : c < 1 := by nlinarith [(div_lt_one ap).mpr da]
  let w := (1+ε/4)*a
  have wd : 1 ≤ w := by dsimp [w]; nlinarith
  have big : 12 ≤ ε*d := by
    have hg : 12/ε ≤ d := (le_max_right _ _).trans (by change A ≤ d; dsimp [d]; linarith)
    simpa [mul_comm] using (div_le_iff₀ hε).mp hg
  have bound : w+5 ≤ (1+ε)*d := by
    have hd : a ≤ 2*d := by dsimp [d]; linarith
    dsimp [w]
    linarith [mul_le_mul_of_nonneg_left hd hε.le,show a = d+1/2 by dsimp [d]; ring]
  refine ⟨d,by dsimp [d]; linarith,w,wd,bound,c,cl,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp supply
  let t := max 2 m
  have t1 : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let F := fun v : ℝ => a * v ^ 2 / log v
  filter_upwards [eventually_ge_atTop (t/c), eventually_ge_atTop (F t/d)] with u hu hU
  have lt : t ≤ c*u := by simpa [mul_comm] using (div_le_iff₀ cp).mp hu
  have up : 0 < u := (div_pos (by linarith : 0 < t) cp).trans_le hu
  have cu : c*u ≤ u := mul_le_of_le_one_left up.le cl.le
  have pp : 1 < c*u := t1.trans_le lt
  have lp := log_pos (pp.trans_le cu)
  let B := d*u^2/log u
  have left : F t ≤ B := by
    have lo : F t ≤ u*d := (div_le_iff₀ dp).mp hU
    have logu := Real.log_le_sub_one_of_pos up
    have hv := mul_le_mul_of_nonneg_left (show log u ≤ u by linarith) (mul_pos up dp).le
    exact lo.trans ((le_div_iff₀ lp).mpr (by linarith only [hv]))
  have right : B ≤ F (c*u) := by
    have eq : a*(c*u)^2 = d*u^2 := by rw [mul_pow,sq]; field_simp
    dsimp [F,B]
    rw [eq]
    exact div_le_div_of_nonneg_left (by positivity) (log_pos pp) (log_le_log (by positivity) cu)
  have hc : ContinuousOn F (Set.Icc t (c*u)) := by
    have hpos : ∀ v ∈ Set.Icc t (c*u), 1 < v := fun _ h' => t1.trans_le h'.1
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
      (continuousOn_id.log fun v h' => ne_of_gt (lt_trans zero_lt_one (hpos v h')))
      (fun v h' => (log_pos (hpos v h')).ne')
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc lt hc (show B ∈ Set.Icc (F t) (F (c*u)) from ⟨left,right⟩)
  have hcount := hm v ((le_max_right _ _).trans hv.1)
  change a*v^2/log v = B at eq
  dsimp only at hcount
  rw [eq] at hcount
  dsimp only
  refine le_trans ?_ (le_trans hcount ?_)
  · apply exp_le_exp.mpr
    have vu := hv.2.trans cu
    change B - (w+1)*u ≤ B - w*v
    nlinarith
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨mem,cond⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem, fun q hq hd => (cond q hq hd).trans (exp_le_exp.mpr hv.2)⟩

/- Lift the two characters to the product modulus. This also handles the primes dividing the levels. -/
lemma correlation (h : H2) :
  ∀ᶠ b : ℝ in atTop,
    let V := (Nat.primesLE ⌊exp b⌋₊).filter (fun p : ℕ => exp b / 2 < (p:ℝ))
    ∀ d e : ℕ, 0 < d → 0 < e → log d ≤ exp (b/100) → log e ≤ exp (b/100) →
    ∀ (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨d,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ ⟨e,ψ⟩ →
      ∑ p ∈ V, (χ p * star (ψ p)).re ≤ exp (3*b/4) := by
  filter_upwards [h] with b hb
  intro V d e hd he ld le χ ψ hχ hψ ne
  let _ : NeZero (d*e) := ⟨(Nat.mul_pos hd he).ne'⟩
  let l := Nat.dvd_mul_right d e
  let r := Nat.dvd_mul_left e d
  let ξ := changeLevel l χ * (changeLevel r ψ)⁻¹
  have hn : ξ ≠ 1 := by
    intro eq
    have same : changeLevel l χ = changeLevel r ψ := mul_inv_eq_one.mp eq
    have de : d = e := by
      have u := congrArg (fun f : DirichletCharacter ℂ (d*e) => f.conductor) same
      rwa [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).mp hχ,
        (isPrimitive_def _).mp hψ] at u
    subst e
    have heq : χ = ψ := changeLevel_injective l same
    subst ψ
    exact ne rfl
  have hlog : log ((d*e:ℕ):ℝ) ≤ 2 * exp (b/100) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) (hb (d*e) (Nat.mul_pos hd he) hlog ξ hn)
  apply sum_congr rfl
  intro p _
  apply congrArg Complex.re
  by_cases cop : p.Coprime (d*e)
  · have h1 : changeLevel l χ p = χ p := by
      simpa using changeLevel_eq_cast_of_dvd' χ l (Nat.isCoprime_iff_coprime.mpr cop)
    have h2 : changeLevel r ψ p = ψ p := by
      simpa using changeLevel_eq_cast_of_dvd' ψ r (Nat.isCoprime_iff_coprime.mpr cop)
    unfold ξ
    rw [MulChar.mul_apply,← MulChar.star_apply',h1,h2]
  · rw [MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime ..).mp cop)]
    rw [Nat.coprime_mul_iff_right] at cop
    by_cases hp : p.Coprime d
    · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime ..).mp (fun h' => cop ⟨hp,h'⟩)),star_zero,mul_zero]
    · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime ..).mp hp),zero_mul]

/- All candidate primitive characters have bounded conductor. -/
lemma catalogue (X : ℝ) :
    ∃ A : Finset (Σ m : ℕ, DirichletCharacter ℂ m),
    ∀ (d : ℕ) (χ : DirichletCharacter ℂ d), 0 < d → log d ≤ X →
      (⟨d,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∈ A := by
  classical
  let F (d : ℕ) : Finset (Σ m : ℕ, DirichletCharacter ℂ m) :=
    if h : d = 0 then ∅ else
      letI : NeZero d := ⟨h⟩
      univ.image (fun χ : DirichletCharacter ℂ d => ⟨d,χ⟩)
  refine ⟨(Icc 1 ⌊exp X⌋₊).biUnion F, ?_⟩
  intro d χ hd h
  refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd, Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp h)⟩, ?_⟩
  unfold F
  rw [dif_neg hd.ne']
  exact mem_image.mpr ⟨χ, mem_univ _, rfl⟩

/- Select auxiliary primes before the modulus is known. Each exceptional character of that modulus has a unique representative in the catalogue. -/
lemma auxiliary {P V : Finset ℕ} (sub : P ⊆ V) {X : ℝ} (hX : 0 ≤ X)
    (k : ℕ) (hsize : 8 * k < P.card)
    (budget : 128 * (V.card:ℝ) ≤ exp ((k:ℝ)/8 - 2))
    (corr : ∀ d e : ℕ, 0 < d → 0 < e → log d ≤ X → log e ≤ X →
      ∀ (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨d,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ ⟨e,ψ⟩ →
      ∑ p ∈ V, (χ p * star (ψ p)).re ≤ (P.card:ℝ)/128) :
    ∃ Q ⊆ V, Q.card = k ∧
    ∀ m : ℕ, [NeZero m] → log m ≤ X → (∀ p ∈ P ∪ Q, p.Coprime m) →
      ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ m)).erase 1).filter
        (fun χ => (P.card:ℝ)/8 < ∑ p ∈ P, (χ p).re),
        ∏ p ∈ Q, ‖1 + χ p‖ / 2 < 1/2 := by
  classical
  obtain ⟨F, hF⟩ := catalogue X
  let val (i : Σ m : ℕ, DirichletCharacter ℂ m) (p : ℕ) : ℂ := i.2 p
  let A := F.filter fun i => 0 < i.1 ∧ log i.1 ≤ X ∧ i.2.IsPrimitive ∧ i.2 ≠ 1 ∧
    (P.card:ℝ)/8 < ∑ p ∈ P, (val i p).re
  have hn : ∀ i ∈ A, ∀ p ∈ V, ‖val i p‖ ≤ 1 := fun i _ p _ => i.2.norm_le_one p
  have hA : (A.card:ℝ) ≤ 128 * V.card := by
    refine few_large A val P V sub (by omega) (fun i hi => (mem_filter.mp hi).2.2.2.2.2) hn ?_
    intro i hi j hj ne
    obtain ⟨-,hd,hb,hχ,-⟩ := mem_filter.mp hi
    obtain ⟨-,he,hc,hψ,-⟩ := mem_filter.mp hj
    exact corr _ _ hd he hb hc i.2 j.2 hχ hψ ne
  have good (i) (hi : i ∈ A) : ∑ p ∈ V, ‖1 + val i p‖ / 2 ≤ 3/4 * (V.card:ℝ) := by
    obtain ⟨-,hd,hb,hχ,hne,-⟩ := mem_filter.mp hi
    have ne : i ≠ (⟨1,1⟩ : Σ d : ℕ, DirichletCharacter ℂ d) := by
      intro eq
      subst i
      exact hne rfl
    have c := corr _ 1 hd (by decide) hb (by simpa using hX) i.2 1 hχ isPrimitive_one_level_one ne
    have e1 (p : ℕ) : (1 : DirichletCharacter ℂ 1) p = 1 := by
      rw [Subsingleton.elim (p:ZMod 1) 1, map_one]
    simp_rw [e1, star_one, mul_one] at c
    apply contraction i.2
    have hsub : (P.card:ℝ) ≤ V.card := by exact_mod_cast card_le_card sub
    linarith [Nat.cast_nonneg (α := ℝ) P.card]
  let b := fun i p => ‖1 + val i p‖ / 2
  obtain ⟨Q,hQ,hk,hm⟩ := select_weight A V b (fun i p => by dsimp [b]; positivity)
    (fun _ => 1) (fun _ => by norm_num) k (hsize.trans_le (card_le_card sub)) good
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hm
  refine ⟨Q,hQ,hk,?_⟩
  intro m inst hlog hcop
  let E := ((univ : Finset (DirichletCharacter ℂ m)).erase 1).filter
    (fun χ => (P.card:ℝ)/8 < ∑ p ∈ P, (χ p).re)
  let lift (χ : DirichletCharacter ℂ m) : Σ d : ℕ, DirichletCharacter ℂ d :=
    ⟨χ.conductor,χ.primitiveCharacter⟩
  have incl : E.image lift ⊆ A := by
    intro i hi
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hi
    obtain ⟨hn1,large⟩ := mem_filter.mp hχ
    have pos := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have le : log χ.conductor ≤ X :=
      (Real.log_le_log (by positivity) (show (χ.conductor:ℝ) ≤ m by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level)).trans hlog
    refine mem_filter.mpr ⟨hF _ _ pos le,pos,le,χ.primitiveCharacter_isPrimitive,?_,?_⟩
    · intro eq
      apply (mem_erase.mp hn1).1
      exact χ.changeLevel_primitiveCharacter.symm.trans
        ((congrArg (changeLevel χ.conductor_dvd_level) eq).trans (changeLevel_one _))
    · apply lt_of_lt_of_eq large
      exact sum_congr rfl fun p hp => congrArg Complex.re
        (prim_eval χ (hcop p (mem_union_left _ hp))).symm
  calc
    _ = ∑ i ∈ E.image lift, ∏ p ∈ Q, b i p := by
      rw [sum_image (show Set.InjOn lift (↑E) from prim_inj.injOn)]
      apply sum_congr rfl
      intro χ _
      apply prod_congr rfl
      intro p hp
      dsimp [b,val,lift]
      rw [prim_eval χ (hcop p (mem_union_right _ hp))]
    _ ≤ ∑ i ∈ A, ∏ p ∈ Q, b i p := sum_le_sum_of_subset_of_nonneg incl
      (fun i _ _ => prod_nonneg fun p _ => by dsimp [b]; positivity)
    _ < _ := hm.trans_lt (decays (Nat.cast_nonneg _) (hA.trans budget))

/- The union suffices even if the two reserves overlap. -/
lemma reserve {P Q : Finset ℕ} (r : ℕ) (hsize : 8 * r < P.card)
    {m : ℕ} [NeZero m] (budget : (m:ℝ) ≤ exp ((r:ℝ)/8 - 2))
    (exc : ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ m)).erase 1).filter
        (fun χ => (P.card:ℝ)/8 < ∑ p ∈ P, (χ p).re),
        ∏ p ∈ Q, ‖1 + χ p‖ / 2 < 1/2) :
    ∃ R ⊆ P ∪ Q, R.card ≤ r + Q.card ∧
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
        ∏ p ∈ R, ‖1 + χ p‖ / 2 < 1 := by
  classical
  let D := (univ : Finset (DirichletCharacter ℂ m)).erase 1
  let bad (χ : DirichletCharacter ℂ m) := (P.card:ℝ)/8 < ∑ p ∈ P, (χ p).re
  let G := D.filter (fun χ => ¬ bad χ)
  let b (χ : DirichletCharacter ℂ m) (p : ℕ) := ‖1 + χ p‖ / 2
  have pos : ∀ χ p, 0 ≤ b χ p := fun χ p => by dsimp [b]; positivity
  have one (χ) (p : ℕ) : b χ p ≤ 1 := by
    dsimp [b]
    linarith [norm_add_le (1:ℂ) (χ p), norm_one (α := ℂ), χ.norm_le_one p]
  have bound (χ) (hχ : χ ∈ G) : ∑ p ∈ P, b χ p ≤ 3/4 * (P.card:ℝ) :=
    contraction χ P (le_of_not_gt (mem_filter.mp hχ).2)
  obtain ⟨S,hS,hs,hb⟩ := select_weight G P b pos (fun _ => 1) (fun _ => by norm_num) r hsize bound
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hb
  have small : (G.card:ℝ) ≤ m := by
    have hc : G.card ≤ m := by
      apply (card_le_univ G).trans
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le m
    exact_mod_cast hc
  refine ⟨S ∪ Q, union_subset_union hS Subset.rfl, (card_union_le _ _).trans (by rw [hs]), ?_⟩
  have red (T : Finset ℕ) (hT : T ⊆ S ∪ Q) (A : Finset (DirichletCharacter ℂ m)) :
      ∑ χ ∈ A, ∏ p ∈ S ∪ Q, b χ p ≤ ∑ χ ∈ A, ∏ p ∈ T, b χ p :=
    sum_le_sum fun χ _ => prod_le_prod_of_subset_of_le_one hT (fun p _ => pos χ p) (fun p _ _ => one χ p)
  change ∑ χ ∈ D, ∏ p ∈ S ∪ Q, b χ p < 1
  rw [← sum_filter_add_sum_filter_not D bad]
  have hbad := (red Q subset_union_right (D.filter bad)).trans_lt exc
  have hgood := (red S subset_union_left G).trans_lt
    (hb.trans_lt (decays (Nat.cast_nonneg _) (small.trans budget)))
  exact (add_lt_add hbad hgood).trans_eq (by norm_num)

/- All primes in the interval are odd and the ratio of two of them is less than two. -/
lemma dyadic {Y : ℝ} (hY : 4 < Y) (V : Finset ℕ)
    (v : ∀ p ∈ V, p.Prime ∧ Y/2 < (p:ℝ) ∧ (p:ℝ) ≤ Y)
    (p : ℕ) (hp : p ∈ V) (q : ℕ) (hq : q ∈ V) : p.Coprime (q-1) := by
  obtain ⟨pp,pl,-⟩ := v p hp
  obtain ⟨pq,ql,qu⟩ := v q hq
  have p2 : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  have q2 : 2 < q := by exact_mod_cast (show (2:ℝ) < q by linarith)
  have lt : q < 2*p := by exact_mod_cast (show (q:ℝ) < 2*p by linarith)
  apply pp.coprime_iff_not_dvd.mpr
  intro hd
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : q-1 ≠ 0) hd (by omega)
  have := pp.eq_two_or_odd
  have := pq.eq_two_or_odd
  omega
private theorem lcm_log_bound {P : Finset ℕ} (w : ℕ → ℕ) {b z : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z)
    (h : ∀ p ∈ P, 0 < w p ∧ (w p : ℝ) ≤ b ∧ ∀ q ∈ (w p).primeFactors, (q : ℝ) ≤ z) :
    log ((P.lcm w : ℕ) : ℝ) ≤ z * log b := by
  classical
  by_cases he : P.Nonempty
  · let M := P.lcm w
    have hn (p : ℕ) (hp : p ∈ P) : w p ≠ 0 := (h p hp).1.ne'
    have hM : M ≠ 0 := lcm_ne_zero_iff.mpr hn
    have power {q : ℕ} (hq : q ∈ M.primeFactors) :
        (q : ℝ) ≤ z ∧ ((q ^ M.factorization q : ℕ) : ℝ) ≤ b := by
      obtain ⟨p, hp, hv⟩ := Finset.sup_mem_of_nonempty (f := fun a => (w a).factorization q) he
      have eqn : (w p).factorization q = M.factorization q := hv.trans (Finset.factorization_lcm hn q).symm
      have hqv : (w p).factorization q ≠ 0 := by
        rw [eqn]
        exact Finsupp.mem_support_iff.mp (by simpa using hq)
      have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        Nat.dvd_of_factorization_pos hqv, hn p hp⟩
      refine ⟨(h p hp).2.2 q hmem, ?_⟩
      rw [← eqn]
      exact (show ((q ^ (w p).factorization q : ℕ) : ℝ) ≤ w p by
        exact_mod_cast Nat.le_of_dvd (h p hp).1 (Nat.ordProj_dvd (w p) q)).trans (h p hp).2.1
    have hsub : M.primeFactors ⊆ Icc 1 ⌊z⌋₊ := by
      intro q hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos, (Nat.le_floor_iff hz).mpr (power hq).1⟩
    have hcard : (M.primeFactors.card : ℝ) ≤ z := by
      apply le_trans _ (Nat.floor_le hz)
      exact_mod_cast (show M.primeFactors.card ≤ ⌊z⌋₊ by simpa [Nat.card_Icc] using card_le_card hsub)
    have hprod := Nat.prod_factorization_pow_eq_self hM
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    change log (M : ℝ) ≤ _
    nth_rw 1 [← hprod]
    rw [Nat.cast_prod, Real.log_prod (fun q hq => by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    calc
      _ ≤ ∑ _q ∈ M.primeFactors, log b := sum_le_sum fun q hq =>
        Real.log_le_log (by exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (power hq).2
      _ = (M.primeFactors.card : ℝ) * log b := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hb)
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp [mul_nonneg hz (Real.log_nonneg hb)]

theorem choose_lower {N k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 < B)
    (supply : (k : ℝ) * (1 + B ^ (1 / (k : ℝ))) ≤ N) : B ≤ (N.choose k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let z := B ^ (1 / (k : ℝ))
  have hz : 0 < z := Real.rpow_pos_of_pos hB _
  have supply' : (k : ℝ) * (1 + z) ≤ N := supply
  have hkN' : (k : ℝ) ≤ N := by nlinarith [mul_pos hk' hz]
  have hkN : k ≤ N + 1 := by exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) + 1 by linarith)
  have hroom : (k : ℝ) * z ≤ ((N + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkN, Nat.cast_add, Nat.cast_one]
    linarith
  have hfact : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
  have hzp : z ^ k = B := by
    rw [← Real.rpow_natCast z, ← Real.rpow_mul hB.le]
    rw [show (1 / (k : ℝ)) * (k : ℝ) = 1 by field_simp, Real.rpow_one]
  calc
    B = z ^ k := hzp.symm
    _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k / k.factorial := by
      apply (le_div_iff₀ (by exact_mod_cast k.factorial_pos)).mpr
      calc
        _ ≤ z ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hfact (by positivity)
        _ = ((k : ℝ) * z) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hroom k
    _ ≤ _ := by exact_mod_cast (Nat.pow_le_choose (α := ℝ) k N)

/- Recovering the free subset from the completed product avoids any multiplicity loss. -/
lemma count_completed {C : ℕ → Prop}
    (core : ∀ {S : Finset ℕ} {M : ℕ}, 1 < S.card → (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, p - 1 ∣ M) → (∏ p ∈ S, p) ≡ 1 [MOD M] → C (∏ p ∈ S, p))
    {m : ℕ} [NeZero m] {x B : ℝ} (hb : 0 ≤ B)
    (P R : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (budget : ((n:ℝ) + R.card) * B ≤ log x) (hx : 0 < x)
    (props : ∀ p ∈ P ∪ R, p.Prime ∧ p.Coprime m ∧ p-1 ∣ m ∧ (p:ℝ) ≤ exp B)
    (mass : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
      ∏ p ∈ R, ‖1 + χ p‖ / 2 < 1) :
    (P \ R).card.choose n ≤ {N : ℕ | C N ∧ (N:ℝ) ≤ x}.ncard := by
  classical
  let good := {N : ℕ | C N ∧ (N:ℝ) ≤ x}
  have fin : good.Finite := (Set.finite_Iic ⌊x⌋₊).subset fun N hN => Nat.le_floor hN.2
  let recover (N : ℕ) := N.primeFactors \ R
  have cover : (↑((P \ R).powersetCard n) : Set (Finset ℕ)) ⊆ recover '' good := by
    intro S hS
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
    have sP : S ⊆ P := sub.trans sdiff_subset
    have hc : (∏ p ∈ S, p).Coprime m :=
      Nat.Coprime.prod_left (fun p hp => (props p (mem_union_left _ (sP hp))).2.1)
    obtain ⟨T,hT,eq⟩ := cover_units R
      (fun p hp => (ZMod.isUnit_iff_coprime p m).mpr (props p (mem_union_right _ hp)).2.1)
      mass _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)
    have dis : Disjoint S T := disjoint_left.mpr (fun p hp h => (mem_sdiff.mp (sub hp)).2 (hT h))
    have union : S ∪ T ⊆ P ∪ R := union_subset_union sP hT
    have prime (p : ℕ) (hp : p ∈ S ∪ T) := (props p (union hp)).1
    have modone : (∏ p ∈ S ∪ T, p) ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, prod_union dis, Nat.cast_mul, Nat.cast_one]
      exact eq
    have cs : (S ∪ T).card = n + T.card := by rw [card_union_of_disjoint dis, card]
    refine ⟨∏ p ∈ S ∪ T, p, ⟨core (by omega) prime
      (fun p hp => (props p (union hp)).2.2.1) modone, ?_⟩, ?_⟩
    · rw [Nat.cast_prod]
      calc
        _ ≤ ∏ _p ∈ S ∪ T, exp B := prod_le_prod (fun _ _ => by positivity)
          (fun p hp => (props p (union hp)).2.2.2)
        _ = exp (((S ∪ T).card:ℝ) * B) := by rw [prod_const, Real.exp_nat_mul]
        _ ≤ x := by
          apply le_trans _ (exp_log hx).le
          apply exp_le_exp.mpr
          apply le_trans _ budget
          exact mul_le_mul_of_nonneg_right (by rw [cs, Nat.cast_add]; exact add_le_add_right (Nat.cast_le.mpr (card_le_card hT)) _) hb
    · unfold recover
      rw [Nat.primeFactors_prod prime]
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right (fun h' => h.2 (hT h')),
        fun h => ⟨Or.inl h, (mem_sdiff.mp (sub h)).2⟩⟩
  have H := (Set.ncard_le_ncard cover (fin.image recover)).trans (Set.ncard_image_le (f := recover) fin)
  simpa only [Set.ncard_coe_finset, card_powersetCard] using H

/- Take the lcm of the smooth predecessors times the product of the auxiliary predecessors. -/
lemma make_mod {V P Q : Finset ℕ} {Y B z : ℝ} (hY : 4 < Y) (hB : Y ≤ exp B)
    (hz : 0 ≤ z)
    (v : ∀ p ∈ V, p.Prime ∧ Y/2 < (p:ℝ) ∧ (p:ℝ) ≤ Y)
    (hP : P ⊆ V) (hQ : Q ⊆ V)
    (smooth : ∀ p ∈ P, ∀ q : ℕ, q ∈ (p-1).primeFactors → (q:ℝ) ≤ z) :
    ∃ m : ℕ, m ≠ 0 ∧ log m ≤ (z + Q.card) * B ∧
      ∀ p ∈ P ∪ Q, p.Coprime m ∧ p-1 ∣ m := by
  let w (p : ℕ) := p-1
  let L := P.lcm w
  let D := Q.prod w
  have wp (p : ℕ) (h : p ∈ V) : 0 < w p := Nat.sub_pos_of_lt (v p h).1.one_lt
  have wb (p : ℕ) (h : p ∈ V) : (w p:ℝ) ≤ exp B :=
    (Nat.cast_le.mpr (Nat.sub_le p 1)).trans ((v p h).2.2.trans hB)
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun p hp => (wp p (hP hp)).ne'
  have hD : D ≠ 0 := (Finset.prod_pos fun p hp => wp p (hQ hp)).ne'
  refine ⟨L * D, mul_ne_zero hL hD, ?_, ?_⟩
  · rw [Nat.cast_mul, log_mul (by exact_mod_cast hL) (by exact_mod_cast hD), add_mul]
    apply add_le_add
    · have hl := lcm_log_bound (P := P) w (show 1 ≤ exp B by linarith) hz (fun p hp =>
        ⟨wp p (hP hp), wb p (hP hp), smooth p hp⟩)
      rwa [log_exp] at hl
    · apply (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hD)).mpr
      unfold D
      rw [Nat.cast_prod, exp_nat_mul, ← prod_const]
      exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => wb p (hQ hp)
  · intro p hp
    have cp := dyadic hY V v p (union_subset hP hQ hp)
    constructor
    · exact Nat.Coprime.mul_right
        ((Nat.Coprime.prod_right (fun q hq => cp q (hP hq))).of_dvd_right (P.lcm_dvd_prod w))
        (Nat.Coprime.prod_right fun q hq => cp q (hQ hq))
    · rcases mem_union.mp hp with h | h
      · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (f := w) h) _
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem w h) _

/- Finite transfer from prime counts and character estimates. -/
set_option maxHeartbeats 800000 in
lemma reduce_count {C : ℕ → Prop}
    (core : ∀ {S : Finset ℕ} {M : ℕ}, 1 < S.card → (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, p - 1 ∣ M) → (∏ p ∈ S, p) ≡ 1 [MOD M] → C (∏ p ∈ S, p))
    {Y B z x : ℝ} (hY : 4 < Y) (hB : Y ≤ exp B) (hb : 0 ≤ B)
    (hx : 0 < x) (hz : 0 ≤ z)
    (P V : Finset ℕ) (v : ∀ p ∈ V, p.Prime ∧ Y/2 < (p:ℝ) ∧ (p:ℝ) ≤ Y)
    (sub : P ⊆ V)
    (smooth : ∀ p ∈ P, ∀ q : ℕ, q ∈ (p-1).primeFactors → (q:ℝ) ≤ z)
    {X : ℝ} (hX : 0 ≤ X) (k r n : ℕ)
    (hk : 8 * k < P.card) (hr : 8 * r < P.card) (hn : 2 ≤ n)
    (auxcost : 128 * (V.card:ℝ) ≤ exp ((k:ℝ)/8 - 2))
    (modcost : (z + k) * B ≤ (r:ℝ)/8 - 2) (cap : (z + k) * B ≤ X)
    (cost : ((n:ℝ) + ((r:ℝ)+k)) * B ≤ log x)
    (corr : ∀ d e : ℕ, 0 < d → 0 < e → log d ≤ X → log e ≤ X →
      ∀ (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨d,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ ⟨e,ψ⟩ →
      ∑ p ∈ V, (χ p * star (ψ p)).re ≤ (P.card:ℝ)/128)
    {W : ℝ} (hw : 0 < W)
    (supply : (n:ℝ)*(1 + W^(1/(n:ℝ))) + ((r:ℝ)+k) ≤ P.card) :
    W ≤ ({N : ℕ | C N ∧ (N:ℝ) ≤ x}.ncard:ℝ) := by
  classical
  obtain ⟨Q,hQ,qk,good⟩ := auxiliary sub hX k hk auxcost corr
  obtain ⟨m,hm,ml,mc⟩ := make_mod hY hB hz v sub hQ smooth
  rw [qk] at ml
  let _ : NeZero m := ⟨hm⟩
  have bound : (m:ℝ) ≤ exp ((r:ℝ)/8 - 2) :=
    (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hm)).mp (ml.trans modcost)
  obtain ⟨R,subR,rc,mass⟩ := reserve r hr bound (good m (ml.trans cap) (fun p h => (mc p h).1))
  rw [qk] at rc
  have sz : (R.card:ℝ) ≤ (r:ℝ) + k := by exact_mod_cast rc
  have counted := count_completed (C := C) core hb P R n hn
    ((mul_le_mul_of_nonneg_right (add_le_add_right sz _) hb).trans cost) hx (by
      intro p hp
      have pq := union_subset (show P ⊆ P ∪ Q from subset_union_left) subR hp
      obtain ⟨ppr,-,ple⟩ := v p (union_subset sub hQ pq)
      exact ⟨ppr,(mc p pq).1,(mc p pq).2,ple.trans hB⟩) mass
  have rest : (P.card:ℝ) ≤ (P \ R).card + (R.card:ℝ) := by
    exact_mod_cast (show P.card ≤ (P \ R).card + R.card by
      have h := card_sdiff_add_card_inter P R
      have h' : (P ∩ R).card ≤ R.card := card_le_card inter_subset_right
      omega)
  exact (choose_lower (N := (P \ R).card) (show 0 < n by omega) hw (by linarith only [rest,supply,sz])).trans
    (by exact_mod_cast counted)

/- Group the primes by half-unit intervals in the logarithm, then take a largest class. -/
lemma find_window {P : Finset ℕ} {B u D : ℝ} (hb : 0 ≤ B)
    (bins : 2*B+1 ≤ exp u)
    (pr : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ exp B)
    (many : exp (D+u) ≤ P.card) :
    ∃ b : ℝ, D ≤ b ∧ b ≤ B ∧ ∃ S ⊆ P, exp D ≤ S.card ∧
      ∀ p ∈ S, exp b / 2 < (p:ℝ) ∧ (p:ℝ) ≤ exp b := by
  classical
  let f (p : ℕ) := ⌊2*(B-log p)⌋₊
  let I := range (⌊2*B⌋₊+1)
  let T (i : ℕ) := P.filter (fun p => f p = i)
  have hi (p) (hp : p ∈ P) : f p ∈ I := by
    have l : 0 ≤ log p := log_nonneg (by exact_mod_cast (pr p hp).1.pos)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith)))
  have cover : P ⊆ I.biUnion T :=
    fun p hp => mem_biUnion.mpr ⟨f p,hi p hp,mem_filter.mpr ⟨hp,rfl⟩⟩
  have cap : (I.card:ℝ) ≤ exp u := by
    dsimp [I]
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*B by positivity)]
  have sum : ∑ _i ∈ I, exp D ≤ ∑ i ∈ I, ((T i).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum]
    apply (mul_le_mul_of_nonneg_right cap (exp_pos D).le).trans
    rw [← exp_add,add_comm]
    exact many.trans (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le))
  obtain ⟨i,hiI,hiT⟩ := exists_le_of_sum_le (show I.Nonempty by simp [I]) sum
  let b := B - (i:ℝ)/2
  have h2 : exp (1/2) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    apply (exp_le_exp.mpr (show 1/2 ≤ log 2 by linarith)).trans
    exact (exp_log (by norm_num : (0:ℝ) < 2)).le
  have prop (p) (hp : p ∈ T i) : exp b / 2 < (p:ℝ) ∧ (p:ℝ) ≤ exp b := by
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    have ph := pr p hp
    have pp : (0:ℝ) < p := by exact_mod_cast ph.1.pos
    have pl := (log_le_iff_le_exp pp).mpr ph.2
    have lo := Nat.floor_le (show 0 ≤ 2*(B-log p) by linarith)
    have up := Nat.lt_floor_add_one (2*(B-log p))
    unfold f at eq
    rw [eq] at lo up
    dsimp [b]
    refine ⟨(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_, (log_le_iff_le_exp pp).mp (by linarith)⟩
    calc
      _ < exp (log p + 1/2) := exp_lt_exp.mpr (by linarith)
      _ ≤ _ := by rw [exp_add,exp_log pp]; exact mul_le_mul_of_nonneg_left h2 pp.le
  refine ⟨b,?_,by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) i],T i,filter_subset _ _,hiT,prop⟩
  have incl : T i ⊆ Icc 1 ⌊exp b⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(pr p (mem_filter.mp hp).1).1.pos, Nat.le_floor (prop p hp).2⟩
  have cc : (T i).card ≤ ⌊exp b⌋₊ := by simpa [Nat.card_Icc] using card_le_card incl
  exact exp_le_exp.mp (hiT.trans ((Nat.cast_le.mpr cc).trans (Nat.floor_le (exp_pos b).le)))

/- Allow u^4 auxiliary primes and t/u^4 more reserve primes, rounding down. -/
set_option maxHeartbeats 800000 in
lemma parameters {B u t : ℝ} (hu : 100 ≤ u) (ht : u^12 ≤ t)
    (hl : 1 ≤ B) (hb : B ≤ u^2) :
    let z := t/u^8
    ∃ k r n : ℕ, 2 ≤ n ∧ (k:ℝ) ≤ t ∧ (r:ℝ) ≤ t ∧
      128 + B ≤ (k:ℝ)/8 - 2 ∧
      (z+k)*B ≤ (r:ℝ)/8 - 2 ∧
      ((n:ℝ) + ((r:ℝ)+k)) * B ≤ t ∧ t - t/u ≤ (n:ℝ)*B := by
  let z := t/u^8
  let k := ⌊u^4⌋₊
  let r := ⌊z*u^4⌋₊
  let m := ⌊t/B⌋₊
  have up : 0 < u := by linarith
  have tp : 0 < t := (pow_pos up _).trans_le ht
  have bp : 0 < B := by linarith
  have u1 : 1 ≤ u := by linarith
  have u2 : 100 ≤ u^2 := by nlinarith
  have u4 : 100*u^2 ≤ u^4 := by nlinarith [mul_le_mul_of_nonneg_right u2 (sq_nonneg u)]
  have zl : u^4 ≤ z := (le_div_iff₀ (by positivity : 0 < u^8)).mpr (by
    rw [← pow_add]; exact ht)
  have zp : 0 < z := (pow_pos up _).trans_le zl
  have hk : (k:ℝ) ≤ u^4 := Nat.floor_le (by positivity)
  have hr : (r:ℝ) ≤ z*u^4 := Nat.floor_le (by positivity)
  have kg : u^4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have rg : z*u^4 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have kz : (k:ℝ) ≤ z := hk.trans zl
  have kt : (k:ℝ) ≤ t := hk.trans ((pow_le_pow_right₀ u1 (by decide : 4 ≤ 12)).trans ht)
  have rt : (r:ℝ) ≤ t := by
    calc
      _ ≤ z*u^4 := hr
      _ ≤ z*u^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u1 (by decide)) zp.le
      _ = t := div_mul_cancel₀ _ (by positivity)
  have reserveBudget : (z+k)*B ≤ (r:ℝ)/8 - 2 := by
    calc
      _ ≤ 2*z*u^2 := mul_le_mul (by linarith) hb bp.le (by positivity)
      _ ≤ _ := by
        have h : 1 ≤ z := by linarith
        have h' : 1 ≤ z*u^2 := one_le_mul_of_one_le_of_one_le h (by linarith)
        linarith only [h',rg,mul_le_mul_of_nonneg_left u4 zp.le]
  have rpt : (r:ℝ) + k + 3 ≤ 3*(z*u^4) := by
    have h : z ≤ z*u^4 := le_mul_of_one_le_right zp.le (by linarith)
    linarith
  have budget : ((r:ℝ) + k + 3)*B ≤ t/u := by
    calc
      _ ≤ 3*(z*u^4)*u^2 := mul_le_mul rpt hb bp.le (by positivity)
      _ ≤ u*(z*u^4)*u^2 := by gcongr; linarith
      _ = t/u := by dsimp [z]; field_simp
  have tu : t/u ≤ t := div_le_self tp.le u1
  have mc : (m:ℝ)*B ≤ t := (le_div_iff₀ bp).mp (Nat.floor_le (by positivity))
  have ms : t < ((m:ℝ)+1)*B := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
  have room : r+k+2 ≤ m := by
    have h := (mul_lt_mul_iff_left₀ bp).mp ((budget.trans tu).trans_lt ms)
    exact_mod_cast (show (r:ℝ)+k+2 ≤ m by linarith)
  refine ⟨k,r,m-(r+k),by omega,kt,rt,by linarith,reserveBudget,?_⟩
  rw [Nat.cast_sub (by omega : r+k ≤ m),Nat.cast_add,sub_add_cancel]
  exact ⟨mc,by linarith only [ms,budget,bp]⟩

/- Absorb the cost of the reserve and the binomial coefficient into the allowed slack. -/
lemma entropy {a u t B ε w : ℝ} (hw : 1 ≤ w) (ha : 1 ≤ a) (hu : 100 ≤ u) (hl : a ≤ log u)
    (he : w+5 ≤ (1+ε)*a) (ht : t = exp u) (hB : B = a*u^2/log u)
    (big : (w+4)*u ≤ B)
    {n : ℕ} (hn : 2 ≤ n) (hi : (n:ℝ)*B ≤ t) (lo : t - t/u ≤ (n:ℝ)*B)
    {s : ℝ} (hs : s ≤ 2*t) :
    (n:ℝ) * (1 + (exp (t - (1+ε)*(t*log u/u)))^(1/(n:ℝ))) + s ≤
      exp (B - (w+2)*u) := by
  have hp : 0 < u := by linarith
  have ap : 0 < a := by linarith
  have tp : 0 < t := ht.symm ▸ exp_pos u
  have lp : 0 < log u := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 ≤ t*log u/u := by positivity
  have wp : 0 < w := by linarith
  have budget : (n:ℝ)*((w+4)*u) ≤ ((w+4)/a)*(t*log u/u) := by
    calc
      _ = ((w+4)/a)*(((n:ℝ)*B)*log u/u) := by rw [hB]; field_simp
      _ ≤ _ := by gcongr
  have le : (w+4)/a + 1/a ≤ 1+ε := by rw [← add_div,div_le_iff₀ ap]; linarith
  have ucost : t/u ≤ (1/a)*(t*log u/u) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl tp.le]
  have cost : t - (1+ε)*(t*log u/u) ≤ (n:ℝ)*(B-(w+4)*u) := by
    have h := mul_le_mul_of_nonneg_right le hA
    linarith only [h,lo,budget,ucost]
  have root : (exp (t - (1+ε)*(t*log u/u)))^(1/(n:ℝ)) ≤ exp (B-(w+4)*u) := by
    rw [rpow_def_of_pos (exp_pos _) _,log_exp,exp_le_exp,← div_eq_mul_one_div]
    apply (div_le_iff₀ np).mpr
    simpa only [mul_comm (B - (w+4)*u)] using cost
  have nt : (n:ℝ) ≤ t := (le_mul_of_one_le_right np.le (by nlinarith : 1 ≤ B)).trans hi
  let Z := exp (B-(w+4)*u)
  have hz : 1 ≤ Z := Real.one_le_exp (by linarith)
  calc
    _ ≤ t*(1+Z) + 2*t := add_le_add (mul_le_mul nt (add_le_add_right root _) (by positivity) tp.le) hs
    _ ≤ 4*(t*Z) := by nlinarith
    _ ≤ exp u * (t*Z) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp u]) (by nlinarith)
    _ = exp (B-(w+2)*u) := by
      dsimp [Z]
      rw [ht, ← exp_add, ← exp_add]
      congr 1
      ring

lemma small_log {d : ℝ} (hd : 0 < d) : ∀ᶠ u : ℝ in atTop, log u ≤ d*u := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hd, eventually_ge_atTop (1:ℝ)] with u h hu
  simpa [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hu), abs_of_nonneg (show 0 ≤ u by linarith)] using h

lemma large_scale {a c w : ℝ} (hw : 1 ≤ w) (ha : 1 ≤ a) (hc : c < 1) :
    ∀ᶠ u : ℝ in atTop,
    let B := a*u^2/log u
    100 ≤ u ∧ a ≤ log u ∧ u^12 ≤ exp u ∧ exp (c*u) ≤ exp u / u^8 ∧
      200*(w+4)*u ≤ B ∧ B ≤ u^2 := by
  have ap : 0 < a := by linarith
  have wp : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (100:ℝ),tendsto_log_atTop.eventually_ge_atTop a,
    small_log (by norm_num : (0:ℝ) < 1/12),small_log (by linarith : 0 < (1-c)/8),
    small_log (show 0 < a/(200*(w+4)) by positivity)] with u hu hl h1 h2 h3
  have hp : 0 < u := by linarith
  have lp : 0 < log u := by linarith
  refine ⟨hu,hl,?_,?_,?_,?_⟩
  · rw [← log_le_iff_le_exp (by positivity),log_pow]; push_cast; linarith
  · rw [le_div_iff₀ (by positivity),← log_le_iff_le_exp (by positivity),log_mul (by positivity)
      (by positivity),log_exp,log_pow]
    push_cast
    linarith
  · rw [le_div_iff₀ lp]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h3
    linarith only [mul_le_mul_of_nonneg_right h3 hp.le]
  · rw [div_le_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg u)]

lemma size_bounds {a u B D : ℝ} (ha : 1 ≤ a) (hu : 100 ≤ u)
    (hB : 200*(a+4)*u ≤ B) (d : D = B-(a+2)*u) :
    100*u ≤ D ∧ (a+4)*u ≤ B ∧ 8 * exp u < exp D ∧
    exp (3*B/4) ≤ exp D / 128 := by
  have h : 100*u ≤ D := by nlinarith
  refine ⟨h,by nlinarith,?_,?_⟩
  · calc
      _ ≤ exp 8 * exp u := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 8]) (exp_pos _).le
      _ < _ := by rw [← exp_add,exp_lt_exp]; linarith
  · apply (le_div_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
    calc
      _ ≤ exp (3*B/4) * exp 128 := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 128]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; nlinarith

lemma prime_window {b : ℝ} (hb : 4 ≤ b) :
    let V := (Nat.primesLE ⌊exp b⌋₊).filter (fun p : ℕ => exp b / 2 < (p:ℝ))
    4 < exp b ∧ (V.card:ℝ) ≤ exp b ∧
      ∀ p ∈ V, p.Prime ∧ exp b/2 < (p:ℝ) ∧ (p:ℝ) ≤ exp b := by
  intro V
  have v (p) (hp : p ∈ V) : p.Prime ∧ exp b/2 < (p:ℝ) ∧ (p:ℝ) ≤ exp b := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp h
    exact ⟨pr,h',(Nat.le_floor_iff (exp_pos b).le).mp l⟩
  have incl : V ⊆ Icc 1 ⌊exp b⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(v p hp).1.pos, Nat.le_floor (v p hp).2.2⟩
  have le : V.card ≤ ⌊exp b⌋₊ := by simpa [Nat.card_Icc] using card_le_card incl
  exact ⟨by linarith [add_one_le_exp b],(Nat.cast_le.mpr le).trans (Nat.floor_le (exp_pos b).le),v⟩

/- Assemble the estimates at t = log x and u = log t. -/
set_option maxHeartbeats 1600000 in
lemma transfer {C : ℕ → Prop}
    (core : ∀ {S : Finset ℕ} {M : ℕ}, 1 < S.card → (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, p - 1 ∣ M) → (∏ p ∈ S, p) ≡ 1 [MOD M] → C (∏ p ∈ S, p))
    (shifts : H1) (characters : H2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      x * exp (-(1+ε)*(log x * log (log (log x)) / log (log x))) ≤
        ({N : ℕ | C N ∧ (N:ℝ) ≤ x}.ncard:ℝ) := by
  intro ε hε
  obtain ⟨a,ha,w,hw,he,c,hc,hs⟩ := adjust shifts ε hε
  obtain ⟨b0,hb0⟩ := eventually_atTop.mp (correlation characters)
  have huTop := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [huTop.eventually (large_scale hw ha hc),huTop.eventually hs,
    huTop.eventually_ge_atTop b0, eventually_gt_atTop (1:ℝ)] with x params counts ub hx
  let t := log x
  let u := log t
  let B := a*u^2/log u
  let D := B - (w+2)*u
  let L := (Nat.primesLE ⌊exp B⌋₊).filter
      (fun p : ℕ => ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ exp (c*u))
  have ht : t = exp u := (exp_log (log_pos hx)).symm
  have tp : 0 < t := log_pos hx
  change b0 ≤ u at ub
  change exp (B-(w+1)*u) ≤ (L.card:ℝ) at counts
  change 100 ≤ u ∧ a ≤ log u ∧ u^12 ≤ exp u ∧ exp (c*u) ≤ exp u/u^8 ∧
      200*(w+4)*u ≤ B ∧ B ≤ u^2 at params
  rw [← ht] at params
  obtain ⟨hu,hl,ut,hz,large,small⟩ := params
  obtain ⟨hd,hB0,hD,err⟩ := size_bounds hw hu large (show D = B - (w+2)*u from rfl)
  have up : 0 < u := by linarith
  have one : 1 ≤ B := by nlinarith
  have bp : 0 ≤ B := by linarith
  have bins : 2*B+1 ≤ exp u := by
    rw [← ht]
    have le : 3*u^2 ≤ u^12 := by
      calc
        _ ≤ u^2*u^2 := by gcongr; nlinarith
        _ = u^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have info (p) (hp : p ∈ L) : p.Prime ∧ (p:ℝ) ≤ exp B := by
    obtain ⟨h,h'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact ⟨h',(Nat.le_floor_iff (exp_pos B).le).mp h⟩
  have many : exp (D+u) ≤ (L.card:ℝ) := by
    rwa [show D+u = B-(w+1)*u by dsimp [D]; ring]
  obtain ⟨b,bd,bb,P,sub,supply,window⟩ := find_window bp bins info many
  let V := (Nat.primesLE ⌊exp b⌋₊).filter (fun p : ℕ => exp b / 2 < (p:ℝ))
  obtain ⟨hY,vcard,v⟩ := prime_window (show 4 ≤ b by linarith)
  have s : P ⊆ V := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (window p hp).2,
      (info p (sub hp)).1⟩,(window p hp).1⟩
  have smooth : ∀ p ∈ P, ∀ q : ℕ, q ∈ (p-1).primeFactors → (q:ℝ) ≤ t/u^8 :=
    fun p hp q hq => ((mem_filter.mp (sub hp)).2 q (Nat.mem_primeFactors.mp hq).1
      (Nat.mem_primeFactors.mp hq).2.1).trans hz
  obtain ⟨k,r,n,hn,kt,rt,hk,hr,cost,low⟩ := parameters hu ut one small
  have manyP : 8*t < (P.card:ℝ) := by rw [ht]; exact hD.trans_le supply
  have sk : 8*k < P.card := by exact_mod_cast (show 8*(k:ℝ) < P.card by linarith)
  have sr : 8*r < P.card := by exact_mod_cast (show 8*(r:ℝ) < P.card by linarith)
  have aux : 128 * (V.card:ℝ) ≤ exp ((k:ℝ)/8 - 2) := by
    calc
      _ ≤ exp 128 * exp b := mul_le_mul (by linarith [add_one_le_exp 128]) vcard
        (Nat.cast_nonneg _) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith
  have cap : (t/u^8+(k:ℝ))*B ≤ exp (b/100) := by
    calc
      _ ≤ t := by linarith
      _ ≤ _ := by rw [ht,exp_le_exp]; linarith
  have high : (n:ℝ)*B ≤ t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ (r:ℝ)+k)) bp).trans cost
  have ent := entropy hw ha hu hl he ht (show B = a*u^2/log u from rfl) hB0 hn high low
    (show (r:ℝ)+k ≤ 2*t by linarith)
  change x * exp (-(1+ε)*(t * log u / u)) ≤ _
  rw [show x * exp (-(1+ε)*(t * log u / u)) = exp (t-(1+ε)*(t*log u/u)) by
    rw [sub_eq_add_neg,exp_add,neg_mul,show exp t = x from exp_log (by linarith)]]
  apply reduce_count (C := C) core hY (exp_le_exp.mpr bb) bp (by linarith) (by positivity)
    P V v s smooth (exp_pos (b/100)).le k r n sk sr hn aux hr cap cost _ (exp_pos _) (ent.trans supply)
  intro d e d0 e0 ld le χ ψ hχ hψ ne
  exact (hb0 b (by linarith) d e d0 e0 ld le χ ψ hχ hψ ne).trans
    (((exp_le_exp.mpr (by linarith : 3*b/4 ≤ 3*B/4)).trans err).trans
      (div_le_div_of_nonneg_right supply (by norm_num)))

lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p - 1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N - 1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  have : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b ^ (N - 1) - 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1.H2 := by
  exact transfer (C := IsCarmichael) product_carmichael

end OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1_H2_R2
