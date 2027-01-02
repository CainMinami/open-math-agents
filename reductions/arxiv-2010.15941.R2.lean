import OMAStatements.S_arxiv_2010_15941
/-!
# A norm criterion for the Benedetto–Ih conjecture, arxiv-2010.15941.R2

Credit: @PythonProgrammer77
Source: https://arxiv.org/abs/2010.15941, Conjecture 1.2.

For a PCF parameter c let D be its absolute degree and a the absolute
numerator of the norm of c − α from ℚ(c − α) down to ℚ. Growth is
measured per degree of c − α, comparable to D for fixed α. The sign of
the constant coefficient is irrelevant. We ask for two estimates along all
PCF parameters, independent of relative integrality and the set of places.
They compare exponential growth of a to subexponential growth at a single
fixed rational prime.

We prove that relative integrality confines the prime support of a to a
fixed finite set, even though conjugation over ℚ can move the ground
field. We also prove bounded-degree finiteness from the monic critical
orbit polynomials, complex escape and Northcott for the Mahler measure.
The first estimate is proved here when all conjugates of α lie outside
the disk of radius three. With no finite exceptions we then have an
empty set of solutions.
-/
namespace OMA.R_arxiv_2010_15941_R2

open NumberField IsDedekindDomain Polynomial
open scoped NNReal

/-- Exponential lower bound for the absolute numerator of the rational norm. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
  ∀ α : AlgebraicClosure K,
    (¬ ∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + α)^[m]) 0 = ((fun z => z ^ d + α)^[n]) 0) →
    (∃ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ 3) →
    ∃ B N : ℕ, 0 < B ∧ ∀ c : AlgebraicClosure K,
      (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) →
      let D := (minpoly ℤ c).natDegree
      let a := ((minpoly ℚ (c - α)).coeff 0).num.natAbs
      N ≤ D → 2 ^ (minpoly ℚ (c - α)).natDegree ≤ a ^ B

/-- Subexponential growth of each fixed prime part of that numerator. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
  ∀ α : AlgebraicClosure K,
    (¬ ∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + α)^[m]) 0 = ((fun z => z ^ d + α)^[n]) 0) →
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ N : ℕ, ∀ c : AlgebraicClosure K,
      (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) →
      let D := (minpoly ℤ c).natDegree
      let a := ((minpoly ℚ (c - α)).coeff 0).num.natAbs
      N ≤ D → (p ^ a.factorization p) ^ k ≤ 2 ^ (minpoly ℚ (c - α)).natDegree

/-- A collision in the critical orbit is cut out by one monic integral
polynomial, valid over every field. -/
lemma collisionPolynomial {d m n : ℕ} (hd : 2 ≤ d) (hmn : m < n) :
    ∃ P : ℤ[X], P.Monic ∧ ∀ (L : Type) [Field L] (z : L), aeval z P = 0 ↔
      ((fun x => x ^ d + z)^[m]) 0 = ((fun x => x ^ d + z)^[n]) 0 := by
  let f := fun q : ℤ[X] => q ^ d + X
  let Q := fun j => f^[j] 0
  have hq (j : ℕ) : Q (j + 1) = Q j ^ d + X := Function.iterate_succ_apply' f j 0
  have h0 : Q 0 = 0 := rfl
  have hd' : d ≠ 0 := by omega
  have h1 : Q 1 = X := by rw [hq 0, h0, zero_pow hd', zero_add]
  have hmon (j : ℕ) : (Q (j + 1)).Monic ∧ (Q (j + 1)).natDegree = d ^ j := by
    induction j with
    | zero => simp [h1]
    | succ j ih =>
      have hgt : (X : ℤ[X]).natDegree < (Q (j + 1) ^ d).natDegree := by
        rw [natDegree_pow, ih.2, natDegree_X]
        have hp : 0 < d ^ j := by positivity
        nlinarith
      rw [hq (j + 1)]
      refine ⟨(ih.1.pow d).add_of_left (degree_lt_degree hgt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hgt, natDegree_pow, ih.2, pow_succ']
  have hdeg : (Q m).natDegree < (Q n).natDegree := by
    cases n with
    | zero => omega
    | succ n =>
      rw [(hmon n).2]
      cases m with
      | zero => rw [h0, natDegree_zero]; positivity
      | succ m =>
        rw [(hmon m).2]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨Q n - Q m, ?_, ?_⟩
  · have hm : (Q n).Monic := by
      cases n with
      | zero => omega
      | succ n => exact (hmon n).1
    exact hm.sub_of_left (degree_lt_degree hdeg)
  · intro L _ z
    have hev (j) : aeval z (Q j) = ((fun x => x ^ d + z)^[j]) 0 := by
      induction j with
      | zero => simp [h0]
      | succ j ih =>
        rw [hq, map_add, map_pow, ih, aeval_X, Function.iterate_succ_apply']
    rw [map_sub, sub_eq_zero, hev, hev, eq_comm]

/-- Escape of the critical orbit outside the closed disk of radius two. -/
lemma complexBound {d : ℕ} (hd : 2 ≤ d) (z : ℂ)
    (h : ∃ m n : ℕ, m < n ∧ ((fun x => x ^ d + z)^[m]) 0 = ((fun x => x ^ d + z)^[n]) 0) :
    ‖z‖ ≤ 2 := by
  by_contra! hz
  let f := fun x : ℂ => x ^ d + z
  let a := fun j => ‖f^[j] 0‖
  have h1 : a 1 = ‖z‖ := by simp [a, f, zero_pow (show d ≠ 0 by omega)]
  have step (j : ℕ) (hj : ‖z‖ ≤ a j) : a j < a (j+1) := by
    have he : a j ^ d ≤ a (j+1) + ‖z‖ := by
      have ht := norm_sub_le (f (f^[j] 0)) z
      simp only [f, add_sub_cancel_right, norm_pow] at ht
      simpa only [a, Function.iterate_succ_apply', f] using ht
    have hpow : a j ^ 2 ≤ a j ^ d := pow_le_pow_right₀ (by linarith) hd
    nlinarith
  have low (j : ℕ) : ‖z‖ ≤ a (j+1) := by
    induction j with
    | zero => exact h1.ge
    | succ j ih => exact ih.trans (step _ ih).le
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    rintro (_ | j)
    · rw [h1]
      simpa [a] using (show (0 : ℝ) < ‖z‖ by linarith)
    · exact step _ (low j)
  obtain ⟨m, n, hmn, he⟩ := h
  exact (inc hmn).ne (congrArg norm he)


variable {K : Type} [Field K] [NumberField K]

/-- PCF parameters of bounded degree form a finite set, even with
no relative integrality conditions imposed. -/
lemma finiteDegree {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    {c : AlgebraicClosure K |
      (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) ∧
      (minpoly ℤ c).natDegree ≤ N}.Finite := by
  classical
  let L := AlgebraicClosure K
  let rootsOf := fun p : ℤ[X] => ((p.map (algebraMap ℤ L)).roots.toFinset : Set L)
  have hf := (finite_mahlerMeasure_le N (2 ^ N)).biUnion
    (fun p _ => (show (rootsOf p).Finite from Finset.finite_toSet _))
  apply hf.subset
  rintro c ⟨⟨m, n, hmn, he⟩, hdeg⟩
  obtain ⟨P, hP, hp⟩ := collisionPolynomial hd hmn
  have hzero := (hp _ c).mpr he
  have hi : IsIntegral ℤ c := ⟨P, hP, hzero⟩
  let Q := minpoly ℤ c
  have hq : Q.Monic := minpoly.monic hi
  have hdv : Q ∣ P := minpoly.isIntegrallyClosed_dvd hi hzero
  refine Set.mem_iUnion₂.mpr ⟨Q, ⟨hdeg, ?_⟩, ?_⟩
  · let R := Q.map (Int.castRingHom ℂ)
    have hr : R.Monic := hq.map _
    have hb (z : ℂ) (hz : z ∈ R.roots) : ‖z‖ ≤ 2 := by
      have hv : aeval z Q = 0 := by
        rw [← eval_map_algebraMap]
        exact (mem_roots hr.ne_zero).mp hz
      apply complexBound hd z
      refine ⟨m, n, hmn, (hp _ z).mp ?_⟩
      obtain ⟨U, hu⟩ := hdv
      rw [hu, map_mul, hv, zero_mul]
    have hcard : R.roots.card ≤ N := by
      rw [← (IsAlgClosed.splits R).natDegree_eq_card_roots]
      exact natDegree_map_le.trans hdeg
    have hprod : (R.roots.map (fun z => max 1 ‖z‖)).prod ≤ (2 : ℝ) ^ R.roots.card := by
      revert hb
      generalize R.roots = s
      intro hb
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons z s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        apply mul_le_mul (max_le (by norm_num) (hb _ (Multiset.mem_cons_self _ _)))
          (ih (fun w hw => hb _ (Multiset.mem_cons_of_mem hw)))
        · exact Multiset.prod_nonneg (fun x hx => by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
            positivity)
        · norm_num
    change R.mahlerMeasure ≤ _
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hr.leadingCoeff, norm_one, one_mul]
    simpa using (hprod.trans (pow_le_pow_right₀ (by norm_num) hcard))
  · change c ∈ (Q.map (algebraMap ℤ L)).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots (hq.map _).ne_zero, IsRoot.def, eval_map_algebraMap]
    exact minpoly.aeval ℤ c


private lemma valInt {L : Type} [Field L] (w : Valuation L ℝ≥0)
    {x : L} (hx : IsIntegral ℤ x) : w x ≤ 1 :=
  (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp hx.tower_top

private lemma valZ {L : Type} [Field L] (w : Valuation L ℝ≥0) (x : ℤ) :
    w (x : L) ≤ 1 := valInt w (isIntegral_intCast x)

/-- A prime dividing the reduced numerator gives strict smallness at
every valuation over it. -/
private lemma small {L : Type} [Field L] [CharZero L] (w : Valuation L ℝ≥0)
    (p : ℕ) (hp : w (p : L) < 1) (q : ℚ) (h : p ∣ q.num.natAbs) : w (q : L) < 1 := by
  have hn : w (q.num : L) < 1 := by
    have hv : (p : ℤ) ∣ q.num := by
      rw [← dvd_abs, ← Int.natCast_natAbs]
      exact_mod_cast h
    obtain ⟨a, ha⟩ := hv
    rw [ha, Int.cast_mul, Int.cast_natCast, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valZ w a)) hp
  have hd : 1 ≤ w (q.den : L) := by
    by_contra! he
    obtain ⟨a, b, hb⟩ := (q.reduced.of_dvd_left h).isCoprime
    have hh := congrArg (fun x : ℤ => (x : L)) hb
    push_cast at hh
    have hw := w.map_add ((a : L) * p) ((b : L) * q.den)
    rw [hh, map_one, map_mul, map_mul] at hw
    exact (not_lt.mpr hw) (max_lt
      ((mul_le_of_le_one_left zero_le (valZ w a)).trans_lt hp)
      ((mul_le_of_le_one_left zero_le (valZ w b)).trans_lt he))
  have he : (q : L) * (q.den : L) = (q.num : L) := by
    exact_mod_cast (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp
      (Rat.num_div_den q) |>.symm
  rw [← he, map_mul] at hn
  exact lt_of_le_of_lt (le_mul_of_one_le_right zero_le hd) hn

private lemma above (p : ℕ) (hp : p.Prime) :
    ∃ w : Valuation (AlgebraicClosure K) ℝ≥0, w (p : AlgebraicClosure K) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let e : AlgebraicClosure K →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨(Valued.v (R := PadicAlgCl p)).comap e.toRingHom, ?_⟩
  rw [Valuation.comap_apply, map_natCast, PadicAlgCl.valuation_p]
  exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)

private lemma center (p : ℕ) (hp : p.Prime)
    (w : Valuation (AlgebraicClosure K) ℝ≥0) (hw : w (p : AlgebraicClosure K) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), ringChar (𝓞 K ⧸ v.asIdeal) = p ∧
      (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) ≤ 1) ∧
      (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) < 1 ↔ x ∈ v.asIdeal) := by
  let f := algebraMap (𝓞 K) (AlgebraicClosure K)
  have hf (x : 𝓞 K) : f x = algebraMap K (AlgebraicClosure K) (x : K) :=
    IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K) x
  have hi (x : 𝓞 K) : w (f x) ≤ 1 := valInt w x.isIntegral.algebraMap
  let I : Ideal (𝓞 K) := {
    carrier := {x | w (f x) < 1}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change w (f (x+y)) < 1
      rw [map_add]
      exact (w.map_add _ _).trans_lt (max_lt hx hy)
    smul_mem' := by
      intro x y hy
      change w (f (x*y)) < 1
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_left zero_le (hi x)).trans_lt hy }
  have hmem (x : 𝓞 K) : x ∈ I ↔ w (f x) < 1 := Iff.rfl
  have hI : I.IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
    · intro ht
      have he : (1 : 𝓞 K) ∈ I := by rw [ht]; trivial
      simp [hmem] at he
    · intro x y hxy
      rw [hmem, map_mul, map_mul] at hxy
      rw [hmem, hmem]
      by_contra! h
      exact hxy.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)
  have hpin : (p : 𝓞 K) ∈ I := (hmem _).mpr (by rw [map_natCast]; exact hw)
  have hne : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpin
    exact hp.ne_zero (by exact_mod_cast hpin)
  refine ⟨⟨I, hI, hne⟩, ?_, fun x => (hf x) ▸ hi x, fun x => ?_⟩
  · have : I.IsPrime := hI
    have hz : (p : 𝓞 K ⧸ I) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hpin)
    let : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    exact ringChar.eq (𝓞 K ⧸ I) p
  · rw [← hf]
    exact (hmem x).symm


/-- Testing all extensions of one rational prime absorbs the action
of the full absolute Galois group, including automorphisms moving K. -/
private lemma normSupport (δ : AlgebraicClosure K) (p : ℕ) (hp : p.Prime)
    (hdiv : p ∣ ((minpoly ℚ δ).coeff 0).num.natAbs) :
    ∃ w : Valuation (AlgebraicClosure K) ℝ≥0,
      w (p : AlgebraicClosure K) < 1 ∧ w δ < 1 := by
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hd : IsIntegral ℚ δ := Algebra.IsIntegral.isIntegral δ
  let P := (minpoly ℚ δ).map (algebraMap ℚ (AlgebraicClosure K))
  have hm : P.Monic := (minpoly.monic hd).map _
  obtain ⟨w, hw⟩ := above (K := K) p hp
  have hlt := small w p hw ((minpoly ℚ δ).coeff 0) hdiv
  have hc : P.coeff 0 = (((minpoly ℚ δ).coeff 0 : ℚ) : AlgebraicClosure K) := by
    simp only [P, coeff_map, eq_ratCast]
  rw [← hc, (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm,
    map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod] at hlt
  by_contra hno
  refine hlt.not_ge (Multiset.one_le_prod ?_)
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  have hroot : aeval y (minpoly ℚ δ) = 0 := by
    rw [← eval_map_algebraMap]
    exact (mem_roots hm.ne_zero).mp hy
  let : Normal ℚ (AlgebraicClosure K) := { splits' := fun _ => IsAlgClosed.splits _ }
  obtain ⟨σ, hσ⟩ := ((isConjRoot_iff_aeval_eq_zero hd).mpr hroot).symm.exists_algEquiv
  by_contra! he
  refine hno ⟨w.comap σ.toAlgHom.toRingHom, ?_, ?_⟩
  · rwa [Valuation.comap_apply, map_natCast]
  · change w (σ δ) < 1
    rwa [hσ]

/-- No finite places other than those below S can divide the
reduced norm numerator. No denominator bound on α is needed. -/
lemma finiteSupport (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α c : AlgebraicClosure K) (hi : IsIntegral ℤ c)
    (hrel : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ w : Valuation (AlgebraicClosure K) ℝ≥0,
        (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) ≤ 1) →
        (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) < 1 ↔ x ∈ v.asIdeal) →
        w α ≤ 1 → 1 ≤ w (c - α)) :
    ((minpoly ℚ (c - α)).coeff 0).num.natAbs.primeFactors ⊆
      S.image (fun v => ringChar (𝓞 K ⧸ v.asIdeal)) := by
  intro p hp
  obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨w, hw, hlt⟩ := normSupport (c - α) p hpr hdiv
  obtain ⟨v, hv, ho, hv'⟩ := center p hpr w hw
  have ha : w α ≤ 1 := by
    have h := (w.map_sub c (c - α)).trans (max_le (valInt w hi) hlt.le)
    rwa [sub_sub_cancel] at h
  have hvs : v ∈ S := by
    by_contra he
    exact hlt.not_ge (hrel v he w ho hv' ha)
  exact Finset.mem_image.mpr ⟨v, hvs, hv⟩


private lemma rationalBound (q : ℚ) : ‖(q : ℂ)‖ ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have he : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun x : ℤ => (x : ℝ)) (Int.natCast_natAbs q.num)
  rw [he]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)

/-- A common power suffices for the lower bound if every conjugate
of α is outside the disk of radius three. -/
private lemma uniformOutside (α : AlgebraicClosure K)
    (hout : ¬∃ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ 3) :
    ∃ B : ℕ, 0 < B ∧ ∀ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, 2 ≤ (‖σ α‖ - 2) ^ B := by
  classical
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let P := (minpoly ℚ α).map (algebraMap ℚ ℂ)
  have hm : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
  have hex (x : ℂ) : ∃ n : ℕ, 3 < ‖x‖ → 2 ≤ (‖x‖ - 2) ^ n := by
    by_cases hx : 3 < ‖x‖
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show 1 < ‖x‖ - 2 by linarith)
      exact ⟨n, fun _ => hn.le⟩
    · exact ⟨0, fun he => (hx he).elim⟩
  choose n hn using hex
  refine ⟨P.roots.toFinset.sup n + 1, Nat.succ_pos _, ?_⟩
  intro σ
  have hσ : 3 < ‖σ α‖ := lt_of_not_ge (fun h => hout ⟨σ, h⟩)
  have hroot : σ α ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot.def]
    unfold P
    rw [eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  exact (hn _ hσ).trans (pow_le_pow_right₀ (by linarith)
    ((Finset.le_sup hroot).trans (Nat.le_succ _)))

/-- Lower bound for the full rational norm, from a pointwise bound
at each conjugate of the difference. -/
private lemma normLower (δ : AlgebraicClosure K) (B : ℕ)
    (h : ∀ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, 2 ≤ ‖σ δ‖ ^ B) :
    2 ^ (minpoly ℚ δ).natDegree ≤ ((minpoly ℚ δ).coeff 0).num.natAbs ^ B := by
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let : Normal ℚ (AlgebraicClosure K) := { splits' := fun _ => IsAlgClosed.splits _ }
  let e : AlgebraicClosure K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let P := (minpoly ℚ δ).map (algebraMap ℚ (AlgebraicClosure K))
  have hd : IsIntegral ℚ δ := Algebra.IsIntegral.isIntegral δ
  have hm : P.Monic := (minpoly.monic hd).map _
  have hb (y) (hy : y ∈ P.roots) : (2 : ℝ) ≤ ‖e y‖ ^ B := by
    have hv : aeval y (minpoly ℚ δ) = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots hm.ne_zero).mp hy
    obtain ⟨σ, he⟩ := ((isConjRoot_iff_aeval_eq_zero hd).mpr hv).symm.exists_algEquiv
    rw [← he]
    exact h (e.comp σ.toAlgHom)
  have hprod : (2 : ℝ) ^ P.roots.card ≤ ‖e P.roots.prod‖ ^ B := by
    revert hb
    generalize P.roots = s
    intro hb
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, map_mul, norm_mul, mul_pow]
      exact mul_le_mul (hb _ (Multiset.mem_cons_self _ _))
        (ih (fun a ha => hb _ (Multiset.mem_cons_of_mem ha))) (by positivity) (by positivity)
  have hcard : P.roots.card = (minpoly ℚ δ).natDegree := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (algebraMap ℚ (AlgebraicClosure K)).injective _
  have hcoef : e (P.coeff 0) = (((minpoly ℚ δ).coeff 0 : ℚ) : ℂ) := by
    simp only [P, coeff_map, eq_ratCast, map_ratCast]
  have heq : ‖(((minpoly ℚ δ).coeff 0 : ℚ) : ℂ)‖ = ‖e P.roots.prod‖ := by
    rw [← hcoef, (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm]
    simp [norm_pow]
  rw [hcard, ← heq] at hprod
  exact_mod_cast hprod.trans (pow_le_pow_left₀ (norm_nonneg _) (rationalBound _) B)

/-- In the exterior case the first estimate holds at every degree. -/
lemma outsideGrowth {d : ℕ} (hd : 2 ≤ d) (α : AlgebraicClosure K)
    (hout : ¬∃ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ 3) :
    ∃ B : ℕ, 0 < B ∧ ∀ c : AlgebraicClosure K,
      (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) →
      2 ^ (minpoly ℚ (c - α)).natDegree ≤ ((minpoly ℚ (c - α)).coeff 0).num.natAbs ^ B := by
  obtain ⟨B, hB, hu⟩ := uniformOutside α hout
  refine ⟨B, hB, ?_⟩
  rintro c ⟨m, n, hmn, he⟩
  apply normLower
  intro σ
  obtain ⟨P, _, hp⟩ := collisionPolynomial hd hmn
  have hv : aeval (σ c) P = 0 := by
    change aeval ((σ.restrictScalars ℤ) c) P = 0
    rw [Polynomial.aeval_algHom_apply]
    exact (congrArg (σ.restrictScalars ℤ) ((hp _ c).mpr he)).trans (map_zero _)
  have hb := complexBound hd (σ c) ⟨m, n, hmn, (hp _ _).mp hv⟩
  have hσ : 3 < ‖σ α‖ := lt_of_not_ge (fun h => hout ⟨σ, h⟩)
  rw [map_sub, norm_sub_rev]
  exact (hu σ).trans (pow_le_pow_left₀ (by linarith)
    (le_trans (sub_le_sub_left hb _) (norm_sub_norm_le _ _)) _)


/-- With no finite exceptions the exterior case has no solutions.
It suffices to assume the integrality test for the identity pair. -/
lemma noExterior {d : ℕ} (hd : 2 ≤ d) (α : AlgebraicClosure K)
    (hout : ¬∃ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ 3)
    (c : AlgebraicClosure K)
    (hc : ∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0)
    (hrel : ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : Valuation (AlgebraicClosure K) ℝ≥0,
      (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) ≤ 1) →
      (∀ x : 𝓞 K, w (algebraMap K (AlgebraicClosure K) (x : K)) < 1 ↔ x ∈ v.asIdeal) →
      w α ≤ 1 → 1 ≤ w (c - α)) : False := by
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨B, _, hb⟩ := outsideGrowth hd α hout
  have h := hb c hc
  have hi : IsIntegral ℤ c := by
    obtain ⟨m, n, hmn, he⟩ := hc
    obtain ⟨P, hp, hp'⟩ := collisionPolynomial hd hmn
    exact ⟨P, hp, (hp' _ c).mpr he⟩
  let a := ((minpoly ℚ (c - α)).coeff 0).num.natAbs
  have hpos : 0 < (minpoly ℚ (c - α)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
  have hgt : 1 < a := by
    by_contra! he
    exact (Nat.one_lt_two_pow hpos.ne').not_ge
      (h.trans (by simpa using (Nat.pow_le_pow_left he B)))
  have hs := finiteSupport ∅ α c hi (fun v _ => hrel v)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hgt.ne'
  have := hs (Nat.mem_primeFactors.mpr ⟨hp, hpa, (Nat.zero_lt_of_lt hgt).ne'⟩)
  simp at this


/-- Growth of the whole numerator cannot come from a fixed finite
set of subexponential prime parts. -/
private lemma incompatible (T : Finset ℕ) {D a B : ℕ} (hD : 0 < D)
    (hbig : 2 ^ D ≤ a ^ B) (ha : a ≠ 0) (ht : a.primeFactors ⊆ T)
    (hloc : ∀ p ∈ a.primeFactors, (p ^ a.factorization p) ^ (B * (T.card + 1)) ≤ 2 ^ D) :
    False := by
  have hsmall : (a ^ B) ^ (T.card + 1) ≤ (2 ^ D) ^ a.primeFactors.card := by
    rw [← pow_mul]
    calc
      _ = (∏ p ∈ a.primeFactors, p ^ a.factorization p) ^ (B * (T.card + 1)) :=
        congrArg (fun x => x ^ (B * (T.card + 1))) (Nat.prod_primeFactors_pow_factorization ha)
      _ = ∏ p ∈ a.primeFactors, (p ^ a.factorization p) ^ (B * (T.card + 1)) :=
        (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ _p ∈ a.primeFactors, 2 ^ D := Finset.prod_le_prod' hloc
      _ = _ := by simp
  have hcard := Finset.card_le_card ht
  have hlt : (2 ^ D : ℕ) ^ a.primeFactors.card < (2 ^ D) ^ (T.card + 1) :=
    Nat.pow_lt_pow_right (Nat.one_lt_two_pow hD.ne') (by omega)
  exact hlt.not_ge ((Nat.pow_le_pow_left hbig _).trans hsmall)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_15941.main := by
  classical
  intro h₁ h₂ K _ _ S d hd α hα
  have globalBound : ∃ B N : ℕ, 0 < B ∧ ∀ c : AlgebraicClosure K,
      (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) →
      N ≤ (minpoly ℤ c).natDegree →
      2 ^ (minpoly ℚ (c - α)).natDegree ≤ ((minpoly ℚ (c - α)).coeff 0).num.natAbs ^ B := by
    by_cases hnear : ∃ σ : AlgebraicClosure K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ 3
    · exact h₁ K d hd α hα hnear
    obtain ⟨B, hB, hh⟩ := outsideGrowth hd α hnear
    exact ⟨B, 0, hB, fun c hc _ => hh c hc⟩
  obtain ⟨B, M, _, hb⟩ := globalBound
  let T := S.image (fun v => ringChar (𝓞 K ⧸ v.asIdeal))
  let k := B * (T.card + 1)
  have thresholds (p : ℕ) : ∃ N : ℕ, p.Prime → ∀ c : AlgebraicClosure K,
        (∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0) →
        let D := (minpoly ℤ c).natDegree
        let a := ((minpoly ℚ (c - α)).coeff 0).num.natAbs
        N ≤ D → (p ^ a.factorization p) ^ k ≤ 2 ^ (minpoly ℚ (c - α)).natDegree := by
    by_cases hp : p.Prime
    · obtain ⟨N, hN⟩ := h₂ K d hd α hα p hp k
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun e => (hp e).elim⟩
  choose N hN using thresholds
  apply (finiteDegree (K := K) hd (M + T.sup N)).subset
  rintro c ⟨hc, hr⟩
  refine ⟨hc, ?_⟩
  by_contra! hlarge
  let D := (minpoly ℤ c).natDegree
  let a := ((minpoly ℚ (c - α)).coeff 0).num.natAbs
  change M + T.sup N < D at hlarge
  have hne : c ≠ α := fun he => hα (he ▸ hc)
  have hi : IsIntegral ℤ c := by
    obtain ⟨m, n, hmn, he⟩ := hc
    obtain ⟨P, hp, hp'⟩ := collisionPolynomial hd hmn
    exact ⟨P, hp, (hp' _ c).mpr he⟩
  have hsupport : a.primeFactors ⊆ T :=
    finiteSupport S α c hi fun v hv w ho hw =>
      (hr v hv w ho hw (AlgEquiv.refl) (AlgEquiv.refl)).1
  have ha : a ≠ 0 := by
    let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr
      (minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral _) (sub_ne_zero.mpr hne)))
  have hpos : 0 < (minpoly ℚ (c - α)).natDegree := by
    let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
  have hbig : 2 ^ (minpoly ℚ (c - α)).natDegree ≤ a ^ B := hb c hc (show M ≤ D by omega)
  refine incompatible T hpos hbig ha hsupport ?_
  intro p hp
  have hle : N p ≤ T.sup N := Finset.le_sup (hsupport hp)
  exact hN p (Nat.mem_primeFactors.mp hp).1 c hc (show N p ≤ D by omega)

end OMA.R_arxiv_2010_15941_R2

