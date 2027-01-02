import OMAStatements.S_mo_314392

-- Reduction mo-314392.R2 of Integers with fixed number of prime factors in arithmetic progression
-- Credit: @winsid96
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Finset

namespace OMA.R_mo_314392_R2

/- N = 2^(t^10) and the sieve cutoff is 2^t. Use weight 1/t^10
on numbers without a prime divisor up to the cutoff. The first estimate
concerns only such numbers. The second treats a single prime weight
against arbitrary bounded tests on the remaining slopes. -/

/-- Lower-bound sieve for an admissible family of affine forms.
The total rough weight must exceed the sum of the error budgets. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j, ¬ q ∣ c j + m j * (u + j.val * v)) →
    ∀ᶠ t : ℕ in atTop,
      let N : ℕ := 2 ^ (t ^ 10)
      let E : ℝ := (N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))
      ((k + 1 : ℕ) : ℝ) * E <
        ∑ z ∈ range N ×ˢ range N, ∏ j : Fin (k + 1),
          if Nat.Coprime (c j + m j * (z.1 + j.val * z.2)) (Nat.factorial (2 ^ t))
          then (1 : ℝ) / (t : ℝ) ^ 10 else 0

/-- One-sided discrepancy for a single affine prime weight. The tests
on all other slopes can be chosen after the prime weight is fixed. -/
def H2 : Prop :=
  ∀ (k : ℕ) (i : Fin (k + 1)) (c m : ℕ), 0 < m →
    ∀ᶠ t : ℕ in atTop,
      let N : ℕ := 2 ^ (t ^ 10)
      let E : ℝ := (N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))
      ∃ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 1 ∧ (f n ≠ 0 → (c + m * n).Prime)) ∧
        ∀ g : Fin (k + 1) → ℕ → ℝ, (∀ j n, g j n ∈ Set.Icc 0 1) →
          ∑ z ∈ range N ×ˢ range N,
            ((if Nat.Coprime (c + m * (z.1 + i.val * z.2)) (Nat.factorial (2 ^ t))
                then (1 : ℝ) / (t : ℝ) ^ 10 else 0) - f (z.1 + i.val * z.2)) *
              (∏ j ∈ univ.erase i, g j (z.1 + j.val * z.2)) ≤ E

/-- A finite replacement argument. The maps w need no independence
assumptions. The estimate for each coordinate is used once. -/
lemma transfer {ι α : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (w : ι → α → ℕ) (A B : ι → ℕ → ℝ) (E : ℝ)
    (ha : ∀ j n, A j n ∈ Set.Icc 0 1) (hb : ∀ j n, B j n ∈ Set.Icc 0 1)
    (hd : ∀ i (g : ι → ℕ → ℝ), (∀ j n, g j n ∈ Set.Icc 0 1) →
      ∑ z ∈ s, (A i (w i z) - B i (w i z)) * (∏ j ∈ univ.erase i, g j (w j z)) ≤ E) :
    (∑ z ∈ s, ∏ i, A i (w i z)) ≤ (∑ z ∈ s, ∏ i, B i (w i z)) + (Fintype.card ι : ℝ) * E := by
  let g (r : Finset ι) (i : ι) := if i ∈ r then B i else A i
  let F (r : Finset ι) := ∑ z ∈ s, ∏ i, g r i (w i z)
  have step (r : Finset ι) (i : ι) (hi : i ∉ r) : F r - F (insert i r) ≤ E := by
    have hg : ∀ j n, g r j n ∈ Set.Icc 0 1 := by
      intro j n
      by_cases h : j ∈ r
      · simpa only [g, if_pos h] using hb j n
      · simpa only [g, if_neg h] using ha j n
    refine le_of_eq_of_le ?_ (hd i (g r) hg)
    unfold F
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    have heq : (∏ j ∈ univ.erase i, g (insert i r) j (w j z)) =
        ∏ j ∈ univ.erase i, g r j (w j z) := by
      refine prod_congr rfl fun j hj => ?_
      simp only [g, mem_insert, (mem_erase.mp hj).1, false_or]
    rw [← mul_prod_erase univ (fun j => g r j (w j z)) (mem_univ i),
        ← mul_prod_erase univ (fun j => g (insert i r) j (w j z)) (mem_univ i), heq, sub_mul]
    simp only [g, hi, mem_insert_self, if_true, if_false]
  have bound (r : Finset ι) : F ∅ ≤ F r + (r.card : ℝ) * E := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [ih, step r i hi]
  simpa [F, g] using bound univ

lemma prime_patterns (hs : H1) (hp : H2) :
  ∀ (k : ℕ) (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v)) →
    ∃ u v : ℕ, ∀ j, (c j + m j * (u + j.val * v)).Prime := by
  intro k c m hm hl
  have hall := Filter.eventually_all.mpr
    (fun i : Fin (k + 1) => hp k i (c i) (m i) (hm i))
  obtain ⟨t, hsieve, ht, hdisc⟩ :=
    ((hs k c m hm hl).and ((eventually_ge_atTop (1 : ℕ)).and hall)).exists
  let N : ℕ := 2 ^ (t ^ 10)
  let E : ℝ := (N : ℝ) ^ 2 / (t : ℝ) ^ (12 * (k + 1))
  let s := range N ×ˢ range N
  let w (i : Fin (k + 1)) (z : ℕ × ℕ) := z.1 + i.val * z.2
  let A (i : Fin (k + 1)) (n : ℕ) : ℝ :=
    if Nat.Coprime (c i + m i * n) (Nat.factorial (2 ^ t)) then 1 / (t : ℝ) ^ 10 else 0
  have ha : ∀ i n, A i n ∈ Set.Icc 0 1 := by
    intro i n
    unfold A
    split
    · exact ⟨by positivity, div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast ht))⟩
    · exact ⟨le_rfl, zero_le_one⟩
  choose B hB htest using hdisc
  have hbound := transfer s w A B E ha (fun i n => (hB i n).1) htest
  rw [Fintype.card_fin] at hbound
  change ((k + 1 : ℕ) : ℝ) * E < ∑ z ∈ s, ∏ i, A i (w i z) at hsieve
  have hpos : 0 < ∑ z ∈ s, ∏ i, B i (w i z) := by
    linarith only [hbound, hsieve]
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨z.1, z.2, fun i => (hB i (w i z)).2 (prod_ne_zero_iff.mp hz i (mem_univ i))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7ff3b209df3123ec249213dd98c86953d4ce39c/proofs/mo-314392.R1.H1.lean#L7-L70 (via LTS Wiki)
-- Credit: @dogaozden
lemma normalize :
  ∀ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ j, 0 < a j) →
    ∃ (s M : ℕ) (p c m : Fin (k + 1) → ℕ),
      (∀ j, (p j).Prime ∧ 0 < m j ∧
        p j ^ (a j - 1) * c j = s + j.val ∧
        p j ^ (a j - 1) * m j = M) ∧
      ∀ j, Nat.Coprime (c j) M := by
  classical
  intro k a ha
  let p (j : Fin (k+1)) := Nat.nth Nat.Prime (k+2+j.val)
  have hp (j) : (p j).Prime := Nat.prime_nth_prime _
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have large (j) : k+1 < p j := by
    have h := hmono.le_apply (x := k+2+j.val)
    exact lt_of_lt_of_le (by omega : k+1 < k+2+j.val) h
  have distinct : Function.Injective p := by
    intro i j h
    have h' := hmono.injective h
    exact Fin.ext (by omega)
  let w (j : Fin (k+1)) := (p j)^(a j - 1)
  let modl (j : Fin (k+1)) := w j * p j
  have hw (j) : 0 < w j := pow_pos (hp j).pos _
  have hm (j) : modl j = (p j)^(a j) := by
    change (p j)^(a j-1) * p j = (p j)^(a j)
    rw [← pow_succ, Nat.sub_add_cancel (ha j)]
  let residue (j : Fin (k+1)) := w j * (k+1) - j.val
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset residue modl Finset.univ
    (fun j _ => (Nat.mul_pos (hw j) (hp j).pos).ne') (by
      intro i _ j _ hij
      change (modl i).Coprime (modl j)
      rw [hm, hm]
      exact (((Nat.coprime_primes (hp i) (hp j)).mpr (fun e => hij (distinct e))).pow_left _).pow_right _)
  have eqm (j : Fin (k+1)) : s+j.val ≡ w j * (k+1) [MOD modl j] := by
    have h := (hs j (Finset.mem_univ _)).add_right j.val
    have big : j.val ≤ w j * (k+1) := by
      have h' := Nat.mul_le_mul_right (k+1) (show 1 ≤ w j from hw j)
      simp only [one_mul] at h'
      exact j.isLt.le.trans h'
    simpa [residue,Nat.sub_add_cancel big] using h
  have divides (j : Fin (k+1)) : w j ∣ s+j.val :=
    ((eqm j).dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  let c (j : Fin (k+1)) := (s+j.val) / w j
  have hprod (j) : w j * c j = s+j.val := Nat.mul_div_cancel' (divides j)
  let M := ∏ i, w i
  have dw (j : Fin (k+1)) : w j ∣ M := Finset.dvd_prod_of_mem w (Finset.mem_univ j)
  have Mpos : 0 < M := Finset.prod_pos (fun j _ => hw j)
  refine ⟨s,M,p,c,(fun j => M / w j),fun j => ⟨hp j,
    Nat.div_pos (Nat.le_of_dvd Mpos (dw j)) (hw j),hprod j,Nat.mul_div_cancel' (dw j)⟩,?_⟩
  intro j
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  by_cases hz : a i - 1 = 0
  · simp [w,hz]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (hp i).coprime_iff_not_dvd.mpr
  intro hbad
  by_cases he : j = i
  · subst j
    have bad : modl i ∣ s+i.val := hprod i ▸ (Nat.mul_dvd_mul_left (w i) hbad)
    have wrong := ((eqm i).dvd_iff (dvd_refl (modl i))).mp bad
    have hpk : p i ∣ k+1 := (Nat.mul_dvd_mul_iff_left (hw i)).mp wrong
    exact (not_le_of_gt (large i)) (Nat.le_of_dvd (by omega) hpk)
  · have hwi : p i ∣ w i := dvd_pow_self _ hz
    have hi : p i ∣ s+i.val := hwi.trans (divides i)
    have hj : p i ∣ s+j.val := hprod j ▸ (hbad.trans (dvd_mul_left _ _))
    have same : j.val ≡ i.val [MOD p i] := Nat.ModEq.add_left_cancel' s
      (hj.modEq_zero_nat.trans hi.modEq_zero_nat.symm)
    apply he
    exact Fin.ext (same.eq_of_lt_of_lt (j.isLt.trans (large i)) (i.isLt.trans (large i)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7ff3b209df3123ec249213dd98c86953d4ce39c/reductions/mo-314392.R1.lean#L40-L84 (via LTS Wiki)
-- Credit: @ashikul
theorem main : H1 → H2 → type_of% @OMA.S_mo_314392.main := by
  intro hs hp k a ha
  obtain ⟨s, M, p, c, m, hcoeff, hcop⟩ := normalize k a ha
  have factor (j : Fin (k + 1)) (u v : ℕ) :
      p j ^ (a j - 1) * (c j + m j * (u + j.val * v)) =
        (s + M * u) + j.val * (1 + M * v) := by
    obtain ⟨_, _, hc, hm⟩ := hcoeff j
    rw [mul_add, ← mul_assoc, hc, hm]
    ring
  have hlocal (q : ℕ) (hq : q.Prime) : ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v) := by
    by_cases h : q ∣ M
    · refine ⟨0, 0, ?_⟩
      intro j hd
      have hd' : q ∣ c j := by simpa using hd
      exact hq.not_dvd_one (by simpa only [(hcop j).gcd_eq_one] using Nat.dvd_gcd hd' h)
    · letI : Fact q.Prime := ⟨hq⟩
      have hM : (M : ZMod q) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff M q).1 hz)
      let u : ZMod q := (1 - (s : ZMod q)) / M
      let v : ZMod q := (-1 : ZMod q) / M
      have hu : (M : ZMod q) * u = 1 - s := by dsimp [u]; field_simp [hM] <;> ring
      have hv : (M : ZMod q) * v = -1 := by dsimp [v]; field_simp [hM] <;> ring
      refine ⟨u.val, v.val, ?_⟩
      intro j hdiv
      have hz := (ZMod.natCast_eq_zero_iff _ q).2 hdiv
      have hid := congrArg (fun n : ℕ => (n : ZMod q)) (factor j u.val v.val)
      change ((p j ^ (a j - 1) * (c j + m j * (u.val + j.val * v.val)) : ℕ) : ZMod q) =
        (((s + M * u.val) + j.val * (1 + M * v.val) : ℕ) : ZMod q) at hid
      rw [Nat.cast_mul, hz, mul_zero] at hid
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, hu, hv] at hid
      have hfalse : (0 : ZMod q) = 1 := by linear_combination hid
      exact zero_ne_one hfalse
  obtain ⟨u, v, hv⟩ := prime_patterns hs hp k c m (fun j => (hcoeff j).2.1) hlocal
  refine ⟨s + M * u, 1 + M * v, by omega, ?_⟩
  intro j
  have hp := (hcoeff j).1
  let q := c j + m j * (u + j.val * v)
  have hq : q.Prime := hv j
  have heq : p j ^ (a j - 1) * q = (s + M * u) + j.val * (1 + M * v) := factor j u v
  change ((s + M * u) + j.val * (1 + M * v)).primeFactorsList.length = a j
  rw [← heq, (Nat.perm_primeFactorsList_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero).length_eq,
    List.length_append, hp.primeFactorsList_pow, Nat.primeFactorsList_prime hq]
  simp only [List.length_replicate, List.length_cons, List.length_nil]
  have hj := ha j
  omega

end OMA.R_mo_314392_R2
