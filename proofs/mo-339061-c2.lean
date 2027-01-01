import OMAStatements.S_mo_339061_c2

open OMA.S_mo_339061_c2 MvPolynomial Finset
open scoped ContDiff
noncomputable section

private theorem shiftX (i : ℕ) : D (X i) = X (i+1) :=
  mkDerivation_X _ _ _

private theorem absent {n : ℕ} {w : List ℕ} (hw : w ∈ words n)
    (k : ℕ) (hk : n ≤ k) : w.count k = 0 := by
  induction n generalizing w with
  | zero =>
    simp [words] at hw
    simp [hw]
  | succ n ih =>
    rw [words, mem_map] at hw
    obtain ⟨⟨l,i⟩, h, rfl⟩ := hw
    obtain ⟨hl, hi⟩ := mem_product.mp h
    change i ∈ range (n+1) at hi
    rw [mem_range] at hi
    change (i :: l).count k = 0
    simp [ih hl (by omega), show i ≠ k by omega]

private def weight (s : Finset ℕ) (w : List ℕ) : MvPolynomial ℕ ℤ :=
  ∏ i ∈ s, X (w.count i)

private theorem step (s : Finset ℕ) (w : List ℕ) :
    D (weight s w) = ∑ i ∈ s, weight s (i :: w) := by
  induction s using Finset.induction_on with
  | empty => simp [weight, Derivation.map_one_eq_zero]
  | @insert a s ha ih =>
    have unchanged : weight s (a :: w) = weight s w := by
      apply prod_congr rfl
      intro i hi
      have h : a ≠ i := by rintro rfl; contradiction
      simp [h]
    have ins (v : List ℕ) : weight (insert a s) v = X (v.count a) * weight s v :=
      prod_insert ha
    rw [ins, Derivation.leibniz, smul_eq_mul, smul_eq_mul, shiftX, ih,
      sum_insert ha, ins, unchanged, add_comm, mul_comm (weight s w), mul_sum]
    congr 1
    · simp
    · apply sum_congr rfl
      intro i hi
      have h : i ≠ a := by rintro rfl; contradiction
      simp [ins, h]

private theorem expansion (n : ℕ) :
    T^[n] (X 0) = ∑ w ∈ words n, weight (range (n+1)) w := by
  induction n with
  | zero => simp [words, weight]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T, map_sum, mul_sum, words,
      sum_map, sum_product]
    apply sum_congr rfl
    intro w hw
    rw [step, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    change _ = weight (range (n+1+1)) (i :: w)
    unfold weight
    rw [prod_range_succ _ (n+1), mul_comm]
    simp [absent hw (n+1) (by omega), show i ≠ n+1 by omega]

private theorem counts (n : ℕ) (m : ℕ →₀ ℕ) :
    coeff m (T^[n] (X 0)) =
      (((words n).filter fun w => profile n w = m).card : ℤ) := by
  rw [expansion, coeff_sum, ← sum_boole]
  apply sum_congr rfl
  intro w _
  have h : weight (range (n+1)) w = monomial (profile n w) 1 := by
    rw [profile, monomial_sum_one]
    rfl
  rw [h, coeff_monomial]

private def jet (A g : ℝ → ℝ) (t : ℝ) : MvPolynomial ℕ ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) (fun k => iteratedDeriv k g (A t))

private theorem chain (A g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (ha : ∀ t, HasDerivAt A (g (A t)) t) (t : ℝ) (p : MvPolynomial ℕ ℤ) :
    HasDerivAt (fun x => jet A g x p) (jet A g t (T p)) t := by
  have jx (x : ℝ) (i : ℕ) : jet A g x (X i) = iteratedDeriv i g (A x) :=
    eval₂Hom_X' _ _ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    have dc : D (C a) = 0 := by rw [← MvPolynomial.algebraMap_eq, D.map_algebraMap]
    simp only [T, dc, mul_zero, jet, eval₂Hom_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [T, map_add, mul_add] at *
    exact hp.add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (fun x => iteratedDeriv i g (A x))
        (iteratedDeriv (i+1) g (A t) * g (A t)) t := by
      rw [iteratedDeriv_succ]
      exact ((hg.differentiable_iteratedDeriv i (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i)) (A t)).hasDerivAt).comp t (ha t)
    simp only [T, Derivation.leibniz, smul_eq_mul, shiftX, map_mul,
      map_add, jx, iteratedDeriv_zero] at hp ⊢
    convert! hp.mul hi using 1
    ring

private theorem flow (A g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (ha : ∀ t, HasDerivAt A (g (A t)) t) (n : ℕ) :
    iteratedDeriv (n+1) A = fun t => jet A g t (T^[n] (X 0)) := by
  induction n with
  | zero =>
    funext t
    simpa [iteratedDeriv_succ, jet, eval₂Hom_X'] using (ha t).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact (chain A g hg ha t _).deriv

theorem OMA.solution : type_of% @OMA.S_mo_339061_c2.main := by
  intro n
  refine ⟨counts n, ?_⟩
  intro A g hg h0 ha
  rw [flow A g hg ha n, expansion]
  simp only [weight, map_sum, map_prod, jet, eval₂Hom_X', h0]

end
