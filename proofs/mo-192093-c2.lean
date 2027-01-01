import OMAStatements.S_mo_192093_c2

open Filter Topology
namespace OMA.S_mo_192093_c2

variable {S : Type} [Fintype S] [DecidableEq S]
variable {A : ℕ → Matrix S S ℝ} {M : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] in
private lemma entries :
    Tendsto A atTop (𝓝 M) ↔ ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (M i j)) := by
  have aux (g : ℕ → S → S → ℝ) (m : S → S → ℝ) :
      Tendsto g atTop (𝓝 m) ↔ ∀ i j, Tendsto (fun n => g n i j) atTop (𝓝 (m i j)) := by
    simp only [tendsto_pi_nhds]
  exact aux A M

private lemma step (A : ℕ → Matrix S S ℝ) (n : ℕ) :
    prodUpTo A (n+1) = prodUpTo A n * A (n+1) := by
  simp [prodUpTo, List.range_succ]

private lemma stochastic (h : ∀ n, IsTransition (A n)) (n : ℕ) :
    IsTransition (prodUpTo A n) := by
  induction n with
  | zero =>
    simp [prodUpTo, IsTransition, Matrix.one_apply]
    intros
    split <;> simp
  | succ n ih =>
    rw [step]
    constructor
    · intro i j
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) ((h _).1 k j)
    · intro i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (h (n+1)).2, mul_one, ih.2]

private lemma bounds (h : ∀ n, IsTransition (A n)) (n : ℕ) (i j : S) :
    prodUpTo A n i j ∈ Set.Icc (0 : ℝ) 1 := by
  have p := stochastic h n
  exact ⟨p.1 i j, (Finset.single_le_sum (f := prodUpTo A n i)
    (fun k _ => p.1 i k) (Finset.mem_univ j)).trans_eq (p.2 i)⟩

private lemma small (x y : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto (fun n => x n * y n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_)
    ((tendsto_zero_iff_abs_tendsto_zero _).1 hy)
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (hx n).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx n).2

private lemma avg {B : ℕ → Matrix S S ℝ} (hb : Tendsto B atTop (𝓝 M)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, B n) atTop (𝓝 M) := by
  apply entries.2
  intro i j
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] using
    (entries.1 hb i j).cesaro


private lemma subharmonic (h : ∀ n, IsTransition (A n)) (U : Matrix S S ℝ)
    (hu : ∀ᶠ n in atTop, ∀ i j, U i j ≤ (A n * U) i j) :
    ∃ L, Tendsto (fun n => prodUpTo A n * U) atTop (𝓝 L) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hu
  let f := fun (i j : S) (n : ℕ) => (prodUpTo A (n+b) * U) i j
  refine ⟨Matrix.of fun i j => ⨆ n, f i j n, entries.2 ?_⟩
  intro i j
  apply (tendsto_add_atTop_iff_nat b).1
  change Tendsto (f i j) atTop (𝓝 (⨆ n, f i j n))
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro n
    dsimp [f]
    rw [show n + 1 + b = n + b + 1 by omega, step, mul_assoc]
    simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hb (n+b+1) (by omega) k j) ((stochastic h _).1 i k)
  · refine ⟨∑ k, |U k j|, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [f]
    rw [Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro k _
    have hk := bounds h (n+b) i k
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hk.2)

private lemma errorLimit (h : ∀ n, IsTransition (A n)) (ha : Tendsto A atTop (𝓝 M)) :
    Tendsto (fun n => prodUpTo A (n+1) * (A (n+1+1) - M)) atTop (𝓝 0) := by
  apply entries.2
  intro i j
  have e (k : S) : Tendsto (fun n => A (n+1+1) k j - M k j) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (((entries.1 ha k j).comp (tendsto_add_atTop_nat 2)).sub_const (M k j))
  have t := tendsto_finsetSum Finset.univ (fun k _ =>
    small _ _ (fun n => bounds h (n+1) i k) (e k))
  simpa only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_const_zero, Matrix.zero_apply] using t

private lemma boundary (h : ∀ n, IsTransition (A n)) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • prodUpTo A (b n)) atTop (𝓝 0) := by
  apply entries.2
  intro i j
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_comm] using
    small _ _ (fun n => bounds h (b n) i j) t

private lemma coboundary (h : ∀ n, IsTransition (A n)) (ha : Tendsto A atTop (𝓝 M)) :
    Tendsto (fun n => cesaro A n * (1 - M)) atTop (𝓝 0) := by
  have t := ((boundary h (fun _ => 1)).sub (boundary h (fun n => n+1))).add
    (avg (errorLimit h ha))
  rw [sub_zero, add_zero] at t
  apply t.congr'
  filter_upwards with N
  have iden (n : ℕ) : prodUpTo A (n+1) * (1 - M) =
      (prodUpTo A (n+1) - prodUpTo A (n+1+1)) +
      prodUpTo A (n+1) * (A (n+1+1) - M) := by
    rw [step A (n+1), mul_sub, mul_one, mul_sub]
    abel
  simp only [cesaro, Matrix.smul_mul, Matrix.sum_mul, iden, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub' (fun n => prodUpTo A (n+1)), smul_add, smul_sub]

end OMA.S_mo_192093_c2

open OMA.S_mo_192093_c2

theorem OMA.solution : type_of% @OMA.S_mo_192093_c2.main := by
  intro S _ _ A M h _ ha
  rintro ⟨U, V, W, he, hu⟩
  obtain ⟨L, hl⟩ := subharmonic h U hu
  have t : Tendsto (fun n => cesaro A n * U) atTop (𝓝 L) := by
    simpa only [cesaro, Matrix.smul_mul, Matrix.sum_mul] using
      avg ((tendsto_add_atTop_iff_nat 1).2 hl)
  refine ⟨L * V, ?_⟩
  have lim := (t.mul_const V).add ((coboundary h ha).mul_const W)
  rw [zero_mul, add_zero] at lim
  apply lim.congr'
  filter_upwards with n
  rw [mul_assoc, mul_assoc, ← mul_add, ← he, mul_one]
