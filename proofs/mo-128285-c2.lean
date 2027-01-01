import OMAStatements.S_mo_128285_c2
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_128285_c2.main := by
  intro d hd Ω m μ hp Z X M start birth meas finiteZ finiteX mean branch
  let A := M.map Complex.ofRealHom
  have step (i : Fin d) (n : ℕ) (j : Fin d) :
      (∫ ω, (Z i (n+1) ω j : ℝ) ∂μ) =
      ∑ k, (∫ ω, (Z i n ω k : ℝ) ∂μ) * M k j := by
    let s := fun z : Fin d → ℕ => {ω | Z i n ω = z}
    have hs : ∀ z, MeasurableSet (s z) := fun z =>
      (meas i n) (measurableSet_singleton z)
    have dis : Pairwise (Function.onFun Disjoint s) := by
      intro z w h
      exact Set.disjoint_left.mpr fun ω hz hw =>
        h ((show Z i n ω = z from hz).symm.trans hw)
    have cover : (⋃ z, s z) = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨Z i n ω, rfl⟩
    let f := fun ω => ∑ k, (Z i n ω k : ℝ) * M k j
    have hf (k) := (finiteZ i n k).mul_const (M k j)
    have fi : Integrable f μ := integrable_finsetSum _ fun k _ => hf k
    have ef : (∫ ω, f ω ∂μ) = ∑ k, (∫ ω, (Z i n ω k : ℝ) ∂μ) * M k j := by
      unfold f
      rw [integral_finsetSum _ (fun k _ => hf k)]
      simp only [integral_mul_const]
    have split (g : Ω → ℝ) (hg : Integrable g μ) :
        (∫ ω, g ω ∂μ) = ∑' z, ∫ ω in s z, g ω ∂μ := by
      simpa only [cover, setIntegral_univ] using integral_iUnion hs dis
        (show IntegrableOn g (⋃ z, s z) μ from hg.integrableOn)
    rw [← ef, split _ (finiteZ i (n+1) j), split f fi]
    apply tsum_congr
    intro z
    have ix (k) (r) := (finiteX i n k r j).integrableOn (s := s z)
    rw [setIntegral_congr_fun (hs z) (g := fun ω =>
      ∑ k, ∑ r ∈ Finset.range (z k), (X i n k r j ω : ℝ)) (by
        intro ω h
        simp only [birth, show Z i n ω = z from h, Nat.cast_sum])]
    rw [setIntegral_congr_fun (hs z) (f := f)
      (g := fun _ => ∑ k, (z k : ℝ) * M k j) (by
        intro ω h
        simp only [f, show Z i n ω = z from h])]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ => ix k r),
      setIntegral_const, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun r _ => ix k r),
      Finset.sum_congr rfl (fun r hr => branch i n z k r (Finset.mem_range.mp hr) j)]
    rw [← mean k j]
    simp [s, mul_left_comm]
  have entries (n : ℕ) (i j : Fin d) :
      (A ^ n) i j = Complex.ofReal (∫ ω, (Z i n ω j : ℝ) ∂μ) := by
    induction n generalizing j with
    | zero =>
      by_cases h : i = j <;> simp [start, h]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, step]
      simp only [ih, Complex.ofReal_sum, Complex.ofReal_mul]
      rfl
  apply (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).congr'
  filter_upwards with n
  rw [Matrix.linfty_opNNNorm_def]
  have row (i : Fin d) : (∑ j, ‖(A ^ n) i j‖₊) =
      Real.toNNReal (∫ ω, (∑ j, (Z i n ω j : ℝ)) ∂μ) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (integral_nonneg fun ω => by positivity),
      NNReal.coe_sum, integral_finsetSum _ (fun j _ => finiteZ i n j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entries, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun ω => by positivity)]
  simp only [row]
