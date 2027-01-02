import OMAStatements.S_mo_383725_c2

/- Spectral comparison and almost-additivity adapted from the mo-383725 proof. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open Set (range)

namespace OMA.S_mo_383725_c2
open scoped Kronecker

private lemma diagonal_expect {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix d d ℂ) (b : d → ℝ) (i : d) :
    ((W * diagonal (fun j => (b j : ℂ)) * star W) i i).re =
      ∑ j, Complex.normSq (W i j) * b j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  change (W i j * (b j : ℂ) * (starRingEnd ℂ) (W i j)).re = _
  rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma unitary_row {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  simpa only [← Matrix.diagonal_one, Matrix.mul_one, diagonal_expect, mul_one,
    Matrix.diagonal_apply_eq, Complex.one_re] using
      (show (((W : Matrix d d ℂ) * diagonal (fun _ : d => ((1 : ℝ) : ℂ)) *
          (star W : Matrix d d ℂ)) i i).re = ((1 : Matrix d d ℂ) i i).re by
        simp)

private lemma unitary_column {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix.unitaryGroup d ℂ) (j : d) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.normSq_conj]
    using unitary_row (star W) j

set_option maxHeartbeats 800000 in
private lemma spectral_expect_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A).PosSemidef)
    (i : ι) :
    hA.eigenvalues i ≤ C +
      ∑ j, Complex.normSq ((star hA.eigenvectorUnitary * hB.eigenvectorUnitary) i j) *
        hB.eigenvalues j := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  let aut := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ)
    (star hA.eigenvectorUnitary)
  have hB' : aut B = Unitary.conjStarAlgAut ℂ _ W
      (diagonal (RCLike.ofReal ∘ hB.eigenvalues)) := by
    dsimp only [aut, W]
    rw [Unitary.conjStarAlgAut_mul_apply, ← hB.spectral_theorem]
  have hPSD : (aut ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A)).PosSemidef := by
    simpa only [aut, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose] using
      h.conjTranspose_mul_mul_same
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hii : 0 ≤ (aut ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A) i i).re :=
    (Complex.nonneg_iff.mp hPSD.diag_nonneg).1
  have hA' : aut A = diagonal (RCLike.ofReal ∘ hA.eigenvalues) :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_sub, map_add, map_smul, map_one, hA', hB'] at hii
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, diagonal_apply_eq, Function.comp_apply, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Unitary.conjStarAlgAut_apply] at hii
  let Wm : Matrix ι ι ℂ := W
  change 0 ≤ C + ((Wm * diagonal (fun j => (hB.eigenvalues j : ℂ)) *
      star Wm) i i).re - hA.eigenvalues i at hii
  rw [diagonal_expect] at hii
  exact sub_nonneg.mp hii

noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def decouple (A : Op I) (B : Op J) : Op (I × J) :=
  A ⊗ₖ (1 : Op J) + (1 : Op I) ⊗ₖ B

private lemma diagZ (A : Op I) (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ)
    (h : A = (U : Op I) * diagonal (fun i => (a i : ℂ)) * star (U : Op I)) :
    logZ A = Real.log (∑ i, Real.exp (a i)) := by
  unfold logZ
  rw [h, charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
    charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma spectralZ (A : Op I) (h : A.IsHermitian) :
    logZ A = Real.log (∑ i, Real.exp (h.eigenvalues i)) :=
  diagZ A h.eigenvectorUnitary h.eigenvalues h.spectral_theorem

set_option maxHeartbeats 800000 in
private lemma partition_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A).PosSemidef) :
    logZ A - logZ B ≤ C := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  have hp (i : ι) : Real.exp (hA.eigenvalues i) ≤
      Real.exp C * ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) := by
    have hJ : Real.exp (∑ j, Complex.normSq (W i j) * hB.eigenvalues j) ≤
        ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) :=
      convexOn_exp.map_sum_le (fun _ _ => Complex.normSq_nonneg _) (unitary_row W i)
        (fun _ _ => Set.mem_univ _)
    calc
      Real.exp (hA.eigenvalues i) ≤
        Real.exp (C + ∑ j, Complex.normSq (W i j) * hB.eigenvalues j) :=
          Real.exp_le_exp.mpr (spectral_expect_le A B hA hB C h i)
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
  have hsum : (∑ i, Real.exp (hA.eigenvalues i)) ≤
      Real.exp C * ∑ j, Real.exp (hB.eigenvalues j) := by
    calc
      _ ≤ ∑ i, Real.exp C * ∑ j, Complex.normSq (W i j) * Real.exp (hB.eigenvalues j) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.sum_mul, unitary_column, one_mul]
  have ha : 0 < ∑ i, Real.exp (hA.eigenvalues i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  have hb : 0 < ∑ j, Real.exp (hB.eigenvalues j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  have hlog := Real.log_le_log ha hsum
  rw [Real.log_mul (Real.exp_ne_zero _) hb.ne', Real.log_exp] at hlog
  rw [spectralZ A hA, spectralZ B hB]
  exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hlog)

private lemma bounded_subadditive {a : ℕ → ℝ} {C : ℝ} (ha₀ : a 0 = 0)
    (hC : 0 ≤ C) (h : ∀ m n, |a (m + n) - a m - a n| ≤ C) :
    Subadditive (fun n => a n + C) ∧
      BddBelow (range (fun n : ℕ => (a n + C) / (n : ℝ))) := by
  have hadd (m n : ℕ) := abs_le.mp (h m n)
  have hlow (n : ℕ) : (n : ℝ) * (a 1 - C) ≤ a n := by
    induction n with
    | zero => simp [ha₀]
    | succ n ih =>
      have hn := (hadd n 1).1
      rw [Nat.cast_succ]
      linarith
  refine ⟨fun m n => by have hn := (hadd m n).2; simpa only using
    (show a (m + n) + C ≤ a m + C + (a n + C) by linarith),
    ⟨min 0 (a 1 - C), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst n
    simp
  · apply (min_le_right (0 : ℝ) (a 1 - C)).trans
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    linarith [hlow n]

private lemma pressure_limit (a : ℕ → ℝ) (C : ℝ) (ha₀ : a 0 = 0) (hC : 0 ≤ C)
    (h : ∀ m n, |a (m + n) - a m - a n| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → |a n / (n : ℝ) - p| ≤ C / (n : ℝ) := by
  have hneg (m n : ℕ) : |(-a (m+n)) - (-a m) - (-a n)| ≤ C := by
    convert h m n using 1
    rw [← abs_neg (a (m+n) - a m - a n)]
    congr 1
    ring
  obtain ⟨hu, hub⟩ := bounded_subadditive ha₀ hC h
  obtain ⟨hv, hvb⟩ := bounded_subadditive (a := fun n => -a n) (by simp [ha₀]) hC hneg
  have h0 := tendsto_const_div_atTop_nhds_zero_nat C
  have tl (b : ℕ → ℝ) (p : ℝ)
      (hb : Tendsto (fun n : ℕ => (b n + C) / (n : ℝ)) atTop (𝓝 p)) :
      Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 p) := by
    simpa only [add_div, add_sub_cancel_right, sub_zero] using (hb.sub h0)
  have tu := tl a hu.lim (hu.tendsto_lim hub)
  have tv := tl (fun n => -a n) hv.lim (hv.tendsto_lim hvb)
  have heq : hu.lim = -hv.lim := tendsto_nhds_unique tu (by simpa only [neg_div, neg_neg] using tv.neg)
  refine ⟨hu.lim, tu, fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh := hu.lim_le_div hub hn.ne'
    rw [add_div] at hh
    linarith
  · have hh := hv.lim_le_div hvb hn.ne'
    have hh' : hv.lim ≤ (-a n + C) / (n : ℝ) := hh
    rw [add_div, neg_div] at hh'
    rw [heq]
    linarith


set_option maxHeartbeats 800000 in
private lemma productZ [Nonempty I] [Nonempty J] (A : Op I) (B : Op J)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    logZ (decouple A B) = logZ A + logZ B := by
  let U := ha.eigenvectorUnitary
  let V := hb.eigenvectorUnitary
  let W : Matrix.unitaryGroup (I × J) ℂ :=
    ⟨(U : Op I) ⊗ₖ (V : Op J), kronecker_mem_unitary U.property V.property⟩
  let a := ha.eigenvalues
  let b := hb.eigenvalues
  let D := diagonal (fun i => (a i : ℂ))
  let E := diagonal (fun j => (b j : ℂ))
  have hd : diagonal (fun x : I × J => ((a x.1 + b x.2 : ℝ) : ℂ)) = decouple D E := by
    unfold decouple D E
    rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal, diagonal_add]
    simp
  have hU : (U : Op I) * D * star (U : Op I) = A := ha.spectral_theorem.symm
  have hV : (V : Op J) * E * star (V : Op J) = B := hb.spectral_theorem.symm
  rw [diagZ _ W (fun x => a x.1 + b x.2) ?_, spectralZ A ha, spectralZ B hb]
  · rw [Fintype.sum_prod_type]
    simp only [Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
    exact Real.log_mul (by positivity) (by positivity)
  · rw [hd]
    simp only [decouple, W, mul_add, add_mul, star_eq_conjTranspose,
      conjTranspose_kronecker, ← mul_kronecker_mul, mul_one]
    simp only [← star_eq_conjTranspose, hU, hV]
    simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private lemma hermKron {A : Op I} {B : Op J} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_kronecker, ha.eq, hb.eq]

variable {d : ℕ} {K : Op (Fin d × Fin d)}
private lemma hermChain (hk : K.IsHermitian) (n : ℕ) : (chain K n).IsHermitian := by
  induction n with
  | zero => rw [chain]; exact isHermitian_zero
  | succ n ih =>
    cases n with
    | zero => rw [chain]; exact isHermitian_zero
    | succ n =>
      rw [chain]
      exact ((hermKron hk isHermitian_one).submatrix _).add
        ((hermKron isHermitian_one ih).submatrix _)

open scoped MatrixOrder Matrix.Norms.L2Operator
private def controlled (c : ℝ) (D : Op I) : Prop :=
  ((c : ℂ) • (1 : Op I) - D).PosSemidef ∧ ((c : ℂ) • (1 : Op I) + D).PosSemidef

private lemma localBound (hk : K.IsHermitian) : controlled ‖K‖ K := by
  have hs : IsSelfAdjoint K := hk
  have h := Matrix.le_iff.mp hs.le_algebraMap_norm_self
  have g := Matrix.le_iff.mp hs.neg.le_algebraMap_norm_self
  constructor
  · simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using h
  · simpa only [norm_neg, Algebra.algebraMap_eq_smul_one, Complex.coe_smul, sub_neg_eq_add] using g

omit [Fintype I] [Fintype J] in
private lemma pullBound {c : ℝ} {D : Op I} (h : controlled c D) (e : J ≃ I) :
    controlled c (D.submatrix e e) := by
  constructor
  · rw [← submatrix_one_equiv (α := ℂ) e]
    exact h.1.submatrix e
  · rw [← submatrix_one_equiv (α := ℂ) e]
    exact h.2.submatrix e

private lemma leftBound {c : ℝ} {D : Op I} (h : controlled c D) (J : Type) [DecidableEq J] [Fintype J] :
    controlled c ((1 : Op J) ⊗ₖ D) := by
  have ho : (1 : Op J).PosSemidef := PosSemidef.one
  have lin (A B : Op I) : (1 : Op J) ⊗ₖ (A - B) =
      (1 : Op J) ⊗ₖ A - (1 : Op J) ⊗ₖ B := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [mul_sub]
  constructor
  · simpa only [lin, kronecker_smul, one_kronecker_one]
      using ho.kronecker h.1
  · simpa only [kronecker_add, kronecker_smul, one_kronecker_one] using ho.kronecker h.2

private lemma rightBound {c : ℝ} {D : Op I} (h : controlled c D) (J : Type) [DecidableEq J] [Fintype J] :
    controlled c (D ⊗ₖ (1 : Op J)) := by
  have ho : (1 : Op J).PosSemidef := PosSemidef.one
  have lin (A B : Op I) : (A - B) ⊗ₖ (1 : Op J) =
      A ⊗ₖ (1 : Op J) - B ⊗ₖ (1 : Op J) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [sub_mul]
  constructor
  · simpa only [lin, smul_kronecker, one_kronecker_one] using h.1.kronecker ho
  · simpa only [add_kronecker, smul_kronecker, one_kronecker_one] using h.2.kronecker ho

private def shift (d m n : ℕ) :
    Config d (m+1) × Config d n ≃ Fin d × (Config d m × Config d n) :=
  (Equiv.prodCongr (peel d m) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

private def join (d n : ℕ) : (m : ℕ) → Config d m × Config d n ≃ Config d (n+m)
  | 0 => Equiv.uniqueProd _ _
  | m+1 => (shift d m n).trans
      ((Equiv.prodCongr (Equiv.refl _) (join d n m)).trans (peel d (n+m)).symm)

private lemma peel_join (n m : ℕ) (x : Config d (m+1) × Config d n) :
    peel d (n+m) (join d n (m+1) x) =
      ((peel d m x.1).1, join d n m ((peel d m x.1).2, x.2)) := by
  simp [join, shift]

private def defect (K : Op (Fin d × Fin d)) (m n : ℕ) : Op (Config d m × Config d n) :=
  (chain K (n+m)).submatrix (join d n m) (join d n m) - decouple (chain K m) (chain K n)

omit [Fintype I] [Fintype J] in
private lemma idProd (a b : I) (x y : J) :
    (1 : Op (I × J)) (a,x) (b,y) = (1 : Op I) a b * (1 : Op J) x y := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

omit [Fintype I] [Fintype J] in
private lemma idEquiv (e : I ≃ J) (x y : I) :
    (1 : Op J) (e x) (e y) = (1 : Op I) x y := by
  simp [Matrix.one_apply]

private lemma peel_join_two (n m : ℕ) (x : Config d (m+2) × Config d n) :
    peel d (n+m+1) (join d n (m+2) x) =
      ((peel d (m+1) x.1).1, join d n (m+1) ((peel d (m+1) x.1).2, x.2)) :=
  peel_join n (m+1) x

private lemma peel_join_one (n : ℕ) (x : Config d 1 × Config d n) :
    peel d n (join d n 1 x) = ((peel d 0 x.1).1, x.2) :=
  peel_join n 0 x

set_option maxHeartbeats 800000 in
private lemma stepDefect (m n : ℕ) :
    defect K (m+2) n = ((1 : Op (Fin d)) ⊗ₖ defect K (m+1) n).submatrix
      (shift d (m+1) n) (shift d (m+1) n) := by
  unfold defect decouple
  erw [chain.eq_3 K (n+m), chain.eq_3 K m]
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  have hab := (idEquiv (peel d (m+1)) a b).symm
  simp only [pairSites, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.prodAssoc_symm_apply, submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    peel_join_two, peel_join, shift, Equiv.prodAssoc_apply, kroneckerMap_apply]
  rw [hab]
  generalize peel d (m+1) a = u
  generalize peel d (m+1) b = v
  obtain ⟨i,u⟩ := u
  obtain ⟨j,v⟩ := v
  rw [idProd]
  erw [idEquiv (join d n m) ((peel d m u).2, x) ((peel d m v).2, y),
    idProd (peel d m u).2 (peel d m v).2 x y]
  ring!

set_option maxHeartbeats 800000 in
private lemma firstDefect (hk : K.IsHermitian) (n : ℕ) :
    controlled ‖K‖ (defect K 1 (n+1)) := by
  let e := (join d (n+1) 1).trans (pairSites d n)
  have he : defect K 1 (n+1) = (K ⊗ₖ (1 : Op (Config d n))).submatrix e e := by
    unfold defect decouple
    rw [chain.eq_3 K n, chain.eq_2 K, zero_kronecker, zero_add]
    ext ⟨a,x⟩ ⟨b,y⟩ : 1
    have hab := (idEquiv (peel d 0) a b).symm
    simp only [submatrix_apply, Matrix.add_apply, Matrix.sub_apply, e, Equiv.trans_apply, peel_join_one,
      kroneckerMap_apply]
    rw [hab]
    generalize peel d 0 a = u
    generalize peel d 0 b = v
    obtain ⟨i,u⟩ := u
    obtain ⟨j,v⟩ := v
    rw [idProd, Subsingleton.elim u v, Matrix.one_apply_eq, mul_one]
    exact add_sub_cancel_right _ _
  rw [he]
  exact pullBound (rightBound (localBound hk) _) e

private lemma cutBound (hk : K.IsHermitian) (m n : ℕ) :
    controlled ‖K‖ (defect K (m+1) (n+1)) := by
  induction m with
  | zero => exact firstDefect hk n
  | succ m ih =>
    rw [stepDefect]
    exact pullBound (leftBound ih _) _

private lemma compareZ [Nonempty I] {A B : Op I} {c : ℝ} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (h : controlled c (A - B)) : |logZ A - logZ B| ≤ c := by
  have h₁ := partition_le A B ha hb c (by
    rw [show (c : ℂ) • (1 : Op I) + B - A = (c : ℂ) • (1 : Op I) - (A - B) by abel]
    exact h.1)
  have h₂ := partition_le B A hb ha c (by
    rw [add_sub_assoc]
    exact h.2)
  exact abs_le.mpr ⟨by linarith, h₁⟩

private lemma freeZero : freeEnergy K 0 = 0 := by
  rw [freeEnergy, chain, diagZ _ 1 (fun _ => 0) (by simp)]
  simp [Config]

set_option maxHeartbeats 800000 in
private lemma freeCut [NeZero d] (hk : K.IsHermitian) (m n : ℕ) :
    |freeEnergy K (m+n) - freeEnergy K m - freeEnergy K n| ≤ ‖K‖ := by
  cases m with
  | zero => simp [freeZero]
  | succ m =>
    cases n with
    | zero => simp [freeZero]
    | succ n =>
      let e := join d (n+1) (m+1)
      have ha := hermChain hk (m+1)
      have hb := hermChain hk (n+1)
      have hc : (decouple (chain K (m+1)) (chain K (n+1))).IsHermitian :=
        (hermKron ha isHermitian_one).add (hermKron isHermitian_one hb)
      have h := compareZ ((hermChain hk _).submatrix e) hc (cutBound hk m n)
      have hre (A : Op (Config d (n+1+(m+1)))) :
          logZ (A.submatrix e e) = logZ A := by
        unfold logZ
        rw [show A.submatrix e e = reindex e.symm e.symm A by rfl, charpoly_reindex]
      rw [hre, productZ _ _ ha hb] at h
      unfold freeEnergy
      rw [Nat.add_comm (m+1) (n+1), ← abs_neg]
      convert h using 2
      ring

end
end OMA.S_mo_383725_c2

open OMA.S_mo_383725_c2
open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_383725_c2.main := by
  intro d inst K hk
  exact pressure_limit (freeEnergy K) ‖K‖ freeZero (norm_nonneg _) (freeCut hk)

