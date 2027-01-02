import OMAStatements.S_mo_453607_c2

namespace OMAPf

open OMA.S_mo_453607_c2

theorem single_isUnit {d : ℕ} (x : Fin d → ℤ) :
    IsUnit (AddMonoidAlgebra.single x (1 : ℚ) : LaurentPoly d) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-x) (1 : ℚ)) ?_
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]

theorem isUnit_eq_single {d : ℕ} (g : LaurentPoly d) (hg : IsUnit g) :
    ∃ (e : Fin d → ℤ) (c : ℚ), c ≠ 0 ∧ g = AddMonoidAlgebra.single e c := by
  classical
  obtain ⟨h, hgh⟩ := hg.exists_right_inv
  have hA : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [AddMonoidAlgebra.coeff_eq_zero] at h0
    rw [h0, zero_mul] at hgh
    exact zero_ne_one hgh
  have hB : h.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [AddMonoidAlgebra.coeff_eq_zero] at h0
    rw [h0, mul_zero] at hgh
    exact zero_ne_one hgh
  have hcard : g.coeff.support.card = 1 := by
    by_contra hne
    have hApos := hA.card_pos
    have hBpos := hB.card_pos
    have h1 : 1 < g.coeff.support.card * h.coeff.support.card := by
      have h2 : 2 ≤ g.coeff.support.card := by omega
      nlinarith
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h1
    rw [Finset.mem_product] at hp1 hp2
    have c1 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu1
    have c2 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu2
    rw [hgh] at c1 c2
    have n1 : g.coeff p1.1 * h.coeff p1.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp hp1.1) (Finsupp.mem_support_iff.mp hp1.2)
    have n2 : g.coeff p2.1 * h.coeff p2.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp hp2.1) (Finsupp.mem_support_iff.mp hp2.2)
    have e1 : p1.1 + p1.2 = 0 := by
      by_contra hx
      apply n1
      rw [← c1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg (Ne.symm hx)]
    have e2 : p2.1 + p2.2 = 0 := by
      by_contra hx
      apply n2
      rw [← c2, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg (Ne.symm hx)]
    have := hu1 hp2.1 hp2.2 (e2.trans e1.symm)
    exact hne12 (Prod.ext this.1.symm this.2.symm)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hne, heq⟩ := Finsupp.support_eq_singleton.mp he
  refine ⟨e, g.coeff e, hne, AddMonoidAlgebra.coeff_injective ?_⟩
  rw [AddMonoidAlgebra.coeff_single]
  exact heq

theorem pullback_single {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (e : Fin d → ℤ) (c : ℚ) :
    pullback W (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (W.transpose.mulVec e) c := by
  unfold pullback
  exact AddMonoidAlgebra.mapDomain_single

theorem partialDeriv_single {d : ℕ} (b : Fin d) (e : Fin d → ℤ) (c : ℚ) :
    partialDeriv b (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (e - Pi.single b 1) (c * (e b : ℚ)) := by
  unfold partialDeriv
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  rw [zero_mul, AddMonoidAlgebra.single_zero]

theorem transpose_mulVec_single {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (a : Fin d) :
    W.transpose.mulVec (Pi.single a 1) = fun j => W a j := by
  funext j
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

theorem jac_entry {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (a b : Fin d) :
    jacobianMatrix W a b =
      AddMonoidAlgebra.single ((fun j => W a j) - Pi.single b 1) ((W a b : ℤ) : ℚ) := by
  show partialDeriv b (pullback W (coord a)) = _
  unfold coord
  rw [pullback_single, transpose_mulVec_single, partialDeriv_single, one_mul]

theorem jac_eq {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) :
    jacobianMatrix W =
      Matrix.diagonal (fun a =>
          (AddMonoidAlgebra.single (fun j => W a j) (1 : ℚ) : LaurentPoly d)) *
        W.map (fun x : ℤ => (x : LaurentPoly d)) *
        Matrix.diagonal
          (fun b => (AddMonoidAlgebra.single (-Pi.single b 1) (1 : ℚ) : LaurentPoly d)) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  rw [jac_entry, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  · abel
  · ring

theorem det_jac {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) :
    (jacobianMatrix W).det =
      AddMonoidAlgebra.single (fun j => ∑ a, W a j - 1) ((W.det : ℤ) : ℚ) := by
  rw [jac_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← Int.cast_det, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  · funext j
    simp [Finset.sum_apply, Pi.single_apply] <;> ring
  · simp

theorem pfc_single {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (e : Fin d → ℤ) (c : ℚ) (r : ℕ) :
    pullbackFormCoeff W (AddMonoidAlgebra.single e c) r =
      AddMonoidAlgebra.single (W.transpose.mulVec e + r • (fun j => ∑ a, W a j - 1))
        (c * ((W.det : ℤ) : ℚ) ^ r) := by
  unfold pullbackFormCoeff
  rw [pullback_single, det_jac, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]

theorem ord_single {d : ℕ} (j : Fin d) (x : Fin d → ℤ) (c : ℚ) (hc : c ≠ 0) :
    ord j (AddMonoidAlgebra.single x c) = x j := by
  have hs : (AddMonoidAlgebra.single x c : LaurentPoly d).coeff.support = {x} := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc]
  unfold ord
  rw [dif_pos (by rw [hs]; exact Finset.singleton_nonempty x)]
  apply le_antisymm
  · apply Finset.min'_le
    rw [hs, Finset.image_singleton]
    exact Finset.mem_singleton_self _
  · apply Finset.le_min'
    intro y hy
    rw [hs, Finset.image_singleton, Finset.mem_singleton] at hy
    exact le_of_eq hy.symm

theorem ord_pfc {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (hW : IsUnit W.det) (j : Fin d)
    (e : Fin d → ℤ) (c : ℚ) (hc : c ≠ 0) (r : ℕ) :
    ord j (pullbackFormCoeff W (AddMonoidAlgebra.single e c) r) =
      ∑ a, W a j * e a + (r : ℤ) * (∑ a, W a j - 1) := by
  have hdet : ((W.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hW.ne_zero
  rw [pfc_single, ord_single _ _ _ (mul_ne_zero hc (pow_ne_zero _ hdet)), Pi.add_apply,
    Pi.smul_apply, nsmul_eq_mul]
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]

theorem logDisc_single {d : ℕ} (W : Matrix (Fin d) (Fin d) ℤ) (hW : IsUnit W.det) (j : Fin d)
    (e : Fin d → ℤ) (c : ℚ) (hc : c ≠ 0) (r : ℕ) (hr : 0 < r) :
    logDiscrepancy W j (AddMonoidAlgebra.single e c) r =
      ∑ a, ((e a : ℚ) / r + 1) * (W a j : ℚ) := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold logDiscrepancy discrepancy
  rw [ord_pfc W hW j e c hc r]
  have key : ∀ a, ((e a : ℚ) / r + 1) * (W a j : ℚ) = (W a j : ℚ) * e a / r + W a j := by
    intro a
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_comm (e a : ℚ)]
  simp only [key, Finset.sum_add_distrib, ← Finset.sum_div]
  push_cast
  rw [add_div, mul_div_cancel_left₀ _ hr']
  ring

theorem part1 (d : ℕ) (ι : Type) (v : ι → Fin d → ℤ) (g : LaurentPoly d) (r : ℕ)
    (hreg : IsRegPluricanonical v g r) :
    ∃ m : Fin d → ℚ,
        (∀ ρ : ι, ∑ a : Fin d, m a * (v ρ a : ℚ) = 1) ∧
        (∀ (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d), IsUnit W.det →
          logDiscrepancy W j g r = ∑ a : Fin d, m a * (W a j : ℚ)) ∧
        ((∀ w : Fin d → ℚ, (∀ ρ : ι, ∑ a : Fin d, w a * (v ρ a : ℚ) = 0) → w = 0) →
          ∀ m' : Fin d → ℚ, (∀ ρ : ι, ∑ a : Fin d, m' a * (v ρ a : ℚ) = 1) → m' = m) := by
  unfold IsRegPluricanonical at hreg
  obtain ⟨hr, hg, hρ⟩ := hreg
  obtain ⟨e, c, hc, rfl⟩ := isUnit_eq_single g hg
  have hrays : ∀ ρ : ι, ∑ a : Fin d, ((e a : ℚ) / r + 1) * (v ρ a : ℚ) = 1 := by
    intro ρ
    obtain ⟨W, j₀, hW, hcol, hord⟩ := hρ ρ
    have h1 := logDisc_single W hW j₀ e c hc r hr
    have h2 : logDiscrepancy W j₀ (AddMonoidAlgebra.single e c) r = 1 := by
      unfold logDiscrepancy discrepancy
      rw [hord]
      simp
    calc ∑ a : Fin d, ((e a : ℚ) / r + 1) * (v ρ a : ℚ)
        = ∑ a : Fin d, ((e a : ℚ) / r + 1) * (W a j₀ : ℚ) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hcol a]
      _ = logDiscrepancy W j₀ (AddMonoidAlgebra.single e c) r := h1.symm
      _ = 1 := h2
  refine ⟨fun a => (e a : ℚ) / r + 1, hrays, fun W j hW => logDisc_single W hW j e c hc r hr, ?_⟩
  intro hspan m' hm'
  have hz := hspan (fun a => m' a - ((e a : ℚ) / r + 1)) (fun ρ => by
    simp only [sub_mul, Finset.sum_sub_distrib, hm' ρ, hrays ρ, sub_self])
  funext a
  have ha := congrFun hz a
  simp only [Pi.zero_apply] at ha
  show m' a = (e a : ℚ) / r + 1
  linarith

theorem part2 (d : ℕ) (ι : Type) (v : ι → Fin d → ℤ) (m : Fin d → ℚ) (r : ℕ) (hr : 0 < r)
    (hz : ∀ a : Fin d, ∃ z : ℤ, (r : ℚ) * m a = (z : ℚ))
    (hm : ∀ ρ : ι, ∑ a : Fin d, m a * (v ρ a : ℚ) = 1) :
    ∃ g : LaurentPoly d,
        IsUnit g ∧
        (∀ (ρ : ι) (W : Matrix (Fin d) (Fin d) ℤ) (j₀ : Fin d),
          IsUnit W.det → (∀ a, W a j₀ = v ρ a) →
          ord j₀ (pullbackFormCoeff W g r) = 0) ∧
        (∀ (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d), IsUnit W.det →
          logDiscrepancy W j g r = ∑ a : Fin d, m a * (W a j : ℚ)) := by
  choose z hz using hz
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hm' : ∀ a, (((z a - (r : ℤ) : ℤ) : ℚ) / r + 1) = m a := by
    intro a
    push_cast
    rw [← hz a, sub_div, mul_div_cancel_left₀ _ hr', div_self hr', sub_add_cancel]
  have hformula : ∀ (W : Matrix (Fin d) (Fin d) ℤ) (j : Fin d), IsUnit W.det →
      logDiscrepancy W j (AddMonoidAlgebra.single (fun a => z a - (r : ℤ)) (1 : ℚ)) r =
        ∑ a : Fin d, m a * (W a j : ℚ) := by
    intro W j hW
    rw [logDisc_single W hW j _ 1 one_ne_zero r hr]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    show ((((z a - (r : ℤ)) : ℤ) : ℚ) / r + 1) * (W a j : ℚ) = m a * (W a j : ℚ)
    rw [hm' a]
  refine ⟨AddMonoidAlgebra.single (fun a => z a - (r : ℤ)) (1 : ℚ), single_isUnit _, ?_,
    hformula⟩
  intro ρ W j₀ hW hcol
  have h1 := hformula W j₀ hW
  have h2 : ∑ a : Fin d, m a * (W a j₀ : ℚ) = 1 := by
    rw [← hm ρ]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hcol a]
  rw [h2] at h1
  unfold logDiscrepancy discrepancy at h1
  have h3 : ((ord j₀ (pullbackFormCoeff W
      (AddMonoidAlgebra.single (fun a => z a - (r : ℤ)) (1 : ℚ)) r) : ℤ) : ℚ) = 0 := by
    have h4 : ((ord j₀ (pullbackFormCoeff W
        (AddMonoidAlgebra.single (fun a => z a - (r : ℤ)) (1 : ℚ)) r) : ℤ) : ℚ) / r = 0 := by
      linarith
    rcases div_eq_zero_iff.mp h4 with h | h
    · exact h
    · exact absurd h hr'
  exact_mod_cast h3

theorem exampleRays_zero (n : ℕ) : exampleRays n 0 = ![0, 1] := rfl

theorem exampleRays_one (n : ℕ) : exampleRays n 1 = ![(n : ℤ), 1] := rfl

theorem exampleConeMatrix_det (i : ℕ) : (exampleConeMatrix i).det = -1 := by
  rw [exampleConeMatrix, Matrix.det_fin_two_of]
  ring

theorem exampleConeMatrix_isUnit (i : ℕ) : IsUnit (exampleConeMatrix i).det := by
  rw [exampleConeMatrix_det]
  exact isUnit_one.neg

theorem rays_iff (n : ℕ) (hn : 0 < n) (m : Fin 2 → ℚ) :
    (∀ ρ : Fin 2, ∑ a : Fin 2, m a * (exampleRays n ρ a : ℚ) = 1) ↔ m = ![0, 1] := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [Fin.sum_univ_two, exampleRays_zero, exampleRays_one] at h0 h1
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hm0 : m 0 = 0 := by
      have h2 : m 0 * (n : ℚ) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hn'
    suffices hsuff : ∀ a, m a = ![0, 1] a from funext hsuff
    rw [Fin.forall_fin_two]
    simp [hm0, h0]
  · rintro rfl
    rw [Fin.forall_fin_two]
    simp [exampleRays_zero, exampleRays_one, Fin.sum_univ_two]

theorem cone_ineq (n : ℕ) (hn : 0 < n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (m : Fin 2 → ℤ)
    (hm : ∀ ρ : Fin 2, 0 ≤ ∑ a : Fin 2, m a * exampleRays n ρ a) (j : Fin 2) :
    0 ≤ (exampleConeMatrix i).transpose.mulVec m j := by
  have h0 := hm 0
  have h1 := hm 1
  simp [Fin.sum_univ_two, exampleRays_zero, exampleRays_one] at h0 h1
  have hi1' : (1 : ℤ) ≤ i := by exact_mod_cast hi1
  have hin' : (i : ℤ) ≤ n := by exact_mod_cast hin
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hA : 0 ≤ ((i : ℤ) - 1) * (m 0 * n + m 1) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ ((n : ℤ) - i + 1) * m 1 := mul_nonneg (by linarith) (by linarith)
  have hC : 0 ≤ (i : ℤ) * (m 0 * n + m 1) := mul_nonneg (by linarith) (by linarith)
  have hD : 0 ≤ ((n : ℤ) - i) * m 1 := mul_nonneg (by linarith) (by linarith)
  revert j
  rw [Fin.forall_fin_two]
  simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.transpose_apply]
  simp [exampleConeMatrix]
  constructor <;> nlinarith [hA, hB, hC, hD, hn']

theorem example_reg (n : ℕ) :
    ∃ g₀ : LaurentPoly 2, IsRegPluricanonical (exampleRays n) g₀ 1 := by
  refine ⟨AddMonoidAlgebra.single ![-1, 0] (1 : ℚ), ?_⟩
  unfold IsRegPluricanonical
  refine ⟨one_pos, single_isUnit _, ?_⟩
  rw [Fin.forall_fin_two]
  constructor
  · refine ⟨exampleConeMatrix 1, 0, exampleConeMatrix_isUnit 1, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      simp [exampleConeMatrix, exampleRays_zero]
    · rw [ord_pfc _ (exampleConeMatrix_isUnit 1) 0 _ 1 one_ne_zero 1]
      simp [exampleConeMatrix, Fin.sum_univ_two]
  · refine ⟨exampleConeMatrix n, 1, exampleConeMatrix_isUnit n, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      simp [exampleConeMatrix, exampleRays_one]
    · rw [ord_pfc _ (exampleConeMatrix_isUnit n) 1 _ 1 one_ne_zero 1]
      simp [exampleConeMatrix, Fin.sum_univ_two]

theorem example_logdisc (n : ℕ) (hn : 0 < n) (g : LaurentPoly 2) (r : ℕ)
    (hreg : IsRegPluricanonical (exampleRays n) g r) (i : ℕ) :
    logDiscrepancy (exampleConeMatrix i) 0 g r = 1 ∧
      logDiscrepancy (exampleConeMatrix i) 1 g r = 1 := by
  obtain ⟨m, hm, hformula, -⟩ := part1 2 (Fin 2) (exampleRays n) g r hreg
  have hm' := (rays_iff n hn m).mp hm
  subst hm'
  rw [hformula _ 0 (exampleConeMatrix_isUnit i), hformula _ 1 (exampleConeMatrix_isUnit i)]
  simp [exampleConeMatrix, Fin.sum_univ_two]

end OMAPf

theorem OMA.solution : type_of% @OMA.S_mo_453607_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d ι v g r hreg
    exact OMAPf.part1 d ι v g r hreg
  · intro d ι v m r hr hz hm
    exact OMAPf.part2 d ι v m r hr hz hm
  · intro n hn
    refine ⟨fun i hi1 hin => ⟨OMAPf.exampleConeMatrix_isUnit i, ?_⟩, OMAPf.example_reg n,
      OMAPf.rays_iff n hn, ?_⟩
    · intro m hm j
      exact OMAPf.cone_ineq n hn i hi1 hin m hm j
    · intro g r hreg i _ _
      exact OMAPf.example_logdisc n hn g r hreg i
