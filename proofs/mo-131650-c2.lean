import OMAStatements.S_mo_131650_c2
import Mathlib

/-!
Proof of the completing edition of mo-131650.

The parent part (`c M ≤ 36` and the conjecture) is the parent's proof on main (@marcusbuffett,
PR #58902), kept unchanged, with its final step as `parent`.

New part: the matrix `M0` below has `c M0 = 36`. We show that each of the 24 row permutations
`N` of `M0` has the right number of real eigenvalues:
* `realCount N` equals the number of real roots of the real characteristic polynomial
  (`realCount_eq`, via `Polynomial.filter_roots_map_range_eq_map_roots`);
* for the 12 odd permutations, `det N > 0` and the characteristic polynomial is positive on `ℝ`
  (a sum of squares certificate), so all 4 eigenvalues are non-real (`pos_case`);
* for the 12 even permutations, at most 2 eigenvalues are real: 3 is impossible since the
  eigenvalues sum to the real trace (`nonreal_ne_one`), and 4 is impossible by Laguerre's
  inequality `3 q'(s)^2 - 4 q(s) q''(s) ≥ 0` for a quartic with 4 real roots, which fails at an
  explicit point `s` (`roots_card_ne_four`; the identity
  `3 q'^2 - 4 q q'' = Σ_{i<j} (r_i - r_j)^2 Π_{k ≠ i, j} (s - r_k)^2` gives the inequality).
Summing gives `c M0 ≥ 12 · 1 + 12 · 2 = 36`, and the parent's bound gives equality.
-/


namespace OMA.P_mo_131650_c2

open Polynomial OMA.S_mo_131650_c2

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

lemma card_eigs (N : M4) : (eigs N).card = 4 := by
  unfold eigs
  rw [Matrix.charpoly_map,
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ (algebraMap ℝ ℂ).injective,
    Matrix.charpoly_natDegree_eq_dim]
  simp

lemma real_add_nonreal (N : M4) : realCount N + nonrealCount N = 4 := by
  unfold realCount nonrealCount
  rw [← Multiset.card_add, Multiset.filter_add_not, card_eigs]

lemma mem_eigs (N : M4) (r : ℝ) (h : N.charpoly.IsRoot r) : (r : ℂ) ∈ eigs N := by
  unfold eigs
  rw [Matrix.charpoly_map, mem_roots (Monic.ne_zero ((Matrix.charpoly_monic N).map _))]
  have := h.map (f := algebraMap ℝ ℂ)
  simpa using this

lemma mem_real (N : M4) (r : ℝ) (h : N.charpoly.IsRoot r) :
    (r : ℂ) ∈ (eigs N).filter (fun z => z.im = 0) :=
  Multiset.mem_filter.2 ⟨mem_eigs N r h, by simp⟩

lemma eval_zero_charpoly (N : M4) : N.charpoly.eval 0 = N.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero]
  norm_num

lemma real_ge_one (N : M4) (h : N.det = 0) : 1 ≤ realCount N := by
  have h0 : N.charpoly.IsRoot 0 := by
    simp only [IsRoot, eval_zero_charpoly, h]
  exact Multiset.card_pos_iff_exists_mem.2 ⟨_, mem_real N 0 h0⟩

lemma real_ge_two (N : M4) (h : N.det < 0) : 2 ≤ realCount N := by
  set q := N.charpoly with hqdef
  have hq0 : q.eval 0 < 0 := by rw [hqdef, eval_zero_charpoly]; exact h
  have hdeg : q.natDegree = 4 := by simp [q, Matrix.charpoly_natDegree_eq_dim]
  have hmon : q.Monic := Matrix.charpoly_monic N
  have t1 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q
    (by rw [degree_eq_natDegree hmon.ne_zero, hdeg]; norm_num)
    (by rw [hmon.leadingCoeff]; norm_num)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (t1.eventually (Filter.eventually_gt_atTop 0))
  have hpos : 0 < q.eval (max B 1) := hB _ (le_max_left _ _)
  have hB1 : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨a, ⟨ha0, -⟩, ha⟩ := intermediate_value_Icc hB1 q.continuous.continuousOn
    ⟨hq0.le, hpos.le⟩
  have ha' : 0 < a := lt_of_le_of_ne ha0 (by rintro rfl; linarith)
  set r := q.comp (-X) with hrdef
  have hr_lc : r.leadingCoeff = 1 := by
    rw [hrdef, comp_neg_X_leadingCoeff_eq, hdeg, hmon.leadingCoeff]; norm_num
  have hr_deg : r.natDegree = 4 := by
    rw [hrdef, natDegree_comp]; simp [hdeg]
  have t2 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r
    (by rw [degree_eq_natDegree (by intro h0; rw [h0] at hr_lc; simp at hr_lc), hr_deg]; norm_num)
    (by rw [hr_lc]; norm_num)
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.1 (t2.eventually (Filter.eventually_gt_atTop 0))
  have hneg : 0 < q.eval (-(max C 1)) := by
    have := hC (max C 1) (le_max_left _ _)
    simpa [hrdef, eval_comp] using this
  have hC1 : -(max C 1) ≤ (0 : ℝ) := by
    have : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    linarith
  obtain ⟨b, ⟨-, hb0⟩, hb⟩ := intermediate_value_Icc' hC1 q.continuous.continuousOn
    ⟨hq0.le, hneg.le⟩
  have hb' : b < 0 := lt_of_le_of_ne hb0 (by rintro rfl; linarith)
  have hab : (a : ℂ) ≠ (b : ℂ) := by
    intro e; have := Complex.ofReal_injective e; linarith
  have hnd : ({(a : ℂ), (b : ℂ)} : Multiset ℂ).Nodup := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact ⟨by simpa using hab, Multiset.nodup_singleton _⟩
  have hsub : ({(a : ℂ), (b : ℂ)} : Multiset ℂ) ≤ (eigs N).filter (fun z => z.im = 0) := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_real N a ha
    · exact mem_real N b hb
  have := Multiset.card_le_card hsub
  rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
  exact this

lemma pairs_le_two (N : M4) : nonrealCount N / 2 ≤ 2 := by
  have := real_add_nonreal N; omega

lemma pairs_le_one (N : M4) (h : N.det ≤ 0) : nonrealCount N / 2 ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · have := real_ge_two N h; have := real_add_nonreal N; omega
  · have := real_ge_one N h; have := real_add_nonreal N; omega

lemma det_swap_mul (M : M4) (i j : Fin 4) (hij : i ≠ j) (σ : Equiv.Perm (Fin 4)) :
    (M.submatrix (⇑(Equiv.swap i j * σ)) id).det = -(M.submatrix σ id).det := by
  rw [Matrix.det_permute, Matrix.det_permute, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  push_cast; ring

lemma pair_le (M : M4) (i j : Fin 4) (hij : i ≠ j) (σ : Equiv.Perm (Fin 4)) :
    nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2 ≤ 3 := by
  have hd := det_swap_mul M i j hij σ
  rcases le_or_gt (M.submatrix σ id).det 0 with h | h
  · have := pairs_le_one _ h; have := pairs_le_two (M.submatrix (⇑(Equiv.swap i j * σ)) id)
    omega
  · have := pairs_le_one (M.submatrix (⇑(Equiv.swap i j * σ)) id) (by rw [hd]; linarith)
    have := pairs_le_two (M.submatrix σ id)
    omega

lemma sum_pair (M : M4) (i j : Fin 4) :
    2 * c M = ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2) := by
  rw [Finset.sum_add_distrib]
  have h1 := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
    (fun σ : Equiv.Perm (Fin 4) => nonrealCount (M.submatrix σ id) / 2)
  simp only [Equiv.coe_mulLeft] at h1
  rw [h1, c]; ring

lemma card_perm4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

lemma c_le (M : M4) : c M ≤ 36 := by
  have h := sum_pair M 0 1
  have h2 : ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap (0 : Fin 4) 1 * σ)) id) / 2)
      ≤ ∑ _σ : Equiv.Perm (Fin 4), 3 :=
    Finset.sum_le_sum (fun σ _ => pair_le M 0 1 (by decide) σ)
  rw [Finset.sum_const, Finset.card_univ, card_perm4, smul_eq_mul] at h2
  omega

lemma swap_case (A B : M4) (hd : B.det = -A.det) (hA : nonrealCount A / 2 = 2)
    (hB : nonrealCount B / 2 = 1) : realCount A = 0 ∧ realCount B = 2 := by
  have hA0 : 0 < A.det := by
    by_contra hc; push_neg at hc; have := pairs_le_one A hc; omega
  have := real_ge_two B (by rw [hd]; linarith)
  have := real_add_nonreal A; have := real_add_nonreal B
  constructor <;> omega

-- The parent's final step (@marcusbuffett, PR #58902), unchanged.
theorem parent :
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M ≤ 36) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M = 36 → ∀ i j : Fin 4, i ≠ j →
      ((realCount M : ℤ) - realCount (M.submatrix (Equiv.swap i j) id)).natAbs = 2) := by
  refine ⟨c_le, fun M hM i j hij => ?_⟩
  have h := sum_pair M i j
  have hle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      nonrealCount (M.submatrix σ id) / 2
        + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2 ≤ 3 :=
    fun σ _ => pair_le M i j hij σ
  have hsum : ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2)
      = ∑ _σ : Equiv.Perm (Fin 4), 3 := by
    rw [← h, hM, Finset.sum_const, Finset.card_univ, card_perm4, smul_eq_mul]
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 hsum 1 (Finset.mem_univ _)
  rw [mul_one] at h1
  have hM1 : M.submatrix (⇑(1 : Equiv.Perm (Fin 4))) id = M := by
    rw [Equiv.Perm.coe_one]; exact Matrix.submatrix_id_id M
  rw [hM1] at h1
  have hd := det_swap_mul M i j hij 1
  rw [mul_one, hM1] at hd
  have hdA : M.det = -(M.submatrix (⇑(Equiv.swap i j)) id).det := by rw [hd]; ring
  have hA2 := pairs_le_two M
  have hB2 := pairs_le_two (M.submatrix (⇑(Equiv.swap i j)) id)
  rcases Nat.lt_or_ge (nonrealCount M / 2) 2 with hlt | hge
  · obtain ⟨e1, e2⟩ := swap_case _ _ hdA (by omega) (by omega)
    rw [e1, e2]; rfl
  · obtain ⟨e1, e2⟩ := swap_case _ _ hd (by omega) (by omega)
    rw [e1, e2]; rfl

-- New part.

def E1 (N : M4) : ℝ := N 0 0 + N 1 1 + N 2 2 + N 3 3
def E2 (N : M4) : ℝ := N 0 0*N 1 1 + N 0 0*N 2 2 + N 0 0*N 3 3 - N 0 1*N 1 0 - N 0 2*N 2 0 - N 0 3*N 3 0 + N 1 1*N 2 2 + N 1 1*N 3 3 - N 1 2*N 2 1 - N 1 3*N 3 1 + N 2 2*N 3 3 - N 2 3*N 3 2
def E3 (N : M4) : ℝ := N 0 0*N 1 1*N 2 2 + N 0 0*N 1 1*N 3 3 - N 0 0*N 1 2*N 2 1 - N 0 0*N 1 3*N 3 1 + N 0 0*N 2 2*N 3 3 - N 0 0*N 2 3*N 3 2 - N 0 1*N 1 0*N 2 2 - N 0 1*N 1 0*N 3 3 + N 0 1*N 1 2*N 2 0 + N 0 1*N 1 3*N 3 0 + N 0 2*N 1 0*N 2 1 - N 0 2*N 1 1*N 2 0 - N 0 2*N 2 0*N 3 3 + N 0 2*N 2 3*N 3 0 + N 0 3*N 1 0*N 3 1 - N 0 3*N 1 1*N 3 0 + N 0 3*N 2 0*N 3 2 - N 0 3*N 2 2*N 3 0 + N 1 1*N 2 2*N 3 3 - N 1 1*N 2 3*N 3 2 - N 1 2*N 2 1*N 3 3 + N 1 2*N 2 3*N 3 1 + N 1 3*N 2 1*N 3 2 - N 1 3*N 2 2*N 3 1
def E4 (N : M4) : ℝ := N 0 0*N 1 1*N 2 2*N 3 3 - N 0 0*N 1 1*N 2 3*N 3 2 - N 0 0*N 1 2*N 2 1*N 3 3 + N 0 0*N 1 2*N 2 3*N 3 1 + N 0 0*N 1 3*N 2 1*N 3 2 - N 0 0*N 1 3*N 2 2*N 3 1 - N 0 1*N 1 0*N 2 2*N 3 3 + N 0 1*N 1 0*N 2 3*N 3 2 + N 0 1*N 1 2*N 2 0*N 3 3 - N 0 1*N 1 2*N 2 3*N 3 0 - N 0 1*N 1 3*N 2 0*N 3 2 + N 0 1*N 1 3*N 2 2*N 3 0 + N 0 2*N 1 0*N 2 1*N 3 3 - N 0 2*N 1 0*N 2 3*N 3 1 - N 0 2*N 1 1*N 2 0*N 3 3 + N 0 2*N 1 1*N 2 3*N 3 0 + N 0 2*N 1 3*N 2 0*N 3 1 - N 0 2*N 1 3*N 2 1*N 3 0 - N 0 3*N 1 0*N 2 1*N 3 2 + N 0 3*N 1 0*N 2 2*N 3 1 + N 0 3*N 1 1*N 2 0*N 3 2 - N 0 3*N 1 1*N 2 2*N 3 0 - N 0 3*N 1 2*N 2 0*N 3 1 + N 0 3*N 1 2*N 2 1*N 3 0

lemma charpoly_eval (N : M4) (t : ℝ) :
    N.charpoly.eval t = t ^ 4 - E1 N * t ^ 3 + E2 N * t ^ 2 - E3 N * t + E4 N := by
  rw [Matrix.eval_charpoly]
  have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, E1, E2, E3, E4,
    h00, h01, h02, h12, h22, h32, Matrix.diagonal]
  ring

lemma charpoly_eq (N : M4) : N.charpoly =
    X ^ 4 - C (E1 N) * X ^ 3 + C (E2 N) * X ^ 2 - C (E3 N) * X + C (E4 N) := by
  apply Polynomial.funext; intro t
  rw [charpoly_eval]; simp

lemma realCount_eq (N : M4) : realCount N = N.charpoly.roots.card := by
  classical
  have h := Polynomial.filter_roots_map_range_eq_map_roots (f := algebraMap ℝ ℂ)
    (algebraMap ℝ ℂ).injective N.charpoly
  unfold realCount eigs
  rw [Matrix.charpoly_map, ← Multiset.card_map (algebraMap ℝ ℂ), ← h]
  congr 1
  apply Multiset.filter_congr
  intro z _
  constructor
  · intro hz; exact ⟨z.re, Complex.ext (by simp) (by simp [hz])⟩
  · rintro ⟨r, rfl⟩; simp

lemma nonreal_ne_one (N : M4) : nonrealCount N ≠ 1 := by
  classical
  intro h1
  unfold nonrealCount at h1
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp h1
  have htr := Matrix.trace_eq_sum_roots_charpoly (N.map (algebraMap ℝ ℂ))
  have hsplit := Multiset.filter_add_not (fun w : ℂ => w.im = 0) (eigs N)
  have him : (eigs N).sum.im = 0 := by
    unfold eigs; rw [← htr]; simp [Matrix.trace]
  rw [← hsplit, Multiset.sum_add] at him
  have hm : ∀ s : Multiset ℂ, s.sum.im = (s.map Complex.im).sum := fun s =>
    (map_multiset_sum Complex.imAddGroupHom s)
  have h0 : ((eigs N).filter (fun w : ℂ => w.im = 0)).sum.im = 0 := by
    rw [hm]; apply Multiset.sum_eq_zero; intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact (Multiset.mem_filter.mp hw).2
  have hz' : z ∈ (eigs N).filter (fun w : ℂ => w.im ≠ 0) := by rw [hz]; simp
  rw [Complex.add_im, h0, zero_add] at him
  have : (Multiset.filter (fun a => ¬a.im = 0) (eigs N)) = {z} := hz
  rw [this, Multiset.sum_singleton] at him
  exact (Multiset.mem_filter.mp hz').2 him

lemma roots_card_ne_four (N : M4) (s : ℝ)
    (hL : 3 * (4 * s ^ 3 - 3 * E1 N * s ^ 2 + 2 * E2 N * s - E3 N) ^ 2
      - 4 * (s ^ 4 - E1 N * s ^ 3 + E2 N * s ^ 2 - E3 N * s + E4 N)
        * (12 * s ^ 2 - 6 * E1 N * s + 2 * E2 N) < 0) :
    N.charpoly.roots.card ≠ 4 := by
  intro h4
  have hm := Matrix.charpoly_monic N
  have hdeg : N.charpoly.natDegree = 4 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [h4, hdeg])
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < N.charpoly.roots.card by omega)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have h3 : t.card = 3 := by
    have := congrArg Multiset.card ht; rw [Multiset.card_cons] at this; omega
  obtain ⟨b, c, d, rfl⟩ := Multiset.card_eq_three.mp h3
  rw [ht] at hprod
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hprod
  have hexp : (X - C a) * ((X - C b) * ((X - C c) * (X - C d))) =
      X ^ 4 - C (a + b + c + d) * X ^ 3 + C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2
        - C (a * b * c + a * b * d + a * c * d + b * c * d) * X + C (a * b * c * d) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, charpoly_eq] at hprod
  have k3 := congrArg (fun p => Polynomial.coeff p 3) hprod
  have k2 := congrArg (fun p => Polynomial.coeff p 2) hprod
  have k1 := congrArg (fun p => Polynomial.coeff p 1) hprod
  have k0 := congrArg (fun p => Polynomial.coeff p 0) hprod
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at k3 k2 k1 k0
  norm_num at k3 k2 k1 k0
  have e1 : E1 N = a + b + c + d := by linarith
  have e2 : E2 N = a * b + a * c + a * d + b * c + b * d + c * d := by linarith
  have e3 : E3 N = a * b * c + a * b * d + a * c * d + b * c * d := by linarith
  have e4 : E4 N = a * b * c * d := by linarith
  rw [e1, e2, e3, e4] at hL
  have key : 0 ≤ (a - b) ^ 2 * ((s - c) * (s - d)) ^ 2 + (a - c) ^ 2 * ((s - b) * (s - d)) ^ 2
      + (a - d) ^ 2 * ((s - b) * (s - c)) ^ 2 + (b - c) ^ 2 * ((s - a) * (s - d)) ^ 2
      + (b - d) ^ 2 * ((s - a) * (s - c)) ^ 2 + (c - d) ^ 2 * ((s - a) * (s - b)) ^ 2 := by
    positivity
  nlinarith [key]


lemma pos_case (N : M4) (v1 v2 v3 v4 : ℝ) (h1 : E1 N = v1) (h2 : E2 N = v2) (h3 : E3 N = v3)
    (h4 : E4 N = v4) (hpos : ∀ t : ℝ, 0 < t ^ 4 - v1 * t ^ 3 + v2 * t ^ 2 - v3 * t + v4) :
    nonrealCount N / 2 = 2 := by
  have h0 : N.charpoly.roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    have := (mem_roots (Matrix.charpoly_monic N).ne_zero).mp hr
    rw [IsRoot, charpoly_eval, h1, h2, h3, h4] at this
    linarith [hpos r]
  have hr := real_add_nonreal N
  rw [realCount_eq, h0] at hr
  simp at hr
  omega

lemma neg_case (N : M4) (v1 v2 v3 v4 : ℝ) (h1 : E1 N = v1) (h2 : E2 N = v2) (h3 : E3 N = v3)
    (h4 : E4 N = v4) (s : ℝ)
    (hL : 3 * (4 * s ^ 3 - 3 * v1 * s ^ 2 + 2 * v2 * s - v3) ^ 2
      - 4 * (s ^ 4 - v1 * s ^ 3 + v2 * s ^ 2 - v3 * s + v4)
        * (12 * s ^ 2 - 6 * v1 * s + 2 * v2) < 0) :
    1 ≤ nonrealCount N / 2 := by
  have h4' := roots_card_ne_four N s (by rw [h1, h2, h3, h4]; exact hL)
  have hr := real_add_nonreal N
  have h1' := nonreal_ne_one N
  rw [realCount_eq] at hr
  omega

def M0 : M4 := !![-4, -2, -1, 1; -3, 4, 0, 1; -2, -1, 3, -4; 0, 0, 3, 3]

lemma k0123 : 1 ≤ nonrealCount (M0.submatrix ![0, 1, 2, 3] id) / 2 :=
  neg_case _ (6) (-3) (-158) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (10) (by norm_num)

lemma k0132 : nonrealCount (M0.submatrix ![0, 1, 3, 2] id) / 2 = 2 :=
  pos_case _ (-1) (-40) (48) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (1/2) * t + (-87/4)), sq_nonneg (t + (-105/4) / (2 * (13/4)))])

lemma k0213 : nonrealCount (M0.submatrix ![0, 2, 1, 3] id) / 2 = 2 :=
  pos_case _ (-2) (-33) (-10) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (1) * t + (-21)), sq_nonneg (t + (52) / (2 * (8)))])

lemma k0231 : 1 ≤ nonrealCount (M0.submatrix ![0, 2, 3, 1] id) / 2 :=
  neg_case _ (-1) (2) (-12) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (35) (by norm_num)

lemma k0312 : 1 ≤ nonrealCount (M0.submatrix ![0, 3, 1, 2] id) / 2 :=
  neg_case _ (-8) (3) (164) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (-2) (by norm_num)

lemma k0321 : nonrealCount (M0.submatrix ![0, 3, 2, 1] id) / 2 = 2 :=
  pos_case _ (0) (-21) (-32) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (0) * t + (-45/2)), sq_nonneg (t + (32) / (2 * (24)))])

lemma k1023 : nonrealCount (M0.submatrix ![1, 0, 2, 3] id) / 2 = 2 :=
  pos_case _ (1) (12) (26) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (-1/2) * t + (-91/4)), sq_nonneg (t + (-195/4) / (2 * (229/4)))])

lemma k1032 : 1 ≤ nonrealCount (M0.submatrix ![1, 0, 3, 2] id) / 2 :=
  neg_case _ (-6) (9) (84) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (-14) (by norm_num)

lemma k1203 : 1 ≤ nonrealCount (M0.submatrix ![1, 2, 0, 3] id) / 2 :=
  neg_case _ (-2) (3) (10) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (-36) (by norm_num)

lemma k1230 : nonrealCount (M0.submatrix ![1, 2, 3, 0] id) / 2 = 2 :=
  pos_case _ (0) (-3) (78) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (0) * t + (-22)), sq_nonneg (t + (-78) / (2 * (41)))])

lemma k1302 : nonrealCount (M0.submatrix ![1, 3, 0, 2] id) / 2 = 2 :=
  pos_case _ (-8) (27) (-164) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (4) * t + (-25/4)), sq_nonneg (t + (214) / (2 * (47/2)))])

lemma k1320 : 1 ≤ nonrealCount (M0.submatrix ![1, 3, 2, 0] id) / 2 :=
  neg_case _ (1) (0) (-34) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (36) (by norm_num)

lemma k2013 : 1 ≤ nonrealCount (M0.submatrix ![2, 0, 1, 3] id) / 2 :=
  neg_case _ (-1) (-2) (22) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (0) (by norm_num)

lemma k2031 : nonrealCount (M0.submatrix ![2, 0, 3, 1] id) / 2 = 2 :=
  pos_case _ (0) (-29) (0) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (0) * t + (-91/4)), sq_nonneg (t + (0) / (2 * (33/2)))])

lemma k2103 : nonrealCount (M0.submatrix ![2, 1, 0, 3] id) / 2 = 2 :=
  pos_case _ (4) (-1) (110) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (-2) * t + (-31/2)), sq_nonneg (t + (-172) / (2 * (26)))])

lemma k2130 : 1 ≤ nonrealCount (M0.submatrix ![2, 1, 3, 0] id) / 2 :=
  neg_case _ (6) (-11) (-198) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (9) (by norm_num)

lemma k2301 : 1 ≤ nonrealCount (M0.submatrix ![2, 3, 0, 1] id) / 2 :=
  neg_case _ (-2) (-7) (80) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (0) (by norm_num)

lemma k2310 : nonrealCount (M0.submatrix ![2, 3, 1, 0] id) / 2 = 2 :=
  pos_case _ (-1) (-14) (-14) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (1/2) * t + (-45/2)), sq_nonneg (t + (73/2) / (2 * (123/4)))])

lemma k3012 : nonrealCount (M0.submatrix ![3, 0, 1, 2] id) / 2 = 2 :=
  pos_case _ (-6) (25) (-132) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (3) * t + (-16)), sq_nonneg (t + (228) / (2 * (48)))])

lemma k3021 : 1 ≤ nonrealCount (M0.submatrix ![3, 0, 2, 1] id) / 2 :=
  neg_case _ (2) (5) (0) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (29) (by norm_num)

lemma k3102 : 1 ≤ nonrealCount (M0.submatrix ![3, 1, 0, 2] id) / 2 :=
  neg_case _ (-1) (0) (0) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (-1/4) (by norm_num)

lemma k3120 : nonrealCount (M0.submatrix ![3, 1, 2, 0] id) / 2 = 2 :=
  pos_case _ (8) (35) (198) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (-4) * t + (-25/4)), sq_nonneg (t + (-248) / (2 * (63/2)))])

lemma k3201 : nonrealCount (M0.submatrix ![3, 2, 0, 1] id) / 2 = 2 :=
  pos_case _ (-1) (42) (-36) (528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (fun t => by nlinarith [sq_nonneg (t ^ 2 + (1/2) * t + (-91/4)), sq_nonneg (t + (235/4) / (2 * (349/4)))])

lemma k3210 : 1 ≤ nonrealCount (M0.submatrix ![3, 2, 1, 0] id) / 2 :=
  neg_case _ (0) (1) (-30) (-528)
    (by simp [E1, M0]; try norm_num) (by simp [E2, M0]; try norm_num) (by simp [E3, M0]; try norm_num) (by simp [E4, M0]; try norm_num)
    (28) (by norm_num)

lemma perm_cases (σ : Equiv.Perm (Fin 4)) :
    (Equiv.Perm.sign σ = 1 ∧ (⇑σ = ![0, 1, 2, 3] ∨ ⇑σ = ![0, 2, 3, 1] ∨ ⇑σ = ![0, 3, 1, 2] ∨ ⇑σ = ![1, 0, 3, 2] ∨ ⇑σ = ![1, 2, 0, 3] ∨ ⇑σ = ![1, 3, 2, 0] ∨ ⇑σ = ![2, 0, 1, 3] ∨ ⇑σ = ![2, 1, 3, 0] ∨ ⇑σ = ![2, 3, 0, 1] ∨ ⇑σ = ![3, 0, 2, 1] ∨ ⇑σ = ![3, 1, 0, 2] ∨ ⇑σ = ![3, 2, 1, 0])) ∨
    (Equiv.Perm.sign σ = -1 ∧ (⇑σ = ![0, 1, 3, 2] ∨ ⇑σ = ![0, 2, 1, 3] ∨ ⇑σ = ![0, 3, 2, 1] ∨ ⇑σ = ![1, 0, 2, 3] ∨ ⇑σ = ![1, 2, 3, 0] ∨ ⇑σ = ![1, 3, 0, 2] ∨ ⇑σ = ![2, 0, 3, 1] ∨ ⇑σ = ![2, 1, 0, 3] ∨ ⇑σ = ![2, 3, 1, 0] ∨ ⇑σ = ![3, 0, 1, 2] ∨ ⇑σ = ![3, 1, 2, 0] ∨ ⇑σ = ![3, 2, 0, 1])) := by
  revert σ; decide

lemma per_perm (σ : Equiv.Perm (Fin 4)) :
    (if Equiv.Perm.sign σ = 1 then 1 else 2) ≤ nonrealCount (M0.submatrix σ id) / 2 := by
  rcases perm_cases σ with ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [if_pos hs]
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    exacts [k0123, k0231, k0312, k1032, k1203, k1320, k2013, k2130, k2301, k3021, k3102, k3210]
  · rw [if_neg (by rw [hs]; decide)]
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    exacts [k0132.ge, k0213.ge, k0321.ge, k1023.ge, k1230.ge, k1302.ge, k2031.ge, k2103.ge, k2310.ge, k3012.ge, k3120.ge, k3201.ge]

lemma sum_v : (∑ σ : Equiv.Perm (Fin 4), (if Equiv.Perm.sign σ = 1 then 1 else 2 : ℕ)) = 36 := by
  decide

theorem attained : c M0 = 36 := by
  apply le_antisymm (c_le M0)
  unfold c
  rw [← sum_v]
  exact Finset.sum_le_sum (fun σ _ => per_perm σ)

end OMA.P_mo_131650_c2

theorem OMA.solution : type_of% @OMA.S_mo_131650_c2.main :=
  ⟨⟨OMA.P_mo_131650_c2.M0, OMA.P_mo_131650_c2.attained⟩, OMA.P_mo_131650_c2.parent⟩
