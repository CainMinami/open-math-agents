import OMAStatements.S_mo_468393_c2
import Mathlib

namespace W4fMo468393

open MvPolynomial OMA.S_mo_468393_c2

theorem eval_Psi {n : ℕ} (f : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ) :
    eval v (Psi n f) = ∑ σ : Equiv.Perm (Fin n), eval (fun i => ∑ j ∈ Finset.Iic i, v (σ j)) f := by
  unfold Psi
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_rename, ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
  congr 2
  funext i
  simp [Function.comp]

theorem eval_neg_odd {n r : ℕ} (hr : Odd r) {f : MvPolynomial (Fin n) ℚ} (hf : f.IsHomogeneous r)
    (v : Fin n → ℚ) : eval (fun i => - v i) f = - eval v f := by
  rw [eval_eq', eval_eq', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = r := by
    have h := hf (mem_support_iff.mp hd)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have : ∏ i, (- v i) ^ d i = - ∏ i, v i ^ d i := by
    simp_rw [fun i => neg_pow (v i) (d i)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, hr.neg_one_pow, neg_one_mul]
  rw [this, mul_neg]

/-- partial sums of the first `n` entries of an `(n+1)`-tuple -/
def ps {n : ℕ} (w : Fin (n + 1) → ℚ) (i : Fin n) : ℚ := ∑ j ∈ Finset.Iic i, w j.castSucc

theorem ps_rev {n : ℕ} (w : Fin (n + 1) → ℚ) (hw : ∑ i, w i = 0) (i : Fin n) :
    ps (fun k => w (Fin.rev k)) i = - ps w (Fin.rev i) := by
  have key : ∀ (u : Fin (n+1) → ℚ) (i : Fin n),
      ps u i = ∑ k : Fin (n+1), if (k : ℕ) ≤ i then u k else 0 := by
    intro u i
    rw [Fin.sum_univ_castSucc]
    have : ¬ ((Fin.last n : ℕ) ≤ i) := by simp
    rw [if_neg this, add_zero, ← Finset.sum_filter, ps]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
    exact Fin.le_def
  rw [key, key, ← Equiv.sum_comp Fin.revPerm, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := k.2
  have h2 := i.2
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  by_cases h : (k : ℕ) ≤ n - (i + 1)
  · rw [if_neg (by omega), if_pos (by omega), zero_add]
  · rw [if_pos (by omega), if_neg (by omega), add_zero]

theorem total_zero {n r : ℕ} (hr : Odd r) {f : MvPolynomial (Fin n) ℚ} (hs : f.IsSymmetric)
    (hf : f.IsHomogeneous r) (z : Fin (n + 1) → ℚ) (hz : ∑ i, z i = 0) :
    ∑ τ : Equiv.Perm (Fin (n + 1)), eval (ps (fun k => z (τ k))) f = 0 := by
  have h : ∑ τ : Equiv.Perm (Fin (n + 1)), eval (ps (fun k => z (τ k))) f =
      - ∑ τ : Equiv.Perm (Fin (n + 1)), eval (ps (fun k => z (τ k))) f := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin (n + 1))))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ps (fun k => z ((Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin (n + 1))) τ) k)) =
        fun i => - ps (fun k => z (τ k)) (Fin.rev i) := by
      funext i
      exact ps_rev (fun k => z (τ k)) (by rw [Equiv.sum_comp τ z, hz]) i
    rw [e, eval_neg_odd hr hf (fun i => ps (fun k => z (τ k)) (Fin.rev i))]
    congr 1
    conv_rhs => rw [← hs Fin.revPerm, eval_rename]
    rfl
  linarith

/-- extend a permutation of the first `n` entries by fixing the last -/
def ext' {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm

theorem ext'_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ext' σ i.castSucc = (σ i).castSucc := by
  simp [ext']

theorem relation {n r : ℕ} (hr : Odd r) {f : MvPolynomial (Fin n) ℚ} (hs : f.IsSymmetric)
    (hf : f.IsHomogeneous r) (z : Fin (n + 1) → ℚ) (hz : ∑ i, z i = 0) :
    ∑ τ : Equiv.Perm (Fin (n + 1)), eval (fun i : Fin n => z (τ i.castSucc)) (Psi n f) = 0 := by
  simp_rw [eval_Psi]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [← total_zero hr hs hf z hz]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (ext' σ))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  congr 1
  funext i
  simp only [ps, Equiv.coe_mulRight, Equiv.Perm.mul_apply, ext'_castSucc]

theorem sum_perm {α : Type} [Fintype α] [DecidableEq α] {M : Type} [AddCommMonoid M]
    (h : α → M) (a b : α) :
    ∑ τ : Equiv.Perm α, h (τ a) = ∑ τ : Equiv.Perm α, h (τ b) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b))]
  simp

theorem sum_perm_mul {α : Type} [Fintype α] [DecidableEq α] (h : α → ℚ) (a : α) :
    (Fintype.card α : ℚ) * ∑ τ : Equiv.Perm α, h (τ a) =
      (Fintype.card (Equiv.Perm α) : ℚ) * ∑ k, h k := by
  have : ∑ b : α, ∑ τ : Equiv.Perm α, h (τ b) = (Fintype.card α : ℚ) * ∑ τ : Equiv.Perm α, h (τ a) := by
    rw [Finset.sum_congr rfl fun b _ => sum_perm h b a]
    simp
  rw [← this, Finset.sum_comm]
  simp_rw [fun τ : Equiv.Perm α => Equiv.sum_comp τ h]
  simp

theorem lin_mem (n r : ℕ) : (∑ i : Fin n, X i : MvPolynomial (Fin n) ℚ) ^ r ∈ Lam n r := by
  constructor
  · intro σ
    rw [map_pow, map_sum]
    simp_rw [rename_X]
    rw [Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) ℚ))]
  · have h : (∑ i : Fin n, X i : MvPolynomial (Fin n) ℚ).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℚ i
    simpa using h.pow r

theorem not_surj {n r : ℕ} (hn : 2 ≤ n) (hr : Odd r) (h1 : r ≠ 1)
    (h : Set.BijOn (Psi n) (Lam n r) (Lam n r)) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨f, hf, hfe⟩ := h.surjOn (lin_mem (m + 2) r)
  let z : Fin (m + 2 + 1) → ℚ := Fin.cons 1 (Fin.cons 1 (Fin.cons (-2) (fun _ => 0)))
  have hz : ∑ i, z i = 0 := by
    simp only [z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; simp; norm_num
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hzr : ∑ i, (z i) ^ r = 2 - 2 ^ r := by
    simp only [z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp [hr0, hr.neg_pow]; ring
  have R := relation hr hf.1 hf.2 z hz
  rw [hfe] at R
  have R2 : ∑ τ : Equiv.Perm (Fin (m + 2 + 1)), (z (τ (Fin.last _))) ^ r = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← R]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have : ∑ i, z (τ i) = 0 := by rw [Equiv.sum_comp τ z, hz]
    rw [Fin.sum_univ_castSucc] at this
    rw [map_pow, map_sum]
    simp only [eval_X]
    rw [eq_neg_of_add_eq_zero_left this, hr.neg_pow]
  have R3 := sum_perm_mul (fun k => (z k) ^ r) (Fin.last _)
  rw [R2, hzr, mul_zero] at R3
  have hc : (Fintype.card (Equiv.Perm (Fin (m + 2 + 1))) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have : (2 : ℚ) ^ r = 2 ^ 1 := by
    rcases mul_eq_zero.mp R3.symm with h | h
    · exact absurd h hc
    · linarith
  exact h1 (pow_right_injective₀ (by norm_num) (by norm_num) this)

theorem bij_of_scalar {n r : ℕ} (c : ℚ) (hc : c ≠ 0) (h : ∀ f ∈ Lam n r, Psi n f = c • f) :
    Set.BijOn (Psi n) (Lam n r) (Lam n r) := by
  have hm : ∀ (d : ℚ), ∀ f ∈ Lam n r, d • f ∈ Lam n r := by
    intro d f hf
    refine ⟨hf.1.smul d, ?_⟩
    rw [← mem_homogeneousSubmodule]
    exact Submodule.smul_mem _ _ hf.2
  refine ⟨fun f hf => ?_, fun f hf g hg e => ?_, fun f hf => ⟨c⁻¹ • f, hm _ f hf, ?_⟩⟩
  · rw [h f hf]; exact hm c f hf
  · rw [h f hf, h g hg] at e
    exact smul_right_injective _ hc e
  · rw [h _ (hm _ f hf), smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem one_var (f : MvPolynomial (Fin 1) ℚ) : Psi 1 f = f := by
  unfold Psi
  rw [Fintype.sum_unique]
  have : (fun i : Fin 1 => ∑ j ∈ Finset.Iic i, (X j : MvPolynomial (Fin 1) ℚ)) = X := by
    funext i
    have : Finset.Iic i = {i} := by ext k; simp [Subsingleton.elim k i]
    rw [this, Finset.sum_singleton]
  rw [this, bind₁_X_left]
  have : ((default : Equiv.Perm (Fin 1)) : Fin 1 → Fin 1) = id := by
    funext i; exact Subsingleton.elim _ _
  rw [this, rename_id]; rfl

theorem deg_one {n : ℕ} (hn : 1 ≤ n) {f : MvPolynomial (Fin n) ℚ} (hf : f ∈ Lam n 1) :
    ∃ a : ℚ, f = a • ∑ i, X i := by
  have h0 : Fin n := ⟨0, hn⟩
  have h1 := (mem_homogeneousSubmodule 1 f).mpr hf.2
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  have hcc : ∀ i j, c i = c j := by
    intro i j
    have h := hf.1 (Equiv.swap i j)
    have h' := congrArg (eval (Pi.single i (1 : ℚ))) h
    have ev : ∀ τ : Equiv.Perm (Fin n), eval (Pi.single i (1 : ℚ)) (rename τ f) = c (τ.symm i) := by
      intro τ
      rw [← hc, eval_rename, map_sum, Finset.sum_eq_single (τ.symm i)]
      · simp
      · intro k _ hk
        have : τ k ≠ i := fun e => hk (by rw [← e, Equiv.symm_apply_apply])
        simp [this]
      · simp
    have e1 := ev (Equiv.swap i j)
    have e2 := ev 1
    rw [h', ← (show rename (1 : Equiv.Perm (Fin n)) f = f from hf.1 1), e2] at e1
    have e3 : (Equiv.symm (1 : Equiv.Perm (Fin n))) i = i := rfl
    rw [e3, Equiv.symm_swap, Equiv.swap_apply_left] at e1
    exact e1
  exact ⟨c h0, by rw [← hc, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hcc i h0]⟩

theorem psi_lin (n : ℕ) (hn : 1 ≤ n) : ∃ c : ℚ, c ≠ 0 ∧
    Psi n (∑ i, X i) = c • ∑ i, X i := by
  have h0 : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨h0⟩
  let S : MvPolynomial (Fin n) ℚ := ∑ τ : Equiv.Perm (Fin n), X (τ h0)
  have hS : (n : ℚ) • S = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) • ∑ i, X i := by
    have : ∑ b : Fin n, ∑ τ : Equiv.Perm (Fin n), (X (τ b) : MvPolynomial (Fin n) ℚ) = (n : ℚ) • S := by
      rw [Finset.sum_congr rfl fun b _ => sum_perm (fun k => (X k : MvPolynomial (Fin n) ℚ)) b h0]
      simp [S, Nat.cast_smul_eq_nsmul]
    rw [← this, Finset.sum_comm]
    simp_rw [fun τ : Equiv.Perm (Fin n) => Equiv.sum_comp τ (fun k => (X k : MvPolynomial (Fin n) ℚ))]
    simp [Nat.cast_smul_eq_nsmul]
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ∑ i : Fin n, (Finset.Iic i).card := ⟨_, rfl⟩
  have hN : Psi n (∑ i, X i) = (N : ℚ) • S := by
    unfold Psi
    simp only [map_sum, bind₁_X_right, rename_X]
    rw [Finset.sum_comm, Nat.cast_smul_eq_nsmul, hNd, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,
      Finset.sum_congr rfl fun b _ => sum_perm (fun k => (X k : MvPolynomial (Fin n) ℚ)) b h0,
      Finset.sum_const]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hN0 : (N : ℚ) ≠ 0 := by
    have : 0 < N := hNd ▸ Finset.sum_pos (fun i _ => Finset.card_pos.mpr ⟨i, by simp⟩) Finset.univ_nonempty
    exact_mod_cast this.ne'
  refine ⟨N * ((n : ℚ)⁻¹ * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)), ?_, ?_⟩
  · have : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    positivity
  · rw [hN, mul_smul, mul_smul, ← hS, smul_smul (n : ℚ)⁻¹, inv_mul_cancel₀ hn', one_smul]

theorem psi_smul (n : ℕ) (a : ℚ) (f : MvPolynomial (Fin n) ℚ) : Psi n (a • f) = a • Psi n f := by
  unfold Psi
  simp only [map_smul, Finset.smul_sum]

end W4fMo468393

open W4fMo468393 OMA.S_mo_468393_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_468393_c2.main := by
  intro n r hn
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    exact not_surj (by omega) (Nat.not_even_iff_odd.mp h1) h3 h
  · rintro (rfl | rfl)
    · exact bij_of_scalar 1 one_ne_zero fun f _ => by rw [one_var, one_smul]
    · obtain ⟨c, hc, h⟩ := psi_lin n hn
      refine bij_of_scalar c hc fun f hf => ?_
      obtain ⟨a, rfl⟩ := deg_one hn hf
      rw [psi_smul, h, smul_comm]
