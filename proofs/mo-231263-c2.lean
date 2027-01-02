import OMAStatements.S_mo_231263_c2
import Mathlib
open OMA.S_mo_231263_c2

private lemma comm_identity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A.transpose = -A) (v : Fin d → ℝ) :
    block A 0 * off v - off v * block A 0 = off (A.mulVec v) := by
  have hh : -Matrix.replicateRow Unit (A.mulVec v) =
      Matrix.replicateRow Unit v * A := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hk : A k j = - A j k := congrFun (congrFun h j) k
    rw [hk]
    ring
  simp [block, off, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec, hh]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks]

private lemma conj_identity {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v) := by
  simp [block, off, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      mul_comm]

private lemma standard : Standard := fun d => by
  refine ⟨fun v w h => funext fun i => congrFun (congrFun h (.inl i)) (.inr ()), fun v w c => ?_, fun X => ⟨?_, fun ⟨hs, hz, hl⟩ => ⟨fun i => X (.inl i) (.inr ()), ?_⟩⟩, fun A h v => comm_identity A h v, fun Q _ v => conj_identity Q v⟩
  · ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks] <;> ring
  · rintro ⟨v, rfl⟩
    refine ⟨?_, by simp [off], by simp [off]⟩
    ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks]
  · have := fun j => congrFun (congrFun hs (.inl j)) (.inr ())
    simp at this
    ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks, hz, hl, this]

open Matrix
variable {n : ℕ}

private lemma invariant_zero (hn : 3 ≤ n)
    (ω : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (halt : ∀ v, ω v v = 0)
    (hinv : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
        ∀ v w, ω (A.mulVec v) w + ω v (A.mulVec w) = 0) : ω = 0 := by
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro j
  simp only [Pi.basisFun_apply, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst j
    exact halt _
  have hc : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [hij, show 2 < n by omega]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  let A : Matrix (Fin n) (Fin n) ℝ := single i k 1 - single k i 1
  have ha : A.transpose = -A := by simp [A, transpose_sub, transpose_single, neg_sub]
  have h := hinv A ha (Pi.single k 1) (Pi.single j 1)
  simp only [A, sub_mulVec, single_mulVec_eq] at h
  simpa [hk.1, hk.2, Ne.symm hk.1, Ne.symm hk.2,
    hij, Ne.symm hij] using h

private lemma skew_off (v : Fin n → ℝ) : (off v).transpose = -off v :=
  ((standard n).2.2.1 (off v) |>.mp ⟨v, rfl⟩).1

private lemma skew_comm {X Y : Ambient n} (hx : X.transpose = -X)
    (hy : Y.transpose = -Y) : (X * Y - Y * X).transpose = -(X * Y - Y * X) := by
  rw [transpose_sub, transpose_mul, transpose_mul, hx, hy, neg_mul_neg, neg_mul_neg, neg_sub]

private lemma no_covector (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) :
    ¬ HasOrbitCovector n r := by
  rintro ⟨μ, hrad⟩
  have hμ (X : Ambient n) (hx : X.transpose = -X) :
      velocity X = 0 ↔ ∀ Y : Ambient n, Y.transpose = -Y → μ (X * Y - Y * X) = 0 := by
    rw [← hrad X hx]
    constructor
    · intro h
      funext i
      change X i ⬝ᵥ Pi.single (.inr ()) r = 0
      rw [dotProduct_single]
      cases i with
      | inl j => exact mul_eq_zero.mpr (.inl (congrFun h j))
      | inr u =>
        cases u
        have he : X (.inr ()) (.inr ()) = -X (.inr ()) (.inr ()) :=
          congrFun (congrFun hx (.inr ())) (.inr ())
        exact mul_eq_zero.mpr (.inl (by linarith))
    · intro h
      funext i
      have he : X (.inl i) ⬝ᵥ Pi.single (.inr ()) r = 0 := congrFun h (.inl i)
      rw [dotProduct_single] at he
      exact (mul_eq_zero.mp he).resolve_right hr.ne'
  have add (v w : Fin n → ℝ) : off (v + w) = off v + off w := by
    simpa using (standard n).2.1 v w 1
  have sm (c : ℝ) (v : Fin n → ℝ) : off (c • v) = c • off v := by
    ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks]
  let ω := LinearMap.mk₂ ℝ (fun v w : Fin n → ℝ => μ (off v * off w - off w * off v))
    (by intros; rw [add, add_mul, mul_add, add_sub_add_comm, map_add])
    (by intros; rw [sm, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul])
    (by intros; rw [add, add_mul, mul_add, add_sub_add_comm, map_add])
    (by intros; rw [sm, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul])
  have hz : ω = 0 := by
    apply invariant_zero hn
    · intro v
      change μ (off v * off v - off v * off v) = 0
      simp
    intro A ha v w
    have hb : (block A 0).transpose = -block A 0 := by
      ext (i|i) (j|j)
      · exact congrFun (congrFun ha i) j
      all_goals simp [block, Matrix.fromBlocks]
    have h := (hμ _ hb).mp rfl _ (skew_comm (skew_off v) (skew_off w))
    simp only [ω, LinearMap.mk₂_apply]
    rw [← comm_identity A ha v, ← comm_identity A ha w, ← map_add]
    refine Eq.trans (congrArg μ ?_) h
    noncomm_ring
  let v : Fin n → ℝ := fun _ => 1
  have hv : velocity (off v) = 0 := by
    apply (hμ _ (skew_off v)).mpr
    intro Y hy
    let Z := Y - off (velocity Y)
    have hs : Z.transpose = -Z := by
      rw [show Z = Y - off (velocity Y) from rfl, transpose_sub, hy, skew_off]; abel
    have h0 : velocity Z = 0 := by
      funext i
      change Y (.inl i) (.inr ()) - Y (.inl i) (.inr ()) = 0
      exact sub_self _
    have h1 := (hμ Z hs).mp h0 _ (skew_off v)
    have h2 : μ (off v * off (velocity Y) - off (velocity Y) * off v) = 0 := by
      change ω v (velocity Y) = 0
      rw [hz]
      rfl
    rw [show off v * Y - Y * off v =
      (off v * off (velocity Y) - off (velocity Y) * off v) -
      (Z * off v - off v * Z) by unfold Z; noncomm_ring, map_sub, h1, h2, sub_zero]
  exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hv ⟨0, by omega⟩)

theorem OMA.solution : type_of% @OMA.S_mo_231263_c2.main :=
  ⟨standard, fun _ hn => ⟨invariant_zero hn, no_covector hn⟩⟩
