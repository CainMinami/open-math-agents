import OMAStatements.S_mo_357497_c2
import Mathlib

open Finset

namespace ChainSignature

/-- The chain form `∑ aᵢ xᵢ² + 2 ∑ xᵢ xᵢ₊₁` in the first `N` variables. -/
noncomputable def chain (N : ℕ) (a x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, (a i * x i ^ 2 + if i + 1 < N then 2 * x i * x (i + 1) else 0)

noncomputable def sg (r : ℝ) : ℤ := (SignType.sign r : ℤ)

lemma sg_pos {r : ℝ} (h : 0 < r) : sg r = 1 := by simp [sg, sign_pos h]
lemma sg_neg {r : ℝ} (h : r < 0) : sg r = -1 := by simp [sg, sign_neg h]
lemma sg_zero : sg 0 = 0 := by simp [sg]
lemma sg_mul (r s : ℝ) : sg (r * s) = sg r * sg s := by simp [sg, sign_mul]
lemma sg_sq {r : ℝ} (h : r ≠ 0) : sg r * sg r = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sg_neg h]; norm_num
  · rw [sg_pos h]; norm_num
lemma abs_sg {r : ℝ} (h : r ≠ 0) : |sg r| = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sg_neg h]; norm_num
  · rw [sg_pos h]; norm_num

abbrev Fun := ℕ → ℝ

/-- Put a term in front of a sequence. -/
def cons {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i + 1 => f i

@[simp] lemma cons_zero {α : Type} (x : α) (f : ℕ → α) : cons x f 0 = x := rfl
@[simp] lemma cons_succ {α : Type} (x : α) (f : ℕ → α) (i : ℕ) : cons x f (i + 1) = f i := rfl

def pr (i : ℕ) : Fun →ₗ[ℝ] ℝ := LinearMap.proj i
def sh (j : ℕ) : Fun →ₗ[ℝ] Fun := LinearMap.funLeft ℝ ℝ (fun i => i + j)

lemma pr_apply (i : ℕ) (x : Fun) : pr i x = x i := rfl
lemma sh_apply (j : ℕ) (x : Fun) (i : ℕ) : sh j x i = x (i + j) := rfl

/-- Diagonalization of the chain form by completing squares; `D` is the sequence of leading minors up to scaling. -/
lemma core : ∀ (N : ℕ) (a D : ℕ → ℝ), D 0 ≠ 0 → (1 ≤ N → D 1 = a 0 * D 0) →
    (∀ k, k + 2 ≤ N → D (k + 2) = a (k + 1) * D (k + 1) - D k) →
    ∃ (w : ℕ → ℝ) (e : ℕ → Fun →ₗ[ℝ] ℝ),
      (∀ x, chain N a x = ∑ i ∈ range N, w i * (e i x) ^ 2) ∧
      (∀ x, (∀ i < N, e i x = 0) → ∀ i < N, x i = 0) ∧
      ∑ i ∈ range N, sg (w i) = ∑ k ∈ range N, sg (D k * D (k + 1)) ∧
      ∑ i ∈ range N, |sg (w i)| = N - if D N = 0 then 1 else 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a D h0 h1 h2
  rcases N with _ | N
  · exact ⟨fun _ => 0, fun _ => 0, by simp [chain], by simp, by simp, by simp [h0]⟩
  have hD1 := h1 (by omega)
  by_cases ha : a 0 = 0
  · rcases N with _ | M
    · refine ⟨fun _ => 0, fun i => pr i, ?_, ?_, ?_, ?_⟩
      · simp [chain, ha]
      · intro x hx i hi
        exact hx i hi
      · simp [hD1, ha]
      · simp [hD1, ha, sg_zero]
    · rw [ha, zero_mul] at hD1
      have hD2 : D 2 = - D 0 := by rw [h2 0 (by omega), hD1]; ring
      obtain ⟨w, e, hq, hi, hs, hs'⟩ := ih M (by omega) (fun i => a (i + 2)) (fun i => D (i + 2))
        (by simpa [hD2] using h0)
        (fun hM => by have := h2 1 (by omega); simp only [hD1, sub_zero] at this; simpa using this)
        (fun k hk => h2 (k + 2) (by omega))
      let L : Fun →ₗ[ℝ] ℝ := pr 0 + (a 1 / 2) • pr 1 + if 0 < M then pr 2 else 0
      have hL : ∀ x, L x = x 0 + a 1 / 2 * x 1 + if 0 < M then x 2 else 0 := by
        intro x
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, pr_apply, smul_eq_mul]
        split_ifs <;> simp [pr_apply]
      refine ⟨cons (1 / 2) (cons (-1 / 2) w),
        cons (pr 1 + L) (cons (pr 1 - L) fun i => (e i).comp (sh 2)),
        ?_, ?_, ?_, ?_⟩
      · intro x
        have h := hq (sh 2 x)
        rw [chain, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
        have h' : ∑ k ∈ range M, (a (k + 1 + 1) * x (k + 1 + 1) ^ 2 +
            if k + 1 + 1 + 1 < M + 1 + 1 then 2 * x (k + 1 + 1) * x (k + 1 + 1 + 1) else 0) =
            chain M (fun i => a (i + 2)) (sh 2 x) := by
          refine sum_congr rfl fun k _ => ?_
          rw [if_congr (show k + 1 + 1 + 1 < M + 1 + 1 ↔ k + 1 < M by omega) rfl rfl]
          rfl
        rw [h', h]
        simp only [cons_zero, cons_succ, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, pr_apply, hL, ha]
        by_cases hM : 0 < M
        · simp [hM]; ring
        · simp [hM]; ring
      · intro x hx
        have e0 : x 1 + L x = 0 := hx 0 (by omega)
        have e1 : x 1 - L x = 0 := hx 1 (by omega)
        have e2 := hi (sh 2 x) fun i hiM => hx (i + 2) (by omega)
        have x1 : x 1 = 0 := by linarith
        have hLx : L x = 0 := by linarith
        rw [hL, x1] at hLx
        have x0 : x 0 = 0 := by
          by_cases hM : 0 < M
          · have x2 : x 2 = 0 := e2 0 hM
            simpa [hM, x2] using hLx
          · simpa [hM] using hLx
        intro i hiN
        rcases i with _ | _ | i
        · exact x0
        · exact x1
        · exact e2 i (by omega)
      · rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
        simp only [cons_zero, cons_succ, zero_add, hD1, mul_zero, zero_mul, sg_zero, Nat.reduceAdd]
        rw [sg_pos (by norm_num : (0 : ℝ) < 1 / 2), sg_neg (by norm_num : (-1 / 2 : ℝ) < 0), hs]
        simp only [add_assoc, Nat.reduceAdd]
        norm_num
      · rw [sum_range_succ', sum_range_succ']
        simp only [cons_zero, cons_succ]
        rw [sg_pos (by norm_num : (0 : ℝ) < 1 / 2), sg_neg (by norm_num : (-1 / 2 : ℝ) < 0), hs']
        push_cast
        norm_num
        ring
  · have hD1' : D 1 ≠ 0 := by rw [hD1]; exact mul_ne_zero ha h0
    obtain ⟨w, e, hq, hi, hs, hs'⟩ := ih N (by omega) (fun i => a (i + 1) - if i = 0 then 1 / a 0 else 0)
      (fun i => D (i + 1)) hD1'
      (fun hN => by
        have := h2 0 (by omega)
        simp only [zero_add, if_true] at this ⊢
        rw [this, hD1]
        field_simp)
      (fun k hk => by simpa using h2 (k + 1) (by omega))
    let L : Fun →ₗ[ℝ] ℝ := pr 0 + if 0 < N then (1 / a 0) • pr 1 else 0
    have hL : ∀ x, L x = x 0 + if 0 < N then 1 / a 0 * x 1 else 0 := by
      intro x
      simp only [L, LinearMap.add_apply, pr_apply]
      split_ifs <;> simp [pr_apply]
    refine ⟨cons (a 0) w, cons L fun i => (e i).comp (sh 1),
      ?_, ?_, ?_, ?_⟩
    · intro x
      have h := hq (sh 1 x)
      rw [chain, sum_range_succ', sum_range_succ']
      have h' : chain N (fun i => a (i + 1) - if i = 0 then 1 / a 0 else 0) (sh 1 x) =
          ∑ k ∈ range N, (a (k + 1) * x (k + 1) ^ 2 +
            if k + 1 + 1 < N + 1 then 2 * x (k + 1) * x (k + 1 + 1) else 0) -
          if 0 < N then 1 / a 0 * x 1 ^ 2 else 0 := by
        have : (if 0 < N then 1 / a 0 * x 1 ^ 2 else 0) =
            ∑ k ∈ range N, if k = 0 then 1 / a 0 * x (k + 1) ^ 2 else 0 := by
          rw [sum_ite_eq' (range N) 0 (fun k => 1 / a 0 * x (k + 1) ^ 2)]
          simp
        rw [this, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        simp only [sh_apply, add_lt_add_iff_right]
        by_cases hk : k = 0
        · simp only [hk, if_true]; ring
        · simp only [hk, if_false]; ring
      simp only [cons_zero, cons_succ, LinearMap.comp_apply]
      rw [← h, h', hL]
      by_cases hN : 0 < N
      · rw [if_pos hN, if_pos hN, if_pos (show 0 + 1 < N + 1 by omega)]
        simp only [zero_add]
        field_simp
        ring
      · simp [hN]
    · intro x hx
      have e0 : L x = 0 := hx 0 (by omega)
      have e2 := hi (sh 1 x) fun i hiM => hx (i + 1) (by omega)
      rw [hL] at e0
      intro i hiN
      rcases i with _ | i
      · by_cases hN : 0 < N
        · have x1 : x 1 = 0 := e2 0 hN
          simpa [hN, x1] using e0
        · simpa [hN] using e0
      · exact e2 i (by omega)
    · rw [sum_range_succ', sum_range_succ']
      simp only [cons_zero, cons_succ, zero_add]
      rw [hs, hD1, show D 0 * (a 0 * D 0) = a 0 * (D 0 * D 0) by ring, sg_mul, sg_mul (D 0), sg_sq h0, mul_one]
    · rw [sum_range_succ']
      simp only [cons_zero, cons_succ]
      rw [hs', abs_sg ha]
      push_cast
      ring

end ChainSignature

namespace ChainSignature

open QuadraticMap QuadraticForm

/-- Extension of a vector by zero. -/
noncomputable def ext0 (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] Fun where
  toFun x i := if h : i < N then x ⟨i, h⟩ else 0
  map_add' x y := by funext i; by_cases h : i < N <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i < N <;> simp [h]

lemma ext0_apply (N : ℕ) (x : Fin N → ℝ) (i : Fin N) : ext0 N x i = x i := by
  simp [ext0]

/-- Signature of a form that is a sum of weighted squares of independent linear forms. -/
lemma signature_eq (N : ℕ) (Q : QuadraticForm ℝ (Fin N → ℝ)) (w : ℕ → ℝ) (e : ℕ → Fun →ₗ[ℝ] ℝ)
    (hq : ∀ x, Q x = ∑ i ∈ range N, w i * (e i (ext0 N x)) ^ 2)
    (hi : ∀ x, (∀ i < N, e i x = 0) → ∀ i < N, x i = 0) :
    (sigPos Q : ℤ) - sigNeg Q = ∑ i ∈ range N, sg (w i) ∧
    (sigPos Q : ℤ) + sigNeg Q = ∑ i ∈ range N, |sg (w i)| := by
  let E : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := LinearMap.pi fun i => (e i).comp (ext0 N)
  have hE : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext i
    rw [← ext0_apply N x i]
    exact hi _ (fun j hj => congrFun hx ⟨j, hj⟩) i i.2
  have heq : Equivalent Q (weightedSumSquares ℝ fun i : Fin N => w i) :=
    ⟨{ LinearEquiv.ofInjectiveEndo E hE with
        map_app' := fun x => by
          rw [weightedSumSquares_apply, hq, Finset.sum_range]
          refine sum_congr rfl fun i _ => ?_
          change w i * (E x i * E x i) = _
          simp only [E, LinearMap.pi_apply, LinearMap.comp_apply]
          ring }⟩
  rw [sigPos_of_equiv_weightedSumSquares heq, sigNeg_of_equiv_weightedSumSquares heq]
  have c1 : ({i : Fin N | 0 < w i}.ncard : ℤ) = ∑ i : Fin N, if 0 < w i then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    simp
  have c2 : ({i : Fin N | w i < 0}.ncard : ℤ) = ∑ i : Fin N, if w i < 0 then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    simp
  rw [c1, c2, Finset.sum_range, Finset.sum_range, ← sum_sub_distrib, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;> rcases lt_trichotomy (w i) 0 with h | h | h
  · simp [sg_neg h, h, h.not_gt]
  · simp [h, sg_zero]
  · simp [sg_pos h, h, h.not_gt]
  · simp [sg_neg h, h, h.not_gt]
  · simp [h, sg_zero]
  · simp [sg_pos h, h, h.not_gt]

open OMA.S_mo_357497_c2

lemma ext0_of_le (N : ℕ) (x : Fin N → ℝ) (i : ℕ) (h : ¬ i < N) : ext0 N x i = 0 := by
  simp [ext0, h]

lemma tri_sum (N : ℕ) (a : ℕ → ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin N, x i * ∑ j : Fin N,
      (if i = j then a i else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * x j =
      chain N a (ext0 N x) := by
  set y := ext0 N x with hy
  have hx : ∀ i : Fin N, x i = y i := fun i => (ext0_apply N x i).symm
  have inner : ∀ i : Fin N, ∑ j : Fin N, (if i.val + 1 = j.val then 1 else 0) * x j = y (i + 1) := by
    intro i
    simp only [hx]
    rw [← Finset.sum_range (fun j => (if i.val + 1 = j then 1 else 0) * y j)]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · exact (ext0_of_le N x _ h).symm
  have h1 : ∑ i : Fin N, x i * ∑ j : Fin N, (if i.val + 1 = j.val then 1 else 0) * x j =
      ∑ i : Fin N, y i * y (i + 1) := sum_congr rfl fun i _ => by rw [inner, hx]
  have h2 : ∑ i : Fin N, x i * ∑ j : Fin N, (if j.val + 1 = i.val then 1 else 0) * x j =
      ∑ i : Fin N, y i * y (i + 1) := by
    rw [← h1]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h0 : ∑ i : Fin N, x i * ∑ j : Fin N, (if i = j then a i else 0) * x j =
      ∑ i : Fin N, a i * y i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [hx]; ring
  have split : ∀ i j : Fin N, (if i = j then a i else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
      (if i = j then a i else 0) + (if i.val + 1 = j.val then 1 else 0) +
        (if j.val + 1 = i.val then (1 : ℝ) else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · by_cases h3 : i.val + 1 = j.val
      · simp [h, h3, show ¬ j.val + 1 = i.val by omega]
      · simp [h, h3]
  simp only [split, add_mul, sum_add_distrib, mul_add]
  rw [h0, h1, h2, chain, Finset.sum_range, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · ring
  · rw [hy, ext0_of_le N x _ h]; ring

lemma form_eq_chain (n : ℕ) (m : ℕ → ℤ) (x : Fin (n - 1) → ℝ) :
    intersectionForm n m x = chain (n - 1) (fun i => (-1) ^ (i + 1) * (m (i + 1) : ℝ)) (ext0 (n - 1) x) := by
  have h1 : intersectionForm n m x = ∑ i, x i * ∑ j, intersectionMatrix n m i j * x j := by
    simp [intersectionForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  rw [h1, ← tri_sum]
  rfl

/-- The signs relating leading minors and the determinants `det(v₀, v_k)`. -/
def eps : ℕ → ℤ
  | 0 => -1
  | k + 1 => (-1) ^ (k + 1) * eps k

lemma eps_sq (k : ℕ) : eps k * eps k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : ((-1 : ℤ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
    rw [eps]
    linear_combination h * (eps k * eps k) + ih

lemma sg_cast (r : ℤ) : sg (r : ℝ) = r.sign := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [sg_neg (by exact_mod_cast h), Int.sign_eq_neg_one_of_neg h]
  · rw [h]; simp [sg_zero]
  · rw [sg_pos (by exact_mod_cast h), Int.sign_eq_one_of_pos h]

lemma det_colMat (x y : Fin 2 → ℤ) : (colMat x y).det = x 0 * y 1 - y 0 * x 1 := by
  simp [colMat, Matrix.det_fin_two]

/-- The gluing integers in the form `v_{k+1} = v_{k-1} + m_k v_k`. -/
lemma gluing_rec {n : ℕ} {v : ℕ → Fin 2 → ℤ} {m : ℕ → ℤ} (h : IsGluingData n v m) (k : ℕ) (hk : k + 2 ≤ n)
    (i : Fin 2) : v (k + 2) i = v k i + m (k + 1) * v (k + 1) i := by
  have h1 := h.2 (k + 1) (by omega) (by omega)
  have hu : IsUnit (colMat (v (k + 1 - 1)) (v (k + 1))).det := by
    rw [h.1 (k + 1) (by omega) (by omega)]
    exact (isUnit_one.neg).pow _
  have h2 := Matrix.mul_nonsing_inv_cancel_left (colMat (v (k + 1 - 1)) (v (k + 1)))
    (colMat (v (k + 1)) (v (k + 1 + 1))) hu
  rw [h1] at h2
  have h3 := congrFun (congrFun h2 i) 1
  simp only [Nat.add_sub_cancel] at h3
  fin_cases i <;> simp [colMat, Matrix.mul_apply, Fin.sum_univ_two] at h3 ⊢ <;> linarith

end ChainSignature

open ChainSignature OMA.S_mo_357497_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_357497_c2.main := by
  intro n v m hn h
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let d : ℕ → ℤ := fun k => (colMat (v 0) (v k)).det
  have hd0 : d 0 = 0 := by simp only [d, det_colMat]; ring
  have hd1 : d 1 = -1 := by simpa [d] using h.1 1 le_rfl (by omega)
  have hrec : ∀ k, k + 2 ≤ N + 1 → d (k + 2) = d k + m (k + 1) * d (k + 1) := by
    intro k hk
    simp only [d, det_colMat, gluing_rec h k hk]
    ring
  let D : ℕ → ℝ := fun k => ((eps k * d (k + 1) : ℤ) : ℝ)
  obtain ⟨w, e, hq, hi, hs, hs'⟩ := core N (fun i => (-1) ^ (i + 1) * (m (i + 1) : ℝ)) D
    (by simp [D, eps, hd1])
    (fun hN => by
      have h2 := hrec 0 (by omega)
      have : eps 1 * d 2 = (-1) ^ 1 * m 1 * (eps 0 * d 1) := by
        simp only [zero_add] at h2
        rw [h2, hd0]; simp only [eps]; ring
      simp only [D, zero_add]
      exact_mod_cast this)
    (fun k hk => by
      have h2 := hrec (k + 1) (by omega)
      have h3 : ((-1 : ℤ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
      have : eps (k + 2) * d (k + 3) =
          (-1) ^ (k + 1 + 1) * m (k + 1 + 1) * (eps (k + 1) * d (k + 2)) - eps k * d (k + 1) := by
        rw [show k + 3 = k + 1 + 2 by ring, h2]
        simp only [eps, pow_succ (-1 : ℤ) (k + 1)]
        linear_combination (-(eps k * d (k + 1))) * h3
      simp only [D]
      exact_mod_cast this)
  have hfin := signature_eq N (intersectionForm (N + 1) m) w e
    (fun x => by rw [← hq]; exact form_eq_chain (N + 1) m x) hi
  constructor
  · refine hfin.1.trans (hs.trans ?_)
    refine Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp at hk ⊢; omega
    · intro k hk; simp at hk ⊢; omega
    · intro k hk; simp
    · intro k hk; simp at hk ⊢; omega
    · intro k _
      have h4 : (eps k * d (k + 1)) * (eps (k + 1) * d (k + 2)) = (-1) ^ (k + 1) * (d (k + 1) * d (k + 2)) := by
        simp only [eps]
        linear_combination ((-1) ^ (k + 1) * (d (k + 1) * d (k + 2))) * eps_sq k
      have h5 : D k * D (k + 1) = (((-1) ^ (k + 1) * (d (k + 1) * d (k + 2)) : ℤ) : ℝ) := by
        rw [← h4]; simp only [D]; push_cast; rfl
      rw [h5, sg_cast, Int.sign_mul]
      congr 1
      rcases neg_one_pow_eq_or ℤ (k + 1) with h6 | h6 <;> rw [h6] <;> rfl
  · have h6 : D N = 0 ↔ d (N + 1) = 0 := by
      have : eps N ≠ 0 := fun h0 => by have := eps_sq N; rw [h0] at this; simp at this
      simp only [D, Int.cast_eq_zero, mul_eq_zero, this, false_or]
    have h7 := hfin.2.trans hs'
    rw [show (colMat (v 0) (v (N + 1))).det = d (N + 1) from rfl, Ne, ← h6]
    change sigPos (intersectionForm (N + 1) m) + sigNeg (intersectionForm (N + 1) m) =
      N ↔ _
    by_cases h8 : D N = 0
    · simp only [h8, if_true] at h7 ⊢
      simp only [not_true, iff_false]
      omega
    · simp only [h8, if_false] at h7 ⊢
      simp only [not_false_iff, iff_true]
      omega
