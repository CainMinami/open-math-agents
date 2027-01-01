import OMAStatements.S_mo_246898_c2
import Mathlib

open Matrix OMA.S_mo_246898_c2

namespace P246898

variable {n : ℕ}

abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

/-- the matrix with columns `v, e v, e² v, …` -/
def K (e : Mat n) (v : Fin n → ℝ) : Mat n := Matrix.of fun i j => ((e ^ (j : ℕ)) *ᵥ v) i

/-- the shift `b_j ↦ b_{j+1}` -/
def S (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem K_mulVec (e : Mat n) (v c : Fin n → ℝ) : K e v *ᵥ c = ∑ j, c j • ((e ^ (j : ℕ)) *ᵥ v) := by
  ext i
  simp [K, Matrix.mulVec, dotProduct, mul_comm]

theorem cyc (e : Mat n) (he : IsRegularNilpotent e) : ∃ v, (e ^ (n - 1)) *ᵥ v ≠ 0 := by
  by_contra! h
  exact he.2 (Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec])

theorem pow_zero_of_le (e : Mat n) (he : IsRegularNilpotent e) {k : ℕ} (hk : n ≤ k) : e ^ k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, he.1, zero_mul]

theorem K_unit (e : Mat n) (he : IsRegularNilpotent e) (v : Fin n → ℝ) (hv : (e ^ (n - 1)) *ᵥ v ≠ 0) :
    IsUnit (K e v).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨c, hc, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc
  have key : ∀ k : ℕ, ∀ hk : k < n, c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := congrArg (fun w => (e ^ (n - 1 - k)) *ᵥ w) h
      simp only [K_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
        Matrix.mulVec_zero] at h1
      rw [Finset.sum_eq_single ⟨k, hk⟩] at h1
      · have h2 : n - 1 - k + k = n - 1 := by omega
        simp only [h2] at h1
        exact (smul_eq_zero.1 h1).resolve_right hv
      · intro j _ hj
        have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        rcases lt_or_gt_of_ne hj' with h3 | h3
        · rw [show c j = 0 from ih j h3 j.2, zero_smul]
        · rw [pow_zero_of_le e he (by omega), Matrix.zero_mulVec, smul_zero]
      · simp
  funext i
  exact key i i.2

theorem K_shift (e : Mat n) (he : IsRegularNilpotent e) (v : Fin n → ℝ) : e * K e v = K e v * S n := by
  ext i j
  have h1 : (e * K e v) i j = ((e ^ ((j : ℕ) + 1)) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  rw [h1, Matrix.mul_apply]
  by_cases h : (j : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨j + 1, h⟩]
    · simp [S, K]
    · intro b _ hb
      have : (b : ℕ) ≠ j + 1 := fun h => hb (Fin.ext h)
      simp [S, this]
    · simp
  · rw [pow_zero_of_le e he (by omega), Matrix.zero_mulVec]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have : (b : ℕ) ≠ j + 1 := by have := b.2; omega
    simp [S, this]

/-- the centralizer of a regular nilpotent consists of scalar plus nilpotent matrices -/
theorem cent (hn : 2 ≤ n) (e : Mat n) (he : IsRegularNilpotent e) (c : Mat n) (hc : c * e = e * c) :
    ∃ (a : ℝ) (N : Mat n), IsNilpotent N ∧ c = a • (1 : Mat n) + N := by
  obtain ⟨v, hv⟩ := cyc e he
  have hu := K_unit e he v hv
  let a : Fin n → ℝ := (K e v)⁻¹ *ᵥ (c *ᵥ v)
  have ha : c *ᵥ v = ∑ j, a j • ((e ^ (j : ℕ)) *ᵥ v) := by
    rw [← K_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  let p : Mat n := ∑ j : Fin n, a j • e ^ (j : ℕ)
  have hcomm : ∀ k : ℕ, Commute c (e ^ k) := fun k => Commute.pow_right hc k
  have hp : c * K e v = p * K e v := by
    have col : ∀ (x : Mat n) (j : Fin n), (fun i => (x * K e v) i j) = x *ᵥ ((e ^ (j : ℕ)) *ᵥ v) :=
      fun x j => rfl
    ext i j
    refine congrFun (?_ : (fun i => (c * K e v) i j) = fun i => (p * K e v) i j) i
    have hpj : p * e ^ (j : ℕ) = ∑ i : Fin n, a i • e ^ ((j : ℕ) + i) := by
      simp only [p, Finset.sum_mul, smul_mul_assoc, ← pow_add]
      exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [col, col, Matrix.mulVec_mulVec, (hcomm j).eq, ← Matrix.mulVec_mulVec, ha,
      Matrix.mulVec_sum, Matrix.mulVec_mulVec, hpj, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
  have hcp : c = p := by
    have := congrArg (fun x => x * (K e v)⁻¹) hp
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu] using this
  have h0 : 0 < n := by omega
  refine ⟨a ⟨0, h0⟩, ∑ j ∈ Finset.univ.erase (⟨0, h0⟩ : Fin n), a j • e ^ (j : ℕ), ?_, ?_⟩
  · have hf : (∑ j ∈ Finset.univ.erase (⟨0, h0⟩ : Fin n), a j • e ^ (j : ℕ)) =
        e * ∑ j ∈ Finset.univ.erase (⟨0, h0⟩ : Fin n), a j • e ^ ((j : ℕ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hf]
    refine Commute.isNilpotent_mul_right ?_ ⟨n, he.1⟩
    exact Commute.sum_right _ _ _ fun j _ => ((Commute.refl e).pow_right _).smul_right _
  · rw [hcp]
    have := (Finset.add_sum_erase Finset.univ (fun j : Fin n => a j • e ^ (j : ℕ))
      (Finset.mem_univ (⟨0, h0⟩ : Fin n))).symm
    simpa [p] using this

theorem det_cent (a : ℝ) (N : Mat n) (hN : IsNilpotent N) : (a • (1 : Mat n) + N).det = a ^ n := by
  have h1 : (-N).charpoly = Polynomial.X ^ n := by
    have h2 : IsNilpotent (Matrix.toLin' (-N)) := by
      have := hN.neg.map (Matrix.toLinAlgEquiv' : Mat n ≃ₐ[ℝ] _)
      exact this
    have h3 := h2.charpoly_eq_X_pow_finrank
    rw [Matrix.charpoly_toLin'] at h3
    simpa using h3
  have h4 := Matrix.eval_charpoly (-N) a
  rw [h1] at h4
  simp only [Polynomial.eval_pow, Polynomial.eval_X, sub_neg_eq_add] at h4
  rw [h4, Matrix.smul_one_eq_diagonal]
  rfl

theorem levi (hn : 2 ≤ n) (e : Mat n) (L : Set (Mat n)) (he : IsRegularNilpotent e) (hL : IsRealLevi L)
    (heL : e ∈ L) : L = sl n := by
  obtain ⟨P, d, hP, rfl⟩ := hL
  obtain ⟨a, N, ⟨k, hk⟩, h⟩ := cent hn e he _ heL.2.symm
  have h1 : diagonal d = a • (1 : Mat n) + P⁻¹ * N * P := by
    have h2 := congrArg (fun x => P⁻¹ * x * P) h
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hP] at h2
    rw [← h2]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  have h3 : diagonal (fun i => d i - a) = P⁻¹ * N * P := by
    have : diagonal (fun i => d i - a) = diagonal d - a • (1 : Mat n) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    rw [this, h1, add_sub_cancel_left]
  have h4 : ∀ j : ℕ, (P⁻¹ * N * P) ^ j = P⁻¹ * N ^ j * P := by
    intro j
    induction j with
    | zero => simp [Matrix.nonsing_inv_mul _ hP]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      calc P⁻¹ * N ^ j * P * (P⁻¹ * N * P) = P⁻¹ * N ^ j * (P * P⁻¹) * N * P := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hP]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have h5 : ∀ i, d i = a := by
    intro i
    have h6 := congrArg (fun x => x ^ k) h3
    simp only [h4, hk, Matrix.diagonal_pow, Matrix.mul_zero, Matrix.zero_mul] at h6
    have h7 := congrFun (congrFun h6 i) i
    rw [Matrix.diagonal_apply_eq] at h7
    have h8 : d i - a = 0 := eq_zero_of_pow_eq_zero h7
    linarith
  have h9 : P * diagonal d * P⁻¹ = a • (1 : Mat n) := by
    have : diagonal d = a • (1 : Mat n) := by
      rw [Matrix.smul_one_eq_diagonal]; congr 1; funext i; exact h5 i
    rw [this]
    simp [Matrix.mul_nonsing_inv _ hP]
  rw [h9]
  ext x
  simp

theorem glconj (e e' : Mat n) (he : IsRegularNilpotent e) (he' : IsRegularNilpotent e') :
    ∃ g : Mat n, IsUnit g.det ∧ g * e = e' * g := by
  obtain ⟨v, hv⟩ := cyc e he
  obtain ⟨w, hw⟩ := cyc e' he'
  have hu := K_unit e he v hv
  have hu' := K_unit e' he' w hw
  have hs := K_shift e he v
  have hs' := K_shift e' he' w
  have h1 : (K e v)⁻¹ * e = S n * (K e v)⁻¹ := by
    calc (K e v)⁻¹ * e = (K e v)⁻¹ * (e * K e v) * (K e v)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = _ := by rw [hs, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  refine ⟨K e' w * (K e v)⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hu'.mul (Matrix.isUnit_nonsing_inv_det _ hu)
  · rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← hs', Matrix.mul_assoc]

theorem scale (hn : 2 ≤ n) (e e' g : Mat n) (hg : 0 < g.det) (h : g * e = e' * g) : SLConj e e' := by
  have hn0 : n ≠ 0 := by omega
  have h1 : ((g.det⁻¹) ^ ((n : ℝ)⁻¹)) ^ n = g.det⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hn0
  have hd : (((g.det⁻¹) ^ ((n : ℝ)⁻¹)) • g).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, h1, inv_mul_cancel₀ hg.ne']
  refine ⟨((g.det⁻¹) ^ ((n : ℝ)⁻¹)) • g, hd, ?_⟩
  rw [Matrix.smul_mul, h, ← Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hd]; exact isUnit_one),
    Matrix.mul_one]

theorem S_reg (hn : 2 ≤ n) : IsRegularNilpotent (S n) := by
  have key : ∀ k : ℕ, ∀ i j : Fin n, ((S n) ^ k) i j = if (i : ℕ) = j + k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro i j; simp [Matrix.one_apply, Fin.ext_iff]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : (j : ℕ) + 1 < n
      · rw [Finset.sum_eq_single ⟨j + 1, h⟩]
        · rw [ih]; simp [S, add_assoc, add_comm 1 k]
        · intro b _ hb
          have : (b : ℕ) ≠ j + 1 := fun h => hb (Fin.ext h)
          simp [S, this]
        · simp
      · rw [if_neg (by have := i.2; omega)]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : (b : ℕ) ≠ j + 1 := by have := b.2; omega
        simp [S, this]
  constructor
  · ext i j
    rw [key, if_neg (by have := i.2; omega)]; rfl
  · intro h
    have h1 := key (n - 1) ⟨n - 1, by omega⟩ ⟨0, by omega⟩
    rw [h] at h1
    simp at h1

def H (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => 2 * (i : ℝ) - (n - 1)

def T (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then (i + 1 : ℝ) * (n - 1 - i) else 0

theorem trip : IsTriple (S n) (H n) (T n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [H, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, S,
      Matrix.of_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]; push_cast; ring
    · ring
  · ext i j
    simp only [H, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, T,
      Matrix.of_apply, smul_eq_mul, Matrix.neg_apply]
    split_ifs with h
    · rw [h]; push_cast; ring
    · ring
  · have h1 : S n * T n = diagonal fun i : Fin n => (i : ℝ) * (n - i) := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases h : (i : ℕ) = 0
      · rw [Finset.sum_eq_zero]
        · by_cases hij : i = j
          · subst hij; simp [h]
          · rw [Matrix.diagonal_apply_ne _ hij]
        · intro b _
          simp [S, h]
      · have hi := i.2
        rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
        · have e1 : (i : ℕ) = i - 1 + 1 := by omega
          have e2 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have e3 : S n i ⟨i - 1, by omega⟩ = 1 := if_pos e1
          have e4 : T n ⟨i - 1, by omega⟩ j = if (j : ℕ) = i then (i : ℝ) * (n - i) else 0 := by
            simp only [T, Matrix.of_apply, e2, ← e1]
            congr 1
            ring
          rw [e3, e4, one_mul]
          by_cases hij : i = j
          · subst hij; simp
          · rw [Matrix.diagonal_apply_ne _ hij, if_neg (fun h => hij (Fin.ext h.symm))]
        · intro b _ hb
          have : ¬ (i : ℕ) = b + 1 := fun h => hb (Fin.ext (by simp; omega))
          simp [S, this]
        · simp
    have h2 : T n * S n = diagonal fun i : Fin n => (i + 1 : ℝ) * (n - 1 - i) := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases h : (i : ℕ) + 1 < n
      · rw [Finset.sum_eq_single ⟨i + 1, h⟩]
        · by_cases hij : i = j
          · subst hij; simp [S, T]
          · rw [Matrix.diagonal_apply_ne _ hij]
            have : ¬ (i : ℕ) = j := fun h => hij (Fin.ext h)
            simp [S, this]
        · intro b _ hb
          have : ¬ (b : ℕ) = i + 1 := fun h => hb (Fin.ext h)
          simp [T, this]
        · simp
      · have hi : (n : ℝ) = i + 1 := by
          have := i.2
          have h3 : n = i + 1 := by omega
          exact_mod_cast h3
        rw [Finset.sum_eq_zero]
        · by_cases hij : i = j
          · subst hij; rw [Matrix.diagonal_apply_eq, hi]; ring
          · rw [Matrix.diagonal_apply_ne _ hij]
        · intro b _
          have : ¬ (b : ℕ) = i + 1 := by have := b.2; omega
          simp [T, this]
    rw [h1, h2, Matrix.diagonal_sub, H]
    congr 1
    funext i
    ring

def D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => if (i : ℕ) = 0 then -1 else 1

theorem DD : D n * D n = 1 := by
  rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

theorem D_det (hn : 2 ≤ n) : (D n).det = -1 := by
  rw [D, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Fin.ext h)]
  · simp

theorem conjD_mul (x y : Mat n) : (D n * x * D n) * (D n * y * D n) = D n * (x * y) * D n := by
  calc _ = D n * x * (D n * D n) * y * D n := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [DD]; simp only [Matrix.mul_assoc, Matrix.one_mul]

theorem conjD_pow (x : Mat n) (k : ℕ) : (D n * x * D n) ^ k = D n * x ^ k * D n := by
  induction k with
  | zero => simp [DD]
  | succ k ih => rw [pow_succ, ih, conjD_mul, ← pow_succ]

theorem conjD_conjD (x : Mat n) : D n * (D n * x * D n) * D n = x := by
  calc _ = (D n * D n) * x * (D n * D n) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [DD, Matrix.one_mul, Matrix.mul_one]

theorem conjD_reg (x : Mat n) (hx : IsRegularNilpotent x) : IsRegularNilpotent (D n * x * D n) := by
  refine ⟨by rw [conjD_pow, hx.1]; simp, fun h => hx.2 ?_⟩
  rw [conjD_pow] at h
  rw [← conjD_conjD (x ^ (n - 1)), h]; simp

theorem conjD_H : D n * H n * D n = H n := by
  rw [D, H, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

theorem trip' : IsTriple (D n * S n * D n) (H n) (D n * T n * D n) := by
  obtain ⟨h1, h2, h3⟩ := trip (n := n)
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← conjD_H]
    rw [conjD_mul, conjD_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, h1]
    simp
  · conv_lhs => rw [← conjD_H]
    rw [conjD_mul, conjD_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, h2]
    simp
  · rw [conjD_mul, conjD_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, h3, conjD_H]

theorem not_conj (hn : 2 ≤ n) (hev : Even n) : ¬ SLConj (S n) (D n * S n * D n) := by
  rintro ⟨g, hg, h⟩
  have h1 : g * S n = D n * S n * D n * g := by
    rw [← h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hg]; exact isUnit_one), Matrix.mul_one]
  have h2 : (D n * g) * S n = S n * (D n * g) := by
    rw [Matrix.mul_assoc, h1]
    calc _ = (D n * D n) * S n * D n * g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [DD, Matrix.one_mul, Matrix.mul_assoc]
  obtain ⟨a, N, hN, h3⟩ := cent hn _ (S_reg hn) _ h2
  have h4 := det_cent a N hN
  rw [← h3, Matrix.det_mul, D_det hn, hg] at h4
  have := hev.pow_nonneg a
  linarith

end P246898

open P246898 in
theorem OMA.solution : type_of% @OMA.S_mo_246898_c2.main := by
  intro n hn
  refine ⟨levi hn, fun e e' he he' => ?_, fun hev => ?_⟩
  · obtain ⟨g, hg, h⟩ := glconj e e' he he'
    refine ⟨⟨g, hg, by rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg, Matrix.mul_one]⟩, fun ho => ?_⟩
    rcases lt_or_gt_of_ne hg.ne_zero with h1 | h1
    · refine scale hn e e' (-g) ?_ (by rw [Matrix.neg_mul, h, Matrix.mul_neg])
      rw [Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow]
      linarith
    · exact scale hn e e' g h1 h
  · refine ⟨S n, D n * S n * D n, H n, T n, D n * T n * D n, S_reg hn, conjD_reg _ (S_reg hn), trip, trip',
      not_conj hn hev, fun x hx => ?_⟩
    obtain ⟨g, hg, h⟩ := glconj _ x (S_reg hn) hx
    rcases lt_or_gt_of_ne hg.ne_zero with h1 | h1
    · right
      refine scale hn _ _ (g * D n) ?_ ?_
      · rw [Matrix.det_mul, D_det hn]; linarith
      · calc _ = g * (D n * D n) * S n * D n := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [DD, Matrix.mul_one, h, Matrix.mul_assoc]
    · left
      exact scale hn _ _ g h1 h
