import OMAStatements.S_mo_476806_c2
import Mathlib

open Matrix OMA.S_mo_476806_c2

namespace EPSol

lemma qsym {n : ℕ} (A : Sq n) (hA : A.IsHermitian) (x y : Vec n) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

lemma qnonneg {n : ℕ} (A : Sq n) (hA : A.PosDef) (x : Vec n) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have := hA.posSemidef.dotProduct_mulVec_nonneg x
  simpa using this

lemma key {n : ℕ} (A B : Sq n) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : Vec n, w ⬝ᵥ (A *ᵥ w) ≤ c * (w ⬝ᵥ (B *ᵥ w))) (v : Vec n) :
    v ⬝ᵥ (B⁻¹ *ᵥ v) ≤ c * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  set x := B⁻¹ *ᵥ v with hx
  set y := A⁻¹ *ᵥ v with hy
  have hBx : B *ᵥ x = v := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hBd, one_mulVec]
  have hAy : A *ᵥ y = v := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hAd, one_mulVec]
  have h1 := qnonneg A hA (c⁻¹ • x - y)
  have h2 := h (c⁻¹ • x)
  have hs := qsym A hA.isHermitian x y
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hAy, hBx] at h1 h2 hs
  rw [dotProduct_comm v x, dotProduct_comm v y]
  rw [← hs] at h1
  have e2 : c * (c⁻¹ * (c⁻¹ * (x ⬝ᵥ v))) = c⁻¹ * (x ⬝ᵥ v) := by field_simp
  have h3 : c⁻¹ * (x ⬝ᵥ v) ≤ y ⬝ᵥ v := by rw [e2] at h2; nlinarith
  calc x ⬝ᵥ v = c * (c⁻¹ * (x ⬝ᵥ v)) := by field_simp
    _ ≤ c * (y ⬝ᵥ v) := by gcongr

lemma half {n : ℕ} (R X Y : Sq n) (hR : R.PosDef) (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hXY : ∀ w : Vec n, t * (w ⬝ᵥ (X *ᵥ w)) ≤ w ⬝ᵥ (Y *ᵥ w)) (v : Vec n) :
    t * (v ⬝ᵥ ((R + X⁻¹)⁻¹ *ᵥ v)) ≤ v ⬝ᵥ ((R + Y⁻¹)⁻¹ *ᵥ v) := by
  have h1 : ∀ u : Vec n, u ⬝ᵥ (Y⁻¹ *ᵥ u) ≤ t⁻¹ * (u ⬝ᵥ (X⁻¹ *ᵥ u)) := by
    intro u
    apply key X Y hX hY t⁻¹ (inv_pos.2 ht0)
    intro w
    calc w ⬝ᵥ (X *ᵥ w) = t⁻¹ * (t * (w ⬝ᵥ (X *ᵥ w))) := by
          rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
      _ ≤ t⁻¹ * (w ⬝ᵥ (Y *ᵥ w)) := by gcongr; exact hXY w
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht1
  have h2 := key (R + Y⁻¹) (R + X⁻¹) (hR.add hY.inv) (hR.add hX.inv) t⁻¹ (inv_pos.2 ht0) ?_ v
  · have := mul_le_mul_of_nonneg_left h2 ht0.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
  · intro w
    simp only [add_mulVec, dotProduct_add]
    have := h1 w
    have := qnonneg R hR w
    nlinarith [mul_nonneg (sub_nonneg.2 hti) (qnonneg R hR w)]

lemma obj_scale {n : ℕ} (P Q X Y : Sq n) (v : Vec n) (hP : P.PosDef) (hQ : Q.PosDef)
    (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hXY : ∀ w : Vec n, t * (w ⬝ᵥ (X *ᵥ w)) ≤ w ⬝ᵥ (Y *ᵥ w)) :
    t * objective P Q X v ≤ objective P Q Y v := by
  unfold objective
  have := half P X Y hP hX hY t ht0 ht1 hXY v
  have := half Q X Y hQ hX hY t ht0 ht1 hXY v
  rw [mul_add]; linarith

lemma obj_nonneg {n : ℕ} (P Q X : Sq n) (v : Vec n) (hP : P.PosDef) (hQ : Q.PosDef)
    (hX : X.PosDef) : 0 ≤ objective P Q X v := by
  unfold objective
  have := qnonneg _ (hP.add hX.inv).inv v
  have := qnonneg _ (hQ.add hX.inv).inv v
  linarith

lemma obj_le {n : ℕ} (P Q X : Sq n) (v : Vec n) (hP : P.PosDef) (hQ : Q.PosDef)
    (hX : X.PosDef) : objective P Q X v ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) + v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
  unfold objective
  have h1 := key P (P + X⁻¹) hP (hP.add hX.inv) 1 one_pos (fun w => by
    simp only [add_mulVec, dotProduct_add, one_mul]; linarith [qnonneg _ hX.inv w]) v
  have h2 := key Q (Q + X⁻¹) hQ (hQ.add hX.inv) 1 one_pos (fun w => by
    simp only [add_mulVec, dotProduct_add, one_mul]; linarith [qnonneg _ hX.inv w]) v
  simp only [one_mul] at h1 h2
  linarith

lemma entry_bound {n : ℕ} (X : Sq n) (hX : X.PosDef) (htr : X.trace ≤ 1) (i j : Fin n) :
    |X i j| ≤ 1 := by
  have hdiag : ∀ k, X k k ≤ 1 := fun k => by
    have : X k k ≤ X.trace := by
      unfold Matrix.trace
      exact Finset.single_le_sum (f := fun k => X.diag k)
        (fun l _ => (hX.diag_pos (i := l)).le) (Finset.mem_univ k)
    linarith
  have hsym : X j i = X i j := by simpa using hX.isHermitian.apply i j
  have hq : ∀ s : ℝ, 0 ≤ X i i + s * X i j + s * X j i + s * s * X j j := by
    intro s
    have := qnonneg X hX (Pi.single i 1 + Pi.single j s)
    simp [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, mulVec_single,
      ] at this
    linarith
  have h1 := hq 1
  have h2 := hq (-1)
  rw [hsym] at h1 h2
  rw [abs_le]; constructor <;> nlinarith [hdiag i, hdiag j]

lemma Ebound {n : ℕ} (E : Sq n) (hE : ∀ i j, |E i j| ≤ 1) (w : Vec n) :
    -((n:ℝ) * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w) := by
  have hterm : ∀ i j, -((w i * w i + w j * w j) / 2) ≤ w i * (E i j * w j) := by
    intro i j
    have := abs_le.mp (hE i j)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ E i j + 1) (sq_nonneg (w i + w j)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - E i j) (sq_nonneg (w i - w j))]
  have e1 : w ⬝ᵥ (E *ᵥ w) = ∑ i, ∑ j, w i * (E i j * w j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have e2 : ∑ i : Fin n, ∑ j : Fin n, -((w i * w i + w j * w j) / 2) = -((n:ℝ) * (w ⬝ᵥ w)) := by
    simp only [Finset.sum_neg_distrib, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  rw [e1, ← e2]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

lemma pw_ind (s M : ℝ) (hs : 0 ≤ s) (hsM : s ≤ M) (p : ℕ) :
    ((p:ℝ) + 1) * s^p * (M - s) ≤ M^(p+1) - s^(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hpow : s^(p+1) ≤ M^(p+1) := pow_le_pow_left₀ hs hsM _
    push_cast
    rw [pow_succ s (p+1), pow_succ s p, pow_succ M (p+1)]
    rw [pow_succ s p] at ih hpow
    nlinarith [mul_le_mul_of_nonneg_left ih hs, mul_nonneg (sub_nonneg.2 hsM) (sub_nonneg.2 hpow)]

lemma pw (s M : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M) (p : ℕ) :
    s^p * (M - s) * ((p:ℝ) + 1) ≤ M^(p+1) := by
  rcases le_or_gt s M with h | h
  · have := pw_ind s M hs h p
    have : 0 ≤ s^(p+1) := pow_nonneg hs _
    nlinarith
  · have : s^p * (M - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs _) (by linarith)
    have : 0 ≤ M^(p+1) := pow_nonneg hM _
    have : (0:ℝ) ≤ (p:ℝ) + 1 := by positivity
    nlinarith

lemma ratio_ge {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (i0 : ι) (m p : ℕ)
    (hp : (m + 2) * Fintype.card ι ≤ p + 1) :
    ((m:ℝ) + 1) / (m + 2) * s i0 ≤ (∑ i, s i ^ (p+1)) / (∑ i, s i ^ p) := by
  have hsum0 : 0 ≤ ∑ i, s i ^ p := Finset.sum_nonneg fun i _ => pow_nonneg (hs i) _
  have hsum1 : 0 ≤ ∑ i, s i ^ (p+1) := Finset.sum_nonneg fun i _ => pow_nonneg (hs i) _
  rcases (hs i0).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact div_nonneg hsum1 hsum0
  set M := s i0 with hMdef
  have hM : 0 ≤ M := hpos.le
  have hge : M^p ≤ ∑ i, s i ^ p :=
    Finset.single_le_sum (f := fun i => s i ^ p) (fun i _ => pow_nonneg (hs i) _) (Finset.mem_univ i0)
  have hMp : 0 < M^p := pow_pos hpos _
  have hS : 0 < ∑ i, s i ^ p := lt_of_lt_of_le hMp hge
  rw [le_div_iff₀ hS]
  have hp1 : (0:ℝ) < (p:ℝ) + 1 := by positivity
  have hterm : ∀ i, M * s i ^ p ≤ s i ^ (p+1) + M^(p+1) / ((p:ℝ) + 1) := by
    intro i
    have h1 : s i ^ p * (M - s i) ≤ M^(p+1) / ((p:ℝ) + 1) := by
      rw [le_div_iff₀ hp1]; exact pw (s i) M (hs i) hM p
    rw [pow_succ]; nlinarith
  have hsumt : M * ∑ i, s i ^ p ≤ ∑ i, s i ^ (p+1) + (Fintype.card ι : ℝ) * (M^(p+1) / ((p:ℝ) + 1)) := by
    rw [Finset.mul_sum]
    calc ∑ i, M * s i ^ p ≤ ∑ i, (s i ^ (p+1) + M^(p+1) / ((p:ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp' : ((m:ℝ) + 2) * (Fintype.card ι : ℝ) ≤ (p:ℝ) + 1 := by exact_mod_cast hp
  set S := ∑ i, s i ^ p
  set N := (Fintype.card ι : ℝ)
  have hMS : M^(p+1) ≤ M * S := by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hge hM
  have hm2 : (0:ℝ) < (m:ℝ) + 2 := by positivity
  have hk : N * (M^(p+1) / ((p:ℝ) + 1)) ≤ M * S / ((m:ℝ) + 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ hp1 hm2]
    have hN : 0 ≤ N := by positivity
    have hMp1 : 0 ≤ M^(p+1) := pow_nonneg hM _
    nlinarith [mul_le_mul_of_nonneg_right hp' hMp1]
  have e : ((m:ℝ) + 1) / (m + 2) * M * S = M * S - M * S / ((m:ℝ) + 2) := by field_simp; ring
  rw [e]; linarith

lemma grid_exists {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : 1 ≤ m) (X : Sq n) (hX : X.PosDef)
    (htr : X.trace ≤ 1) :
    ∃ g : Grid n m, (budget g).PosDef ∧ (budget g).trace ≤ 1 ∧
      ∀ w : Vec n, (m:ℝ) / (m + 1) * (w ⬝ᵥ (X *ᵥ w)) ≤ w ⬝ᵥ (budget g *ᵥ w) := by
  have hb := entry_bound X hX htr
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hKr0 : (0:ℝ) ≤ (n:ℝ)^2 * m := by positivity
  have hlo : ∀ i j, -(((n^2*m : ℕ) : ℤ)) ≤ ⌊(n:ℝ)^2 * m * X i j⌋ := by
    intro i j
    rw [Int.le_floor]
    push_cast
    have := (abs_le.mp (hb i j)).1
    nlinarith
  have hhi : ∀ i j, ⌊(n:ℝ)^2 * m * X i j⌋ ≤ ((n^2*m : ℕ) : ℤ) := by
    intro i j
    have h1 : (⌊(n:ℝ)^2 * m * X i j⌋ : ℝ) ≤ (n:ℝ)^2 * m := by
      have := (abs_le.mp (hb i j)).2
      have := Int.floor_le ((n:ℝ)^2 * m * X i j)
      nlinarith
    exact_mod_cast h1
  let g : Grid n m := fun i j => ⟨(⌊(n:ℝ)^2 * m * X i j⌋ + ((n^2*m : ℕ) : ℤ)).toNat, by
    have h1 := hhi i j
    have h2 := hlo i j
    generalize ⌊(n:ℝ)^2 * m * X i j⌋ = z at h1 h2
    generalize n^2*m = K at h1 h2 ⊢
    omega⟩
  have hg : ∀ i j, (((g i j : Fin _) : ℕ) : ℝ) = (⌊(n:ℝ)^2 * m * X i j⌋ : ℝ) + (n:ℝ)^2 * m := by
    intro i j
    have h0 : 0 ≤ ⌊(n:ℝ)^2 * m * X i j⌋ + ((n^2*m : ℕ) : ℤ) := by linarith [hlo i j]
    show (((⌊(n:ℝ)^2 * m * X i j⌋ + ((n^2*m : ℕ) : ℤ)).toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  set c0 : ℝ := (n:ℝ)^2 * (m + 1) with hc0
  have hc0pos : 0 < c0 := by positivity
  let E : Sq n := Matrix.of fun i j => (⌊(n:ℝ)^2 * m * X i j⌋ : ℝ) - (n:ℝ)^2 * m * X i j
  have hid : budget g = ((n:ℝ)^2 * m / c0) • X + c0⁻¹ • (E + (n:ℝ) • (1 : Sq n)) := by
    ext i j
    simp only [budget, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul, E]
    rw [hg]
    ring
  have hsym : ∀ i j, X j i = X i j := fun i j => by simpa using hX.isHermitian.apply i j
  have hEb : ∀ i j, |E i j| ≤ 1 := by
    intro i j
    simp only [E, of_apply]
    have := Int.floor_le ((n:ℝ)^2 * m * X i j)
    have := Int.lt_floor_add_one ((n:ℝ)^2 * m * X i j)
    rw [abs_le]; constructor <;> linarith
  have ht : (n:ℝ)^2 * m / c0 = m / (m + 1) := by rw [hc0]; field_simp
  have hq : ∀ w : Vec n, w ⬝ᵥ (budget g *ᵥ w) =
      (m:ℝ) / (m + 1) * (w ⬝ᵥ (X *ᵥ w)) + c0⁻¹ * (w ⬝ᵥ (E *ᵥ w) + n * (w ⬝ᵥ w)) := by
    intro w
    rw [hid, ht]
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, one_mulVec]
  have hqge : ∀ w : Vec n, (m:ℝ) / (m + 1) * (w ⬝ᵥ (X *ᵥ w)) ≤ w ⬝ᵥ (budget g *ᵥ w) := by
    intro w
    rw [hq]
    have := Ebound E hEb w
    have : 0 ≤ c0⁻¹ * (w ⬝ᵥ (E *ᵥ w) + n * (w ⬝ᵥ w)) :=
      mul_nonneg (inv_nonneg.2 hc0pos.le) (by linarith)
    linarith
  have hherm : (budget g).IsHermitian := by
    rw [hid]
    ext i j
    have h1 := hsym i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [E, conjTranspose_apply, one_apply, hij, hji, h1]
  refine ⟨g, ?_, ?_, hqge⟩
  · refine PosDef.of_dotProduct_mulVec_pos hherm fun w hw => ?_
    have h1 := hX.dotProduct_mulVec_pos hw
    simp only [star_trivial] at h1 ⊢
    have := hqge w
    have : (0:ℝ) < m / (m + 1) := by positivity
    nlinarith
  · rw [hid, trace_add, trace_smul, trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have htE : E.trace ≤ 0 := by
      unfold Matrix.trace
      apply Finset.sum_nonpos
      intro i _
      simp only [diag, E, of_apply]
      linarith [Int.floor_le ((n:ℝ)^2 * m * X i i)]
    have e1 : (n:ℝ)^2 * m / c0 * X.trace ≤ (n:ℝ)^2 * m / c0 := by
      have : 0 ≤ (n:ℝ)^2 * m / c0 := by positivity
      nlinarith
    have e2 : c0⁻¹ * (E.trace + n * n) ≤ c0⁻¹ * (n * n) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc0pos.le)
    have e3 : (n:ℝ)^2 * m / c0 + c0⁻¹ * (n * n) = 1 := by rw [hc0]; field_simp
    linarith

lemma series (a : ℕ → ℝ) (F : ℝ) (hF : 0 ≤ F) (h1 : ∀ k, a k ≤ F)
    (h2 : ∀ k, (2:ℝ)^k * F ≤ (2^k + 2) * a k) :
    F = a 0 + ∑' k : ℕ, (a (k + 1) - a k) ∧ Summable (fun k : ℕ => a (k + 1) - a k) := by
  have hd : ∀ k, F - a k ≤ 2 * F * (1/2)^k := by
    intro k
    have h2k : (0:ℝ) < 2^k := by positivity
    have e : (2:ℝ) * F * (1/2)^k = 2 * F / 2^k := by rw [div_pow, one_pow, mul_one_div]
    rw [e, le_div_iff₀ h2k]
    nlinarith [h1 k, h2 k]
  have hsum : Summable (fun k : ℕ => a (k + 1) - a k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * F * (1/2:ℝ)^k)
      (summable_geometric_two.mul_left (2*F)) ?_
    intro k
    rw [Real.norm_eq_abs, abs_le]
    have := hd k; have := hd (k+1); have := h1 k; have := h1 (k+1)
    have : (1/2:ℝ)^(k+1) = (1/2)^k * (1/2) := pow_succ _ _
    have : (0:ℝ) ≤ (1/2)^k := by positivity
    constructor <;> nlinarith
  refine ⟨?_, hsum⟩
  have hlim : Filter.Tendsto a Filter.atTop (nhds F) := by
    have hg : Filter.Tendsto (fun k : ℕ => F - 2 * F * (1/2:ℝ)^k) Filter.atTop (nhds F) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul (2 * F)).const_sub F
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds
      (fun k => by linarith [hd k]) h1
  have ht := hsum.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub (f := a)] at ht
  have h3 : Filter.Tendsto (fun N => a N - a 0) Filter.atTop (nhds (F - a 0)) := hlim.sub_const _
  have := tendsto_nhds_unique ht h3
  linarith

end EPSol

open EPSol in
theorem OMA.solution : type_of% @OMA.S_mo_476806_c2.main := by
  intro n hn P Q v hP hQ _ _ _
  have hbdd : BddAbove {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} :=
    ⟨v ⬝ᵥ (P⁻¹ *ᵥ v) + v ⬝ᵥ (Q⁻¹ *ᵥ v), by
      rintro y ⟨X, hX, _, rfl⟩; exact obj_le P Q X v hP hQ hX⟩
  have X0pd : ((n:ℝ)⁻¹ • (1 : Sq n)).PosDef := PosDef.one.smul (inv_pos.2 (by exact_mod_cast hn))
  have X0tr : ((n:ℝ)⁻¹ • (1 : Sq n)).trace ≤ 1 := by
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]
  have hne : {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v}.Nonempty :=
    ⟨_, _, X0pd, X0tr, rfl⟩
  have hF0 : 0 ≤ sSup {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} :=
    le_trans (obj_nonneg P Q _ v hP hQ X0pd) (le_csSup hbdd ⟨_, X0pd, X0tr, rfl⟩)
  have hsn : ∀ m (g : Grid n m), 0 ≤ sample P Q v g := by
    intro m g; unfold sample; split_ifs with h
    · exact obj_nonneg P Q _ v hP hQ h.1
    · exact le_rfl
  have hsl : ∀ m (g : Grid n m), sample P Q v g ≤
      sSup {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} := by
    intro m g; unfold sample; split_ifs with h
    · exact le_csSup hbdd ⟨_, h.1, h.2, rfl⟩
    · exact hF0
  have hup : ∀ k, level P Q v k ≤
      sSup {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} := by
    intro k
    unfold level momentRatio
    apply div_le_of_le_mul₀ (Finset.sum_nonneg fun g _ => pow_nonneg (hsn _ g) _) hF0
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    rw [pow_succ]
    have := hsl _ g
    have := pow_nonneg (hsn _ g) ((2^k + 2) * Fintype.card (Grid n (2^k)))
    nlinarith
  have hlow : ∀ k, (2:ℝ)^k *
      sSup {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v} ≤
      (2^k + 2) * level P Q v k := by
    intro k
    have hm1 : 1 ≤ 2^k := Nat.one_le_two_pow
    have hmr : ((2^k : ℕ) : ℝ) = 2^k := by push_cast; ring
    have hmpos : (0:ℝ) < ((2^k : ℕ) : ℝ) := by exact_mod_cast hm1
    have hbound : ∀ y ∈ {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v},
        y ≤ (((2^k : ℕ) : ℝ) + 2) / ((2^k : ℕ) : ℝ) * level P Q v k := by
      rintro y ⟨X, hX, htr, rfl⟩
      obtain ⟨g, hgpd, hgtr, hgq⟩ := grid_exists hn (2^k) hm1 X hX htr
      have ht0 : (0:ℝ) < ((2^k : ℕ) : ℝ) / (((2^k : ℕ) : ℝ) + 1) := by positivity
      have ht1 : ((2^k : ℕ) : ℝ) / (((2^k : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h1 := obj_scale P Q X (budget g) v hP hQ hX hgpd _ ht0 ht1 hgq
      have h2 := ratio_ge (fun g : Grid n (2^k) => sample P Q v g) (hsn (2^k)) g (2^k)
        ((2^k + 2) * Fintype.card (Grid n (2^k))) (Nat.le_succ _)
      have hsg : sample P Q v g = objective P Q (budget g) v := by
        unfold sample; rw [if_pos ⟨hgpd, hgtr⟩]
      have h2' : (((2^k : ℕ) : ℝ) + 1) / (((2^k : ℕ) : ℝ) + 2) * objective P Q (budget g) v ≤
          level P Q v k := by
        rw [← hsg]; exact h2
      calc objective P Q X v = (((2^k : ℕ) : ℝ) + 2) / ((2^k : ℕ) : ℝ) *
            ((((2^k : ℕ) : ℝ) + 1) / (((2^k : ℕ) : ℝ) + 2) *
              (((2^k : ℕ) : ℝ) / (((2^k : ℕ) : ℝ) + 1) * objective P Q X v)) := by
            field_simp
        _ ≤ (((2^k : ℕ) : ℝ) + 2) / ((2^k : ℕ) : ℝ) *
            ((((2^k : ℕ) : ℝ) + 1) / (((2^k : ℕ) : ℝ) + 2) * objective P Q (budget g) v) := by
            gcongr
        _ ≤ _ := by gcongr
    have hF := csSup_le hne hbound
    rw [← hmr]
    have := mul_le_mul_of_nonneg_left hF hmpos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hmpos.ne'] at this
    exact this
  have hs := series (level P Q v) _ hF0 hup hlow
  exact ⟨hs.1, hs.2, fun k => ⟨hup k, hlow k⟩⟩
