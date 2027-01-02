import OMAReductions.R_oeis_a349295_R3_H1_R1
import Mathlib

/- The doubled Gram matrix characterization through arithmeticCriterion
is adapted from @perturbedmuffin's A349295.R1 (same catalog). -/
open OMA.S_oeis_a349295

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder

private theorem sylvester_three (a b c u v w : ℝ) :
    (!![a, u, v; u, b, w; v, w, c] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      0 < a ∧ 0 < a * b - u ^ 2 ∧
        0 < a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a, u, v; u, b, w; v, w, c]
  change M.PosDef ↔ _
  have hq (x : Fin 3 → ℝ) :
      star x ⬝ᵥ (M *ᵥ x) =
        a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 := by
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  constructor
  · intro hm
    have ha : 0 < a := by
      have hp := hm.dotProduct_mulVec_pos (x := ![1, 0, 0]) (by
        intro he
        have := congrFun he 0
        norm_num at this)
      rw [hq] at hp
      simpa using hp
    have hb : 0 < a * b - u ^ 2 := by
      have hp := hm.dotProduct_mulVec_pos (x := ![-u / a, 1, 0]) (by
        intro he
        have := congrFun he 1
        norm_num at this)
      rw [hq] at hp
      change 0 < a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
        2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0 at hp
      have he : (a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
          2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0) = (a * b - u^2) / a := by
        field_simp
        ring
      rw [he] at hp
      exact (div_pos_iff_of_pos_right ha).mp hp
    have hc := hm.det_pos
    change 0 < M.det at hc
    rw [Matrix.det_fin_three] at hc
    simp [M] at hc
    exact ⟨ha, hb, by linear_combination hc⟩
  · rintro ⟨ha, hb, hc⟩
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · change Mᴴ = M
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · intro x hx
      rw [hq]
      let l₁ := x 0 + u / a * x 1 + v / a * x 2
      let l₂ := x 1 + (a * w - u * v) / (a * b - u ^ 2) * x 2
      let d := a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2
      let e := a * b - u ^ 2
      have he : 0 < e := hb
      have hd : 0 < d := hc
      have hr : a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 =
          a * l₁^2 + (e/a) * l₂^2 + (d/e) * (x 2)^2 := by
        dsimp [l₁, l₂, d, e]
        field_simp [ha.ne', hb.ne']
        ring
      rw [hr]
      have h₁ : 0 ≤ a * l₁^2 := by positivity
      have h₂ : 0 ≤ (e/a) * l₂^2 := by positivity
      have h₃ : 0 ≤ (d/e) * (x 2)^2 := by positivity
      by_cases hz : x 2 = 0
      · by_cases hy : x 1 = 0
        · have hx' : x 0 ≠ 0 := by
            intro h
            apply hx
            ext i
            fin_cases i <;> assumption
          have hpos : 0 < a * l₁^2 := by
            simpa [l₁, hz, hy] using mul_pos ha (sq_pos_of_ne_zero hx')
          linarith
        · have hpos : 0 < (e/a) * l₂^2 := by
            simpa [l₂, hz] using mul_pos (div_pos he ha) (sq_pos_of_ne_zero hy)
          linarith
      · have hpos := mul_pos (div_pos hd he) (sq_pos_of_ne_zero hz)
        linarith

private theorem affineIndependent_iff_differences (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ (fun i : Fin 3 ↦ v i.succ - v 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  symm
  refine linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 4)) ?_
  funext i
  simp [finSuccAboveEquiv_apply]

private theorem distanceGram_posDef_iff (d : Fin 4 → Fin 4 → ℝ)
    (hdiag : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i)
    (hnonneg : ∀ i j, 0 ≤ d i j) :
    (let G : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
     G.PosDef) ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j := by
  classical
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  change G.PosDef ↔ _
  constructor
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
    have hgram : Matrix.gram ℝ w = G := by
      rw [hB]
      ext i j
      simp only [w, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.star_eq_conjTranspose,
        Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hw : LinearIndependent ℝ w :=
      Matrix.linearIndependent_of_posDef_gram (hgram.symm ▸ h)
    let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 w
    have hv0 : v 0 = 0 := rfl
    have hvs (i : Fin 3) : v i.succ = w i := rfl
    refine ⟨v, (affineIndependent_iff_differences v).2 ?_, ?_⟩
    · simpa only [hv0, hvs, sub_zero] using hw
    have hinner (i j : Fin 3) :
        ⟪w i, w j⟫_ℝ = (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2 :=
      congr_fun (congr_fun hgram i) j
    have hnorm (i : Fin 3) : ‖w i‖ ^ 2 = d 0 i.succ ^ 2 := by
      have hself := hinner i i
      rw [real_inner_self_eq_norm_sq, hdiag, zero_pow (by decide : 2 ≠ 0), sub_zero] at hself
      linarith
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [hdiag]
    · rw [hv0, hvs, dist_zero_left]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm j)
    · rw [hvs, hv0, dist_zero_right, hsymm i.succ 0]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm i)
    · rw [hvs, hvs, dist_eq_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1
      rw [norm_sub_sq_real, hnorm, hnorm, hinner]
      ring
  · rintro ⟨v, hv, hd⟩
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ v i.succ - v 0
    have hw : LinearIndependent ℝ w := (affineIndependent_iff_differences v).1 hv
    have hgram : Matrix.gram ℝ w = G := by
      ext i j
      have hnorm (k : Fin 3) : ‖w k‖ = d 0 k.succ := by
        change ‖v k.succ - v 0‖ = d 0 k.succ
        rw [← dist_eq_norm, dist_comm, hd]
      have hdiff : ‖w i - w j‖ = d i.succ j.succ := by
        change ‖v i.succ - v 0 - (v j.succ - v 0)‖ = d i.succ j.succ
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hd]
      have h := norm_sub_sq_real (w i) (w j)
      rw [hnorm, hnorm, hdiff] at h
      simp only [Matrix.gram_apply, G]
      linarith
    rw [← hgram]
    exact Matrix.posDef_gram_of_linearIndependent hw

private theorem edge_criterion (l : Fin 6 → ℝ) (hl : ∀ k, 0 ≤ l k) :
    (!![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] :
      Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧
        dist (v 0) (v 1) = l 0 ∧ dist (v 0) (v 2) = l 1 ∧ dist (v 1) (v 2) = l 2 ∧
        dist (v 2) (v 3) = l 3 ∧ dist (v 1) (v 3) = l 4 ∧ dist (v 0) (v 3) = l 5 := by
  let d : Fin 4 → Fin 4 → ℝ :=
    ![![0, l 0, l 1, l 5], ![l 0, 0, l 2, l 4], ![l 1, l 2, 0, l 3], ![l 5, l 4, l 3, 0]]
  have hdiag : ∀ i, d i i = 0 := by
    intro i
    fin_cases i <;> rfl
  have hsymm : ∀ i j, d i j = d j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnonneg : ∀ i j, 0 ≤ d i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [d, hl]
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  have hG : (2 : ℝ) • G =
      !![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] := by
    ext i j
    change (2 : ℝ) * G i j = _
    fin_cases i <;> fin_cases j <;> norm_num [G, d] <;> ring
  have hscale : ((2 : ℝ) • G).PosDef ↔ G.PosDef := by
    constructor
    · intro h
      have h' := h.smul (show 0 < (2 : ℝ)⁻¹ by norm_num)
      simpa [smul_smul] using h'
    · intro h
      exact h.smul (by norm_num)
  have hdist : G.PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
        AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j :=
    distanceGram_posDef_iff d hdiag hsymm hnonneg
  rw [← hG, hscale, hdist]
  constructor
  · rintro ⟨v, hv, hd⟩
    exact ⟨v, hv, hd 0 1, hd 0 2, hd 1 2, hd 2 3, hd 1 3, hd 0 3⟩
  · rintro ⟨v, hv, h01, h02, h12, h23, h13, h03⟩
    refine ⟨v, hv, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | assumption | (rw [dist_comm]; assumption) | simp [hdiag]

private theorem arithmeticCriterion {n : ℕ} (length : Fin 6 → Fin n) :
    IsRealizable length ↔
      let a : ℤ := (length 0).val + 1
      let b : ℤ := (length 1).val + 1
      let c : ℤ := (length 2).val + 1
      let d : ℤ := (length 3).val + 1
      let e : ℤ := (length 4).val + 1
      let f : ℤ := (length 5).val + 1
      let r := 2 * a ^ 2
      let s := 2 * b ^ 2
      let t := 2 * f ^ 2
      let u := a ^ 2 + b ^ 2 - c ^ 2
      let v := a ^ 2 + f ^ 2 - e ^ 2
      let w := b ^ 2 + f ^ 2 - d ^ 2
      0 < r * s - u ^ 2 ∧
        0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2 := by
  unfold IsRealizable
  rw [← edge_criterion (fun i ↦ ((length i).val : ℝ) + 1) (by intro i; positivity)]
  rw [sylvester_three]
  dsimp only
  constructor
  · rintro ⟨_, hminor, hdet⟩
    exact ⟨by exact_mod_cast hminor, by exact_mod_cast hdet⟩
  · rintro ⟨hminor, hdet⟩
    exact ⟨by positivity, by exact_mod_cast hminor, by exact_mod_cast hdet⟩


open Finset
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a349295_R3_H1_R1.H2 := by
  classical
  intro n
  let splitEdge : ((Fin 5 → Fin n) × Fin n) ≃ (Fin 6 → Fin n) :=
    { toFun := fun z => ![z.1 0,z.1 1,z.1 2,z.2,z.1 3,z.1 4]
      invFun := fun k => (![k 0,k 1,k 2,k 4,k 5],k 3)
      left_inv := by
        rintro ⟨l,d⟩
        apply Prod.ext
        · funext i
          fin_cases i <;> rfl
        · rfl
      right_inv := by
        intro l
        funext i
        fin_cases i <;> rfl }
  let G := fun k : Fin 6 → Fin n => if IsRealizable k then (1:ℕ) else 0
  have sumEq : Nat.card {l : Fin 6 → Fin n // IsRealizable l} =
      ∑ z, G (splitEdge z) := by
    rw [Fintype.sum_equiv splitEdge _ G (fun _ => rfl),
        Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rw [sumEq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  have complete (r s t u v m D : ℤ) (hr : 0 < r) :
      0 < r*s*t + 2*u*v*(m-D) - r*(m-D)^2 - s*v^2 - t*u^2 ↔
      (r*m-u*v-r*D)^2 < (r*s-u^2)*(r*t-v^2) := by
    have e : (r*s-u^2)*(r*t-v^2) - (r*m-u*v-r*D)^2 =
        r*(r*s*t + 2*u*v*(m-D) - r*(m-D)^2 - s*v^2 - t*u^2) := by ring
    symm
    refine sub_pos.symm.trans ?_
    rw [e,mul_pos_iff_of_pos_left hr]
  simp only [G,arithmeticCriterion]
  dsimp [splitEdge]
  have positive : 0 < 2*((l 0).val+1:ℤ)^2 := by positivity
  simp only [complete _ _ _ _ _ _ _ positive]
