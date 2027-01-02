import OMAStatements.S_arxiv_1912_12365_c2
import Mathlib

namespace LowEnergy
open OMA.S_arxiv_1912_12365_c2
open Matrix
open scoped ComplexOrder

/-- The parity character. -/
private def sg : F →* ℤˣ := FreeGroup.lift fun _ => -1

private theorem norm_le_one (g : F) (h : g.norm ≤ 1) : g = 1 ∨ (g.norm = 1 ∧ g ≠ 1 ∧ sg g = -1) := by
  have e := FreeGroup.mk_toWord (x := g)
  unfold FreeGroup.norm at h ⊢
  rcases hw : g.toWord with _ | ⟨⟨i, b⟩, l⟩
  · left; exact FreeGroup.toWord_eq_nil_iff.1 hw
  · right
    rw [hw, List.length_cons] at h
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    refine ⟨rfl, fun h1 => ?_, ?_⟩
    · rw [h1] at hw; simp at hw
    · rw [← e, hw]
      cases b <;> simp [sg]

private theorem sg_sq (g : F) : ((sg g : ℤ) : ℂ) * ((sg g : ℤ) : ℂ) = 1 := by
  have : (sg g : ℤ) * (sg g : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  exact_mod_cast this

variable {d : ℕ} (π : F →* unitaryGroup (Fin d) ℂ)

/-- The kernel `(p δ_1 + q + r sg) π`. -/
private noncomputable def ker (p q r : ℂ) : Kernel d := fun g =>
  ((if g = 1 then p else 0) + q + r * ((sg g : ℤ) : ℂ)) • (π g : Matrix (Fin d) (Fin d) ℂ)

/-- The factor of the block matrix of `χ π` for a character `χ`. -/
private noncomputable def W (χ : F →* ℤˣ) (s : Finset F) : Matrix (Fin d) (s × Fin d) ℂ :=
  fun l j => ((χ j.1.val : ℤ) : ℂ) * (π j.1.val : Matrix (Fin d) (Fin d) ℂ) l j.2

private theorem W_gram (χ : F →* ℤˣ) (s : Finset F) (i j : s × Fin d) :
    ((W π χ s)ᴴ * W π χ s) i j = ((χ (i.1.val⁻¹ * j.1.val) : ℤ) : ℂ) *
      (π (i.1.val⁻¹ * j.1.val) : Matrix (Fin d) (Fin d) ℂ) i.2 j.2 := by
  have h : (π (i.1.val⁻¹ * j.1.val) : Matrix (Fin d) (Fin d) ℂ) =
      (π i.1.val : Matrix (Fin d) (Fin d) ℂ)ᴴ * (π j.1.val : Matrix (Fin d) (Fin d) ℂ) := by
    rw [map_mul, map_inv]; rfl
  have h2 : ((χ (i.1.val⁻¹ * j.1.val) : ℤ) : ℂ) = ((χ i.1.val : ℤ) : ℂ) * ((χ j.1.val : ℤ) : ℂ) := by
    rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
  rw [h, h2, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [W, Matrix.conjTranspose_apply, star_mul', star_intCast]
  ring

private theorem ker_blockGram (p q r : ℂ) (s : Finset F) : blockGram (ker π p q r) s =
    p • (1 : Matrix (s × Fin d) (s × Fin d) ℂ) + q • ((W π 1 s)ᴴ * W π 1 s) +
      r • ((W π sg s)ᴴ * W π sg s) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    W_gram, W_gram]
  simp only [blockGram, ker, Matrix.smul_apply, smul_eq_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one,
    one_mul]
  have h : (if i.1.val⁻¹ * j.1.val = 1 then p else 0) *
      (π (i.1.val⁻¹ * j.1.val) : Matrix (Fin d) (Fin d) ℂ) i.2 j.2 =
      p * (1 : Matrix (s × Fin d) (s × Fin d) ℂ) i j := by
    by_cases hij : i.1 = j.1
    · rw [hij, inv_mul_cancel, if_pos rfl, map_one, Matrix.one_apply]
      change p * (1 : Matrix (Fin d) (Fin d) ℂ) i.2 j.2 = _
      rw [Matrix.one_apply]
      simp only [Prod.ext_iff, hij, true_and]
    · have h1 : i.1.val⁻¹ * j.1.val ≠ 1 := fun h => hij (Subtype.ext (inv_mul_eq_one.1 h))
      have h2 : i ≠ j := fun h => hij (by rw [h])
      rw [if_neg h1, Matrix.one_apply_ne h2]; ring
  rw [← h]; ring

private theorem psd (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s : Finset F) :
    (blockGram (ker π p q r) s).PosSemidef := by
  rw [ker_blockGram]
  refine (PosSemidef.add (PosSemidef.smul PosSemidef.one (by exact_mod_cast hp)) (PosSemidef.smul
    (posSemidef_conjTranspose_mul_self _) (by exact_mod_cast hq))).add
    (PosSemidef.smul (posSemidef_conjTranspose_mul_self _) (by exact_mod_cast hr))

private theorem pd (p q r : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s : Finset F) :
    (blockGram (ker π p q r) s).PosDef := by
  have h := psd π 0 q r le_rfl hq hr s
  have h1 : (((p : ℝ) : ℂ) • (1 : Matrix (s × Fin d) (s × Fin d) ℂ)).PosDef :=
    PosDef.smul PosDef.one (by exact_mod_cast hp)
  have e : blockGram (ker π p q r) s = ((p : ℝ) : ℂ) • (1 : Matrix (s × Fin d) (s × Fin d) ℂ) +
      blockGram (ker π (0 : ℝ) q r) s := by
    rw [ker_blockGram, ker_blockGram]; simp [add_assoc]
  rw [e]
  exact h1.add_posSemidef h

private theorem W_mul (χ χ' : F →* ℤˣ) (s : Finset F) : W π χ s * (W π χ' s)ᴴ =
    (∑ g ∈ s, ((χ g : ℤ) : ℂ) * ((χ' g : ℤ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext l m
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : ∑ k, (π g.val : Matrix (Fin d) (Fin d) ℂ) l k *
      star ((π g.val : Matrix (Fin d) (Fin d) ℂ) m k) = (1 : Matrix (Fin d) (Fin d) ℂ) l m := by
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (π g.val).2) l) m
    rw [Matrix.mul_apply] at this
    exact this
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [W, Matrix.conjTranspose_apply, star_mul', star_intCast]
  ring

/-- Testing on the two-point set `{1, a}` gives the two scalar inequalities. -/
private theorem test (hd : 0 < d) (p q r : ℝ)
    (h : ∀ s, Admissible 1 s → (blockGram (ker π p q r) s).PosSemidef) : 0 ≤ p + 2 * q ∧ 0 ≤ p + 2 * r := by
  classical
  let a : F := FreeGroup.of 0
  have ha : a ≠ 1 := FreeGroup.of_ne_one 0
  have hs : sg a = -1 := by simp [sg, a]
  have hadm : Admissible 1 {1, a} := by
    intro g hg h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [a]
  have H := h _ hadm
  rw [ker_blockGram] at H
  have sum2 : ∀ χ χ' : F →* ℤˣ, ∑ g ∈ ({1, a} : Finset F), ((χ g : ℤ) : ℂ) * ((χ' g : ℤ) : ℂ) =
      1 + ((χ a : ℤ) : ℂ) * ((χ' a : ℤ) : ℂ) := by
    intro χ χ'
    rw [Finset.sum_pair ha.symm]; simp
  have key : ∀ χ : F →* ℤˣ, W π χ {1, a} * (((p : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
      ((q : ℝ) : ℂ) • ((W π 1 {1, a})ᴴ * W π 1 {1, a}) +
      ((r : ℝ) : ℂ) • ((W π sg {1, a})ᴴ * W π sg {1, a})) * (W π χ {1, a})ᴴ =
      ((p : ℂ) * (1 + ((χ a : ℤ) : ℂ) * ((χ a : ℤ) : ℂ)) +
        q * (1 + ((χ a : ℤ) : ℂ)) ^ 2 + r * (1 - ((χ a : ℤ) : ℂ)) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro χ
    have e1 : ∀ χ' : F →* ℤˣ, W π χ {1, a} * ((W π χ' {1, a})ᴴ * W π χ' {1, a}) * (W π χ {1, a})ᴴ =
        (W π χ {1, a} * (W π χ' {1, a})ᴴ) * (W π χ' {1, a} * (W π χ {1, a})ᴴ) := by
      intro χ'; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, e1, e1, Matrix.mul_one]
    simp only [W_mul, sum2]
    simp only [hs, MonoidHom.one_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  have pos : ∀ χ : F →* ℤˣ, (0 : ℂ) ≤ (p : ℂ) * (1 + ((χ a : ℤ) : ℂ) * ((χ a : ℤ) : ℂ)) +
        q * (1 + ((χ a : ℤ) : ℂ)) ^ 2 + r * (1 - ((χ a : ℤ) : ℂ)) ^ 2 := by
    intro χ
    have h1 := H.mul_mul_conjTranspose_same (W π χ {1, a})
    rw [key χ] at h1
    have h2 := h1.diag_nonneg (i := (⟨0, hd⟩ : Fin d))
    simpa using h2
  have h1 := pos 1
  have h2 := pos sg
  rw [hs] at h2
  simp only [MonoidHom.one_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2
  have h1' : (0 : ℂ) ≤ ((2 * p + 4 * q : ℝ) : ℂ) := by
    convert h1 using 1; push_cast; ring
  have h2' : (0 : ℂ) ≤ ((2 * p + 4 * r : ℝ) : ℂ) := by
    convert h2 using 1; push_cast; ring
  have h3 : 0 ≤ 2 * p + 4 * q := by exact_mod_cast h1'
  have h4 : 0 ≤ 2 * p + 4 * r := by exact_mod_cast h2'
  constructor <;> linarith

private theorem sub_ker (T p q r p' q' r' : ℝ) (s : Finset F) :
    (T : ℂ) • blockGram (ker π p q r) s - blockGram (ker π p' q' r') s =
      blockGram (ker π ((T * p - p' : ℝ) : ℂ) ((T * q - q' : ℝ) : ℂ) ((T * r - r' : ℝ) : ℂ)) s := by
  ext i j
  simp only [blockGram, ker, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

end LowEnergy

open LowEnergy OMA.S_arxiv_1912_12365_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_12365_c2.main := by
  intro d n ω hd hω π x hx C hC
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ i, m ≤ 1 - |x i| := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, le_rfl, fun i => h.elim i⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_min fun i => 1 - |x i|
      exact ⟨_, by linarith [hx i0], by linarith [abs_nonneg (x i0)], hi0⟩
  -- the amount of the regular representation that is mixed in
  let ε : ℝ := ω * m / (1 + ω)
  have h1ω : 0 < 1 + ω := by linarith
  have hε0 : 0 < ε := by positivity
  have hεω : (1 + ω) * ε = ω * m := by simp only [ε]; field_simp
  have hεm : ε < m := by nlinarith
  have hb : ∀ i, -(1 - m) ≤ x i ∧ x i ≤ 1 - m := fun i => abs_le.1 (by linarith [hm i])
  let C' : Fin n → Kernel d := fun i =>
    ker π (ε : ℝ) (((1 - ε + x i) / 2 : ℝ) : ℂ) (((1 - ε - x i) / 2 : ℝ) : ℂ)
  have hG : ∀ i, GlobalStrict (C' i) := fun i s =>
    pd π _ _ _ hε0 (by linarith [(hb i).1]) (by linarith [(hb i).2]) s
  have hE : ∀ i, ∀ g : F, g.norm ≤ 1 → C' i g = C i g := by
    intro i g hg
    rcases norm_le_one g hg with rfl | ⟨h1, h2, h3⟩
    · rw [(hC i).1]
      simp only [C', ker, map_one, if_pos, Units.val_one, Int.cast_one, mul_one]
      have : ((ε : ℝ) : ℂ) + (((1 - ε + x i) / 2 : ℝ) : ℂ) + (((1 - ε - x i) / 2 : ℝ) : ℂ) = 1 := by
        push_cast; ring
      rw [this, one_smul]; rfl
    · rw [(hC i).2 g h1]
      simp only [C', ker, if_neg h2, h3]
      congr 1
      push_cast; ring
  have hgram : ∀ i s, Admissible 1 s → blockGram (C i) s = blockGram (C' i) s := by
    intro i s hs
    ext a b
    simp only [blockGram]
    rw [hE i _ (hs _ a.1.2 _ b.1.2)]
  refine ⟨fun i => ⟨(hC i).1, fun s hs => by rw [hgram i s hs]; exact hG i s⟩, C',
    fun i => ⟨hG i, hE i⟩, fun i j t ht s _ => ?_⟩
  have key := test π hd (t * ε - ε) (t * ((1 - ε + x i) / 2) - (1 - ε + x j) / 2)
    (t * ((1 - ε - x i) / 2) - (1 - ε - x j) / 2) (fun s hs => by
      have := ht s hs
      rw [hgram i s hs, hgram j s hs, sub_ker] at this
      exact this)
  obtain ⟨k1, k2⟩ := key
  have k1' : 1 + x j ≤ t * (1 + x i) := by linarith
  have k2' : 1 - x j ≤ t * (1 - x i) := by linarith
  have ht1 : 1 ≤ t := by linarith
  have e1 : ∀ y : ℝ, m ≤ y → t * y ≤ (1 + ω) * t * (y - ε) := by
    intro y hy
    have : 0 ≤ t * (ω * y - (1 + ω) * ε) := by
      rw [hεω]; exact mul_nonneg (by linarith) (by nlinarith)
    linarith
  have f1 := e1 (1 + x i) (by linarith [(hb i).1])
  have f2 := e1 (1 - x i) (by linarith [(hb i).2])
  rw [sub_ker]
  refine psd π _ _ _ ?_ ?_ ?_ s
  · have : 1 ≤ (1 + ω) * t := by nlinarith
    nlinarith
  · linarith
  · linarith
