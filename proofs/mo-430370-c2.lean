import OMAStatements.S_mo_430370_c2
import Mathlib

open Set

namespace AnisoGrid

theorem cell_sub (N : ℕ) (i : Fin N) (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    Ico (a + (i : ℝ) * ℓ) (a + (i : ℝ) * ℓ + ℓ) ⊆ Ico a (a + N * ℓ) := by
  intro x ⟨h1, h2⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  constructor
  · nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ i)]
  · nlinarith

theorem cell_mem_iff (i : ℕ) (a ℓ x : ℝ) (hℓ : 0 < ℓ) :
    x ∈ Ico (a + (i : ℝ) * ℓ) (a + (i : ℝ) * ℓ + ℓ) ↔ ⌊(x - a) / ℓ⌋₊ = i ∧ a ≤ x := by
  rw [mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : a ≤ x := by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    refine ⟨(Nat.floor_eq_iff (div_nonneg (by linarith) hℓ.le)).2 ⟨?_, ?_⟩, hx⟩
    · rw [le_div_iff₀ hℓ]; linarith
    · rw [div_lt_iff₀ hℓ]; linarith
  · rintro ⟨h, hx⟩
    have := (Nat.floor_eq_iff (div_nonneg (by linarith) hℓ.le)).1 h
    rw [le_div_iff₀ hℓ, div_lt_iff₀ hℓ] at this
    constructor <;> linarith [this.1, this.2]

theorem cell (N : ℕ) (a ℓ x : ℝ) (hℓ : 0 < ℓ) (hx : x ∈ Ico a (a + N * ℓ)) :
    ∃! i : Fin N, x ∈ Ico (a + (i : ℝ) * ℓ) (a + (i : ℝ) * ℓ + ℓ) := by
  have hlt : ⌊(x - a) / ℓ⌋₊ < N := by
    rw [Nat.floor_lt (div_nonneg (by linarith [hx.1]) hℓ.le), div_lt_iff₀ hℓ]
    linarith [hx.2]
  refine ⟨⟨_, hlt⟩, (cell_mem_iff _ a ℓ x hℓ).2 ⟨rfl, hx.1⟩, fun i hi => ?_⟩
  apply Fin.ext
  exact ((cell_mem_iff _ a ℓ x hℓ).1 hi).1.symm

theorem scale (k h : ℕ) (hk : 2 ≤ k) (hh : 2 ≤ h) (R : ℝ) (hR : 0 < R) :
    (R / k) ^ (Real.log h / Real.log k) = R ^ (Real.log h / Real.log k) / h := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hlk : Real.log k ≠ 0 := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    exact (Real.log_pos this).ne'
  rw [Real.div_rpow hR.le hk0.le]
  congr 1
  rw [Real.rpow_def_of_pos hk0, mul_div_cancel₀ _ hlk, Real.exp_log hh0]

end AnisoGrid

open OMA.S_mo_430370_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_430370_c2.main := by
  intro d k h hk hh x0 t0 R hR
  have hsc := AnisoGrid.scale k h hk hh R hR
  set p := Real.log h / Real.log k with hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hℓ : 0 < R / k := div_pos hR hk0
  have hτ : 0 < R ^ p / h := div_pos (Real.rpow_pos_of_pos hR p) hh0
  have hRk : R = (k : ℝ) * (R / k) := by field_simp
  have hRh : R ^ p = (h : ℝ) * (R ^ p / h) := by field_simp
  -- membership in a child, coordinatewise
  have memc : ∀ (a : Fin d → Fin k) (b : Fin h) (z : (Fin d → ℝ) × ℝ),
      z ∈ child p k h x0 t0 R a b ↔
        (∀ j, z.1 j ∈ Ico (x0 j + (a j : ℝ) * (R / k)) (x0 j + (a j : ℝ) * (R / k) + R / k)) ∧
        z.2 ∈ Ico (t0 + (b : ℝ) * (R ^ p / h)) (t0 + (b : ℝ) * (R ^ p / h) + R ^ p / h) := by
    intro a b z
    simp only [child, cyl, mem_prod, mem_pi, mem_univ, true_implies, hsc]
  have memp : ∀ z : (Fin d → ℝ) × ℝ, z ∈ cyl p x0 t0 R ↔
      (∀ j, z.1 j ∈ Ico (x0 j) (x0 j + k * (R / k))) ∧
        z.2 ∈ Ico t0 (t0 + h * (R ^ p / h)) := by
    intro z
    simp only [cyl, mem_prod, mem_pi, mem_univ, true_implies]
    rw [← hRk, ← hRh]
  refine ⟨hsc, ?_, ?_⟩
  · intro a b z hz
    rw [memc] at hz
    rw [memp]
    exact ⟨fun j => AnisoGrid.cell_sub k (a j) _ _ hℓ (hz.1 j), AnisoGrid.cell_sub h b _ _ hτ hz.2⟩
  · intro z hz
    rw [memp] at hz
    have hx := fun j => AnisoGrid.cell k (x0 j) (R / k) (z.1 j) hℓ (hz.1 j)
    have ht := AnisoGrid.cell h t0 (R ^ p / h) z.2 hτ hz.2
    choose a ha hau using hx
    obtain ⟨b, hb, hbu⟩ := ht
    refine ⟨(a, b), (memc a b z).2 ⟨ha, hb⟩, ?_⟩
    rintro ⟨a', b'⟩ hz'
    rw [memc] at hz'
    simp only [Prod.mk.injEq]
    exact ⟨funext fun j => hau j _ (hz'.1 j), hbu _ hz'.2⟩
