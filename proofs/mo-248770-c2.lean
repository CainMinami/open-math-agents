import OMAStatements.S_mo_248770_c2
import Mathlib

namespace W3hDir
open OMA.S_mo_248770_c2 Real

lemma ev_lt {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) (i : Fin n) {j k : ℕ} (h : j < k) :
    ev l (i, j) < ev l (i, k) := by
  have h1 : (j : ℝ) < k := by exact_mod_cast h
  have h2 := hl i
  unfold ev
  apply pow_lt_pow_left₀ _ (by positivity) two_ne_zero
  simp only
  gcongr

/-- The lowest eigenvalue is the ground state of its interval. -/
lemma ground {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) {p : Fin n × ℕ} {b : ℝ}
    (hab : ev l p ≤ b) (h : ∀ r, r ≠ p → b ≤ ev l r) : p.2 = 0 := by
  by_contra hk
  have h1 := h (p.1, 0) (fun h => hk (by rw [← h]))
  have h2 := ev_lt hl p.1 (Nat.pos_of_ne_zero hk)
  simp only [Prod.mk.eta] at h2
  linarith

lemma ev_one {n : ℕ} (l : Fin n → ℝ) (i : Fin n) : ev l (i, 1) = 4 * ev l (i, 0) := by
  simp only [ev]; push_cast; ring

lemma second {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) {i : Fin n} {k : ℕ} (hk : k ≠ 0)
    (h : ∀ r, r ≠ (i, 0) → ev l (i, k) ≤ ev l r) : ev l (i, k) = 4 * ev l (i, 0) := by
  have h1 := h (i, 1) (by simp)
  have : k = 1 := by
    by_contra h2
    have := ev_lt hl i (show 1 < k by omega)
    linarith
  rw [this, ev_one]

lemma single_first {l : ℝ} (hl : 0 < l) :
    FirstTwo (fun _ : Fin 1 => l) ((π / l) ^ 2) (4 * (π / l) ^ 2) := by
  have hl' : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => l) i := fun _ => hl
  have h0 : ev (fun _ : Fin 1 => l) (0, 0) = (π / l) ^ 2 := by simp [ev]
  refine ⟨(0, 0), (0, 1), by simp, h0, by rw [ev_one, h0], ?_, ?_⟩
  · nlinarith [sq_nonneg (π / l)]
  · rintro ⟨i, k⟩ hr
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hk : k ≠ 0 := fun h => hr (by rw [h])
    rw [← h0, ← ev_one]
    rcases (Nat.one_le_iff_ne_zero.mpr hk).eq_or_lt with h | h
    · rw [← h]
    · exact (ev_lt hl' 0 h).le

lemma single_eq {α : ℝ} (hα : 0 < α) :
    single α = {z | (π / α) ^ 2 ≤ z.1 ∧ z.2 = 4 * z.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨l, hl, hla, ⟨i, k⟩, ⟨j, k'⟩, hpq, hp, hq, hab, hmin⟩
    have hl' : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => l) i := fun _ => hl
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hk : k = 0 := ground hl' (hp.trans_le hab) hmin
    subst hk
    have hk' : k' ≠ 0 := fun h => hpq (by rw [h])
    simp only at hp hq hmin
    subst hq
    have h4 := second hl' hk' hmin
    refine ⟨?_, by simp only; rw [h4, hp]⟩
    simp only
    rw [← hp]
    simp only [ev, Nat.cast_zero, zero_add, one_mul]
    gcongr
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
    have hs : 0 < √x := sqrt_pos.mpr hx
    have h3 : π / α ≤ √x := by
      rw [← sqrt_sq (show 0 ≤ π / α by positivity)]
      exact sqrt_le_sqrt h1
    have h4 : (π / (π / √x)) ^ 2 = x := by
      rw [div_div_cancel₀ pi_ne_zero, sq_sqrt hx.le]
    have h5 := single_first (show 0 < π / √x by positivity)
    rw [h4, ← h2] at h5
    refine ⟨π / √x, by positivity, ?_, h5⟩
    rw [div_le_iff₀ hα] at h3
    rw [div_le_iff₀ hs]
    linarith

lemma not_conv {α : ℝ} (hα : 0 < α) : ¬ Convex ℝ (union α) := by
  intro hc
  set c := (π / α) ^ 2 with hcdef
  have hc0 : 0 < c := by positivity
  have m1 : (c, 4 * c) ∈ union α :=
    ⟨1, fun _ => α, fun _ => hα, by simp, single_first hα⟩
  have m2 : (4 * c, 4 * c) ∈ union α := by
    have hl' : ∀ i : Fin 2, 0 < (fun _ : Fin 2 => α / 2) i := fun _ => by positivity
    have h0 : ∀ i, ev (fun _ : Fin 2 => α / 2) (i, 0) = 4 * c := by
      intro i
      simp only [ev, hcdef]
      field_simp
      norm_num
    refine ⟨2, fun _ => α / 2, hl', by simp; linarith, (0, 0), (1, 0), by simp, h0 0, h0 1, le_rfl, ?_⟩
    rintro ⟨i, k⟩ -
    rw [← h0 i]
    rcases (Nat.zero_le k).eq_or_lt with h | h
    · rw [← h]
    · exact (ev_lt hl' i h).le
  have hm := hc m1 m2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  obtain ⟨n, l, hl, hs, ⟨i, k⟩, ⟨j, k'⟩, hpq, hp, hq, hab, hmin⟩ := hm
  have hk : k = 0 := ground hl (hp.trans_le hab) hmin
  subst hk
  have hp' : ev l (i, 0) = 5 / 2 * c := by
    rw [hp]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  have hq' : ev l (j, k') = 4 * c := by
    rw [hq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  rw [← hq] at hmin
  by_cases hij : i = j
  · subst hij
    have := second hl (fun h => hpq (by rw [h])) hmin
    rw [hp', hq'] at this
    linarith
  · have hi := hl i
    have hj := hl j
    have e1 : 5 * l i ^ 2 = 2 * α ^ 2 := by
      simp only [ev, hcdef] at hp'
      field_simp at hp'
      push_cast at hp'
      nlinarith [hp', pi_pos]
    have e2 : 4 * l j ^ 2 = ((k' : ℝ) + 1) ^ 2 * α ^ 2 := by
      simp only [ev, hcdef] at hq'
      field_simp at hq'
      nlinarith [hq', pi_pos]
    have b1 : α / 2 < l i := by nlinarith
    have b2 : α / 2 ≤ l j := by
      have : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
      have h1 : α ^ 2 ≤ ((k' : ℝ) + 1) ^ 2 * α ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      nlinarith
    have h2 : l i + l j ≤ ∑ i, l i := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => (hl a).le
    linarith

end W3hDir

open OMA.S_mo_248770_c2 W3hDir Real in
theorem OMA.solution : type_of% @OMA.S_mo_248770_c2.main := by
  intro α hα
  refine ⟨single_eq hα, ?_, not_conv hα⟩
  rw [single_eq hα]
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb hab
  simp only at h1 h2 h1' h2'
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc (π / α) ^ 2 = a * (π / α) ^ 2 + b * (π / α) ^ 2 := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := by gcongr
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2, h2']
    ring
