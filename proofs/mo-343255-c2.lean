import OMAStatements.S_mo_343255_c2
import Mathlib

namespace P343255
open OMA.S_mo_343255_c2

noncomputable def t {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, ∏ j ∈ Finset.univ.erase i, x j

theorem t_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ t x :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => hx j

theorem t_cont {n : ℕ} : Continuous (t (n := n)) := by
  unfold t; fun_prop

theorem t_perm {n : ℕ} (x : Fin n → ℝ) (s : Equiv.Perm (Fin n)) : t (x ∘ s) = t x := by
  unfold t
  rw [← Equiv.sum_comp s fun i => ∏ j ∈ Finset.univ.erase i, x j]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.prod_bij (fun j _ => s j) ?_ (fun _ _ _ _ h => s.injective h) ?_ (fun _ _ => rfl)
  · intro j hj
    simpa using hj
  · intro j hj
    refine ⟨s.symm j, ?_, by simp⟩
    have : j ≠ s i := by simpa using hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    exact this (by rw [← h]; simp)

/-- `t` vanishes if two coordinates vanish -/
theorem t_zero {n : ℕ} {x : Fin n → ℝ} {a b : Fin n} (hab : a ≠ b) (ha : x a = 0) (hb : x b = 0) : t x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : a = i
  · exact Finset.prod_eq_zero (i := b) (by simp [← h, hab.symm]) hb
  · exact Finset.prod_eq_zero (i := a) (by simp [h]) ha

/-- if the only zero coordinate is `a`, then `t` is positive -/
theorem t_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {a : Fin n} (h : ∀ j, j ≠ a → x j ≠ 0) : 0 < t x := by
  refine Finset.sum_pos' (fun _ _ => Finset.prod_nonneg fun j _ => hx j) ⟨a, Finset.mem_univ _, ?_⟩
  refine Finset.prod_pos fun j hj => lt_of_le_of_ne (hx j) (h j (Finset.ne_of_mem_erase hj)).symm

noncomputable def g {n : ℕ} (x : stdSimplex ℝ (Fin n)) : stdSimplex ℝ (Fin n) :=
  ⟨fun i => (x.1 i + t x.1) / (1 + n * t x.1), by
    have h := t_nonneg x.2.1
    have h1 : 0 < 1 + n * t x.1 := by positivity
    refine ⟨fun i => div_nonneg (add_nonneg (x.2.1 i) h) h1.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_add_distrib, x.2.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self h1.ne'⟩

theorem g_cont {n : ℕ} : Continuous (g (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h1 : Continuous fun x : stdSimplex ℝ (Fin n) => t x.1 := t_cont.comp continuous_subtype_val
  refine Continuous.div (((continuous_apply i).comp continuous_subtype_val).add h1)
    (continuous_const.add (continuous_const.mul h1)) fun x => ?_
  have h := t_nonneg x.2.1
  positivity

theorem g_fix {n : ℕ} {x : stdSimplex ℝ (Fin n)} (h : t x.1 = 0) : g x = x := by
  apply Subtype.ext
  funext i
  simp [g, h]

theorem g_full {n : ℕ} : FullySymmetric (g (n := n)) := by
  intro s x y h
  funext i
  simp [g, h, t_perm]

theorem g_good {n : ℕ} (hn : 3 ≤ n) : Good (g (n := n)) := by
  have hex : ∀ i : Fin n, ∃ a b : Fin n, a ≠ b ∧ a ≠ i ∧ b ≠ i := by
    intro i
    have h : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    exact ⟨a, b, hab, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb⟩
  refine ⟨g_cont, fun i x hx => ?_, fun hs => ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := hex i
    exact g_fix (t_zero hab (by rw [hx]; simp [ha]) (by rw [hx]; simp [hb]))
  · -- the centre of a facet is not hit
    let o : Fin n := ⟨0, by omega⟩
    have hn1 : (0 : ℝ) < n - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let y : stdSimplex ℝ (Fin n) := ⟨fun i => if i = o then 0 else 1 / ((n : ℝ) - 1), by
      refine ⟨fun i => by dsimp only; split_ifs <;> positivity, ?_⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
      field_simp⟩
    obtain ⟨x, hx⟩ := hs y
    have h := t_nonneg x.2.1
    have hc : ∀ i, (x.1 i + t x.1) / (1 + n * t x.1) = if i = o then 0 else 1 / ((n : ℝ) - 1) :=
      fun i => congrFun (congrArg Subtype.val hx) i
    have h1 : 0 < 1 + n * t x.1 := by positivity
    have ho := hc o
    rw [if_pos rfl, div_eq_zero_iff] at ho
    have h2 := x.2.1 o
    have ho' : x.1 o + t x.1 = 0 := ho.resolve_right h1.ne'
    have ht : t x.1 = 0 := by linarith
    refine (t_pos x.2.1 (a := o) fun j hj h0 => ?_).ne' ht
    have := hc j
    rw [if_neg hj, h0, ht] at this
    have h3 : 0 < 1 / ((n : ℝ) - 1) := by positivity
    rw [← this] at h3
    simp at h3

theorem small {n : ℕ} (hn : n < 3) (f : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) : ¬ Good f := by
  rintro ⟨hc, hv, hs⟩
  apply hs
  intro y
  interval_cases n
  · have := y.2.2
    simp at this
  · refine ⟨y, Subtype.ext (funext fun i => ?_)⟩
    have h1 := (f y).2.2
    have h2 := y.2.2
    rw [Fin.sum_univ_one] at h1 h2
    rw [Subsingleton.elim i 0]
    exact h1.trans h2.symm
  · haveI : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    let v : Fin 2 → stdSimplex ℝ (Fin 2) := fun i => ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
    have hcont : Continuous fun x => (f x).1 0 := (continuous_apply 0).comp (continuous_subtype_val.comp hc)
    have hy := y.2.2
    rw [Fin.sum_univ_two] at hy
    have h0 := y.2.1 0
    have h1 := y.2.1 1
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := y.1 0)
      ⟨v 1, by rw [hv 1 _ rfl]; simpa [v] using h0⟩ ⟨v 0, by rw [hv 0 _ rfl]; simp [v]; linarith⟩
    refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
    have hx' := (f x).2.2
    rw [Fin.sum_univ_two] at hx'
    have hx0 : (f x).1 0 = y.1 0 := hx
    fin_cases i
    · exact hx0
    · change (f x).1 1 = y.1 1
      linarith

end P343255

theorem OMA.solution : type_of% @OMA.S_mo_343255_c2.main := by
  refine ⟨fun n => ⟨fun ⟨g, hg, _⟩ => ?_, fun hn => ⟨P343255.g, P343255.g_good hn, fun i j x y _ h => P343255.g_full _ x y h⟩⟩,
    fun n hn => ⟨P343255.g, P343255.g_good hn, P343255.g_full⟩⟩
  by_contra h
  exact P343255.small (by omega) g hg
