import OMAStatements.S_mo_235650_c2
import Mathlib

open OMA.S_mo_235650_c2 Filter Topology

section
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma heat_eq (b : ℝ) (G : (V → Bool) → ℝ) (s : V → Bool) (v : V) :
    heat b G s v = 1 / (1 + Real.exp (-(b * delta G s v))) := by
  have e : Real.exp (b * G (Function.update s v false)) =
      Real.exp (b * G (Function.update s v true)) * Real.exp (-(b * delta G s v)) := by
    rw [← Real.exp_add, delta]; congr 1; ring
  have := Real.exp_pos (b * G (Function.update s v true))
  have := Real.exp_pos (-(b * delta G s v))
  rw [heat, e]
  field_simp

private lemma heat_mem (b : ℝ) (G : (V → Bool) → ℝ) (s : V → Bool) (v : V) :
    0 < heat b G s v ∧ heat b G s v < 1 := by
  have := Real.exp_pos (-(b * delta G s v))
  rw [heat_eq]
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

private lemma heat_lt {b : ℝ} (hb : 0 < b) (H G : (V → Bool) → ℝ) (s : V → Bool) (v : V) :
    heat b H s v < heat b G s v ↔ delta H s v < delta G s v := by
  have h1 := Real.exp_pos (-(b * delta H s v))
  have h2 := Real.exp_pos (-(b * delta G s v))
  rw [heat_eq, heat_eq, one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left,
    Real.exp_lt_exp, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hb]

private lemma one_step {b : ℝ} (hb : 0 < b) (H G : (V → Bool) → ℝ) (s : V → Bool) (v : V) :
    run (heat b H) H [v] s < run (heat b G) H [v] s ↔
      delta H s v ^ 2 < delta H s v * delta G s v := by
  have e : run (heat b G) H [v] s - run (heat b H) H [v] s =
      (heat b G s v - heat b H s v) * delta H s v := by
    simp only [run, delta]; ring
  rw [← sub_pos, e, ← sub_pos (b := delta H s v ^ 2),
    show delta H s v * delta G s v - delta H s v ^ 2 =
      (delta G s v - delta H s v) * delta H s v by ring]
  have a := heat_lt hb H G s v
  have c := heat_lt hb G H s v
  rw [← sub_pos, ← sub_pos (b := delta H s v)] at a
  rw [← sub_neg, ← sub_neg (b := delta H s v)] at c
  rw [mul_pos_iff, mul_pos_iff, a, c]

private lemma spin_mul (a b : Bool) : spin a * spin b ≤ 1 := by
  cases a <;> cases b <;> norm_num [spin]

variable {J : V → V → ℝ}

private lemma le_max (hJ : ∀ i j, 0 ≤ J i j) (s : V → Bool) :
    ising J s ≤ ∑ i, ∑ j, J i j := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [spin_mul (s i) (s j), hJ i j]

private lemma eq_of_max (hJ : ∀ i j, 0 ≤ J i j) {s : V → Bool}
    (h : ising J s = ∑ i, ∑ j, J i j) {i j : V} (hij : 0 < J i j) : s i = s j := by
  have le : ∀ i j, J i j * (spin (s i) * spin (s j)) ≤ J i j := fun i j => by
    nlinarith [spin_mul (s i) (s j), hJ i j]
  have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => le i j).mp h i
    (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_sum_iff_of_le fun j _ => le i j).mp h1 j (Finset.mem_univ j)
  cases hi : s i <;> cases hj : s j <;> simp [hi, hj, spin] at h2 ⊢ <;> linarith

private lemma run_le (hJ : ∀ i j, 0 ≤ J i j) {q : (V → Bool) → V → ℝ}
    (hq : ∀ s v, 0 < q s v ∧ q s v < 1) :
    ∀ (l : List V) (s : V → Bool), run q (ising J) l s ≤ ∑ i, ∑ j, J i j
  | [], s => le_max hJ s
  | v :: l, s => by
    have h1 := run_le hJ hq l (Function.update s v true)
    have h2 := run_le hJ hq l (Function.update s v false)
    have := hq s v
    simp only [run]
    nlinarith

private lemma run_lt (hJ : ∀ i j, 0 ≤ J i j) (hc : ∀ i, ∃ j, j ≠ i ∧ 0 < J i j)
    {q : (V → Bool) → V → ℝ} (hq : ∀ s v, 0 < q s v ∧ q s v < 1) :
    ∀ (l : List V) (s : V → Bool), l ≠ [] → run q (ising J) l s < ∑ i, ∑ j, J i j
  | [], _, h => absurd rfl h
  | [v], s, _ => by
    have h1 := le_max hJ (Function.update s v true)
    have h2 := le_max hJ (Function.update s v false)
    obtain ⟨w, hw, hp⟩ := hc v
    have h3 : ising J (Function.update s v true) < ∑ i, ∑ j, J i j ∨
        ising J (Function.update s v false) < ∑ i, ∑ j, J i j := by
      by_contra hn
      push Not at hn
      have a := eq_of_max hJ (le_antisymm h1 hn.1) hp
      have b := eq_of_max hJ (le_antisymm h2 hn.2) hp
      simp only [Function.update_self, Function.update_of_ne hw] at a b
      rw [← a] at b
      cases b
    have := hq s v
    simp only [run]
    rcases h3 with h3 | h3 <;> nlinarith
  | v :: w :: l, s, _ => by
    have h1 := run_lt hJ hc hq (w :: l) (Function.update s v true) (by simp)
    have h2 := run_lt hJ hc hq (w :: l) (Function.update s v false) (by simp)
    have := hq s v
    rw [run]
    nlinarith

private lemma run_up : ∀ (l : List V) (s : V → Bool), (∀ v, v ∉ l → s v = true) →
    run (fun _ _ => 1) (ising J) l s = ∑ i, ∑ j, J i j
  | [], s, h => by
    have : ∀ v, s v = true := fun v => h v (by simp)
    simp [run, ising, this, spin]
  | v :: l, s, h => by
    have := run_up l (Function.update s v true) fun w hw => by
      by_cases e : w = v
      · subst e; simp
      · rw [Function.update_of_ne e]; exact h w (by simp [e, hw])
    simp only [run, this]; ring

private lemma delta_field (h : ℝ) (s : V → Bool) (v : V) : delta (field h) s v = h * 2 := by
  rw [delta, field, field, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · norm_num [spin]
  · intro w _ hw; simp [Function.update_of_ne hw]
  · simp

private lemma lim {b : ℝ} (hb : 0 < b) (H : (V → Bool) → ℝ) : ∀ (l : List V) (s : V → Bool),
    Tendsto (fun h : ℝ => run (heat b (field h)) H l s) atTop (𝓝 (run (fun _ _ => 1) H l s))
  | [], s => tendsto_const_nhds
  | v :: l, s => by
    have h1 : Tendsto (fun h : ℝ => heat b (field h) s v) atTop (𝓝 1) := by
      simp only [heat_eq, delta_field]
      have : Tendsto (fun h : ℝ => Real.exp (-(b * (h * 2)))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
        exact (tendsto_id.atTop_mul_const two_pos).const_mul_atTop hb
      simpa using (this.const_add 1).inv₀ (by norm_num)
    simp only [run]
    exact (h1.mul (lim hb H l _)).add ((h1.const_sub 1).mul (lim hb H l _))
end

theorem OMA.solution : type_of% @OMA.S_mo_235650_c2.main := by
  intro V _ _ _
  refine ⟨fun H G b hb s v => one_step hb H G s v, fun J hJ hc l hl s => ?_⟩
  have up : run (fun _ _ => 1) (ising J) l s = ∑ i, ∑ j, J i j :=
    run_up l s fun v hv => absurd (hl v) hv
  refine ⟨fun t => up ▸ le_max hJ t, fun b hb => ?_⟩
  have lt : run (heat b (ising J)) (ising J) l s < run (fun _ _ => 1) (ising J) l s := by
    rw [up]
    refine run_lt hJ hc (heat_mem b _) l s ?_
    rintro rfl
    exact absurd (hl (Classical.arbitrary V)) (by simp)
  exact ⟨lt, eventually_atTop.mp ((lim hb (ising J) l s).eventually_const_lt lt)⟩
