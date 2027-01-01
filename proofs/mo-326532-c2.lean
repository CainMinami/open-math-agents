import OMAStatements.S_mo_326532_c2

open Real Set MeasureTheory OMA.S_mo_326532_c2

private noncomputable def wrap (x : ℝ) := toIocMod Real.two_pi_pos (-π) x

private lemma gap (n : ℕ) (s : Finset ℝ) (hs : s.card ≤ n) (d : ℝ) (hd : 0 < d) :
    ∃ a : ℝ, 0 ≤ a ∧ a + d ≤ ((n : ℝ) + 1) * d ∧
      ∀ t ∈ s, wrap t ∉ Ioc a (a + d) := by
  by_contra! h
  have hit (i : Fin (n+1)) : ∃ t : ↥s,
      wrap t.val ∈ Ioc ((i.val : ℝ) * d) ((i.val : ℝ) * d + d) := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    obtain ⟨t, ht, hm⟩ := h (i.val * d) (by positivity)
      (by rw [add_mul, one_mul]; gcongr)
    exact ⟨⟨t, ht⟩, hm⟩
  choose p hp using hit
  have diff (i j : Fin (n+1)) (hij : i < j) : p i ≠ p j := by
    have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hmul := mul_le_mul_of_nonneg_right hle hd.le
    rw [add_mul, one_mul] at hmul
    intro he
    have hu := (hp i).2
    rw [he] at hu
    exact (not_lt_of_ge (hu.trans hmul)) (hp j).1
  have inj : Function.Injective p := by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun hji => diff j i hji e.symm))
      (le_of_not_gt (fun hij => diff i j hij e))
  have hc := Fintype.card_le_of_injective p inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  omega

private lemma mass (m : Fin 32) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 32) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Ioc (-π) π, f t = if t ∈ Ioc a b then 1 else 0) :
    (b - a) / 2 ≤ ∫ t in (-π)..π, f t * cos ((m.val : ℝ) * t) := by
  have hsub : Ioc a b ⊆ Ioc (-π) π :=
    Ioc_subset_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  have he : EqOn (fun t => f t * cos ((m.val : ℝ) * t))
      ((Ioc a b).indicator (fun t => cos ((m.val : ℝ) * t))) (Ioc (-π) π) := by
    intro t ht
    dsimp only
    rw [hf t ht]
    by_cases h : t ∈ Ioc a b <;> simp [h]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub, ← intervalIntegral.integral_of_le hab]
  have hc : Continuous (fun t : ℝ => cos ((m.val : ℝ) * t)) := by fun_prop
  calc
    _ = ∫ _t in a..b, (1 / 2 : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hc.intervalIntegrable a b)
      intro t ht
      have hm : (m.val : ℝ) ≤ 32 := by exact_mod_cast m.isLt.le
      have ht0 := ha.trans ht.1
      have hmt : (m.val : ℝ) * t ≤ 1 :=
        calc
          _ ≤ 32 * (1 / 32 : ℝ) := mul_le_mul hm (ht.2.trans hb) ht0 (by norm_num)
          _ = _ := by norm_num
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])

theorem OMA.solution : type_of% @OMA.S_mo_326532_c2.main := by
  intro n A hA m
  let z : ℝ → ℝ := fun _ => 0
  have hz : Pulse z := by
    refine ⟨fun _ => rfl, 0, 0, by linarith [Real.pi_pos], le_rfl, Real.pi_pos.le, ?_⟩
    intro t _
    simp [z]
  let d : ℝ := 1 / (32 * ((n : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : ((n : ℝ) + 1) * d = 1 / 32 := by
    unfold d
    field_simp
  obtain ⟨s, hs, same⟩ := hA z hz
  obtain ⟨a, ha, hb, miss⟩ := gap n s hs d hd
  rw [hd'] at hb
  let f : ℝ → ℝ := fun t => if wrap t ∈ Ioc a (a + d) then 1 else 0
  have hf : ∀ t ∈ Ioc (-π) π, f t = if t ∈ Ioc a (a + d) then 1 else 0 := by
    intro t ht
    have hw : wrap t = t := by
      apply (toIocMod_eq_self Real.two_pi_pos).2
      rwa [show -π + 2 * π = π by ring]
    simp only [f, hw]
  have hp : Pulse f := by
    refine ⟨?_, a, a + d, by linarith [Real.pi_pos], by linarith,
      by linarith [Real.pi_gt_three], hf⟩
    intro t
    have eqwrap : wrap (t + 2 * π) = wrap t :=
      toIocMod_add_right Real.two_pi_pos (-π) t
    exact congrArg (fun x : ℝ => if x ∈ Ioc a (a + d) then (1 : ℝ) else 0) eqwrap
  have he : A f = A z := same f hp (by
    intro t ht
    exact if_neg (miss t ht))
  have hmass := mass m a (a + d) ha (by linarith) hb f hf
  have heps : 1 / (128 * ((n : ℝ) + 1)) = d / 4 := by
    unfold d
    field_simp
    <;> ring
  rw [heps]
  by_cases h : d / 4 ≤ |A z m|
  · exact ⟨z, hz, by simpa [z] using h⟩
  · refine ⟨f, hp, ?_⟩
    rw [he]
    apply le_trans _ (neg_le_abs _)
    linarith [le_abs_self (A z m)]
