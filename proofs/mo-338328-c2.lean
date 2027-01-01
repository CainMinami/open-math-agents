import OMAStatements.S_mo_338328_c2
section
open OMA.S_mo_338328_c2 Set Filter
open scoped Topology

private lemma avgLe {a x k c : ℝ} {u w : ℝ → ℝ} (ha : 1 < a) (hx : x ∈ Ioo (0 : ℝ) (1/2))
    (hk : 0 ≤ k) (h : ∀ y ∈ Ioc (0 : ℝ) a, k*(|u y|-c) ≤ w y) :
    k*(|average a u x|-c) ≤ average a w x := by
  obtain ⟨hp, hl⟩ := hx
  have pa : 0 < a := by linarith
  have hm : 0 < 1-x := by linarith
  have hq : 0 < 1+x := by linarith
  have T : |average a u x| ≤ average a (fun y => |u y|) x :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
      (by simp [abs_mul, abs_of_pos, average, hm, hq])
  have h₁ := h (a*x) ⟨by positivity, by nlinarith⟩
  have h₂ := h (a*x/(1-x)) ⟨by positivity, (div_le_iff₀ hm).2 (by nlinarith)⟩
  have h₃ := h (a*x/(1+x)) ⟨by positivity, (div_le_iff₀ hq).2 (by nlinarith)⟩
  unfold average at T ⊢
  linarith [mul_le_mul_of_nonneg_left T hk, mul_le_mul_of_nonneg_left h₂ hm.le,
    mul_le_mul_of_nonneg_left h₃ hq.le]

private lemma budgetPos {a x : ℝ} (ha : 1 < a) (hx : x ∈ Ioc (0 : ℝ) a) : 0 < budget a x := by
  have : 0 < a := by linarith
  have : 0 < a-1 := by linarith
  have := hx.1
  have := sub_nonneg.2 hx.2
  unfold budget
  positivity

private lemma decay {a c B : ℝ} {u : ℕ → ℝ → ℝ} (ha : 1 < a) (hB : 0 ≤ B)
    (h0 : ∀ y ∈ Ioc (0 : ℝ) a, |u 0 y|-c ≤ B) (hb : ∀ n, ∀ y ∈ Icc (1/2 : ℝ) a, |u n y| ≤ c)
    (hs : ∀ n, ∀ y ∈ Ioo (0 : ℝ) (1/2), u (n+1) y = average a (u n) y) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ∀ y ∈ Ioc (0 : ℝ) a, (n+t)*(|u n y|-c) ≤ B*(budget a y+t) := by
  induction n with
  | zero =>
    intro t ht y hy
    rw [Nat.cast_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left (h0 y hy) ht, budgetPos ha hy]
  | succ n ih =>
    intro t ht y hy
    have := budgetPos ha hy
    by_cases h : 1/2 ≤ y
    · have := hb (n+1) y ⟨h, hy.2⟩
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
    · have hi : y ∈ Ioo (0 : ℝ) (1/2) := ⟨hy.1, not_le.1 h⟩
      have : 0 < y := hy.1
      have : 0 < 1-y := by linarith [hi.2]
      have : 0 < a-1 := by linarith
      have d : average a (budget a) y + 1 ≤ budget a y := by
        rw [← sub_nonneg, show budget a y - (average a (budget a) y + 1) = (1-y)/y + y/(2*(a-1)) by
          unfold average budget; field_simp; ring]
        positivity
      have h := avgLe (w := fun z => B*(budget a z+(t+1))) ha hi (by positivity)
        (ih (t+1) (by positivity))
      rw [hs n y hi, Nat.cast_succ]
      replace d := mul_le_mul_of_nonneg_left d hB
      unfold average at h d ⊢
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_338328_c2.main := by
  intro a g f M ha _ hs ⟨B, hB⟩ hg
  have hm : 0 ≤ M := (abs_nonneg _).trans (hg a ⟨by linarith, le_rfl⟩)
  have bound : ∀ y ∈ Ioc (0 : ℝ) a, |f y| ≤ M := fun y hy => by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (B*budget a y/(|f y|-M))
    exact ((div_lt_iff₀ (sub_pos.2 h)).1 hn).not_ge (by
      simpa using decay (u := fun _ => f) (c := M) ha ((abs_nonneg _).trans (hB y hy))
        (fun z hz => by linarith [hB z hz]) (fun _ z hz => hs.1 z hz ▸ hg z hz)
        (fun _ => hs.2) n 0 le_rfl y hy)
  have err : ∀ x ∈ Ioc (0 : ℝ) a, |f x - estimate a g x| ≤ M*x := fun x hx => by
    have hp := hx.1
    refine le_of_mul_le_mul_left ?_ ((div_pos (budgetPos ha hx) hp).trans_le (Nat.le_ceil _))
    have h := decay (u := fun n y => f y - tree a g n y) (c := 0) ha hm
      (fun z hz => by
        simp only [tree]
        split_ifs with h
        · simpa [hs.1 z ⟨h, hz.2⟩]
        · simpa using bound z hz)
      (fun n z hz => by
        cases n <;> simp only [tree, if_pos hz.1, hs.1 z hz, sub_self, abs_zero, le_refl])
      (fun n z hz => by simp only [tree, if_neg (not_le.2 hz.2), hs.2 z hz, average]; ring)
      ⌈budget a x / x⌉₊ 0 le_rfl x hx
    simp only [add_zero, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).1 (Nat.le_ceil _)) hm).trans_eq
      (mul_left_comm _ _ _))
  have d : Tendsto (fun x => dist (f x) (estimate a g x)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (eventually_of_mem (Ioc_mem_nhdsGT (by linarith)) err)
      (((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds)
  refine ⟨err, fun L => tendsto_iff_of_dist d, fun L h => ((tendsto_iff_of_dist d).1 h).comp ?_⟩
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun _ => by simp; positivity⟩
end
