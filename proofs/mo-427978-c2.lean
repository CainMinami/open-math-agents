import OMAStatements.S_mo_427978_c2

open Set OMA.S_mo_427978_c2

private theorem firstRoot (f : ℝ → ℝ) (t : ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hl : f 0 < t) (hu : t < f 1) :
    ∃ a ∈ Icc (0 : ℝ) 1, f a = t ∧ ∀ x ∈ Icc (0 : ℝ) 1, t ≤ f x → a ≤ x := by
  let s := Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici t
  have hs : IsCompact s := by
    let g : Icc (0 : ℝ) 1 → ℝ := fun x => f x
    have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hf
    have heq : s = Subtype.val '' (g ⁻¹' Ici t) := by
      ext x
      constructor
      · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
    rw [heq]
    exact (isClosed_Ici.preimage hg).isCompact.image continuous_subtype_val
  obtain ⟨a, ha, hmin⟩ := hs.exists_isLeast (show s.Nonempty from
    ⟨1, ⟨zero_le_one, le_rfl⟩, hu.le⟩)
  have ha' : a ∈ Icc (0 : ℝ) 1 := ha.1
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc ha'.1
    (hf.mono (Icc_subset_Icc le_rfl ha'.2)) (show t ∈ Icc (f 0) (f a) from ⟨hl.le, ha.2⟩)
  have hab : a ≤ b := hmin (show b ∈ s from ⟨⟨hb.1, hb.2.trans ha'.2⟩, he.ge⟩)
  exact ⟨a, ha', by rwa [le_antisymm hab hb.2], fun x hx ht => hmin ⟨hx, ht⟩⟩

private theorem bound {k : ℕ} (f : ℝ → ℝ) (c : Fin k → ℝ) (n : ℕ) :
    (batch (centers f c n)).card ≤ min k (2 ^ n) := by
  refine le_min (Finset.card_image_le.trans (by simp)) ?_
  induction n with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rfl
  | succ n ih =>
    let s := batch (centers f c n)
    let r := radius (n + 1)
    have sub : batch (centers f c (n + 1)) ⊆
        s.image (· + r) ∪ s.image (· - r) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hm : centers f c n i ∈ s := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [centers, advance, Finset.mem_union]
      split
      · exact Or.inl (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
    rw [pow_succ, mul_two]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans ih) (Finset.card_image_le.trans ih)))

theorem OMA.solution : type_of% @OMA.S_mo_427978_c2.main := by
  intro k f c hf hm hc _hpos hl hu
  constructor
  · choose a ha he hmin using fun i => firstRoot f (c i) hf (hl i) (hu i)
    have hmono : Monotone a := fun i j hij =>
      hmin i _ (ha j) ((hc hij).trans_eq (he j).symm)
    refine ⟨a, hmono, ?_, fun i => ⟨ha i, he i, ?_⟩⟩
    · intro hs i j hij
      exact lt_of_le_of_ne (hmono hij.le) (fun h =>
        (hs hij).ne ((he i).symm.trans ((congrArg f h).trans (he j))))
    · have inv (n : ℕ) : radius n ≤ centers f c n i ∧
          centers f c n i + radius n ≤ 1 ∧ |centers f c n i - a i| ≤ radius n := by
        induction n with
        | zero =>
          rw [centers, abs_le]
          norm_num [radius]
          constructor <;> linarith [(ha i).1, (ha i).2]
        | succ n ih =>
          obtain ⟨h₁, h₂, h₃⟩ := ih
          rw [abs_le] at h₃
          have hr : 0 < radius n := by unfold radius; positivity
          have half : radius (n + 1) = radius n / 2 := by
            unfold radius
            rw [pow_succ]
            ring
          have hx : centers f c n i ∈ Icc (0 : ℝ) 1 := ⟨hr.le.trans h₁, by linarith⟩
          rw [centers, advance, abs_le]
          change _ ≤ (if f (centers f c n i) < c i then _ else _) ∧ _
          split
          · rename_i h
            have hlt : centers f c n i < a i := by
              by_contra! hn
              exact h.not_ge ((he i).symm.le.trans (hm (ha i) hx hn))
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
          · rename_i h
            have hle := hmin i _ hx (le_of_not_gt h)
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      intro n
      obtain ⟨h₁, h₂, h₃⟩ := inv n
      have hr : 0 < radius n := by unfold radius; positivity
      exact ⟨⟨hr.le.trans h₁, by linarith⟩, h₃⟩
  · refine ⟨fun n => Finset.sum_le_sum (fun j _ => bound f c j), ?_⟩
    intro n hk hn
    unfold queries
    calc
      _ < ∑ _j ∈ Finset.range n, k := by
        apply Finset.sum_lt_sum
        · exact fun j _ => (bound f c j).trans (min_le_left _ _)
        · refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
          exact lt_of_le_of_lt ((bound f c 0).trans (min_le_right _ _)) (by simpa using hk)
      _ = k * n := by simp [Nat.mul_comm]
