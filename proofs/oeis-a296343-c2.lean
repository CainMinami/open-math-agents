import OMAStatements.S_oeis_a296343_c2

open OMA.S_oeis_a296343_c2

namespace OMA.A296343Proof

private theorem bounds (p : ℤ × ℤ) :
    -(radius p : ℤ) ≤ p.1 ∧ p.1 ≤ radius p ∧
    -(radius p : ℤ) ≤ p.2 ∧ p.2 ≤ radius p ∧
    -(radius p : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ radius p := by
  unfold radius
  omega

private theorem prior_iff (p q : ℤ × ℤ) :
    p ∈ prior q ↔ earlier p q ∧ aligned p q := by
  classical
  unfold prior
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hb := bounds p
  have he := h.1
  unfold earlier at he
  omega

private theorem different {p q : ℤ × ℤ} (he : earlier p q) (ha : aligned p q) :
    label p ≠ label q := by
  have hp := (prior_iff p q).mpr ⟨he, ha⟩
  intro h
  rw [label.eq_1 q] at h
  have hnot (s : Finset ℕ) : leastMissing s ∉ s := by
    unfold leastMissing
    exact Nat.find_spec (p := fun n : ℕ => n ∉ s)
      ⟨s.sup id + 1, fun hmem => Nat.not_succ_le_self _ (Finset.le_sup (f := id) hmem)⟩
  apply hnot ((prior q).attach.image (fun t => label t.val))
  exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, h⟩

private theorem blocked {m : ℕ} {q : ℤ × ℤ} (h : m < label q) :
    ∃ p, earlier p q ∧ aligned p q ∧ label p = m := by
  rw [label.eq_1] at h
  unfold leastMissing at h
  have hm : m ∈ (prior q).attach.image (fun p => label p.val) := by
    by_contra hn
    exact (not_le.mpr h) (Nat.find_min' _ hn)
  obtain ⟨p, _, hv⟩ := Finset.mem_image.mp hm
  exact ⟨p.val, ((prior_iff _ _).mp p.property).1, ((prior_iff _ _).mp p.property).2, hv⟩

private theorem horizontal_radius (x : ℤ) : radius (x, 0) = x.natAbs := by
  simp [radius]

private theorem horizontal_offset (x : ℤ) :
    offset (x, 0) = if 0 ≤ x then x.natAbs else 4 * x.natAbs := by
  simp only [offset, horizontal_radius]
  split_ifs <;> omega

private theorem horiz_inj : Function.Injective horizontal := by
  intro x y hv
  have h₁ : ¬ earlier (x, 0) (y, 0) :=
    fun he => different he (Or.inr (Or.inl rfl)) hv
  have h₂ : ¬ earlier (y, 0) (x, 0) :=
    fun he => different he (Or.inr (Or.inl rfl)) hv.symm
  simp only [earlier, horizontal_radius, horizontal_offset] at h₁ h₂
  split_ifs at * <;> omega

/-- 正向顶点处若有更早的同线格，且它不在水平轴上，就必在本圈的第一条边上。 -/
private theorem first_side {r : ℕ} {p : ℤ × ℤ}
    (he : earlier p (r, 0)) (ha : aligned p (r, 0)) (hy : p.2 ≠ 0) :
    p.1 = r ∧ -(r : ℤ) ≤ p.2 ∧ p.2 < 0 := by
  have hb := bounds p
  simp only [earlier, horizontal_radius, horizontal_offset, Int.natAbs_natCast,
    Nat.cast_nonneg, if_true] at he
  simp only [aligned, add_zero] at ha
  have hx : p.1 = r := by
    by_contra hne
    have hs : p.1 + p.2 = r := by omega
    have hr : radius p = r := by omega
    have ho : offset p = ((r : ℤ) + p.2).toNat := by
      simp [offset, hr, hs]
    omega
  omega

/-- 单射在任一给定界以下只取有限次值。 -/
private theorem eventually_large {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) :
    ∃ b : ℕ, ∀ n > b, m < f n := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic m).preimage hf.injOn).bddAbove
  refine ⟨b, fun n hn => lt_of_not_ge fun h => ?_⟩
  exact (not_le.mpr hn) (hb (show n ∈ f ⁻¹' Set.Iic m from h))

/-- 两个自然数单射的逐项和不可能恒等于 n 加一个常数。 -/
private theorem impossible_sum {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (c : ℕ) (hs : ∀ n, f n + g n = n + c) : False := by
  obtain ⟨b, hb⟩ := eventually_large hg c
  let N := b + c + 1
  have hm : Set.MapsTo f (↑(Finset.range (N + 1)) : Set ℕ) ↑(Finset.range N) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
    have := hs i
    by_cases h : i > b
    · have := hb i h
      omega
    · unfold N
      omega
  have hc := Finset.card_le_card_of_injOn f hm hf.injOn
  simp at hc

private theorem horiz_surj : Function.Surjective horizontal := by
  intro m
  by_contra hmiss
  have hi : Function.Injective (fun i : ℕ => horizontal (i : ℤ)) := by
    intro i j h
    exact Int.ofNat_inj.mp (horiz_inj h)
  obtain ⟨b, hb⟩ := eventually_large hi m
  let r (n : ℕ) := n + (b + 1)
  have hex (n : ℕ) : ∃ p : ℤ × ℤ,
      p.1 = r n ∧ -(r n : ℤ) ≤ p.2 ∧ p.2 < 0 ∧ label p = m := by
    obtain ⟨p, he, ha, hv⟩ := blocked (q := (r n, 0)) (m := m) (hb (r n) (by unfold r; omega))
    have hy : p.2 ≠ 0 := by
      intro h
      apply hmiss
      refine ⟨p.1, ?_⟩
      unfold horizontal
      rw [← h]
      exact hv
    obtain ⟨h₁, h₂, h₃⟩ := first_side he ha hy
    exact ⟨p, h₁, h₂, h₃, hv⟩
  choose p hp using hex
  have order (i j : ℕ) (h : i < j) : earlier (p i) (p j) := by
    have hr (k : ℕ) : radius (p k) = r k := by
      obtain ⟨h₁, h₂, h₃, _⟩ := hp k
      unfold radius
      omega
    exact Or.inl (by rw [hr, hr]; unfold r; omega)
  have distinct (i j : ℕ) (ha : aligned (p i) (p j)) : i = j := by
    have he := (hp i).2.2.2.trans (hp j).2.2.2.symm
    rcases lt_trichotomy i j with h | h | h
    · exact (different (order i j h) ha he).elim
    · exact h
    · have ha' : aligned (p j) (p i) := by unfold aligned at *; omega
      exact (different (order j i h) ha' he.symm).elim
  let f (i : ℕ) := ((p i).1 + (p i).2).toNat
  let g (i : ℕ) := (-(p i).2).toNat
  apply impossible_sum (f := f) (g := g) _ _ (b + 1)
  · intro i
    obtain ⟨hx, hy, hz, _⟩ := hp i
    unfold f g
    unfold r at hx hy
    omega
  · intro i j h
    have hi' := hp i
    have hj' := hp j
    apply distinct i j
    unfold f at h
    exact Or.inr (Or.inr (by omega))
  · intro i j h
    have hi' := hp i
    have hj' := hp j
    apply distinct i j
    unfold g at h
    exact Or.inr (Or.inl (by omega))

end OMA.A296343Proof

open OMA.A296343Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a296343_c2.main :=
  ⟨horiz_inj, horiz_surj⟩
