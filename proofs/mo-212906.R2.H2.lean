import OMAReductions.R_mo_212906_R2

open Finset

theorem OMA.solution : OMA.R_mo_212906_R2.H2 := by
  classical
  intro E _ _ A _ _ z n B f hz irrational bound
  let G := Gal(E/ℚ)
  let : Fintype G := Fintype.ofFinite _
  let M (σ : G) (i : Fin n) : Prop := ∃ a, σ (f i a) ≠ f i a
  have nz : z ∉ (⊥ : IntermediateField ℚ E) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨q,rfl⟩
    have hq : q ^ 2 = -1 := by
      apply (algebraMap ℚ E).injective
      rw [map_pow, hz, map_neg, map_one]
    nlinarith [sq_nonneg q]
  rw [InfiniteGalois.mem_bot_iff_fixed] at nz
  push Not at nz
  obtain ⟨τ,ht⟩ := nz
  let r (σ : G) : G := if σ z = z then τ * σ else σ
  have flips (σ : G) : r σ z ≠ z := by
    unfold r
    split
    next h => rw [AlgEquiv.mul_apply,h]; exact ht
    next h => exact h
  have neg (σ : G) (h : σ z ≠ z) : σ z = -z := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ z)^2 = z^2 by
      rw [← map_pow,hz,map_neg,map_one])).resolve_left h
  have pair (i : Fin n) : ∃ δ : G, ∀ σ : G, M (r σ) i ∨ M (r (σ * δ)) i := by
    obtain ⟨a,ha⟩ := irrational i
    by_cases h : ∃ δ : G, δ z = z ∧ δ (f i a) ≠ f i a
    · obtain ⟨δ,dz,dx⟩ := h
      refine ⟨δ,fun σ => ?_⟩
      have e : r (σ * δ) = r σ * δ := by
        unfold r
        rw [AlgEquiv.mul_apply, dz]
        split <;> simp [mul_assoc]
      rw [e]
      by_cases hx : r σ (f i a) = f i a
      · exact Or.inr ⟨a, fun eq => dx ((r σ).injective (eq.trans hx.symm))⟩
      · exact Or.inl ⟨a,hx⟩
    push Not at h
    rw [InfiniteGalois.mem_bot_iff_fixed] at ha
    push Not at ha
    obtain ⟨γ,hg⟩ := ha
    have gz : γ z ≠ z := fun he => hg (h γ he)
    refine ⟨1,fun σ => Or.inl ⟨a,fun he => hg ?_⟩⟩
    have same : γ z = r σ z := (neg γ gz).trans (neg _ (flips σ)).symm
    have fixed := h ((r σ)⁻¹ * γ) (by rw [AlgEquiv.mul_apply,same,← AlgEquiv.mul_apply,inv_mul_cancel]; rfl)
    have step := congrArg (r σ) fixed
    rw [AlgEquiv.mul_apply] at step
    rw [← AlgEquiv.mul_apply, mul_inv_cancel,he] at step
    exact step
  let c (σ : G) (i : Fin n) : ℕ := if M (r σ) i then 1 else 0
  have upper (σ : G) : ∑ i, c σ i ≤ B := by
    have h' := bound (r σ) (flips σ) (univ.filter (M (r σ))) (fun _ hi => (mem_filter.mp hi).2)
    rw [card_filter] at h'
    exact h'
  have lower (i : Fin n) : Fintype.card G ≤ 2 * ∑ σ, c σ i := by
    obtain ⟨δ, hd⟩ := pair i
    have shift : (∑ σ : G, c (σ * δ) i) = ∑ σ : G, c σ i :=
      Fintype.sum_equiv (Equiv.mulRight δ) _ _ (fun _ => rfl)
    calc
      _ = ∑ _σ : G, (1 : ℕ) := by simp
      _ ≤ ∑ σ : G, (c σ i + c (σ * δ) i) := by
        apply sum_le_sum
        intro σ _
        rcases hd σ with hs | hs <;> simp [c,hs]
      _ = _ := by rw [sum_add_distrib,shift,two_mul]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  calc
    _ = ∑ _i : Fin n, Fintype.card G := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, 2 * ∑ σ : G, c σ i := sum_le_sum (fun i _ => lower i)
    _ = 2 * ∑ σ : G, ∑ i, c σ i := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _σ : G, B := Nat.mul_le_mul_left _ (sum_le_sum (fun σ _ => upper σ))
    _ = _ := by simp [mul_left_comm]
