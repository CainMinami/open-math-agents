import OMAStatements.S_oeis_a265732_c2

open OMA.S_oeis_a265732_c2

private theorem inRange (n k : ℕ) :
    k ∈ List.range' 2 (n - 1) ↔ 2 ≤ k ∧ k ≤ n := by
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨i, hi, hk⟩
    omega
  · intro h
    exact ⟨k - 2, by omega, by omega⟩

private theorem inPowers (m : ℕ) (p : Power) :
    p ∈ powers m ↔ valid p ∧ (val p ≤ m ∨ p = (2,1)) := by
  obtain ⟨e,b⟩ := p
  simp only [powers, List.mem_cons, List.mem_filter, List.mem_product, inRange,
    valid, val, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨⟨⟨he,_⟩,⟨hb,_⟩⟩,hm⟩)
    · simp
    · exact ⟨⟨by omega,he,by omega⟩, Or.inl (of_decide_eq_true hm)⟩
  · rintro ⟨⟨hb,he,h1⟩,hm⟩
    by_cases h : b = 1
    · exact Or.inl ⟨h1 h,h⟩
    have hb2 : 2 ≤ b := by omega
    have hu : b ^ e ≤ m := hm.resolve_right (fun t => h t.2)
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hb2 e).trans hu)
    have hs : b ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by
      rw [← sq]
      exact (Nat.pow_le_pow_right hb he).trans hu)
    exact Or.inr ⟨⟨⟨he,hl⟩,⟨hb2,hs⟩⟩,decide_eq_true hu⟩

private theorem uniquePowers (m : ℕ) : (powers m).Nodup := by
  unfold powers
  apply List.nodup_cons.mpr
  constructor
  · simp only [List.mem_filter, List.mem_product, inRange]
    omega
  · exact ((List.nodup_range').product (List.nodup_range')).filter _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265732_c2.main := by
  constructor
  · intro m
    have h := uniquePowers m
    refine ⟨((((h.product h).filter _).product h).filter _), ?_⟩
    intro a b c
    simp only [equations, List.mem_filter, List.mem_product, inPowers,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,ho,hm⟩,hc,_⟩,he⟩
      exact ⟨ha,hb,hc,ho,he,he ▸ hm⟩
    · rintro ⟨ha,hb,hc,ho,he,hm⟩
      exact ⟨⟨⟨⟨⟨ha,Or.inl (by omega)⟩,⟨hb,Or.inl (by omega)⟩⟩,ho,by omega⟩,
        hc,Or.inl hm⟩,he⟩
  · decide +kernel
