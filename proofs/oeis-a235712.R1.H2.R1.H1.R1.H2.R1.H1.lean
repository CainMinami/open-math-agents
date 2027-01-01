import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1

-- Credit: @sashaMSU
/- A direct witness for every prime in the interval. Five exponents
suffice, independently of any of the prescribed character conditions. -/
namespace SmallExponents

private def exponent (q : ℕ) : ℕ :=
  if q ∈ [397,593] then 17 else
  if q ∈ [367,491] then 13 else
  if q ∈ [347,379,487,503] then 11 else
  if q ∈ [313,331,359,421,431,433,461,463,479,499,557,563,569,577] then 7 else 5

private def misses (q x : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => (x != (r*r)%q) && misses q x r

private theorem avoid_sq {q x r : ℕ} (h : misses q x r = true) (i : ℕ) (hi : i < r) :
    x ≠ i*i%q := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [misses, Bool.and_eq_true, bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
    · exact e.symm ▸ h.1
    · exact ih h.2 lt

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem check : ∀ i : Fin 300,
    let q := i.val + 301
    let a := exponent q
    q.Prime → Odd a ∧ a ≤ q/2 ∧ a.Prime ∧
      misses q ((2 ^ a + 1) % q) q = true := by
  decide +kernel

theorem witness (q : ℕ) (lo : 300 < q) (hi : q ≤ 600) (hp : q.Prime) :
    ∃ a : ℕ, Odd a ∧ a ≤ q/2 ∧ a.Prime ∧ jacobiSym (2^a+1) q = -1 := by
  obtain ⟨i, he⟩ : ∃ i : Fin 300, q = i.val + 301 := ⟨⟨q-301,by omega⟩,by simp; omega⟩
  have t := check i
  dsimp only at t
  rw [← he] at t
  obtain ⟨odd,small,prime,avoid⟩ := t hp
  let : Fact q.Prime := ⟨hp⟩
  refine ⟨exponent q,odd,small,prime,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
  rintro ⟨y,hy⟩
  have e : ((2 ^ exponent q + 1 : ℕ) : ZMod q) = y*y := by
    push_cast at hy ⊢
    exact hy
  apply avoid_sq avoid y.val y.val_lt
  simpa only [ZMod.val_natCast, ZMod.val_mul] using congrArg ZMod.val e

end SmallExponents

theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q lo hi hp _ _ _ _ _ _
  obtain ⟨a,o,b,h⟩ := SmallExponents.witness q lo hi hp
  exact ⟨a,o,b,Or.inl h⟩

