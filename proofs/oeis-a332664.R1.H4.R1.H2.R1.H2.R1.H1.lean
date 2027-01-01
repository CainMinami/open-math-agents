import OMAReductions.R_oeis_a332664_R1_H4_R1_H2_R1_H2_R1

/-!
A bit at position m records a representation of m. Starting with the singleton
zero, each stage takes the union of translates by powers of the next variable.
Only soundness of these finite stages is needed.
-/

namespace PowerSums

private def extend (b e : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 => extend b e n ||| (b <<< ((n+1)^e))

private lemma extract (b e n m : ℕ) (he : e ≠ 0) (h : (extend b e n).testBit m = true) :
    ∃ r k : ℕ, b.testBit r = true ∧ m = r + k^e := by
  induction n with
  | zero => exact ⟨m,0,h,by rw [zero_pow he,add_zero]⟩
  | succ n ih =>
    rw [extend,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,n+1,h.2,(Nat.sub_add_cancel h.1).symm⟩

private def band : ℕ := (2^615400-1) <<< 615401

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem coverage :
    extend (extend (extend (extend 1 2 1110) 2 1110) 5 16) 9 4 &&& band = band := by decide +kernel

private theorem inBand (m start len : ℕ) (lo : start ≤ m) (hi : m < start+len) :
    (((2^len-1 : ℕ) <<< start)).testBit m = true := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

private theorem decode (m s f g mask : ℕ)
    (cov : extend (extend (extend (extend 1 2 s) 2 s) 5 f) 9 g &&& mask = mask)
    (hm : mask.testBit m = true) :
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^5 + w^9 := by
  have h := congrArg (fun t : ℕ => t.testBit m) cov
  simp only [Nat.testBit_and,hm,Bool.and_true] at h
  obtain ⟨a,w,ha,ew⟩ := extract _ 9 g m (by decide) h
  obtain ⟨b,z,hb,ez⟩ := extract _ 5 f a (by decide) ha
  obtain ⟨c,y,hc,ey⟩ := extract _ 2 s b (by decide) hb
  obtain ⟨d,x,hd,ex⟩ := extract _ 2 s c (by decide) hc
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hd
  exact ⟨x,y,z,w,by rw [ew,ez,ey,ex,hd,zero_add]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem solve (m : ℕ) (lo : 615400 < m) (hi : m ≤ 1230800) :
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^5 + w^9 :=
  decode m 1110 16 4 band coverage (inBand m 615401 615400 lo (by omega))

end PowerSums

theorem OMA.solution : OMA.R_oeis_a332664_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi h
  exact h (PowerSums.solve m lo hi)

