import OMAStatements.S_mo_457091_c2

open OMA.S_mo_457091_c2
namespace Crossing

/- D is the alternating sum of B1. A B block beginning at n with
residual s ends with 1 precisely when s ≤ D n. Otherwise the extra
unit at the end supplies the initial 1 of a virtual B1 at n+10. -/
def D (x : ℚ) : ℚ :=
  1 / x - 2 / (x+1) + 1 / (x+2) - 1 / (x+3) + 2 / (x+4) -
  2 / (x+5) + 2 / (x+6) - 1 / (x+7) + 1 / (x+8) - 2 / (x+9) + 1 / (x+10)

def cap (x : ℚ) := D x + D (x+10)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma one (n : ℕ) (hn : 0 < n) (h : residual n ≤ 1 / (n : ℚ)) : u n = 1 := by
  have h' := (le_div_iff₀ (show (0 : ℚ) < n by positivity)).mp h
  unfold u greedy
  apply max_eq_left
  rw [Nat.ceil_le, Nat.cast_one, mul_comm]
  exact h'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma two (n : ℕ) (hn : 0 < n) (l : 1 / (n : ℚ) < residual n)
    (h : residual n ≤ 2 / (n : ℚ)) : u n = 2 := by
  have hp : (0 : ℚ) < n := by positivity
  have h' := (le_div_iff₀ hp).mp h
  have l' := (div_lt_iff₀ hp).mp l
  have he : ⌈(n : ℚ) * residual n⌉₊ ≤ 2 := by
    rw [Nat.ceil_le, Nat.cast_ofNat, mul_comm]
    exact h'
  have hl : ¬ ⌈(n : ℚ) * residual n⌉₊ ≤ 1 := by
    rw [Nat.ceil_le, Nat.cast_one, mul_comm]
    exact not_le.mpr l'
  unfold u greedy
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma step (n : ℕ) : residual (n+1) = (u n : ℚ) / n - residual n := by
  cases n with
  | zero => simp [OMA.S_mo_457091_c2.residual]
  | succ n => rw [OMA.S_mo_457091_c2.residual, u]

/- Shift x by 114 and clear positive denominators. The resulting
differences have nonnegative coefficients. -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma carry (x : ℚ) (hx : 114 ≤ x) : D x ≤ cap (x+11) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma dpos (x : ℚ) (hx : 114 ≤ x) : 0 ≤ D x := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma small (x : ℚ) (hx : 114 ≤ x) : cap x ≤ 1 / x := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lastBound (x : ℚ) (hx : 114 ≤ x) : cap x ≤ 1 / (x+10) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi1 (x : ℚ) (hx : 114 ≤ x) : 1 / x - (0) ≤ 2 / (x+1) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lo1 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+1) < 1 / x - (cap x) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi2 (x : ℚ) (hx : 114 ≤ x) : 2 / (x+1) - (1 / x - (cap x)) ≤ 1 / (x+2) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi3 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+2) - (2 / (x+1) - (1 / x - (0))) ≤ 1 / (x+3) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi4 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (cap x)))) ≤ 2 / (x+4) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lo4 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+4) < 1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (0)))) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi5 (x : ℚ) (hx : 114 ≤ x) : 2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (0))))) ≤ 2 / (x+5) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lo5 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+5) < 2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (cap x))))) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi6 (x : ℚ) (hx : 114 ≤ x) : 2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (cap x)))))) ≤ 2 / (x+6) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lo6 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+6) < 2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (0)))))) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi7 (x : ℚ) (hx : 114 ≤ x) : 2 / (x+6) - (2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (0))))))) ≤ 1 / (x+7) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi8 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+7) - (2 / (x+6) - (2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (cap x)))))))) ≤ 1 / (x+8) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma hi9 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+8) - (1 / (x+7) - (2 / (x+6) - (2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (0))))))))) ≤ 2 / (x+9) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma lo9 (x : ℚ) (hx : 114 ≤ x) : 1 / (x+9) < 1 / (x+8) - (1 / (x+7) - (2 / (x+6) - (2 / (x+5) - (2 / (x+4) - (1 / (x+3) - (1 / (x+2) - (2 / (x+1) - (1 / x - (cap x))))))))) := by
  obtain ⟨k, hk, rfl⟩ := le_iff_exists_nonneg_add.mp hx
  rw [add_comm (114 : ℚ) k]
  norm_num [cap, D, add_assoc]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma middle (n : ℕ) (hn : 114 ≤ n) (s : ℚ) (hs : 0 ≤ s) (hc : s ≤ cap n)
    (h1 : residual (n+1) = 1 / (n : ℚ) - s) :
    u (n+1) = 2 ∧ u (n+2) = 1 ∧ u (n+3) = 1 ∧ u (n+4) = 2 ∧
    u (n+5) = 2 ∧ u (n+6) = 2 ∧ u (n+7) = 1 ∧ u (n+8) = 1 ∧ u (n+9) = 2 ∧
    residual (n+10) = 1 / ((n : ℚ)+10) + s - D n := by
  have hx : (114 : ℚ) ≤ n := by exact_mod_cast hn
  have e1 : u (n+1) = 2 := by
    apply two _ (by omega)
    · rw [h1]
      push_cast
      linarith only [lo1 n hx, hs, hc]
    · rw [h1]
      push_cast
      linarith only [hi1 n hx, hs, hc]
  have h2 : residual (n+2) = 2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s)) := by
    rw [step (n+1), e1, h1]
    push_cast
    rfl
  have e2 : u (n+2) = 1 := by
    apply one _ (by omega)
    · rw [h2]
      push_cast
      linarith only [hi2 n hx, hs, hc]
  have h3 : residual (n+3) = 1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s))) := by
    rw [step (n+2), e2, h2]
    push_cast
    rfl
  have e3 : u (n+3) = 1 := by
    apply one _ (by omega)
    · rw [h3]
      push_cast
      linarith only [hi3 n hx, hs, hc]
  have h4 : residual (n+4) = 1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s)))) := by
    rw [step (n+3), e3, h3]
    push_cast
    rfl
  have e4 : u (n+4) = 2 := by
    apply two _ (by omega)
    · rw [h4]
      push_cast
      linarith only [lo4 n hx, hs, hc]
    · rw [h4]
      push_cast
      linarith only [hi4 n hx, hs, hc]
  have h5 : residual (n+5) = 2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s))))) := by
    rw [step (n+4), e4, h4]
    push_cast
    rfl
  have e5 : u (n+5) = 2 := by
    apply two _ (by omega)
    · rw [h5]
      push_cast
      linarith only [lo5 n hx, hs, hc]
    · rw [h5]
      push_cast
      linarith only [hi5 n hx, hs, hc]
  have h6 : residual (n+6) = 2 / ((n : ℚ)+5) - (2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s)))))) := by
    rw [step (n+5), e5, h5]
    push_cast
    rfl
  have e6 : u (n+6) = 2 := by
    apply two _ (by omega)
    · rw [h6]
      push_cast
      linarith only [lo6 n hx, hs, hc]
    · rw [h6]
      push_cast
      linarith only [hi6 n hx, hs, hc]
  have h7 : residual (n+7) = 2 / ((n : ℚ)+6) - (2 / ((n : ℚ)+5) - (2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s))))))) := by
    rw [step (n+6), e6, h6]
    push_cast
    rfl
  have e7 : u (n+7) = 1 := by
    apply one _ (by omega)
    · rw [h7]
      push_cast
      linarith only [hi7 n hx, hs, hc]
  have h8 : residual (n+8) = 1 / ((n : ℚ)+7) - (2 / ((n : ℚ)+6) - (2 / ((n : ℚ)+5) - (2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s)))))))) := by
    rw [step (n+7), e7, h7]
    push_cast
    rfl
  have e8 : u (n+8) = 1 := by
    apply one _ (by omega)
    · rw [h8]
      push_cast
      linarith only [hi8 n hx, hs, hc]
  have h9 : residual (n+9) = 1 / ((n : ℚ)+8) - (1 / ((n : ℚ)+7) - (2 / ((n : ℚ)+6) - (2 / ((n : ℚ)+5) - (2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s))))))))) := by
    rw [step (n+8), e8, h8]
    push_cast
    rfl
  have e9 : u (n+9) = 2 := by
    apply two _ (by omega)
    · rw [h9]
      push_cast
      linarith only [lo9 n hx, hs, hc]
    · rw [h9]
      push_cast
      linarith only [hi9 n hx, hs, hc]
  have h10 : residual (n+10) = 2 / ((n : ℚ)+9) - (1 / ((n : ℚ)+8) - (1 / ((n : ℚ)+7) - (2 / ((n : ℚ)+6) - (2 / ((n : ℚ)+5) - (2 / ((n : ℚ)+4) - (1 / ((n : ℚ)+3) - (1 / ((n : ℚ)+2) - (2 / ((n : ℚ)+1) - (1 / (n : ℚ) - (s)))))))))) := by
    rw [step (n+9), e9, h9]
    push_cast
    rfl
  refine ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9, ?_⟩
  rw [h10, D]
  ring


/- The index is the next block boundary. The proposition records
whether the next block must be A. -/
inductive Good : ℕ → Prop → Prop where
  | init : Good 51 True
  | p61 : Good 61 False
  | p72 : Good 72 True
  | p82 : Good 82 False
  | p93 : Good 93 False
  | p104 : Good 104 True
  | regular (n : ℕ) (hn : 114 ≤ n) (hs : 0 ≤ residual n)
      (hc : residual n ≤ cap n) : Good n False
  | afterTwo (n : ℕ) (hn : 114 ≤ n) (s : ℚ) (hs : 0 ≤ s) (hd : s ≤ D n)
      (hr : residual (n+1) = 1 / (n : ℚ) - s) : Good (n+1) True

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma finish (n : ℕ) (hn : 114 ≤ n) (s : ℚ) (hs : 0 ≤ s) (hd : s ≤ D n)
    (hr : residual (n+10) = 1 / ((n : ℚ)+10) + s - D n) :
    u (n+10) = 1 ∧ Good (n+11) False := by
  have hx : (114 : ℚ) ≤ n := by exact_mod_cast hn
  have e : u (n+10) = 1 := by
    apply one _ (by omega)
    push_cast
    linarith only [hr, hd]
  have h : residual (n+11) = D n - s := by
    rw [step (n+10), e, hr]
    push_cast
    ring
  refine ⟨e, Good.regular _ (by omega) (by rw [h]; exact sub_nonneg.mpr hd) ?_⟩
  rw [h]
  push_cast
  exact (sub_le_self _ hs).trans (carry _ hx)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma advance (n : ℕ) (a : Prop) (h : Good n a) :
    ∃ b : Block, (b = .A ↔ a) ∧
      (List.range' n (word b).length).map u = word b ∧
      Good (n + (word b).length) (b = .B2) := by
  cases h with
  | init =>
    refine ⟨.A, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.p61
  | p61 =>
    refine ⟨.B2, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.p72
  | p72 =>
    refine ⟨.A, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.p82
  | p82 =>
    refine ⟨.B1, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.p93
  | p93 =>
    refine ⟨.B2, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.p104
  | p104 =>
    refine ⟨.A, by simp, by decide +kernel, ?_⟩
    simpa [word, Nat.add_assoc] using Good.regular 114 (by decide) (by decide +kernel) (by decide +kernel)
  | afterTwo n hn s hs hd hr =>
    have hx : (114 : ℚ) ≤ n := by exact_mod_cast hn
    have hc : s ≤ cap n :=
      hd.trans (le_add_of_nonneg_right (dpos _ (by linarith : (114 : ℚ) ≤ n + 10)))
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,r⟩ := middle n hn s hs hc hr
    obtain ⟨e10, g⟩ := finish n hn s hs hd r
    refine ⟨.A, by simp, ?_, by simpa [word, Nat.add_assoc] using g⟩
    change [u (n+1),u (n+2),u (n+3),u (n+4),u (n+5),u (n+6),u (n+7),u (n+8),
      u (n+9),u (n+10)] = word .A
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
    rfl
  | regular n hn hs hc =>
    have hx : (114 : ℚ) ≤ n := by exact_mod_cast hn
    have e0 := one n (by omega) (hc.trans (small n hx))
    have h1 : residual (n+1) = 1 / (n : ℚ) - residual n := by
      rw [step, e0, Nat.cast_one]
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,r⟩ := middle n hn _ hs hc h1
    by_cases hd : residual n ≤ D n
    · obtain ⟨e10, g⟩ := finish n hn _ hs hd r
      refine ⟨.B1, by simp, ?_, by simpa [word, Nat.add_assoc] using g⟩
      change [u n,u (n+1),u (n+2),u (n+3),u (n+4),u (n+5),u (n+6),u (n+7),u (n+8),
        u (n+9),u (n+10)] = word .B1
      rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
      rfl
    · have e10 : u (n+10) = 2 := by
        apply two _ (by omega)
        · push_cast
          linarith only [r, hd]
        · push_cast
          have h2 : 2 / ((n : ℚ)+10) = 1 / ((n : ℚ)+10) + 1 / ((n : ℚ)+10) := by ring
          linarith only [h2, r, hc, lastBound n hx, dpos n hx]
      refine ⟨.B2, by simp, ?_, ?_⟩
      · change [u n,u (n+1),u (n+2),u (n+3),u (n+4),u (n+5),u (n+6),u (n+7),u (n+8),
          u (n+9),u (n+10)] = word .B2
        rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
        rfl
      · simp only [eq_self]
        refine Good.afterTwo (n+10) (by omega) (residual n - D n)
          (sub_nonneg.mpr (le_of_not_ge hd)) ?_ ?_
        · push_cast
          unfold cap at hc
          linarith only [hc]
        · rw [step (n+10), e10, r]
          push_cast
          ring

end Crossing

open Crossing

theorem OMA.solution : type_of% @OMA.S_mo_457091_c2.main := by
  classical
  let State := {p : ℕ × Prop // Good p.1 p.2}
  have go (p : State) := advance p.val.1 p.val.2 p.property
  let pick (p : State) := (go p).choose
  let nextState (p : State) : State :=
    ⟨(p.val.1 + (word (pick p)).length, pick p = .B2), (go p).choose_spec.2.2⟩
  let path : ℕ → State := Nat.rec (motive := fun _ => State)
    ⟨(51, True), Good.init⟩ (fun _ p => nextState p)
  refine ⟨fun i => (path i).val.1, fun i => pick (path i), rfl, ?_⟩
  intro i
  exact ⟨rfl, (go (path i)).choose_spec.2.1, (go (path (i+1))).choose_spec.1⟩
