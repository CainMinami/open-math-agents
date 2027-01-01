import OMAReductions.R_oeis_a305931_c2_R2

-- Credit: @ordinarybob for the rolling suffix method for A175403.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d709b97729f3f5bf60cfbd928182950da53a48d/proofs/oeis-a175403.R1.H2.R1.H1.lean
-- Track 144 digits throughout, with a nonzero quotient guard to reject padding.
namespace DecimalWindow
open OMA.R_oeis_a305931_c2_R2

def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | d+1, x => if x % 10 == 0 then x != 0 else scan d (x/10)

def M := 10^144

def run : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => scan 144 x && run n (3*x % M)

def test (k len : ℕ) := run len (3^k % M)

lemma found {d x : ℕ} (h : scan d x = true) :
    ∃ i < d, x / 10^i ≠ 0 ∧ x / 10^i % 10 = 0 := by
  induction d generalizing x with
  | zero => simp [scan] at h
  | succ d ih =>
    rw [scan] at h
    split at h
    · rename_i he
      exact ⟨0, by omega, by simpa using h, by simpa using he⟩
    · obtain ⟨i,hi,hu,hz⟩ := ih h
      refine ⟨i+1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ⟨hu,hz⟩

lemma digit {x : ℕ} (h : scan 144 (x % M) = true) : 0 ∈ Nat.digits 10 x := by
  obtain ⟨i,hi,hu,hz⟩ := found h
  have hp : x % M / 10^i ≤ x / 10^i := Nat.div_le_div_right (Nat.mod_le x M)
  have hd : 10^i * 10 ∣ M := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self] at hz
  apply transfer x i
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (lt_of_lt_of_le (Nat.pos_of_ne_zero hu) hp).ne']
  exact List.mem_cons.mpr (.inl hz.symm)

lemma sound {s len : ℕ} (h : test s len = true) (k : ℕ) (hl : s ≤ k)
    (hu : k < s + len) : 0 ∈ Nat.digits 10 (3^k) := by
  induction len generalizing s with
  | zero => omega
  | succ len ih =>
    unfold test at h
    rw [run, Bool.and_eq_true] at h
    by_cases hk : k = s
    · subst k; exact digit h.1
    apply ih (s := s+1) _ (by omega) (by omega)
    unfold test
    rw [pow_succ', ← Nat.mul_mod_mod]
    exact h.2

def check (i : ℕ) := test (max 69 (1024*i)) (1024*(i+1) - max 69 (1024*i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group0 (j : Fin 8) : check (0*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group1 (j : Fin 8) : check (1*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group2 (j : Fin 8) : check (2*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group3 (j : Fin 8) : check (3*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group4 (j : Fin 8) : check (4*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group5 (j : Fin 8) : check (5*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group6 (j : Fin 8) : check (6*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group7 (j : Fin 8) : check (7*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group8 (j : Fin 8) : check (8*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group9 (j : Fin 8) : check (9*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group10 (j : Fin 8) : check (10*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group11 (j : Fin 8) : check (11*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group12 (j : Fin 8) : check (12*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group13 (j : Fin 8) : check (13*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group14 (j : Fin 8) : check (14*8+j.val) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem group15 (j : Fin 8) : check (15*8+j.val) = true := by
  fin_cases j <;> decide +kernel

theorem checked (i : Fin 16) (j : Fin 8) : check (i.val*8+j.val) = true := by
  fin_cases i
  · exact group0 j
  · exact group1 j
  · exact group2 j
  · exact group3 j
  · exact group4 j
  · exact group5 j
  · exact group6 j
  · exact group7 j
  · exact group8 j
  · exact group9 j
  · exact group10 j
  · exact group11 j
  · exact group12 j
  · exact group13 j
  · exact group14 j
  · exact group15 j

end DecimalWindow

theorem OMA.solution : OMA.R_oeis_a305931_c2_R2.H1 := by
  intro k hl hu
  let i : Fin 16 := ⟨k / 8192, by omega⟩
  let j : Fin 8 := ⟨k / 1024 % 8, by omega⟩
  have h := DecimalWindow.checked i j
  unfold DecimalWindow.check at h
  exact DecimalWindow.sound h k (by dsimp [i,j]; omega) (by dsimp [i,j]; omega)

