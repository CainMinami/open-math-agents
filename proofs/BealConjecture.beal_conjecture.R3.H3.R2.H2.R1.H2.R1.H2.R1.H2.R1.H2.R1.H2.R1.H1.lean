import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.BealAux7Leaf

def cbrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    bif Nat.ble (((lo + hi) / 2) ^ 3) n then cbrtAux n f ((lo + hi) / 2) hi
    else cbrtAux n f lo ((lo + hi) / 2)

def icbrt (n : ℕ) : ℕ := cbrtAux n 40 0 (2 ^ 26)

def goodQ (Q : ℕ) : Bool :=
  Nat.blt (7 * icbrt (Q / 7) ^ 3) Q && Nat.blt Q (7 * (icbrt (Q / 7) + 1) ^ 3)

def good (S u : ℕ) : Bool := goodQ ((u ^ 7 + (S - u) ^ 7) / (u + (S - u)))

theorem goodQ_spec (Q b : ℕ) (h : goodQ Q = true) (hQ : Q = 7 * b ^ 3) : False := by
  simp only [goodQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  subst hQ
  have e1 := Nat.lt_of_mul_lt_mul_left h1
  have e2 := Nat.lt_of_mul_lt_mul_left h2
  have f1 := (Nat.pow_lt_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp e1
  have f2 := (Nat.pow_lt_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp e2
  omega

theorem range_good (S lo n : ℕ)
    (hall : (List.range n).all (fun i => good S (lo + i)) = true)
    (u b : ℕ) (h1 : lo ≤ u) (h2 : u < lo + n)
    (hQ : (u ^ 7 + (S - u) ^ 7) / (u + (S - u)) = 7 * b ^ 3) : False := by
  have hm : u - lo ∈ List.range n := List.mem_range.mpr (by omega)
  have h : good S (lo + (u - lo)) = true := List.all_eq_true.mp hall (u - lo) hm
  rw [show lo + (u - lo) = u by omega] at h
  exact goodQ_spec ((u ^ 7 + (S - u) ^ 7) / (u + (S - u))) b h hQ

end OMA.BealAux7Leaf

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a b h1 h2 hv hvu _ _ _ ha _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ hQ
  have ha3 : 3 ≤ a := by
    by_contra hc
    have : a ^ 3 ≤ 8 := by
      calc a ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 := by norm_num
    omega
  have ha4 : a ≤ 4 := by
    by_contra hc
    have : 125 ≤ a ^ 3 := by
      calc (125:ℕ) = 5 ^ 3 := by norm_num
        _ ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  rcases (by omega : a = 3 ∨ a = 4) with rfl | rfl
  · have hv' : v = 1323 - u := by norm_num at hS; omega
    subst hv'
    exact OMA.BealAux7Leaf.range_good 1323 1201 122 (by decide +kernel) u b (by omega) (by omega) hQ
  · have hv' : v = 3136 - u := by norm_num at hS; omega
    subst hv'
    exact OMA.BealAux7Leaf.range_good 3136 1569 832 (by decide +kernel) u b (by omega) (by omega) hQ
