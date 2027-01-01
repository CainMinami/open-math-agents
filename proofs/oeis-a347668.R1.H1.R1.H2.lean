import OMAReductions.R_oeis_a347668_R1_H1_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 OMA.R_oeis_a347668_R1_H1_R1 Function

private def drops (m e : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y < m)
  | f+1, y => decide (y < m) || (decide (y%2^e ≠ 0) && drops m e f (collatz y))

private def threshold (m : ℕ) :=
  if m < 3 then 2 else if m < 75 then 7 else if m < 151 then 9
  else if m < 1365 then 11 else 13

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1200000 in
private theorem check_prefix : (List.range 5459).all
    (fun i => drops (i+2) (threshold (i+2)) 135 (i+2)) = true := by
  decide +kernel

private theorem drops_forbid (m e : ℕ) (recM : IsRecord m)
    (em : L m = (e:ℤ)) (he : 2 ≤ e) (f x : ℕ) (hx : 1 ≤ x)
    (high : (e:ℤ) ≤ L x) (ok : drops m e f x = true) : False := by
  induction f generalizing x with
  | zero =>
    have h : x < m := by simpa [drops] using ok
    have := recM.2 x hx h
    omega
  | succ f ih =>
    simp only [drops,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with h|⟨nz,h⟩
    · have := recM.2 x hx h
      omega
    have ne : x ≠ 1 := by
      have h1 := power_height 0
      change L 1 = 0 at h1
      intro eq
      rw [eq,h1] at high
      omega
    have ht := (next_iff x e hx he (finite_of_high high) (fun eq => (ne eq).elim)).mp high
    exact ih _ (positive_next hx) (ht.resolve_left (fun d => nz (Nat.mod_eq_zero_of_dvd d))) h

theorem OMA.solution : OMA.R_oeis_a347668_R1_H1_R1.H2 := by
  intro m recM mem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  have h1 := power_height 0
  change L 1 = 0 at h1
  have h3 : L 3 = 4 := (height_at (t:=7) (x:=3) (by decide)).trans (by decide)
  have h75 : L 75 = 8 := (height_at (t:=14) (x:=75) (by decide)).trans (by decide)
  have h151 : L 151 = 10 := (height_at (t:=15) (x:=151) (by decide)).trans (by decide)
  have h1365 : L 1365 = 12 := (height_at (t:=13) (x:=1365) (by decide)).trans (by decide)
  have h5461 : L 5461 = 14 := (height_at (t:=15) (x:=5461) (by decide)).trans (by decide)
  have bound (q : ℕ) (hq : 1 ≤ q) : q ≤ m → L q ≤ L m := by
    intro le
    rcases le.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (recM.2 _ hq h).le
  have c (q : ℕ) (hq : 1 ≤ q) : m < q ∨ L q ≤ L m :=
    or_iff_not_imp_left.mpr fun h => bound q hq (by omega)
  have c3 := c 3 (by decide)
  have c75 := c 75 (by decide)
  have c151 := c 151 (by decide)
  have c1365 := c 1365 (by decide)
  have c5461 := c 5461 (by decide)
  have lo : 2 ≤ m := by
    have := recM.1
    by_contra! lt
    rw [show m = 1 by omega,h1] at mem
    omega
  have hi : m < 5461 := by omega
  have t : (threshold m:ℤ) ≤ L m := by
    unfold threshold
    split_ifs <;> omega
  have checked := List.all_eq_true.mp check_prefix (m-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at checked
  let e := (L m).toNat
  have eq : L m = (e:ℤ) := by unfold e;omega
  have high : 2 ≤ threshold m := by unfold threshold;split_ifs <;> omega
  have weak (f x : ℕ) (h : drops m (threshold m) f x = true) : drops m e f x = true := by
    induction f generalizing x with
    | zero => exact h
    | succ f ih =>
      simp only [drops,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
      rcases h with ha|⟨ha,hb⟩
      · exact .inl ha
      exact .inr ⟨fun rem => ha (Nat.mod_eq_zero_of_dvd
        ((Nat.pow_dvd_pow _ (show threshold m ≤ e by omega)).trans
          (Nat.dvd_of_mod_eq_zero rem))),ih _ hb⟩
  exact drops_forbid m e recM eq (by omega) 135 m recM.1 eq.ge (weak _ _ checked)
