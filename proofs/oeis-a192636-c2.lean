import OMAStatements.S_oeis_a192636_c2
import Mathlib

open OMA.S_oeis_a192636_c2

private theorem square_powerful (m : Nat) (hm : 0 < m) : powerful (m^2) := by
  rw [pow_two]
  refine ⟨Nat.mul_pos hm hm, ?_⟩
  intro p hp hd
  have h : p ∣ m := (hp.2 m m hd).elim id id
  exact Nat.mul_dvd_mul h h

private theorem product_powerful (a b : Nat) (ha : powerful a) (hb : powerful b) :
    powerful (a*b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  intro p hp hd
  rcases hp.2 a b hd with h | h
  · exact dvd_trans (ha.2 p hp h) (dvd_mul_right a b)
  · exact dvd_trans (hb.2 p hp h) (dvd_mul_left b a)

private theorem eight_powerful : powerful 8 := by
  refine ⟨by decide, ?_⟩
  intro p hp hd
  have h : p ∣ 2 := by
    rcases hp.2 2 4 hd with h | h
    · exact h
    · exact (hp.2 2 2 h).elim id id
  have hp2 := hp.1
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h
  have heq : p = 2 := by omega
  subst p
  decide

private theorem even_square (x : Nat) (h : x*x % 2 = 0) :
    x = 2 * (x / 2) := by
  rw [Nat.mul_mod] at h
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx | hx
  · omega
  · rw [hx] at h
    norm_num at h

private theorem double_square (x y : Nat) (hx : 0 < x) :
    2*(x*x) ≠ y*y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    intro h
    have hy : y*y % 2 = 0 := by omega
    have hy' := even_square y hy
    have he : x*x = 2*((y/2)*(y/2)) := by
      calc
        x*x = x*x := rfl
        _ = 2*((y/2)*(y/2)) := by
          have he' : 2*(x*x) = 2*(2*((y/2)*(y/2))) := by
            calc
              2*(x*x) = y*y := h
              _ = (2*(y/2))*(2*(y/2)) := congrArg (fun z : Nat => z*z) hy'
              _ = _ := by ring
          omega
    have hm : x*x % 2 = 0 := by omega
    have hx' := even_square x hm
    have he' : (y/2)*(y/2) = 2*((x/2)*(x/2)) := by
      have hh : 2*((y/2)*(y/2)) = 2*(2*((x/2)*(x/2))) := by
        calc
          2*((y/2)*(y/2)) = x*x := he.symm
          _ = (2*(x/2))*(2*(x/2)) := congrArg (fun z : Nat => z*z) hx'
          _ = _ := by ring
      omega
    exact ih (x/2) (by omega) (y/2) (by omega) he'.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a192636_c2.main := by
  constructor
  · intro m hm
    have h8 := product_powerful 8 (m^2) eight_powerful (square_powerful m hm)
    have h4 : powerful (4*m^2) := by
      have h := square_powerful (2*m) (by omega)
      have he : (2*m)^2 = 4*m^2 := by ring
      rwa [he] at h
    have h9 : powerful (9*m^2) := by
      have h := square_powerful (3*m) (by omega)
      have he : (3*m)^2 = 9*m^2 := by ring
      rwa [he] at h
    exact ⟨⟨h8, 4*m^2, 4*m^2, h4, h4, by ring⟩,
      ⟨h9, m^2, 8*m^2, square_powerful m hm, h8, by ring⟩⟩
  · intro m n hm _ h
    apply double_square (2*m) (3*n) (by omega)
    calc
      2*((2*m)*(2*m)) = 8*m^2 := by ring
      _ = 9*n^2 := h
      _ = (3*n)*(3*n) := by ring
