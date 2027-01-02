import OMAReductions.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Place one unit in digit f(x) for every element x of a finite set.
The number of elements bounds all carries. The extraction formula
uses only the powers below, at, and above the target digit.
-/

open Finset OMA.S_oeis_a383047

private theorem digit {α : Type} (s : Finset α) (f : α → ℕ) (v : ℕ)
    (h : s.card < 100000) :
    (∑ x ∈ s, 100000^f x) / 100000^v % 100000 =
      (s.filter (fun x => f x = v)).card := by
  let l := s.filter (fun x => f x < v)
  let e := s.filter (fun x => f x = v)
  let u := s.filter (fun x => v < f x)
  let L := ∑ x ∈ l, (100000:ℕ)^f x
  let U := ∑ x ∈ u, (100000:ℕ)^f x
  have lo : L < 100000^v := by
    suffices 100000 * L < 100000 * 100000^v by omega
    unfold L
    rw [mul_sum]
    calc
      _ ≤ ∑ _x ∈ l, (100000:ℕ)^v := by
        apply sum_le_sum
        intro x hx
        rw [mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2
      _ = l.card * 100000^v := by rw [sum_const,smul_eq_mul]
      _ < 100000 * 100000^v := Nat.mul_lt_mul_of_pos_right
        ((card_le_card (filter_subset _ _)).trans_lt h) (by positivity)
  have high : 100000^(v+1) ∣ U := by
    apply dvd_sum
    intro x hx
    exact pow_dvd_pow _ (mem_filter.mp hx).2
  have dec : (∑ x ∈ s, (100000:ℕ)^f x) = L + 100000^v*e.card + U := by
    have mid : (100000:ℕ)^v*e.card = ∑ x ∈ e, (100000:ℕ)^f x := by
      calc
        _ = ∑ _x ∈ e, (100000:ℕ)^v := by rw [sum_const,smul_eq_mul,mul_comm]
        _ = _ := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [mid]
    unfold L U l e u
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs <;> omega
  obtain ⟨m,hm⟩ := high
  rw [dec,show L + 100000^v*e.card + U = L + 100000^v*(e.card + 100000*m) by
    rw [hm,pow_succ];ring,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lo,
    zero_add,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((card_le_card (filter_subset _ _)).trans_lt h)

theorem OMA.solution : OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro q valid v small
  let I := Icc (-20:ℤ) 20
  let S := I ×ˢ I ×ˢ I
  let f (t : ℤ × ℤ × ℤ) := (q t.1 t.2.1 t.2.2).toNat
  have sz : S.card < 100000 := by
    simp only [S,I,card_product,Int.card_Icc]
    decide
  have eq : {t : ℤ × ℤ × ℤ | q t.1 t.2.1 t.2.2 = v} =
      ↑(S.filter fun t => f t = v) := by
    ext ⟨x,y,z⟩
    obtain ⟨pos,mem⟩ := valid x y z
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,S,mem_product,f]
    constructor
    · intro he
      exact ⟨mem (by omega),by omega⟩
    · rintro ⟨_,he⟩
      omega
  unfold representations
  rw [eq,Set.ncard_coe_finset,← digit S f v sz]
  simp only [S,I,f,sum_product]
