import OMAReductions.R_oeis_a270920_R1_H2_R1_H2_R1_H2_R1

namespace OMA.FifthShifts

def extend {α : Type} (f : α → ℕ) (s : ℕ) : List α → ℕ
  | [] => 0
  | i::l => (s <<< f i) ||| extend f s l

lemma read {α : Type} {l : List α} {f : α → ℕ} {s n : ℕ}
    (h : (extend f s l).testBit n = true) :
    ∃ i ∈ l, ∃ m, s.testBit m = true ∧ n = m + f i := by
  induction l with
  | nil => simp [extend] at h
  | cons i l ih =>
    simp only [extend, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hi,hb⟩ | h
    · exact ⟨i, by simp, n-f i, hb, by omega⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem _ hj,h⟩


def tri (i : ℕ) := (i+1)*(i+2)/2

def offset (i : ℕ) := (((i : ℤ)-3)^5 + 243).toNat

-- Add 243 to all indices so that negative fifth powers become left shifts.
def sums : ℕ :=
  let a := extend tri 1 (List.range 86)
  let b := extend (fun j => (j+1)^2) a (List.range 61)
  extend offset b (List.range 7)

lemma verified : (sums >>> 486) &&& (2^3152-1) = 2^3152-1 := by decide +kernel

lemma low {a b n : ℕ} (h : a &&& (2^b-1) = 2^b-1) (hn : n < b) :
    a.testBit n = true := by
  have e := congrArg (fun x : ℕ => x.testBit n) h
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true] using e


lemma form (i j : ℕ) :
    8*(tri i + (j+1)^2)+1 = (2*(i+1)+1)^2 + 2*(2*(j+1))^2 := by
  have hd : 2 ∣ (i+1)*(i+2) := by
    rcases Nat.even_or_odd (i+1) with h | h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (by obtain ⟨a,ha⟩ := h; omega) _
  have h : 2*tri i = (i+1)*(i+2) := Nat.mul_div_cancel' hd
  nlinarith only [h]

lemma represent (n : ℕ) (hl : 243 ≤ n) (hu : n ≤ 3394) :
    ∃ t : ℕ, ∃ z : ℤ, |z^5| ≤ n ∧ (n : ℤ) = t + z^5 ∧
      ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ 8*t+1 = u^2 + 2*v^2 := by
  have h := low verified (by omega : n-243 < 3152)
  rw [Nat.testBit_shiftRight] at h
  unfold sums at h
  dsimp only at h
  obtain ⟨k,hk,b,hb,hn⟩ := read h
  obtain ⟨j,_,a,ha,hbj⟩ := read hb
  obtain ⟨i,_,u,hz,hai⟩ := read ha
  have z0 := of_decide_eq_true ((Nat.testBit_two_pow_sub_one 1 u).symm.trans hz)
  have bd : ∀ i ∈ List.range 7, -243 ≤ ((i:ℤ)-3)^5 ∧ ((i:ℤ)-3)^5 ≤ 243 := by decide
  obtain ⟨lo,hi⟩ := bd k hk
  unfold offset at hn
  refine ⟨b,(k:ℤ)-3,abs_le.mpr ⟨by omega,by omega⟩,by omega,
    2*(i+1)+1,2*(j+1),by omega,by omega,?_⟩
  rw [show b = tri i + (j+1)^2 by omega]
  exact form i j

end OMA.FifthShifts

theorem OMA.solution : OMA.R_oeis_a270920_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  exact OMA.FifthShifts.represent n (by omega) (by omega)
