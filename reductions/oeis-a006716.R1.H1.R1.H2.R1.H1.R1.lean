import OMAReductions.R_oeis_a006716_R1_H1_R1_H2_R1
import Mathlib

/-!
Split the square at the length m of the root minus one. A high word
of length m+1 or m+2 determines at most one possible root: the gap
between successive squares exceeds the whole block of 10^m suffixes.
The remaining question tests the suffix of that one candidate per word.
-/

namespace OMA.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r b : ℕ, 0 < b → b ≤ r →
    Nat.sqrt ((r^2 / b + 1) * b - 1) = r

def H2 : Prop :=
  ∀ r : ℕ, 0 < r →
    let m := Nat.log 10 r
    let w := Nat.digits 10 (r^2)
    (w.take m).length = m ∧ m < (w.drop m).length ∧ (w.drop m).length ≤ m + 2

def H3 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ u : List ℕ, m < u.length → u.length ≤ m + 2 →
    (∀ d ∈ u, d = 1 ∨ d = 4 ∨ d = 9) →
    let a := Nat.ofDigits 10 u
    let z := Nat.sqrt ((a+1) * 10^m - 1)
    z^2 / 10^m = a →
    z % 100000000 ∈ ([11006012,61006012,32006012,42006012,82006012,92006012,36006012,86006012,7006012,17006012,57006012,67006012,40206012,90206012,11206012,21206012,61206012,71206012,15206012,65206012,36206012,46206012,86206012,96206012,23506012,73506012,4506012,44506012,54506012,94506012,48506012,98506012,19506012,29506012,69506012,79506012,2706012,52706012,23706012,33706012,73706012,83706012,27706012,77706012,8706012,48706012,58706012,98706012,41406229,91406229,40006357,90006357,11006357,41006357,61006357,91006357,26006357,36006357,76006357,86006357,41406357,91406357,1506357,21506357,51506357,71506357,23506357,43506357,73506357,93506357,36506357,46506357,86506357,96506357,8506357,18506357,58506357,68506357,12406488,22406488,62406488,72406488,43406488,93406488,37406488,47406488,87406488,97406488,18406488,68406488,30906488,80906488,24906488,34906488,74906488,84906488,5906488,55906488,9906488,49906488,59906488,99906488,13107021,23107021,63107021,73107021,14107021,44107021,64107021,94107021,18107021,38107021,68107021,88107021,39107021,49107021,89107021,99107021,27407021,77407021,10607021,20607021,60607021,70607021,3607021,53607021,15607021,35607021,65607021,85607021,21007288,31007288,71007288,81007288] : List ℕ) →
    ∀ v : List ℕ, v.length = m → (∀ d ∈ v, d = 1 ∨ d = 4 ∨ d = 9) →
      z^2 % 10^m ≠ Nat.ofDigits 10 v

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006716_R1_H1_R1_H2_R1.H1 := by
  intro recover lengths h
  obtain ⟨M,hM⟩ := h
  apply (Set.finite_Iio (10^M : ℕ)).subset
  rintro r ⟨hr,hres,hd⟩
  change r < 10^M
  by_contra! hlarge
  let m := Nat.log 10 r
  let w := Nat.digits 10 (r^2)
  have hm : M ≤ m := Nat.le_log_of_pow_le (by decide) hlarge
  obtain ⟨ht,hl,hu⟩ := lengths r hr
  have hi := Nat.self_div_pow_eq_ofDigits_drop m (r^2) (by decide : 2 ≤ 10)
  have lo := Nat.self_mod_pow_eq_ofDigits_take m (r^2) (by decide : 2 ≤ 10)
  have candidate : Nat.sqrt ((Nat.ofDigits 10 (w.drop m)+1) * 10^m - 1) = r := by
    rw [← hi]
    exact recover r (10^m) (by positivity) (Nat.pow_log_le_self _ hr.ne')
  have hex := hM m hm (w.drop m) hl hu (fun d h => hd d (List.mem_of_mem_drop h))
  dsimp only at hex
  rw [candidate] at hex
  exact hex hi hres (w.take m) ht (fun d h => hd d (List.mem_of_mem_take h)) lo

end OMA.R_oeis_a006716_R1_H1_R1_H2_R1_H1_R1
