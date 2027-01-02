import OMAReductions.R_oeis_a025064_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Source: https://oeis.org/A025064 (statement formalized by @DomTheDeveloper)

namespace A025064PrimeRange

-- m = a*b + (a+b)*c となるように、小さいa,bを選んでcを求めた。
private def triples : List (ℕ × ℕ × ℕ) :=
  [(8,9,105), (5,8,141), (2,5,269), (2,21,81), (2,11,147), (2,17,101),
   (2,9,177), (3,4,283), (2,41,45), (3,6,223), (2,11,155), (3,14,119),
   (3,4,295), (2,9,189), (3,8,191), (3,26,71), (2,5,309), (2,9,197),
   (2,11,167), (3,6,243), (3,4,315), (3,16,115), (2,11,171), (2,5,321),
   (3,10,175), (2,15,135), (5,6,213), (3,4,339)]

private def valid (q : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := t
  decide (0 < a ∧ a < b ∧ b < c ∧ 2*q - 1 = a*b + b*c + a*c)

-- 各qは真の約数が見つかるか、法5で1余るか、表の3整数で表される。
private def composite (q : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].any fun d =>
    decide (1 < d ∧ d < q ∧ d ∣ q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem covered : ∀ i : Fin 276,
    let q := 925 + i.val
    (composite q || ((q % 5 == 1) || triples.any (valid q))) = true := by
  decide +kernel

open OMA.S_oeis_a025064 in
theorem represent {q : ℕ} (lo : 924 < q) (hi : q ≤ 1200)
    (hp : q.Prime) (h5 : q % 5 ≠ 1) : Representable (2*q - 1) := by
  have h := covered ⟨q - 925, by omega⟩
  change (composite (925 + (q - 925)) || (((925 + (q - 925)) % 5 == 1) ||
    triples.any (valid (925 + (q - 925))))) = true at h
  rw [show 925 + (q - 925) = q by omega] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hd | hmod | htr
  · unfold composite at hd
    obtain ⟨d, _, hx⟩ := List.any_eq_true.mp hd
    simp only [decide_eq_true_eq] at hx
    rcases hp.eq_one_or_self_of_dvd d hx.2.2 with e | e <;> omega
  · exact (h5 hmod).elim
  · obtain ⟨⟨a,b,c⟩, _, hgood⟩ := List.any_eq_true.mp htr
    refine ⟨a,b,c,?_⟩
    simpa only [valid, decide_eq_true_eq] using hgood

end A025064PrimeRange

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro q _ hi hp lo h5
  exact A025064PrimeRange.represent lo hi hp h5
