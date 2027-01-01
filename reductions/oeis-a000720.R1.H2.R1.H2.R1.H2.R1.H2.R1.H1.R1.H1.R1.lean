import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Prime intervals of even length 602 to 900 with both endpoints prime

Count the left endpoint as well. The first lemma passes to odd residues
coprime to the primorial through 31 and removes one class modulo 37.
The second lemma gives 37 windows to check. For the ten exceptional
starts at length 410 the third lemma uses the missing class modulo 37.
The last task is a finite count using only gcd with a fixed modulus.
-/

namespace OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ x y k : ℕ, 65 < y → y%2 = 1 → Nat.Prime y → x+1 < 2*k →
    ∃ t < 100280245065, Nat.gcd (2*t+1) 200560490130 = 1 ∧
    ∃ r < 37, Nat.primeCounting (x+y) + 1 ≤ Nat.primeCounting y +
      ((Finset.range k).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
        (r+i)%37 ≠ 0).card

def H2 : Prop :=
  ∀ x : ℕ, 600 < x → x ≤ 900 → x%2 = 0 → ¬ Nat.Prime (x+1) →
    ∃ z ∈ ([(303,111), (306,112), (308,113), (315,115), (320,116), (323,118), (326,119),
      (329,120), (336,122), (338,123), (341,124), (345,125), (350,126), (354,127),
      (359,128), (363,129), (366,130), (369,131), (371,132), (375,133), (378,134),
      (380,135), (384,136), (386,137), (393,138), (398,139), (404,140), (410,142),
      (413,144), (419,146), (426,147), (428,148), (431,150), (438,151), (440,152),
      (443,154), (451,155)] : List (ℕ × ℕ)),
      x+1 < 2*z.1 ∧ z.2 ≤ Nat.primeCounting x + 1

def H3 : Prop :=
  ∀ t ∈ ([63971880005, 70441573235, 57056001035, 18237841655,
      63525694265, 43224243620, 36754550390, 82042403000,
      36308364650, 29838671420] : List ℕ), ∀ r : ℕ, r < 37 →
    ((Finset.range 410).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
      (r+i)%37 ≠ 0).card ≤ 142

def H4 : Prop :=
  ∀ t : ℕ, t < 100280245065 → Nat.gcd (2*t+1) 200560490130 = 1 →
    ∀ z ∈ ([(303,111), (306,112), (308,113), (315,115), (320,116), (323,118), (326,119),
      (329,120), (336,122), (338,123), (341,124), (345,125), (350,126), (354,127),
      (359,128), (363,129), (366,130), (369,131), (371,132), (375,133), (378,134),
      (380,135), (384,136), (386,137), (393,138), (398,139), (404,140), (410,142),
      (413,144), (419,146), (426,147), (428,148), (431,150), (438,151), (440,152),
      (443,154), (451,155)] : List (ℕ × ℕ)),
      ((Finset.range z.1).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1).card ≤ z.2 ∨
        (z = (410,142) ∧ t ∈ ([63971880005, 70441573235, 57056001035, 18237841655,
      63525694265, 43224243620, 36754550390, 82042403000,
      36308364650, 29838671420] : List ℕ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro htransfer hlength hexc htable x y hl hu _ _ hev hy ho _ hc hp
  obtain ⟨z,hz,hk,hbound⟩ := hlength x hl hu hev hc
  have hy' : 65 < y := by nlinarith
  obtain ⟨t,ht,hg,r,hr,h⟩ := htransfer x y z.1 hy' ho hp hk
  have hsmall : ((Finset.range z.1).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
      (r+i)%37 ≠ 0).card ≤ z.2 := by
    rcases htable t ht hg z hz with hle|⟨he,ht'⟩
    · apply le_trans _ hle
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi,hi',_⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi,hi'⟩
    · subst z
      exact hexc t ht' r hr
  omega

end OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

