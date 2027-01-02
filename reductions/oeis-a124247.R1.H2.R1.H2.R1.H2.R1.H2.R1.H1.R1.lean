import OMAReductions.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Split the sieve by which endpoint can be certified composite.
Each bit is indexed by i, with n = 2575 + 4*i. The first two masks
use proper divisors or failed Fermat tests. The third gives the residual set. -/

namespace OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a124247

def H1 : Prop :=
  ∀ i : ℕ, i < 643 → ((0x186649498853b42c628f2c801902df0300edb701244d10a7740923904ba99240290294014b348061d09216ea1c2012a020ec04507345ae5c0e288a8c008310a80522a05450c12e102681fe8e9d8cf115 : ℕ) >>> i) % 2 = 1 →
    ¬ (Nat.doubleFactorial (2575+4*i) - 8).Prime

def H2 : Prop :=
  ∀ i : ℕ, i < 643 → ((0x6c588b68250204b009540822ae6b520989b1240d4d83283408204d84b20546d8352244b30a4ca5b800f694911e21fe91f1802b00884a800a121d435730e78ee57ba54160bac124021197e017162730eea : ℕ) >>> i) % 2 = 1 →
    ¬ (Nat.doubleFactorial (2575+4*i) + 8).Prime

/-- The 160 unsieved indices, ranging from n = 2823 through n = 5135. -/
def H3 : Prop :=
  ∀ i : ℕ, i < 643 → ((0x122110034278c00d308305155004800646400082a03806c1809f204249402003c84d920ce1001241e2004a00401c00440c7114ba708125102d0034000f1040100408949a0032c91cec000000000000000 : ℕ) >>> i) % 2 = 1 →
    ¬ InSeq (2575+4*i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro minus plus rem n hlo hhi hm h
  have cover : (List.range 643).all (fun i =>
      decide (((0x186649498853b42c628f2c801902df0300edb701244d10a7740923904ba99240290294014b348061d09216ea1c2012a020ec04507345ae5c0e288a8c008310a80522a05450c12e102681fe8e9d8cf115 : ℕ) >>> i) % 2 = 1) ||
      decide (((0x6c588b68250204b009540822ae6b520989b1240d4d83283408204d84b20546d8352244b30a4ca5b800f694911e21fe91f1802b00884a800a121d435730e78ee57ba54160bac124021197e017162730eea : ℕ) >>> i) % 2 = 1) ||
      decide (((0x122110034278c00d308305155004800646400082a03806c1809f204249402003c84d920ce1001241e2004a00401c00440c7114ba708125102d0034000f1040100408949a0032c91cec000000000000000 : ℕ) >>> i) % 2 = 1)) = true := by decide +kernel
  let i := (n-2575)/4
  have hi : i < 643 := by dsimp [i]; omega
  have hn : 2575+4*i = n := by dsimp [i]; omega
  have hc := List.all_eq_true.mp cover i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rw [← hn] at h
  rcases hc with (hx|hx)|hx
  · exact minus i hi hx h.1
  · exact plus i hi hx h.2.1
  · exact rem i hi hx h

end OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
