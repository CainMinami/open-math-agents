import OMAReductions.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1

/-!
Expand prime arguments recursively into a list of prime nodes. The product
of the nodes divided by the product of their predecessors telescopes to
the initial number, and the list length is the quasi-logarithm. Five
multiplicities alone give a lower estimate on the real logarithm.
Peeling three steps of the Cunningham chain leaves a purely integral
inequality about a balanced product, with no unknown arithmetic function.
-/

namespace OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Real

/-- The list recording all prime nodes in the expansion. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
    (∀ p : ℕ, p.Prime → a p = 1 + a (p-1)) →
    (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
    ∀ w : ℕ, 0 < w → ∃ L : List ℕ, (∀ q ∈ L, Nat.Prime q) ∧
      L.prod = w * (L.map (fun q => q-1)).prod ∧ L.length = a w

/-- A lower estimate using only the multiplicities at 2,3,5,7,11. -/
def H2 : Prop := ∀ w : ℕ, 0 < w → ∀ L : List ℕ, (∀ q ∈ L, Nat.Prime q) →
    L.prod = w * (L.map (fun q => q-1)).prod →
    ((1732*L.count 2 + 1013*L.count 3 + 500*L.count 5 +
      357*L.count 7 + 227*L.count 11 : ℕ) : ℝ) ≤ 2500*log w

/-- Integer multiplicity estimate at the base of a three-step chain. -/
def H3 : Prop := ∀ w : ℕ, 249999 < w → w%30 = 29 →
    (2*w+1).Prime → (4*w+3).Prime → (8*w+7).Prime →
    ∀ L : List ℕ, (∀ q ∈ L, Nat.Prime q) →
    L.prod = w * (L.map (fun q => q-1)).prod →
    1000*L.length + 1069 ≤ 1732*L.count 2 + 1013*L.count 3 + 500*L.count 5 +
      357*L.count 7 + 227*L.count 11

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro expand estimate count a a1 ap am p hp hm pp pq pr
  let w := (p-7)/8
  have eq : p = 8*w+7 := by unfold w; omega
  have hw : 249999 < w := by omega
  have pw : (8*w+7).Prime := eq ▸ pp
  rw [show (p-1)/2=4*w+3 by omega] at pq
  rw [show (p-3)/4=2*w+1 by omega] at pr
  have step (z : ℕ) (hz : 1 < z) (hpz : (2*z+1).Prime) : a (2*z+1) = 2+a z := by
    rw [ap _ hpz,Nat.add_sub_cancel,am 2 z (by decide) hz,ap 2 Nat.prime_two,
      show 2-1=1 by decide,a1]
    omega
  have ea : a p = 6 + a w := by
    have hq := step (2*w+1) (by omega) (by rwa [show 2*(2*w+1)+1=4*w+3 by ring])
    have hr := step (4*w+3) (by omega) (by rwa [show 2*(4*w+3)+1=8*w+7 by ring])
    rw [show 2*(2*w+1)+1=4*w+3 by ring] at hq
    rw [show 2*(4*w+3)+1=p by omega] at hr
    rw [hr,hq,step w (by omega) pr]
    omega
  obtain ⟨L,hL,prod,len⟩ := expand a a1 ap am w (by omega)
  have small := estimate w (by omega) L hL prod
  have big := count w hw (by omega) pr pq pw L hL prod
  rw [len] at big
  have h : ((1000*a w+1069 : ℕ):ℝ) ≤ 2500*log w :=
    le_trans (Nat.cast_le.mpr big) small
  have hlog := log_le_log (show (0:ℝ)<2^3*w by positivity)
    (show (2:ℝ)^3*w ≤ p by exact_mod_cast (by norm_num; omega : 2^3*w ≤ p))
  rw [log_mul (by positivity) (by positivity),log_pow] at hlog
  rw [ea]
  push_cast at *
  linarith only [h,hlog,Real.log_two_gt_d9]

end OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1
