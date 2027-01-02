import OMAReductions.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a113702
namespace OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- The forward greedy rule produces distinct positive divisors.
Any smaller available divisor has already been assigned an index. -/
def H1 : Prop :=
  Function.Injective A111273 ∧ A111273 0 = 0 ∧
  ∀ n : ℕ, 0 < n →
    0 < A111273 n ∧ A111273 n ∣ n*(n+1)/2 ∧
    ∀ d, d ∣ n*(n+1)/2 → d < A111273 n → ∃ j < n, A111273 j = d

/-- Every positive d appears strictly before 2d. At index 2d-1,
the triangle is a multiple of d and all smaller labels have occurred. -/
def H2 : Prop :=
  ∀ F : ℕ → ℕ, Function.Injective F → F 0=0 →
    (∀ n : ℕ, 0 < n → 0 < F n ∧ F n ∣ n*(n+1)/2 ∧
      ∀ d, d ∣ n*(n+1)/2 → d < F n → ∃ j < n, F j = d) →
    ∃ g : ℕ → ℕ, Function.LeftInverse g F ∧ Function.LeftInverse F g ∧
      ∀ d, 0 < d → 0 < g d ∧ g d < 2*d

/-- Reverse the greedy matching. Only roots of i(i+1) modulo 2d are
candidates, and to check availability at i it suffices to inspect
previous labels strictly above i/2. -/
def H3 : Prop :=
  ∀ F g : ℕ → ℕ, Function.LeftInverse g F → Function.LeftInverse F g →
    (∀ n : ℕ, 0 < n → 0 < F n ∧ F n ∣ n*(n+1)/2 ∧
      ∀ d, d ∣ n*(n+1)/2 → d < F n → ∃ j < n, F j = d) →
    (∀ d, 0 < d → 0 < g d ∧ g d < 2*d) →
    ∀ d, 0 < d →
      IsLeast {i : ℕ | 0 < i ∧ i < 2*d ∧ 2*d ∣ i*(i+1) ∧
        ∀ r : ℕ, i < 2*r → r < d → 2*r ∣ i*(i+1) → g r ≠ i} (g d)

/-- A finite computation with the triangular congruence sieve in
increasing order of labels, instead of the forward list recurrence.
The table for label d uses exactly d updates. -/
def H4 : Prop :=
    let step (k : ℕ) (u : ℕ → ℕ) (d : ℕ) :=
      if d=k+1 then
        (((Finset.Ico 1 (2*d)).filter fun i => 2*d ∣ i*(i+1) ∧
          ∀ r ∈ Finset.Ioo (i/2) d, 2*r ∣ i*(i+1) → u r ≠ i).min).untopD 0
      else u d
    let lookup (d : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) step d d
    10 ∉ (Finset.Ioc 2505 5003).image (fun p => lookup^[p] 10)

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro greedy onto matching excludeLoop p lo _ hi _ loop
  obtain ⟨inj,zero,correct⟩ := greedy
  obtain ⟨g,gl,gr,sz⟩ := onto A111273 inj zero correct
  have rule := matching A111273 g gl gr correct sz
  have tr (n) : A111273^[n] 10 = traj n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,traj]
  have back : g^[p] 10 = 10 := by
    have h := gl.iterate p 10
    rwa [tr p,loop] at h
  let step (k : ℕ) (u : ℕ → ℕ) (d : ℕ) :=
    if d=k+1 then
      (((Finset.Ico 1 (2*d)).filter fun i => 2*d ∣ i*(i+1) ∧
        ∀ r ∈ Finset.Ioo (i/2) d, 2*r ∣ i*(i+1) → u r ≠ i).min).untopD 0
    else u d
  let lookup (d : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) step d d
  let table (k : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) step k
  have exactTable (k d : ℕ) (hd : d ≤ k) : table k d = g d := by
    induction k generalizing d with
    | zero =>
      obtain rfl : d = 0 := by omega
      have z := gl 0
      rw [zero] at z
      exact z.symm
    | succ k ih =>
      change step k (table k) d = g d
      unfold step
      split
      next he =>
        have pos : 0 < d := by omega
        obtain ⟨⟨hp,hlt,dv,avoid⟩,mn⟩ := rule d pos
        let s := (Finset.Ico 1 (2*d)).filter fun i => 2*d ∣ i*(i+1) ∧
          ∀ r ∈ Finset.Ioo (i/2) d, 2*r ∣ i*(i+1) → table k r ≠ i
        have member : g d ∈ s := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp,hlt⟩,dv,?_⟩
          intro r rr dr
          obtain ⟨l,h⟩ := Finset.mem_Ioo.mp rr
          rw [ih r (by omega)]
          exact avoid r (by omega) h dr
        have m : s.min = ↑(g d) := by
          refine le_antisymm (Finset.min_le member) (Finset.le_min ?_)
          intro i hi
          obtain ⟨hi,di,free⟩ := Finset.mem_filter.mp hi
          obtain ⟨ip,il⟩ := Finset.mem_Ico.mp hi
          apply WithTop.coe_le_coe.mpr
          refine mn ⟨ip,il,di,?_⟩
          intro r ir rd dr
          rw [←ih r (by omega)]
          exact free r (Finset.mem_Ioo.mpr ⟨by omega,rd⟩) dr
        change s.min.untopD 0 = g d
        exact (congrArg (WithTop.untopD (0:ℕ)) m).trans (WithTop.untopD_coe 0 (g d))
      next he => exact ih d (by omega)
  have eq : lookup = g := funext fun d => exactTable d d le_rfl
  change 10 ∉ (Finset.Ioc 2505 5003).image (fun p => lookup^[p] 10) at excludeLoop
  rw [eq] at excludeLoop
  exact excludeLoop (Finset.mem_image.mpr ⟨p,Finset.mem_Ioc.mpr ⟨lo,hi⟩,back⟩)

end OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1

