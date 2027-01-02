import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1

/-!
If no iterate is integral, the integer recursion has remainders
one and two. Neither remainder can persist forever. Nested intervals
then give a real exponential sequence confined strictly between
two translates of the lattice (n-3)ℤ. The last question involves
only powers, with no recurrence or rational denominators.
-/

namespace OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1

open OMA.R_oeis_a087677_R1 (orbit_eq den_one)

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ E : ℕ → ℕ, E 0 = 1 →
    (∀ i, 1 + 3*E (i+1) ≤ n*E i ∧ n*E i ≤ 2 + 3*E (i+1)) →
    (∀ i, ∀ c : ℕ, 1 ≤ c → c ≤ 2 →
      ∃ j ≥ i, n*E j ≠ c + 3*E (j+1)) →
    ∃ x : ℝ, ∀ i : ℕ, 1 < ((n:ℝ)-3)*E i - x*((n:ℝ)/3)^i ∧
      ((n:ℝ)-3)*E i - x*((n:ℝ)/3)^i < 2

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Nat.Coprime 3 n → ∀ E : ℕ → ℕ, (∀ i, 1 ≤ E i) →
    ∀ i : ℕ, ∀ c : ℕ, 1 ≤ c → c ≤ 2 →
      ∃ j ≥ i, n*E j ≠ c + 3*E (j+1)

def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 1594323 ∈ ([85495,1148377,971230,1502671,675985,1207426,853132,1384573,223276,1286158,400423,1463305,105178,1168060,990913,1522354,33007,564448,387301,1450183,92056,1154938,269203,1332085,52690,584131,406984,1469866,170788,702229,347935,879376,264100,795541,441247,972688,146002,677443,500296,1563178,579028,1110469,756175,1287616,283783,815224,460930,992371,743053,1274494,920200,1451641,624955,1156396,447808,979249,762736,1294177,939883,1471324,172246,1235128,1057981,1589422,2389,1065271,179536,1242418,770026,1301467,947173,1478614,750343,1281784,927490,1458931,632245,1163686,455098,986539,271390,802831,448537,979978,153292,684733,507586,1570468,586318,1117759,763465,1294906,291073,822514,468220,999661,535288,1066729,358141,889582,62896,594337,240043,771484,43213,574654,220360,751801,279409,1342291,456556,1519438,95701,1158583,272848,1335730,863338,1394779,1040485,1571926,56335,587776,410629,1473511,115384,1178266,292531,1355413] : List ℕ) →
    ∀ x : ℝ, (n:ℝ)-5 < x → x < (n:ℝ)-4 → ∃ i : ℕ, ∀ a : ℕ,
      ((n:ℝ)-3)*a - x*((n:ℝ)/3)^i ≤ 1 ∨
      2 ≤ ((n:ℝ)-3)*a - x*((n:ℝ)/3)^i

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro nest vary escape n hn cls
  by_contra bad
  let E := fun i : ℕ => (fun x : ℕ => n*x/3)^[i] 1
  have iter_eq (i : ℕ) : E (i+1) = n*E i/3 := Function.iterate_succ_apply' (fun x : ℕ => n*x/3) i 1
  have nz (i : ℕ) : ¬ 3 ∣ n * E i := by
    intro h
    apply bad
    refine ⟨i,?_⟩
    rw [orbit_eq]
    exact den_one _ h
  have cop : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => nz 0 (dvd_mul_of_dvd_left h _))
  have pos (i : ℕ) : 1 ≤ E i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [iter_eq]
      have := Nat.mul_le_mul_left n ih
      omega
  have step (i : ℕ) : 1 + 3*E (i+1) ≤ n*E i ∧ n*E i ≤ 2 + 3*E (i+1) := by
    have := nz i
    rw [iter_eq]
    omega
  obtain ⟨x,hx⟩ := nest n hn E rfl step (vary n hn cop E pos)
  have h := hx 0
  rw [show E 0 = 1 from rfl,Nat.cast_one,mul_one,pow_zero,mul_one] at h
  obtain ⟨i,hi⟩ := escape n hn cls x (by linarith) (by linarith)
  exact (hi (E i)).elim (not_le_of_gt (hx i).1) (not_le_of_gt (hx i).2)

end OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1
