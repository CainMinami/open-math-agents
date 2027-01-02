import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1

/-!
During a run with no integral value the remainders are one or two.
The extra units give a subset sum modulo a power of three. A finite
Fourier projection counts those subset sums exactly, so cancellation
below one copy of the modulus suffices. All weights are explicit.
-/

namespace OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Finset OMA.R_oeis_a087677_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ E : ℕ → ℕ, E 0 = 1 → (∀ i, E (i+1) = n*E i/3) →
    (∀ i, ¬ 3 ∣ n*E i) → ∀ t : ℕ,
    let w (i : ℕ) := 3^i*n^(t-1-i)
    ∃ S ⊆ range t, 3^t ∣ 3^t - n^t % 3^t + (∑ i ∈ range t, w i) + ∑ i ∈ S, w i

def H2 : Prop :=
  ∀ M a : ℕ, ∀ z : ℂ, IsPrimitiveRoot z M → ∀ s : Finset ℕ, ∀ w : ℕ → ℕ,
    (∑ j ∈ range M, (z^j)^a * ∏ i ∈ s, (1+(z^j)^(w i))) =
      (M:ℂ) * ((s.powerset.filter (fun S => M ∣ a + ∑ i ∈ S, w i)).card:ℂ)

def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 1594323 ∈ ([197806,1260688,374953,1437835,79708,1142590,965443,1496884,40342,571783,217489,748930,335587,867028,512734,1044175,27220,558661,204367,735808,263416,1326298,440563,1503445,578344,1109785,401197,932638,696442,1227883,873589,1405030,796315,1327756,973462,1504903,678217,1209658,501070,1032511,48361,579802,402655,1465537,107410,1170292,284557,1347439,94288,1157170,271435,1334317,861925,1393366,1039072,1570513,232069,763510,409216,940657,113971,645412,468265,1531147,560848,1092289,383701,915142,678946,1210387,856093,1387534,285286,1348168,462433,1525315,167188,1230070,1052923,1584364,744556,1275997,921703,1453144,154066,1216948,1039801,1571242,114700,646141,291847,823288,350896,1413778,528043,1590925,181768,1244650,358915,1421797,63670,1126552,949405,1480846,575428,1106869,752575,1284016,280183,811624,457330,988771,214573,746014,391720,923161,96475,627916,450769,1513651,588550,1119991,765697,1297138,883795,1415236,1060942,1592383] : List ℕ) →
    ∃ t : ℕ, ∃ z : ℂ, IsPrimitiveRoot z (3^t) ∧
      let w (i : ℕ) := 3^i*n^(t-1-i)
      let a := 3^t - n^t % 3^t + (∑ i ∈ range t, w i)
      (∑ j ∈ range (3^t), (z^j)^a * ∏ i ∈ range t, (1+(z^j)^(w i))).re < (3:ℝ)^t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro digits fourier cancel n hn cls
  by_contra bad
  let E := fun i : ℕ => (fun x : ℕ => n*x/3)^[i] 1
  have iter_eq (i : ℕ) : E (i+1) = n*E i/3 :=
    Function.iterate_succ_apply' (fun x : ℕ => n*x/3) i 1
  have nz (i : ℕ) : ¬ 3 ∣ n * E i := by
    intro h
    apply bad
    refine ⟨i,?_⟩
    rw [orbit_eq]
    exact den_one _ h
  obtain ⟨t,z,hz,small⟩ := cancel n hn cls
  let w (i : ℕ) := 3^i*n^(t-1-i)
  let a := 3^t - n^t % 3^t + (∑ i ∈ range t, w i)
  let C := (range t).powerset.filter (fun S => 3^t ∣ a + ∑ i ∈ S, w i)
  obtain ⟨S,hs,dv⟩ := digits n E rfl iter_eq nz t
  have pos : 1 ≤ C.card := card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,dv⟩⟩
  change (∑ j ∈ range (3^t), (z^j)^a * ∏ i ∈ range t, (1+(z^j)^(w i))).re < (3:ℝ)^t at small
  rw [fourier _ _ _ hz] at small
  change (((3^t:ℕ):ℂ) * (C.card:ℂ)).re < (3:ℝ)^t at small
  rw [← Nat.cast_mul,Complex.natCast_re,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at small
  exact (not_le_of_gt small) (le_mul_of_one_le_right (by positivity) (by exact_mod_cast pos))

end OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1
