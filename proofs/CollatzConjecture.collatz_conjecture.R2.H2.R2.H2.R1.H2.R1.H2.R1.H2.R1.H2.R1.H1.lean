import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Collatz10400

open CollatzConjecture

private def cStep (n : ℕ) : ℕ :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

private lemma cStep_eq (n : ℕ) : cStep n = collatzStep n := by
  unfold cStep collatzStep
  by_cases h : Even n
  · have hmod : n % 2 = 0 := Nat.even_iff.mp h
    simp [h, hmod]
  · have hmod : n % 2 ≠ 0 := fun hm => h (Nat.even_iff.mpr hm)
    simp [h, hmod]

private def evensCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m + 1, x, acc => evensCount m (cStep x) (if x % 2 == 0 then acc + 1 else acc)

private lemma evensCount_eq (m x acc : ℕ) :
    evensCount m x acc = acc + ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card := by
  induction m generalizing x acc with
  | zero => simp [evensCount]
  | succ m ih =>
    rw [evensCount, ih, cStep_eq]
    have hsplit : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
        (if x % 2 = 0 then 1 else 0) +
        ((Finset.range m).filter (fun i => collatzStep^[i] (collatzStep x) % 2 = 0)).card := by
      have hsub : (Finset.range (m + 1)).filter (fun i => collatzStep^[i] x % 2 = 0) =
          (if x % 2 = 0 then {0} else ∅) ∪
          ((Finset.range m).filter (fun i => collatzStep^[i] (collatzStep x) % 2 = 0)).image Nat.succ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Function.iterate_zero_apply, Nat.succ_pos, true_and, Nat.succ_ne_zero, and_false,
            exists_false, or_false]
          split_ifs with h0
          · simp [h0]
          · simp [h0]
        | succ k =>
          have hnot0 : k + 1 ∉ (if x % 2 = 0 then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [hnot0, false_or, Function.iterate_succ_apply, Nat.succ_lt_succ_iff,
            Nat.succ_inj, exists_eq_right]
      have hdisj : Disjoint (if x % 2 = 0 then ({0} : Finset ℕ) else ∅)
          (((Finset.range m).filter (fun i => collatzStep^[i] (collatzStep x) % 2 = 0)).image Nat.succ) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
        split_ifs at ha <;> simp at ha
      rw [hsub, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Nat.succ_injective]
      split_ifs <;> simp
    rw [hsplit]
    by_cases h0 : x % 2 = 0
    · simp [h0]; omega
    · simp [h0]

private def maskVal : ℕ :=
  0x6040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276045654460452164404525504045204340454057d5c5d6450585cc5e88451f138dc5de4fb4c5df4d87c5cfccd1c5dd55ad459e47a6c5c6d44b85dedfcdc5df578dc5de4fb4c5df4587c5cec4e1c5d4553e049ac7f7c5d6d54f85dedfcdc5df558dc5de45b4c5d44d07058fccf1c5dd55bf459ec7f7c5d6d54f85decdc5c5dd478545864e3085df4d87c5cfccf1c5dd559f459ec0494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580019a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bbeaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f9011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111

private def remList : List ℕ := [91, 103, 111, 127, 155]

private def witness : ℕ → ℕ
  | 5211 => 32
  | 5223 => 32
  | 5247 => 32
  | 5479 => 52
  | 5503 => 70
  | 5991 => 42
  | 6015 => 34
  | 6235 => 32
  | 6271 => 39
  | 6811 => 70
  | 7039 => 39
  | 7279 => 125
  | 7323 => 44
  | 7527 => 120
  | 7579 => 44
  | 7807 => 34
  | 8283 => 32
  | 8295 => 60
  | 8319 => 32
  | 8859 => 42
  | 9063 => 32
  | 9307 => 37
  | 9343 => 32
  | 9831 => 68
  | 9855 => 52
  | 10087 => 171
  | 10111 => 34
  | 10351 => 47
  | _ => 0

private def checkOne (n : ℕ) : Bool :=
  if !(decide (5200 < n) && decide (n ≤ 10400)) then true
  else if !(Nat.testBit maskVal (1024 * remList.idxOf (n % 256) + n % 262144 / 256)) then true
  else if n % 3 == 2 then true
  else
    let m := witness n
    decide (1 ≤ m) && decide (27 * m ≤ 44 * evensCount m n 0)

private theorem checkAll :
    ((List.range 21).all fun dq => remList.all fun r => checkOne (256 * (20 + dq) + r)) = true := by
  decide +kernel

theorem solve :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hrem hbit hmod3
  have hrem' : n % 256 ∈ remList := hrem
  have hbit' : Nat.testBit maskVal (1024 * remList.idxOf (n % 256) + n % 262144 / 256) = true := hbit
  have hdq : n / 256 - 20 ∈ List.range 21 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp checkAll (n / 256 - 20) hdq
  have h2 := List.all_eq_true.mp h1 (n % 256) hrem'
  have heq : 256 * (20 + (n / 256 - 20)) + n % 256 = n := by omega
  rw [heq] at h2
  unfold checkOne at h2
  have hcond1 : (decide (5200 < n) && decide (n ≤ 10400)) = true := by
    simp [hlo, hhi]
  have hcond3 : (n % 3 == 2) = false := by
    simp [hmod3]
  rw [hcond1, hbit', hcond3] at h2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨witness n, h2.1, ?_⟩
  have hev := evensCount_eq (witness n) n 0
  rw [Nat.zero_add] at hev
  rw [← hev]
  exact h2.2

end OMA.Collatz10400

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Collatz10400.solve
