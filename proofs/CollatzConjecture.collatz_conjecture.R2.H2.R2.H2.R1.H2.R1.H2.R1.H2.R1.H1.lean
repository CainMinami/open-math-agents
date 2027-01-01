import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
A finite check: n ≤ 5200. Under the mod 256, mod 3 and bitmask conditions
only 14 integers n in (2600, 5200] remain, and for each of them the explicit
index m below gives 27*m ≤ 44*(number of even terms of the trajectory prefix).
-/

namespace Aux

open CollatzConjecture

theorem enum_aux : ∀ z : Fin 2600,
    let n := 2601 + z.val
    n % 256 ∈ ([91, 103, 111, 127, 155] : List ℕ) →
    Nat.testBit 0x6040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276045654460452164404525504045204340454057d5c5d6450585cc5e88451f138dc5de4fb4c5df4d87c5cfccd1c5dd55ad459e47a6c5c6d44b85dedfcdc5df578dc5de4fb4c5df4587c5cec4e1c5d4553e049ac7f7c5d6d54f85dedfcdc5df558dc5de45b4c5d44d07058fccf1c5dd55bf459ec7f7c5d6d54f85decdc5c5dd478545864e3085df4d87c5cfccf1c5dd559f459ec0494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580019a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bbeaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f9011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111 (1024 * ([91, 103, 111, 127, 155] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    n = 2715 ∨ n = 2919 ∨ n = 2943 ∨ n = 3175 ∨ n = 3199 ∨ n = 3711 ∨ n = 3739 ∨ n = 3931 ∨ n = 3943 ∨ n = 3951 ∨ n = 4207 ∨ n = 4699 ∨ n = 4719 ∨ n = 4735 := by
  decide +kernel

theorem c2715 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 2715 % 2 = 0)).card :=
  ⟨97, by decide, by decide +kernel⟩

theorem c2919 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 2919 % 2 = 0)).card :=
  ⟨216, by decide, by decide +kernel⟩

theorem c2943 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 2943 % 2 = 0)).card :=
  ⟨172, by decide, by decide +kernel⟩

theorem c3175 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3175 % 2 = 0)).card :=
  ⟨198, by decide, by decide +kernel⟩

theorem c3199 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3199 % 2 = 0)).card :=
  ⟨167, by decide, by decide +kernel⟩

theorem c3711 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3711 % 2 = 0)).card :=
  ⟨237, by decide, by decide +kernel⟩

theorem c3739 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3739 % 2 = 0)).card :=
  ⟨113, by decide, by decide +kernel⟩

theorem c3931 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3931 % 2 = 0)).card :=
  ⟨82, by decide, by decide +kernel⟩

theorem c3943 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3943 % 2 = 0)).card :=
  ⟨175, by decide, by decide +kernel⟩

theorem c3951 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 3951 % 2 = 0)).card :=
  ⟨74, by decide, by decide +kernel⟩

theorem c4207 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 4207 % 2 = 0)).card :=
  ⟨108, by decide, by decide +kernel⟩

theorem c4699 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 4699 % 2 = 0)).card :=
  ⟨82, by decide, by decide +kernel⟩

theorem c4719 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 4719 % 2 = 0)).card :=
  ⟨103, by decide, by decide +kernel⟩

theorem c4735 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 4735 % 2 = 0)).card :=
  ⟨152, by decide, by decide +kernel⟩

end Aux

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hbit h3
  have h := Aux.enum_aux ⟨n - 2601, by omega⟩
  dsimp only at h
  rw [show 2601 + (n - 2601) = n by omega] at h
  have key := h hmod hbit h3
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aux.c2715
  · exact Aux.c2919
  · exact Aux.c2943
  · exact Aux.c3175
  · exact Aux.c3199
  · exact Aux.c3711
  · exact Aux.c3739
  · exact Aux.c3931
  · exact Aux.c3943
  · exact Aux.c3951
  · exact Aux.c4207
  · exact Aux.c4699
  · exact Aux.c4719
  · exact Aux.c4735

