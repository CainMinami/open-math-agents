import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
A finite check: n ≤ 16000. Under the mod 256, mod 3 and bitmask conditions
only 33 integers n in (8000, 16000] remain, and for each of them the explicit
index m below gives 27*m ≤ 44*(number of even terms of the trajectory prefix).
-/

namespace Aux

open CollatzConjecture

set_option maxRecDepth 20000 in
theorem enum_aux : ∀ z : Fin 8000,
    let n := 8001 + z.val
    n % 256 ∈ ([27, 31, 47, 63, 71] : List ℕ) →
    Nat.testBit 0x22102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b820229231a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b22831a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b2283022102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b8202292320226044254420052164404525704045246340456440604420560045015360416027604565446045216440452550404520434045405060402017004541536041602760456544604520444045007040402423004564506044205700454151604160254045644040440160004125304045246340456450604420450045414240414054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d0115910181108158011eaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f99a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bb (1024 * ([27, 31, 47, 63, 71] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    n = 8223 ∨ n = 8239 ∨ n = 8475 ∨ n = 8511 ∨ n = 8751 ∨ n = 9031 ∨ n = 9243 ∨ n = 9247 ∨ n = 9499 ∨ n = 9535 ∨ n = 9775 ∨ n = 10011 ∨ n = 10303 ∨ n = 10311 ∨ n = 11071 ∨ n = 11295 ∨ n = 11547 ∨ n = 11583 ∨ n = 11803 ∨ n = 12315 ∨ n = 12607 ∨ n = 12847 ∨ n = 13083 ∨ n = 14107 ∨ n = 14367 ∨ n = 14619 ∨ n = 14655 ∨ n = 15135 ∨ n = 15387 ∨ n = 15391 ∨ n = 15663 ∨ n = 15679 ∨ n = 15903 := by
  decide +kernel

theorem c8223 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 8223 % 2 = 0)).card :=
  ⟨42, by decide, by decide +kernel⟩
theorem c8239 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 8239 % 2 = 0)).card :=
  ⟨39, by decide, by decide +kernel⟩
theorem c8475 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 8475 % 2 = 0)).card :=
  ⟨42, by decide, by decide +kernel⟩
theorem c8511 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 8511 % 2 = 0)).card :=
  ⟨44, by decide, by decide +kernel⟩
theorem c8751 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 8751 % 2 = 0)).card :=
  ⟨32, by decide, by decide +kernel⟩
theorem c9031 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9031 % 2 = 0)).card :=
  ⟨39, by decide, by decide +kernel⟩
theorem c9243 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9243 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c9247 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9247 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c9499 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9499 % 2 = 0)).card :=
  ⟨37, by decide, by decide +kernel⟩
theorem c9535 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9535 % 2 = 0)).card :=
  ⟨37, by decide, by decide +kernel⟩
theorem c9775 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 9775 % 2 = 0)).card :=
  ⟨44, by decide, by decide +kernel⟩
theorem c10011 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 10011 % 2 = 0)).card :=
  ⟨83, by decide, by decide +kernel⟩
theorem c10303 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 10303 % 2 = 0)).card :=
  ⟨55, by decide, by decide +kernel⟩
theorem c10311 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 10311 % 2 = 0)).card :=
  ⟨32, by decide, by decide +kernel⟩
theorem c11071 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 11071 % 2 = 0)).card :=
  ⟨44, by decide, by decide +kernel⟩
theorem c11295 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 11295 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c11547 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 11547 % 2 = 0)).card :=
  ⟨42, by decide, by decide +kernel⟩
theorem c11583 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 11583 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c11803 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 11803 % 2 = 0)).card :=
  ⟨32, by decide, by decide +kernel⟩
theorem c12315 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 12315 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c12607 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 12607 % 2 = 0)).card :=
  ⟨37, by decide, by decide +kernel⟩
theorem c12847 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 12847 % 2 = 0)).card :=
  ⟨32, by decide, by decide +kernel⟩
theorem c13083 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 13083 % 2 = 0)).card :=
  ⟨70, by decide, by decide +kernel⟩
theorem c14107 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 14107 % 2 = 0)).card :=
  ⟨70, by decide, by decide +kernel⟩
theorem c14367 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 14367 % 2 = 0)).card :=
  ⟨42, by decide, by decide +kernel⟩
theorem c14619 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 14619 % 2 = 0)).card :=
  ⟨42, by decide, by decide +kernel⟩
theorem c14655 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 14655 % 2 = 0)).card :=
  ⟨37, by decide, by decide +kernel⟩
theorem c15135 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15135 % 2 = 0)).card :=
  ⟨55, by decide, by decide +kernel⟩
theorem c15387 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15387 % 2 = 0)).card :=
  ⟨57, by decide, by decide +kernel⟩
theorem c15391 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15391 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c15663 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15663 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c15679 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15679 % 2 = 0)).card :=
  ⟨34, by decide, by decide +kernel⟩
theorem c15903 : ∃ m : ℕ, 1 ≤ m ∧
    27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] 15903 % 2 = 0)).card :=
  ⟨39, by decide, by decide +kernel⟩
end Aux
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hbit h3
  have h := Aux.enum_aux ⟨n - 8001, by omega⟩
  dsimp only at h
  rw [show 8001 + (n - 8001) = n by omega] at h
  have key := h hmod hbit h3
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aux.c8223
  · exact Aux.c8239
  · exact Aux.c8475
  · exact Aux.c8511
  · exact Aux.c8751
  · exact Aux.c9031
  · exact Aux.c9243
  · exact Aux.c9247
  · exact Aux.c9499
  · exact Aux.c9535
  · exact Aux.c9775
  · exact Aux.c10011
  · exact Aux.c10303
  · exact Aux.c10311
  · exact Aux.c11071
  · exact Aux.c11295
  · exact Aux.c11547
  · exact Aux.c11583
  · exact Aux.c11803
  · exact Aux.c12315
  · exact Aux.c12607
  · exact Aux.c12847
  · exact Aux.c13083
  · exact Aux.c14107
  · exact Aux.c14367
  · exact Aux.c14619
  · exact Aux.c14655
  · exact Aux.c15135
  · exact Aux.c15387
  · exact Aux.c15391
  · exact Aux.c15663
  · exact Aux.c15679
  · exact Aux.c15903
