import OMAStatements.S_oeis_a282715_c2
import Mathlib

/-!
Proof of the completing edition oeis-a282715-c2, by @pankajarm.

A word binomial coefficient is nonzero exactly when the word is a subword (Mathlib's
order-embedding description of sublists), so the nonzero columns of row `n` of P_3 are the numbers
whose base-3 digits form a subword of the digits of `n` (`V`, `S_eq`).

The recurrences are the former edition's theorem (merged proof of oeis-a282715, by @nijv), with its
method: the numbers of such columns in the residue classes mod 3 (`v`) are transformed linearly when a
digit is appended to `n` (`T`, `v_step`), hence also when `k` digits are appended (`shift`), and
complementing the appended digits reverses the residue classes.
-/

section
open Finset Matrix OMA.S_oeis_a282715_c2

/-- The columns of row `n` of P_3 with a nonzero entry. -/
def V (n : ℕ) : Finset ℕ := {a ∈ range (n + 1) | (Nat.digits 3 a).Sublist (Nat.digits 3 n)}

/-- The number of these columns in the residue class `i` mod 3. -/
def v (n : ℕ) (i : Fin 3) : ℤ := #{a ∈ V n | a % 3 = i.1}

/-- The transfer matrix of the digit `d`. -/
def T (d : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := .of fun i j => if i.1 = d ∨ i = j then 1 else 0

lemma T_mul (d p i) : (T d *ᵥ p) i = if i.1 = d then ∑ j, p j else p i := by
  split_ifs with h <;> simp [T, mulVec, dotProduct, h]

lemma ofDigits_mono {k l : List ℕ} (h : k.Sublist l) : Nat.ofDigits 3 k ≤ Nat.ofDigits 3 l := by
  induction h <;> simp [Nat.ofDigits_cons] <;> omega

lemma mem_V {a n : ℕ} : a ∈ V n ↔ (Nat.digits 3 a).Sublist (Nat.digits 3 n) := by
  rw [V, mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => by
    simpa [Nat.ofDigits_digits, Nat.lt_succ_iff] using ofDigits_mono h

lemma sum_v (n) : ∑ i, v n i = #(V n) := by
  rw [card_eq_sum_card_fiberwise (f := (· % 3)) (t := range 3) fun _ _ => by simp [Nat.mod_lt]]
  simp [v, Fin.sum_univ_three, sum_range_succ]

lemma S_eq (n) : S n = ∑ i, v n i := by
  have h (a) : P3 n a ≠ 0 ↔ (Nat.digits 3 a).Sublist (Nat.digits 3 n) := by
    rw [← List.reverse_sublist, List.sublist_iff_exists_fin_orderEmbedding_get_eq,
      ← Nat.pos_iff_ne_zero]
    exact Finite.card_pos_iff.trans
      ⟨fun ⟨⟨f, hf, h⟩⟩ => ⟨.ofStrictMono f hf, h⟩, fun ⟨f, h⟩ => ⟨⟨f, f.strictMono, h⟩⟩⟩
  simp only [sum_v, S, h, V]

lemma v_step {x m d : ℕ} (hd : d < 3) (hx : x = 3 * m + d) : v x = T d *ᵥ v m := by
  subst hx
  have key (a) : a ∈ V (3 * m + d) ↔ (if a % 3 = d then a / 3 else a) ∈ V m := by
    simp only [mem_V]
    rcases Nat.eq_zero_or_pos (3 * m + d) with h | h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ d = 0 := by omega
      simp only [mul_zero, add_zero, Nat.digits_zero, List.sublist_nil,
        Nat.digits_eq_nil_iff_eq_zero]
      split <;> omega
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have e := Nat.digits_def' (by norm_num : 1 < 3) ha
    rw [add_comm, Nat.digits_add 3 (by norm_num) d m hd (by omega)]
    split_ifs with hc
    · simp [e, hc]
    · simp [e, hc, List.sublist_cons_iff]
  funext i
  rw [T_mul, sum_v]
  split_ifs with hi
  · rw [v, show {a ∈ V (3 * m + d) | a % 3 = i.1} = (V m).image (3 * · + d) from ?_,
      card_image_of_injective _ fun _ _ h => by omega]
    ext a
    rw [mem_filter, mem_image, key, hi]
    constructor
    · rintro ⟨h, hc⟩
      rw [if_pos hc] at h
      exact ⟨_, h, by omega⟩
    · rintro ⟨b, h, rfl⟩
      have e : (3 * b + d) % 3 = d := by omega
      rw [if_pos e, show (3 * b + d) / 3 = b by omega]
      exact ⟨h, e⟩
  · rw [v, v, show {a ∈ V (3 * m + d) | a % 3 = i.1} = {a ∈ V m | a % 3 = i.1} from ?_]
    ext a
    simp only [mem_filter, key]
    exact and_congr_left fun h => by rw [if_neg (h ▸ hi)]

lemma shift : ∀ k r, r < 3 ^ k → ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∀ m, v (m * 3 ^ k + r) = M *ᵥ v m ∧
    v (m * 3 ^ k + (3 ^ k - 1 - r)) = M.submatrix Fin.revPerm Fin.revPerm *ᵥ v m
  | 0, r, h => ⟨1, fun m => by
      obtain rfl : r = 0 := by simpa using h
      simp [submatrix_one _ Fin.revPerm.injective]⟩
  | k + 1, r, h => by
    rw [pow_succ] at h ⊢
    obtain ⟨M, hM⟩ := shift k (r / 3) (by omega)
    have hd : r % 3 < 3 := by omega
    refine ⟨T (r % 3) * M, fun m => ⟨?_, ?_⟩⟩
    · rw [← mulVec_mulVec, ← (hM m).1]
      exact v_step hd (by rw [← mul_assoc]; omega)
    · rw [← submatrix_mul_equiv _ _ _ Fin.revPerm, ← mulVec_mulVec, ← (hM m).2,
        (by decide : ∀ d < 3, (T d).submatrix Fin.revPerm Fin.revPerm = T (2 - d)) _ hd]
      exact v_step (by omega) (by rw [← mul_assoc]; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a282715_c2.main := by
  refine ⟨?_, fun n => ?_, fun k r hr => ?_, fun k r hr => ?_⟩
  · simp only [S_eq]
    decide
  · have g : ∀ d < 3, v (3 * n + d) = T d *ᵥ v n := fun d hd => v_step hd rfl
    have h : ∀ j < 9, v (9 * n + j) = T (j % 3) *ᵥ T (j / 3) *ᵥ v n := fun j hj => by
      rw [← g (j / 3) (by omega)]
      exact v_step (by omega) (by omega)
    have g0 : v (3 * n) = T 0 *ᵥ v n := g 0 (by omega)
    have h0 : v (9 * n) = T 0 *ᵥ T 0 *ᵥ v n := h 0 (by omega)
    simp (disch := omega) [S_eq, g, h, g0, h0, T_mul, Fin.sum_univ_three]
    omega
  · obtain ⟨M, hM⟩ := shift k r hr
    have h : ∀ m, S (m * 3 ^ k + r) = (1 ᵥ* M) ⬝ᵥ v m := fun m => by
      rw [S_eq, (hM m).1, ← one_dotProduct, dotProduct_mulVec]
    have h0 : S r = (1 ᵥ* M) ⬝ᵥ v 0 := by simpa using h 0
    have h1 : S (3 ^ k + r) = (1 ᵥ* M) ⬝ᵥ v 1 := by simpa using h 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [h, h0, h1, Int.two_mul, ← dotProduct_add, ← dotProduct_sub] <;>
      congr 1 <;> decide
  · obtain ⟨M, hM⟩ := shift k r hr
    rw [S_eq, S_eq, (hM 2).1, (hM 2).2, submatrix_mulVec_equiv,
      show v 2 ∘ Fin.revPerm.symm = v 2 by decide]
    exact (Equiv.sum_comp Fin.revPerm _).symm

end
