import OMAStatements.S_oeis_a259533_c2
import Mathlib

/-
Proof of the completing edition oeis-a259533-c2. Part (2) is the parent's proof (from the upstream
default branch), copied with credit into the namespace Parent259533 below; only the namespace it
opens is changed. Part (1) is new: the surjections Fin n → Fin j number j! S(n, j) (sur_eq, by
splitting off the last element: either the rest is still onto, or it misses exactly the last
element's value and is then a surjection onto the other j - 1 values), and the bar data e number
coeffG j (card_bars).
-/

namespace Parent259533
open OMA.S_oeis_a259533_c2 Nat Finset

lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

lemma Q k : ∀ n j, stirling2 n j * j ! =
    ∑ i ∈ range (j + 1), (-1 : ZMod k) ^ (i + j) * choose j i * i ^ n
  | n, 0 => by cases n <;> simp!
  | 0, j + 1 => by simpa! using sub_pow (1 : ZMod k) 1 (j + 1)
  | n + 1, j + 1 => by
    have g := Q k n (j + 1)
    simp! at *
    rw [add_mul, mul_assoc, g, mul_left_comm, Q]
    simp [sum_range_succ _ (j + 1), mul_add, mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    congr! 2 with i
    have := congr(($(choose_mul_succ_eq j i) : ZMod k))
    simp_all [le_of_lt]
    grind
    ring

theorem periodic : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k] := fun k u => ⟨k, fun n v => by
  have := P n k _ v dvd_rfl
  simp_all [← ZMod.natCast_eq_natCast_iff, a, Q]
  apply eventually_constant_sum
  intro j _
  cases @dvd_factorial k j u (by lia)
  simp_all [← Q]
  lia⟩

end Parent259533

namespace Count259533

open Finset OMA.S_oeis_a259533_c2

/-- The number of surjections `Fin n → Fin j`. -/
def sur (n j : ℕ) : ℕ := (univ.filter fun σ : Fin n → Fin j => Function.Surjective σ).card

/-- `G` hits every value except `c`, and misses `c`. -/
def Miss {n k : ℕ} (c : Fin (k + 1)) (G : Fin n → Fin (k + 1)) : Prop :=
  (∀ i, G i ≠ c) ∧ ∀ b, b ≠ c → ∃ i, G i = b

open Classical in
lemma card_miss (n k : ℕ) (c : Fin (k + 1)) :
    (univ.filter fun G : Fin n → Fin (k + 1) => Miss c G).card = sur n k := by
  classical
  have hinj : Function.Injective fun τ : Fin n → Fin k => c.succAbove ∘ τ :=
    fun τ₁ τ₂ h => funext fun i => Fin.succAbove_right_injective (congrFun h i)
  rw [sur, ← card_image_of_injective _ hinj]
  apply congrArg Finset.card
  ext G
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => Classical.choose (Fin.exists_succAbove_eq (h1 i)), ?_, ?_⟩
    · intro b
      obtain ⟨i, hi⟩ := h2 (c.succAbove b) (Fin.succAbove_ne c b)
      refine ⟨i, Fin.succAbove_right_injective (p := c) ?_⟩
      rw [Classical.choose_spec (Fin.exists_succAbove_eq (h1 i)), hi]
    · funext i
      exact Classical.choose_spec (Fin.exists_succAbove_eq (h1 i))
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨fun i => Fin.succAbove_ne c (τ i), fun b hb => ?_⟩
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨i, hi⟩ := hτ z
    exact ⟨i, by simp [hi, hz]⟩

lemma surj_snoc {n k : ℕ} (G : Fin n → Fin (k + 1)) (c : Fin (k + 1)) :
    Function.Surjective (Fin.snoc G c : Fin (n + 1) → Fin (k + 1)) ↔
      Function.Surjective G ∨ Miss c G := by
  constructor
  · intro h
    by_cases hc : ∃ i, G i = c
    · left
      intro b
      obtain ⟨i, hi⟩ := h b
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last] at hi; subst hi; exact hc
      | cast i => rw [Fin.snoc_castSucc] at hi; exact ⟨i, hi⟩
    · right
      push_neg at hc
      refine ⟨hc, fun b hb => ?_⟩
      obtain ⟨i, hi⟩ := h b
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last] at hi; exact absurd hi.symm hb
      | cast i => rw [Fin.snoc_castSucc] at hi; exact ⟨i, hi⟩
  · rintro (h | ⟨-, h⟩) b
    · obtain ⟨i, hi⟩ := h b
      exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
    · by_cases hb : b = c
      · exact ⟨Fin.last n, by rw [Fin.snoc_last]; exact hb.symm⟩
      · obtain ⟨i, hi⟩ := h b hb
        exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩

lemma not_both {n k : ℕ} (G : Fin n → Fin (k + 1)) (c : Fin (k + 1)) :
    ¬ (Function.Surjective G ∧ Miss c G) := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨i, hi⟩ := h1 c
  exact h2 i hi

lemma sur_succ (n k : ℕ) : sur (n + 1) (k + 1) = (k + 1) * (sur n (k + 1) + sur n k) := by
  classical
  have e : ∀ c : Fin (k + 1),
      (∑ G : Fin n → Fin (k + 1),
        if Function.Surjective (Fin.snoc G c : Fin (n + 1) → Fin (k + 1)) then 1 else 0) =
        sur n (k + 1) + sur n k := by
    intro c
    rw [← card_miss n k c, sur, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    have hnb := not_both G c
    by_cases h1 : Function.Surjective G
    · have h2 : ¬ Miss c G := fun h => hnb ⟨h1, h⟩
      rw [if_pos ((surj_snoc G c).mpr (Or.inl h1)), if_pos h1, if_neg h2]
    · by_cases h2 : Miss c G
      · rw [if_pos ((surj_snoc G c).mpr (Or.inr h2)), if_neg h1, if_pos h2]
      · have h3 : ¬ Function.Surjective (Fin.snoc G c : Fin (n + 1) → Fin (k + 1)) := by
          rw [surj_snoc]; tauto
        rw [if_neg h3, if_neg h1, if_neg h2]
  rw [sur, card_filter, ← (Fin.snocEquiv (fun _ => Fin (k + 1))).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (c : Fin (k + 1)) (G : Fin n → Fin (k + 1)),
      (Fin.snocEquiv (fun _ => Fin (k + 1))) (c, G) = Fin.snoc G c := fun _ _ => rfl
  simp only [hs, e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma sur_zero_zero : sur 0 0 = 1 := by
  rw [sur]
  have : (univ.filter fun σ : Fin 0 → Fin 0 => Function.Surjective σ) = univ := by
    ext σ; simp only [mem_filter, mem_univ, true_and, iff_true]
    intro b; exact b.elim0
  rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

lemma sur_zero_succ (k : ℕ) : sur 0 (k + 1) = 0 := by
  rw [sur, card_eq_zero, filter_eq_empty_iff]
  intro σ _ h
  obtain ⟨i, -⟩ := h 0
  exact i.elim0

lemma sur_succ_zero (n : ℕ) : sur (n + 1) 0 = 0 := by
  rw [sur, card_eq_zero, filter_eq_empty_iff]
  intro σ _ _
  exact (σ 0).elim0

lemma sur_eq (n : ℕ) : ∀ j, sur n j = stirling2 n j * j.factorial := by
  induction n with
  | zero =>
    intro j
    rcases j with _ | k
    · rw [sur_zero_zero]; rfl
    · rw [sur_zero_succ]; simp [stirling2]
  | succ n ih =>
    intro j
    rcases j with _ | k
    · rw [sur_succ_zero]; simp [stirling2]
    · rw [sur_succ, ih, ih, stirling2, Nat.factorial_succ]
      ring

lemma card_bars (j : ℕ) :
    (univ.filter fun e : Fin 3 → Fin 2 => ∑ i, (e i : ℕ) ≤ j).card = coeffG j := by
  rcases j with _ | _ | _ | j
  · decide
  · decide
  · decide
  · have : (univ.filter fun e : Fin 3 → Fin 2 => ∑ i, (e i : ℕ) ≤ j + 3) = univ := by
      ext e
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have h := fun i => (e i).isLt
      simp only [Fin.sum_univ_three]
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl

theorem count_eq (n : ℕ) : count n = a n := by
  classical
  unfold count a
  refine sum_congr rfl fun j _ => ?_
  rw [← univ_product_univ, filter_product (p := fun σ : Fin n → Fin j => Function.Surjective σ)
    (q := fun e : Fin 3 → Fin 2 => ∑ i, (e i : ℕ) ≤ j), card_product, card_bars, ← sur, sur_eq]

end Count259533

theorem OMA.solution : type_of% @OMA.S_oeis_a259533_c2.main :=
  ⟨Count259533.count_eq, Parent259533.periodic⟩
