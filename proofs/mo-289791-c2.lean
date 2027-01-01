import OMAStatements.S_mo_289791_c2
import Mathlib

namespace PropB289791

open OMA.S_mo_289791_c2

theorem partA (k : ℕ) (hk : 1 ≤ k) :
    Forces ((Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k) := by
  intro c
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * k - 1)))) (fun x => c x = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  by_cases h : k ≤ (Finset.univ.filter (fun x => c x = true)).card
  · obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq h
    refine ⟨A, ?_, true, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hAc⟩
    · intro x hx
      have := hAs hx
      simpa using this
  · have h2 : k ≤ (Finset.univ.filter (fun x => ¬ c x = true)).card := by omega
    obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq h2
    refine ⟨A, ?_, false, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hAc⟩
    · intro x hx
      have := hAs hx
      simpa using this

theorem partB (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : n < 2 * k - 1) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, A.card = k) : ¬ Forces F := by
  intro hf
  obtain ⟨A, hA, b, hb⟩ := hf (fun x => decide (x.val < k - 1))
  have hAk := hF A hA
  cases b with
  | true =>
    have : A.card ≤ (Finset.range (k - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin n => x.val)
      · intro a ha
        have := hb a ha
        simp only [decide_eq_true_eq] at this
        simpa using this
      · intro a _ b _ hab
        exact Fin.ext hab
    simp at this
    omega
  | false =>
    have : A.card ≤ (Finset.Ico (k - 1) n).card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin n => x.val)
      · intro a ha
        have := hb a ha
        simp only [decide_eq_false_iff_not, not_lt] at this
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨this, a.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext hab
    simp at this
    omega

open Classical in
theorem monoCount (n : ℕ) (A : Finset (Fin n)) :
    (Finset.univ.filter (fun c : Fin n → Bool => Mono c A)).card ≤ 2 * 2 ^ (n - A.card) := by
  classical
  let t : Bool → Fin n → Finset Bool := fun b x => if x ∈ A then {b} else Finset.univ
  have hsub : Finset.univ.filter (fun c : Fin n → Bool => Mono c A) ⊆
      Fintype.piFinset (t true) ∪ Fintype.piFinset (t false) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨b, hb⟩ := hc
    rw [Finset.mem_union]
    have key : ∀ b' : Bool, b = b' → c ∈ Fintype.piFinset (t b') := by
      intro b' hbb
      rw [Fintype.mem_piFinset]
      intro x
      by_cases hx : x ∈ A
      · simp only [t, hx, if_true, Finset.mem_singleton]
        rw [← hbb]; exact hb x hx
      · simp [t, hx]
    cases b
    · exact Or.inr (key false rfl)
    · exact Or.inl (key true rfl)
  have hcard : ∀ b : Bool, (Fintype.piFinset (t b)).card = 2 ^ (n - A.card) := by
    intro b
    rw [Fintype.card_piFinset]
    have : ∀ x : Fin n, (t b x).card = if x ∈ A then 1 else 2 := by
      intro x
      by_cases hx : x ∈ A <;> simp [t, hx]
    rw [Finset.prod_congr rfl (fun x _ => this x), Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hc : (Finset.univ.filter (fun x => x ∉ A)) = Aᶜ := by
      ext x; simp
    rw [hc, Finset.card_compl, Fintype.card_fin]
  calc (Finset.univ.filter (fun c : Fin n → Bool => Mono c A)).card
      ≤ (Fintype.piFinset (t true) ∪ Fintype.piFinset (t false)).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset (t true)).card + (Fintype.piFinset (t false)).card := Finset.card_union_le _ _
    _ = 2 * 2 ^ (n - A.card) := by rw [hcard, hcard]; ring

open Classical in
theorem partC (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, A.card = k) (hf : Forces F) : 2 ^ (k - 1) ≤ F.card := by
  classical
  obtain ⟨A0, hA0, -⟩ := hf (fun _ => true)
  have hkn : k ≤ n := by
    have := Finset.card_le_univ A0
    rw [Fintype.card_fin] at this
    rw [← hF A0 hA0]; exact this
  have hcov : (Finset.univ : Finset (Fin n → Bool)) ⊆
      F.biUnion (fun A => Finset.univ.filter (fun c : Fin n → Bool => Mono c A)) := by
    intro c _
    obtain ⟨A, hA, hm⟩ := hf c
    rw [Finset.mem_biUnion]
    exact ⟨A, hA, by simp [hm]⟩
  have h1 : 2 ^ n ≤ F.card * (2 * 2 ^ (n - k)) := by
    have e : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := e.symm
      _ ≤ (F.biUnion (fun A => Finset.univ.filter (fun c : Fin n → Bool => Mono c A))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ A ∈ F, (Finset.univ.filter (fun c : Fin n → Bool => Mono c A)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ F, 2 * 2 ^ (n - k) := by
          apply Finset.sum_le_sum
          intro A hA
          have := monoCount n A
          rwa [hF A hA] at this
      _ = F.card * (2 * 2 ^ (n - k)) := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : 2 ^ n = 2 ^ (k - 1) * (2 * 2 ^ (n - k)) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add]
    congr 1
    omega
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

end PropB289791

theorem OMA.solution : type_of% @OMA.S_mo_289791_c2.main := by
  intro k hk
  exact ⟨PropB289791.partA k hk, fun n hn F hF => PropB289791.partB k hk n hn F hF,
    fun n F hF hf => PropB289791.partC k hk n F hF hf⟩
