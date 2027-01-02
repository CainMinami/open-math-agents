import OMAStatements.S_mo_427145_c2
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_427145_c2

theorem large_iff {α : Type} (S : Set α) : Large S ↔ S.Infinite := by
  constructor
  · intro h hf
    obtain ⟨x, hx, hn⟩ := h hf.toFinset.toList
    exact hn (by simpa using hx)
  · intro h l
    by_contra hc
    push_neg at hc
    exact h ((List.finite_toSet l).subset hc)

theorem hasSize_finset {α : Type} : ∀ (n : ℕ) (T : Set α), HasSize n T →
    ∃ s : Finset α, s.card = n ∧ (s : Set α) = T := by
  classical
  intro n
  induction n with
  | zero =>
    intro T h
    have h' : T = ∅ := h
    exact ⟨∅, rfl, by simp [h']⟩
  | succ n ih =>
    intro T h
    obtain ⟨x, U, hU, hx, rfl⟩ := h
    obtain ⟨s, hs, rfl⟩ := ih U hU
    refine ⟨insert x s, ?_, by simp⟩
    rw [Finset.card_insert_of_notMem (by simpa using hx), hs]

theorem ramsey {α : Type} {μ : ℕ} : ∀ (r : ℕ) (S : Set α), S.Infinite →
    ∀ c : Finset α → Fin μ, ∃ (H : Set α) (i : Fin μ), H ⊆ S ∧ H.Infinite ∧
      ∀ t : Finset α, t.card = r → (t : Set α) ⊆ H → c t = i := by
  classical
  intro r
  induction r with
  | zero =>
    intro S hS c
    refine ⟨S, c ∅, subset_rfl, hS, ?_⟩
    intro t ht _
    rw [Finset.card_eq_zero.mp ht]
  | succ r ih =>
    intro S hS c
    have step : ∀ A : {A : Set α // A.Infinite}, ∃ (a : α) (B : {A : Set α // A.Infinite})
        (i : Fin μ), a ∈ A.1 ∧ B.1 ⊆ A.1 ∧ a ∉ B.1 ∧
        ∀ t : Finset α, t.card = r → (t : Set α) ⊆ B.1 → c (insert a t) = i := by
      rintro ⟨A, hA⟩
      obtain ⟨a, ha⟩ := hA.nonempty
      obtain ⟨B, i, hB, hBi, hc⟩ := ih (A \ {a}) (hA.diff (Set.finite_singleton a))
        (fun t => c (insert a t))
      exact ⟨a, ⟨B, hBi⟩, i, ha, fun x hx => (hB hx).1, fun h => (hB h).2 rfl, hc⟩
    choose a B i haA hBA haB hc using step
    let A : ℕ → {A : Set α // A.Infinite} := fun n => B^[n] ⟨S, hS⟩
    have hA1 : ∀ n, A (n+1) = B (A n) := fun n => Function.iterate_succ_apply' B n _
    have hanti : Antitone (fun n => (A n).1) := by
      apply antitone_nat_of_succ_le
      intro n
      change (A (n+1)).1 ⊆ (A n).1
      rw [hA1]
      exact hBA _
    have hmem : ∀ n, a (A n) ∈ (A n).1 := fun n => haA _
    have hnot : ∀ m n, m < n → a (A m) ≠ a (A n) := by
      intro m n hmn he
      have h1 : a (A n) ∈ (A (m+1)).1 := hanti (Nat.succ_le_of_lt hmn) (hmem n)
      rw [hA1, ← he] at h1
      exact haB _ h1
    have hinj : Function.Injective (fun n => a (A n)) := by
      intro m n h
      rcases lt_trichotomy m n with h1 | h1 | h1
      · exact absurd h (hnot _ _ h1)
      · exact h1
      · exact absurd h.symm (hnot _ _ h1)
    obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber (fun n => i (A n))
    have hj' := Set.infinite_coe_iff.mp hj
    refine ⟨(fun n => a (A n)) '' ((fun n => i (A n)) ⁻¹' {j}), j, ?_,
      hj'.image hinj.injOn, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact hanti (Nat.zero_le n) (hmem n)
    · intro t ht hsub
      have hne : t.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hex : ∃ n, a (A n) ∈ t ∧ i (A n) = j := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨n, hn, rfl⟩ := hsub hx
        exact ⟨n, hx, hn⟩
      obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
      have hmin : ∀ n, a (A n) ∈ t ∧ i (A n) = j → Nat.find hex ≤ n :=
        fun n hn => Nat.find_min' hex hn
      generalize Nat.find hex = m at hm1 hm2 hmin
      have key := hc (A m) (t.erase (a (A m)))
        (by rw [Finset.card_erase_of_mem hm1, ht]; rfl) (by
          intro x hx
          have hx' := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
          obtain ⟨n, hn, rfl⟩ := hsub hx'.2
          have h1 := hmin n ⟨hx'.2, hn⟩
          have h2 : n ≠ m := by
            rintro rfl
            exact hx'.1 rfl
          have h3 : m + 1 ≤ n := by omega
          have h4 := hanti h3 (hmem n)
          rw [← hA1]
          exact h4)
      rw [Finset.insert_erase hm1] at key
      rw [key, hm2]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_427145_c2.main := by
  classical
  intro _ _ α S hS r μ _ hμ c
  obtain ⟨H, i, hHS, hH, hc⟩ := OMA_Helpers.ramsey r S ((OMA_Helpers.large_iff S).mp hS)
    (fun t => if h : OMA.S_mo_427145_c2.HasSize r (t : Set α) then c ⟨t, h⟩ else ⟨0, hμ⟩)
  refine ⟨H, i, hHS, (OMA_Helpers.large_iff H).mpr hH, ?_⟩
  rintro ⟨T, hT⟩ hTH
  obtain ⟨s, hs, rfl⟩ := OMA_Helpers.hasSize_finset r T hT
  have := hc s hs hTH
  simpa [hT] using this
