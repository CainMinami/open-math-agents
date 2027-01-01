import OMAStatements.S_mo_495205_c2
import Mathlib

namespace MO495205

open OMA.S_mo_495205_c2

variable (K : Type) [Field K] {n : ℕ}

lemma toE_eq (v : Fin n → ℤ) : toE K v = ((Int.castAddHom K).compLeft (Fin n)) v := rfl

lemma span_top (v : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Submodule.span K (Set.range fun k => toE K (v k)) = ⊤ := by
  have h : ∀ w : Fin n → ℤ, toE K w ∈ Submodule.span K (Set.range fun k => toE K (v k)) := by
    intro w
    rw [← v.sum_repr w, toE_eq, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_zsmul, ← toE_eq]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _
  rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have e : Pi.basisFun K (Fin n) k = toE K (Pi.single k 1) := by
    ext i
    by_cases hi : i = k
    · subst hi; simp [toE]
    · simp [toE, hi]
  rw [e]
  exact h (Pi.single k 1)

lemma li (v : Module.Basis (Fin n) ℤ (Fin n → ℤ)) : LinearIndependent K (fun k => toE K (v k)) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (span_top K v).ge (by simp)

lemma cone (v : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (j : Fin n) (i : ℤ) :
    Submodule.span K (Set.range fun k : {k : Fin n // i ≤ v.coord k (v j)} => toE K (v k.1)) =
        tan K (v j) i := by
  have hc : ∀ k, v.coord k (v j) = if j = k then 1 else 0 := by
    intro k; simp [Module.Basis.coord_apply, Finsupp.single_apply]
  unfold tan
  split_ifs with h0 h1
  · rw [eq_top_iff, ← span_top K v]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨k, ?_⟩, rfl⟩
    rw [hc]; split_ifs <;> omega
  · congr 1
    ext w
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      rw [hc] at hk
      split_ifs at hk with hjk
      · subst hjk; rfl
      · omega
    · rintro rfl
      exact ⟨⟨j, by rw [hc]; simp [h1]⟩, rfl⟩
  · rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    rw [hc] at hk
    split_ifs at hk <;> omega

lemma global (hn : 2 ≤ n) (b : Module.Basis (Fin n) K (Fin n → K))
    (h : ∀ ρ : Option (Fin n), ∃ S : Set (Fin n), tan K (ray n ρ) 1 = Submodule.span K (b '' S)) : False := by
  have hne : ∀ ρ, toE K (ray n ρ) ≠ 0 := by
    intro ρ h0
    cases ρ with
    | none => simpa [toE, ray] using congrFun h0 ⟨0, by omega⟩
    | some j => simpa [toE, ray] using congrFun h0 j
  have hk : ∀ ρ, ∃ k : Fin n, ∃ c : K, c ≠ 0 ∧ c • toE K (ray n ρ) = b k := by
    intro ρ
    obtain ⟨S, hS⟩ := h ρ
    have ht : tan K (ray n ρ) 1 = Submodule.span K {toE K (ray n ρ)} := by simp [tan]
    rw [ht] at hS
    have hSn : S.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he] at hS
      simp [hne ρ] at hS
    obtain ⟨k, hkS⟩ := hSn
    have : b k ∈ Submodule.span K {toE K (ray n ρ)} := by
      rw [hS]; exact Submodule.subset_span ⟨k, hkS, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    refine ⟨k, c, ?_, hc⟩
    rintro rfl
    exact b.ne_zero k (by rw [← hc, zero_smul])
  choose k c hc hcb using hk
  have hinj : Function.Injective k := by
    intro ρ σ hρσ
    have e : c ρ • toE K (ray n ρ) = c σ • toE K (ray n σ) := by rw [hcb, hcb, hρσ]
    have other : ∀ j : Fin n, ∃ l, l ≠ j := by
      intro j
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne j
    cases ρ with
    | none =>
      cases σ with
      | none => rfl
      | some j =>
        obtain ⟨l, hl⟩ := other j
        have := congrFun e l
        simp [toE, ray, hl, hc] at this
    | some i =>
      cases σ with
      | none =>
        obtain ⟨l, hl⟩ := other i
        have := congrFun e l
        simp [toE, ray, hl, hc] at this
      | some j =>
        by_contra hij
        have hij' : i ≠ j := fun h => hij (by rw [h])
        have := congrFun e i
        simp [toE, ray, hij', hc] at this
  have := Fintype.card_le_of_injective k hinj
  simp at this

end MO495205

theorem OMA.solution : type_of% @OMA.S_mo_495205_c2.main := by
  intro K _ n
  refine ⟨fun v j i => ⟨?_, MO495205.cone K v j i⟩, fun hn ⟨b, hb⟩ => MO495205.global K hn b hb⟩
  exact (MO495205.li K v).comp _ Subtype.val_injective
