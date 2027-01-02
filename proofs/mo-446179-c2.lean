import OMAStatements.S_mo_446179_c2
import Mathlib

namespace W446179
open OMA.S_mo_446179_c2 LieAlgebra

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

/-- the centralizer of an ideal, as an ideal -/
def cent (N : LieIdeal K L) : LieIdeal K L where
  carrier := {x | ∀ n ∈ N, ⁅x, n⁆ = 0}
  add_mem' := fun {a b} ha hb n hn => by rw [add_lie, ha n hn, hb n hn, add_zero]
  zero_mem' := fun n _ => zero_lie n
  smul_mem' := fun c x hx n hn => by rw [smul_lie, hx n hn, smul_zero]
  lie_mem := fun {x m} hm n hn => by
    have h1 := hm n hn
    have h2 := hm _ (lie_mem_right K L N x n hn)
    change ⁅⁅x, m⁆, n⁆ = 0
    rw [lie_lie, h1, h2, lie_zero, sub_zero]

lemma nil {N A : LieIdeal K L} (h1 : ∀ x ∈ A, ∀ n ∈ N, ⁅x, n⁆ = 0) (h2 : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ N) :
    LieRing.IsNilpotent A := by
  refine LieModule.IsNilpotent.mk (R := K) (k := 2) A ?_
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, eq_bot_iff]
  have hm : ∀ m ∈ ⁅(⊤ : LieIdeal K A), (⊤ : LieSubmodule K A A)⁆, (m : L) ∈ N := by
    have : ⁅(⊤ : LieIdeal K A), (⊤ : LieSubmodule K A A)⁆ ≤ N.comap A.incl := by
      rw [LieSubmodule.lie_le_iff]
      intro x _ y _
      rw [LieIdeal.mem_comap]
      exact h2 x x.2 y y.2
    intro m hm
    exact this hm
  rw [LieSubmodule.lie_le_iff]
  intro x _ m h
  rw [LieSubmodule.mem_bot]
  ext
  exact h1 x x.2 m (hm m h)

lemma centLe [IsSolvable L] {N : LieIdeal K L} (hN : IsNilradical N) : cent N ≤ N := by
  classical
  have ex : ∃ k, derivedSeriesOfIdeal K L k (cent N) ≤ N := by
    obtain ⟨k, hk⟩ := IsSolvable.solvable K L
    refine ⟨k, (derivedSeriesOfIdeal_mono le_top k).trans ?_⟩
    rw [← derivedSeries_def, hk]; exact bot_le
  have hs := Nat.find_spec ex
  rcases h : Nat.find ex with _ | k
  · rw [h, derivedSeriesOfIdeal_zero] at hs; exact hs
  · exfalso
    refine Nat.find_min ex (m := k) (by omega) (hN.2 _ (nil (N := N) ?_ ?_))
    · intro x hx
      exact derivedSeriesOfIdeal_le_self (cent N) k hx
    · intro x hx y hy
      rw [h, derivedSeriesOfIdeal_succ] at hs
      exact hs (LieSubmodule.lie_mem_lie hx hy)

end W446179

open W446179 OMA.S_mo_446179_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_446179_c2.main := by
  intro K L _ _ _ _ N hN
  have hc : ∀ x : L, (∀ n ∈ N, ⁅x, n⁆ = 0) → x ∈ N := fun x hx => centLe hN hx
  have key : AllInner K L → ∀ D : LieDerivation K L L, (∀ n ∈ N, D n = 0) →
      ∃ z, InCenter N z ∧ ∀ y, D y = ⁅z, y⁆ := by
    intro hL D hD
    obtain ⟨z, hz⟩ := hL D
    have h0 : ∀ n ∈ N, ⁅z, n⁆ = 0 := fun n hn => by rw [← hz, hD n hn]
    exact ⟨z, ⟨hc z h0, h0⟩, hz⟩
  refine ⟨⟨hc, fun x => ?_⟩, fun hL => ⟨fun d => ?_, fun D₁ D₂ => ?_⟩, fun hZ => ⟨fun hL => ⟨fun D => ?_, key hL.2⟩, ?_⟩⟩
  · rw [LieHom.mem_ker]
    constructor
    · intro h
      have h0 : ∀ n ∈ N, ⁅x, n⁆ = 0 := fun n hn => by
        have := congrArg (fun d : LieDerivation K N N => ((d ⟨n, hn⟩ : N) : L)) h
        simpa [rho] using this
      exact ⟨hc x h0, h0⟩
    · intro h
      ext n
      exact h.2 n n.2
  · rw [LieHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨LieDerivation.ad K L x, fun n => ?_⟩
      simp [rho]
    · rintro ⟨D, hD⟩
      obtain ⟨x, hx⟩ := hL.2 D
      refine ⟨x, ?_⟩
      ext n
      rw [← hD, hx]; rfl
  · constructor
    · intro h
      obtain ⟨z, hz, hy⟩ := key hL.2 (D₁ - D₂) (fun n hn => by simp [h n hn])
      refine ⟨z, hz, fun y => ?_⟩
      rw [← hy]; simp
    · rintro ⟨z, hz, h⟩ n hn
      rw [h, hz.2 n hn, add_zero]
  · obtain ⟨x, hx⟩ := hL.2 D
    exact ⟨x, fun n _ => hx n⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hZ, fun D => ?_⟩
    obtain ⟨x, hx⟩ := h1 D
    obtain ⟨z, _, hz⟩ := h2 (D - LieDerivation.ad K L x) (fun n hn => by simp [hx n hn])
    refine ⟨z + x, fun y => ?_⟩
    have := hz y
    simp only [LieDerivation.sub_apply, LieDerivation.ad_apply_apply] at this
    rw [add_lie, ← this]; abel
