import FormalConjectures.GreensOpenProblems.«100»
import Mathlib

/-! Scalar tests for finite unitary models.

Each coordinate is the excess over a squared error bound or the deficit from
the squared separation threshold. H3 only tests a single weighted sum at a time.
H2 gives the exact midpoint operation on excess vectors by repeating each model
as many times as the dimension of the other. H1 uses convex separation to find
a model where all excesses are strictly negative at once. -/

open Green100

open scoped Classical

namespace OMA.R_Green100_green_100_variants_higman_isHyperlinear_R3

def H1 : Prop := ∀ (I : Type) [Fintype I] (S : Set (I → ℝ)), S.Nonempty →
    (∀ x ∈ S, ∀ y ∈ S, (fun i => (x i + y i) / 2) ∈ S) →
    (∀ c : I → ℝ, (∀ i, 0 ≤ c i) → c ≠ 0 → ∃ x ∈ S, ∑ i, c i * x i < 0) →
    ∃ x ∈ S, ∀ i, x i < 0

def H2 : Prop := ∀ n m : ℕ, 0 < n → 0 < m →
    ∃ k : ℕ, 0 < k ∧
    ∃ f : Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin m) ℂ →*
        Matrix.unitaryGroup (Fin k) ℂ, ∀ x y,
      hsDist (f x) (f y) ^ 2 =
        (hsDist x.1 y.1 ^ 2 + hsDist x.2 y.2 ^ 2) / 2

def H3 : Prop := ∀ (F : Finset HigmanGroup) (ε : ℝ), 0 < ε →
    let I := Option (Bool × ↥F × ↥F)
    ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → c ≠ 0 →
      ∃ n : ℕ, 0 < n ∧ ∃ θ : HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ,
        let cost : I → ℝ := fun z => match z with
            | none => hsDist (θ 1) 1 ^ 2 - ε ^ 2
            | some (false, x, y) =>
              hsDist (θ x.val * θ y.val) (θ (x.val * y.val)) ^ 2 - ε ^ 2
            | some (true, x, y) =>
              if x = y then -1 else 1 / 16 - hsDist (θ x.val) (θ y.val) ^ 2
        ∑ i, c i * cost i < 0

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → type_of% @Green100.green_100.variants.higman_isHyperlinear := by
  classical
  intro hsep hmix htest F ε hε
  let I := Option (Bool × ↥F × ↥F)
  let cost : ∀ {n : ℕ}, (HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ) → I → ℝ :=
    fun {_} θ => fun z => match z with
      | none => hsDist (θ 1) 1 ^ 2 - ε ^ 2
      | some (false, x, y) =>
        hsDist (θ x.val * θ y.val) (θ (x.val * y.val)) ^ 2 - ε ^ 2
      | some (true, x, y) =>
        if x = y then -1 else 1 / 16 - hsDist (θ x.val) (θ y.val) ^ 2
  let S : Set (I → ℝ) := {v | ∃ n : ℕ, 0 < n ∧
    ∃ θ : HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ, v = cost θ}
  have hne : S.Nonempty := ⟨_, 1, by decide, (fun _ => 1), rfl⟩
  have hm : ∀ x ∈ S, ∀ y ∈ S, (fun i => (x i + y i) / 2) ∈ S := by
    rintro _ ⟨n, hn, φ, rfl⟩ _ ⟨m, hm, ψ, rfl⟩
    obtain ⟨k, hk, f, hd⟩ := hmix n m hn hm
    refine ⟨k, hk, fun g => f (φ g, ψ g), ?_⟩
    funext i
    rcases i with _ | ⟨b,x,y⟩
    · have h := hd (φ 1, ψ 1) 1
      rw [map_one] at h
      change hsDist _ 1 ^ 2 = (hsDist (φ 1) 1 ^ 2 + hsDist (ψ 1) 1 ^ 2) / 2 at h
      simp only [cost, h]
      ring
    · cases b
      · simp only [cost, ← map_mul, hd, Prod.fst_mul, Prod.snd_mul]
        ring
      · simp only [cost, hd]
        split <;> ring
  have ht : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → c ≠ 0 → ∃ x ∈ S, ∑ i, c i * x i < 0 := by
    intro c hc hne'
    obtain ⟨n,hn,θ,h⟩ := htest F ε hε c hc hne'
    exact ⟨cost θ, ⟨n,hn,θ,rfl⟩, h⟩
  obtain ⟨_, ⟨n,_,θ,rfl⟩, h⟩ := hsep I S hne hm ht
  refine ⟨n, θ, ?_, ?_, ?_⟩
  · intro x hx y hy _
    have hh := h (some (false, ⟨x,hx⟩, ⟨y,hy⟩))
    simp only [cost] at hh
    nlinarith
  · intro _
    have hh := h none
    simp only [cost] at hh
    nlinarith
  · intro x hx y hy hne'
    have hh := h (some (true, ⟨x,hx⟩, ⟨y,hy⟩))
    have hxy : (⟨x,hx⟩ : ↥F) ≠ ⟨y,hy⟩ := fun he => hne' (congrArg Subtype.val he)
    simp only [cost, if_neg hxy] at hh
    have hp : 0 ≤ hsDist (θ x) (θ y) := Real.sqrt_nonneg _
    nlinarith

end OMA.R_Green100_green_100_variants_higman_isHyperlinear_R3
