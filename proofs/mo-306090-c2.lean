import OMAStatements.S_mo_306090_c2
import Mathlib

open OMA.S_mo_306090_c2

private lemma top_of {W : Submodule ℂ V} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : ((c, 0) : V) ∈ W) (h2 : ((0, d) : V) ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have e : ((x, y) : V) = (x / c) • ((c, 0) : V) + (y / d) • ((0, d) : V) := by
    ext <;> simp [hc, hd]
  rw [e]
  exact W.add_mem (W.smul_mem _ h1) (W.smul_mem _ h2)

private lemma spI : special Complex.I 0 := by simp [special]
private lemma sp01 : special 0 1 := by simp [special]

theorem OMA.solution : type_of% @OMA.S_mo_306090_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hA := hW _ _ spI v hv
    have p1 : ((2 * v.1, 0) : V) ∈ W := by
      have := W.add_mem hv (W.smul_mem (-Complex.I) hA)
      convert this using 1
      ext <;> simp [act] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have p2 : ((0, 2 * v.2) : V) ∈ W := by
      have := W.sub_mem hv (W.smul_mem (-Complex.I) hA)
      convert this using 1
      ext <;> simp [act] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
      have q := hW _ _ sp01 _ p2
      have q' : ((2 * v.2, 0) : V) = act 0 1 (0, 2 * v.2) := by ext <;> simp [act]
      rw [← q'] at q
      exact top_of (mul_ne_zero two_ne_zero h2) (mul_ne_zero two_ne_zero h2) q p2
    · have q := hW _ _ sp01 _ p1
      have q' : ((0, -(2 * v.1)) : V) = act 0 1 (2 * v.1, 0) := by ext <;> simp [act]
      rw [← q'] at q
      exact top_of (mul_ne_zero two_ne_zero h1) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero h1)) p1 q
  · intro h
    let W : Submodule ℂ V := Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}
    have mem : ∀ v : V, v ∈ W ↔ v.2 = 0 := by
      intro v
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        simp
      · intro hv
        exact ⟨v.1, by ext <;> simp [hv]⟩
    rcases h W (by
      rintro a b ⟨-, rfl⟩ v hv
      rw [mem] at hv ⊢
      simp [act, hv]) with h0 | h0
    · have : ((1 : ℂ), (0 : ℂ)) ∈ W := (mem _).mpr rfl
      rw [h0, Submodule.mem_bot] at this
      simp at this
    · have : ((0 : ℂ), (1 : ℂ)) ∈ W := by rw [h0]; trivial
      rw [mem] at this
      simp at this
  · rintro a b ⟨-, rfl⟩ t
    constructor <;> ext <;> simp [act]
  · intro v
    ext <;> simp
  · refine ⟨Complex.I, 0, ⟨spI, rfl⟩, ?_⟩
    intro h
    have := congrArg Complex.im h
    simp at this
    norm_num at this
