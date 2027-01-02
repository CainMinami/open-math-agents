import OMAStatements.S_mo_257015_c2
import Mathlib

namespace PlaneC2
open Configuration OMA.S_mo_257015_c2

lemma toTable (q : ℕ) (P L : Type) [Membership P L] [Finite P] [Finite L] [ProjectivePlane P L]
    (hq : ProjectivePlane.order P L = q) : search q = true := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  have hP : Fintype.card P = q ^ 2 + q + 1 := by rw [ProjectivePlane.card_points P L, hq]
  have hL : Fintype.card L = q ^ 2 + q + 1 := by rw [ProjectivePlane.card_lines P L, hq]
  let eP : P ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hP
  let eL : L ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hL
  refine decide_eq_true ⟨fun i l => decide (eP.symm i ∈ eL.symm l), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := HasLines.mkLine_ax (P := P) (L := L) (eP.symm.injective.ne hij)
    exact ⟨eL (HasLines.mkLine (eP.symm.injective.ne hij)), by simpa using h⟩
  · intro k l hkl
    have h := HasPoints.mkPoint_ax (P := P) (L := L) (eL.symm.injective.ne hkl)
    exact ⟨eP (HasPoints.mkPoint (eL.symm.injective.ne hkl)), by simpa using h⟩
  · intro i j k l h1 h2 h3 h4
    simp only [decide_eq_true_eq] at h1 h2 h3 h4
    rcases Nondegenerate.eq_or_eq h1 h2 h3 h4 with h | h
    · exact Or.inl (eP.symm.injective h)
    · exact Or.inr (eL.symm.injective h)
  · intro l
    have h := ProjectivePlane.pointCount_eq P (eL.symm l)
    rw [hq, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [← h]
    refine Finset.card_bij (fun i _ => eP.symm i) (by simp) (by simp) ?_
    intro p hp
    exact ⟨eP p, by simpa using hp, by simp⟩

lemma ofTable (q n : ℕ) (hq : 2 ≤ q) (hn : n = q ^ 2 + q + 1) (m : Table n) (hm : IsPlane q m) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : ProjectivePlane P L),
      ProjectivePlane.order P L = q := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hm
  let pts (l : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => m i l = true
  have hp : ∀ i l, i ∈ pts l ↔ m i l = true := by simp [pts]
  have h4' : ∀ l, (pts l).card = q + 1 := h4
  have hbig : 2 * q + 2 < n := by rw [hn]; nlinarith
  -- a point outside any two lines
  have hout : ∀ k l, ∃ p, m p k ≠ true ∧ m p l ≠ true := by
    intro k l
    have hc : (pts k ∪ pts l).card < (Finset.univ : Finset (Fin n)).card := by
      refine (Finset.card_union_le _ _).trans_lt ?_
      rw [h4', h4', Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨p, -, hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    rw [Finset.mem_union, not_or, hp, hp] at hp'
    exact ⟨p, hp'⟩
  have hthree : ∀ l, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ m a l = true ∧ m b l = true ∧ m c l = true := by
    intro l
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.1 (by rw [h4']; omega : 2 < (pts l).card)
    exact ⟨a, b, c, hab, hac, hbc, (hp _ _).1 ha, (hp _ _).1 hb, (hp _ _).1 hc⟩
  -- configuration
  have hconf : ∀ l₂ p₁, m p₁ l₂ ≠ true → ∃ (p₂ p₃ : Fin n) (l₁ l₃ : Fin n),
      m p₁ l₁ = true ∧ m p₁ l₃ ≠ true ∧ m p₂ l₁ ≠ true ∧ m p₂ l₂ = true ∧ m p₂ l₃ = true ∧
      m p₃ l₁ ≠ true ∧ m p₃ l₂ = true ∧ m p₃ l₃ ≠ true := by
    intro l₂ p₁ h12
    obtain ⟨p₂, p₃, p₄, h23, h24, h34, e2, e3, e4⟩ := hthree l₂
    have n14 : p₁ ≠ p₄ := by rintro rfl; exact h12 e4
    have n12 : p₁ ≠ p₂ := by rintro rfl; exact h12 e2
    obtain ⟨l₁, a1, a4⟩ := h1 p₁ p₄ n14
    obtain ⟨k, k1, k2⟩ := h1 p₁ p₂ n12
    obtain ⟨p₅, o1, o2⟩ := hout l₂ k
    have n25 : p₂ ≠ p₅ := by rintro rfl; exact o1 e2
    obtain ⟨l₃, c2, c5⟩ := h1 p₂ p₅ n25
    refine ⟨p₂, p₃, l₁, l₃, a1, ?_, ?_, e2, c2, ?_, e3, ?_⟩
    · intro h
      rcases h3 _ _ _ _ h c2 k1 k2 with h | h
      · exact n12 h
      · exact o2 (h ▸ c5)
    · intro h
      rcases h3 _ _ _ _ h a4 e2 e4 with h | h
      · exact h24 h
      · exact h12 (h ▸ a1)
    · intro h
      rcases h3 _ _ _ _ h a4 e3 e4 with h | h
      · exact h34 h
      · exact h12 (h ▸ a1)
    · intro h
      rcases h3 _ _ _ _ c2 h e2 e3 with h | h
      · exact h23 h
      · exact o1 (h ▸ c5)
  have hline : ∀ p, ∃ l, m p l ≠ true := by
    intro p
    have l0 : Fin n := p
    by_cases h : m p l0 = true
    · obtain ⟨x, hx, -⟩ := hout l0 l0
      obtain ⟨a, b, c, hab, -, -, ea, eb, -⟩ := hthree l0
      obtain ⟨y, hy, hyp⟩ : ∃ y, m y l0 = true ∧ y ≠ p := by
        by_cases hap : a = p
        · exact ⟨b, eb, fun h => hab (hap.trans h.symm)⟩
        · exact ⟨a, ea, hap⟩
      have hxy : x ≠ y := by rintro rfl; exact hx hy
      obtain ⟨l, lx, ly⟩ := h1 x y hxy
      refine ⟨l, fun hl => ?_⟩
      rcases h3 _ _ _ _ ly hl hy h with h | h
      · exact hyp h
      · exact hx (h ▸ lx)
    · exact ⟨l0, h⟩
  let M : Membership (Fin n) (Fin n) := ⟨fun l p => m p l = true⟩
  have hM : ∀ p l : Fin n, (@Membership.mem (Fin n) (Fin n) M l p) ↔ m p l = true := fun _ _ => Iff.rfl
  let PP : @ProjectivePlane (Fin n) (Fin n) M :=
    { exists_point := fun l => let ⟨p, hp, _⟩ := hout l l; ⟨p, hp⟩
      exists_line := hline
      eq_or_eq := fun {p₁ p₂ l₁ l₂} a b c d => h3 p₁ p₂ l₁ l₂ a b c d
      mkPoint := fun {k l} h => Classical.choose (h2 k l h)
      mkPoint_ax := fun {k l} h => Classical.choose_spec (h2 k l h)
      mkLine := fun {i j} h => Classical.choose (h1 i j h)
      mkLine_ax := fun {i j} h => Classical.choose_spec (h1 i j h)
      exists_config := by
        have l₂ : Fin n := ⟨0, by omega⟩
        obtain ⟨p₁, h, -⟩ := hout l₂ l₂
        obtain ⟨p₂, p₃, l₁, l₃, -, a, b, c, d, e, f, g⟩ := hconf l₂ p₁ h
        exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, h, a, b, c, d, e, f, g⟩ }
  refine ⟨Fin n, Fin n, M, inferInstance, inferInstance, PP, ?_⟩
  have l : Fin n := ⟨0, by omega⟩
  have h := @ProjectivePlane.pointCount_eq (Fin n) (Fin n) M PP _ _ l
  have h' : @pointCount (Fin n) (Fin n) M l = q + 1 := by
    rw [← h4' l, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [hp, Finset.mem_filter, hM]
    simp
  omega

end PlaneC2

open Configuration OMA.S_mo_257015_c2 PlaneC2 in
open scoped LinearAlgebra.Projectivization in
theorem OMA.solution : type_of% @OMA.S_mo_257015_c2.main := by
  classical
  refine ⟨fun q hq => ⟨fun h => ?_, ?_⟩, fun q hq => ?_⟩
  · obtain ⟨m, hm⟩ := of_decide_eq_true h
    exact ofTable q _ hq rfl m hm
  · rintro ⟨P, L, _, _, _, _, h⟩
    exact toTable q P L h
  · obtain ⟨p, k, hp, hk, rfl⟩ := hq
    have : Fact p.Prime := ⟨hp.nat_prime⟩
    let K := GaloisField p k
    have hK : Nat.card K = p ^ k := GaloisField.card p k hk.ne'
    have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hp.nat_prime.pos k).ne')
    have : Finite (ℙ K (Fin 3 → K)) := Quotient.finite _
    have : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
    refine toTable (p ^ k) (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) ?_
    have h1 := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
    have h2 := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
    rw [Nat.card_eq_fintype_card, h1, hK] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
    generalize ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = a at h2 ⊢
    generalize p ^ k = b at h2 ⊢
    rcases lt_trichotomy a b with h | h | h
    · nlinarith
    · exact h
    · nlinarith
