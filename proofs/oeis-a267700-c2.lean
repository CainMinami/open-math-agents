import OMAStatements.S_oeis_a267700_c2

open OMA.S_oeis_a267700_c2

namespace SectorProof

def shear : Site ≃ Site where
  toFun p := (p.1 + min 0 (-p.2), p.2)
  invFun p := (p.1 - min 0 (-p.2), p.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

lemma inside (p : Site) : triangle (shear p) ↔ square p := by
  simp only [triangle, square, shear, Equiv.coe_fn_mk]
  omega

lemma edges (p q : Site) (hp : square p) :
    yEdge (shear p) (shear q) ↔ squareEdge p q := by
  simp only [square, yEdge, squareEdge, radius, shear, Equiv.coe_fn_mk, Prod.mk.injEq] at *
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨e, hr⟩
    rcases e with e | e | e <;> omega
  · rintro (e | e | e | e) <;> omega

lemma bounds (n : ℕ) (p : Site) (h : p ∈ tree square squareEdge n) :
    square p ∧ p.1 ≤ (n : ℤ) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    match n with
    | 0 => simp [tree] at h
    | 1 => simp [tree] at h; subst p; simp [square]
    | k + 2 =>
      rw [tree] at h
      rcases h with old | ⟨s, r, ⟨hr, e⟩, _⟩
      · have := ih (k+1) (by omega) p old
        exact ⟨this.1, by omega⟩
      · have := ih (k+1) (by omega) r hr
        refine ⟨s, ?_⟩
        simp only [squareEdge, Prod.ext_iff] at e
        omega

lemma corresponding (n : ℕ) (q : Site) :
    shear q ∈ tree triangle yEdge n ↔ q ∈ tree square squareEdge n := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    match n with
    | 0 => simp [tree]
    | 1 =>
      simp only [tree, Set.mem_singleton_iff]
      exact shear.injective.eq_iff (a := q) (b := (1,0))
    | k + 2 =>
      simp only [tree]
      simp only [Set.mem_ofPred_eq, inside, ih (k+1) (by omega)]
      have step (p : Site) :
          (shear p ∈ tree triangle yEdge (k+1) ∧ yEdge (shear p) (shear q)) ↔
          (p ∈ tree square squareEdge (k+1) ∧ squareEdge p q) := by
        rw [ih (k+1) (by omega)]
        exact and_congr_right fun hp => edges p q (bounds _ _ hp).1
      apply or_congr Iff.rfl
      apply and_congr Iff.rfl
      constructor
      · rintro ⟨r, hr, hu⟩
        obtain ⟨p, rfl⟩ := shear.surjective r
        exact ⟨p, (step p).mp hr, fun z hz => shear.injective (hu _ ((step z).mpr hz))⟩
      · rintro ⟨p, hp, hu⟩
        refine ⟨shear p, (step p).mpr hp, ?_⟩
        intro r
        obtain ⟨z, rfl⟩ := shear.surjective r
        exact fun hz => congrArg shear (hu _ ((step z).mp hz))

end SectorProof

open SectorProof

theorem OMA.solution : type_of% @OMA.S_oeis_a267700_c2.main := by
  intro n
  have fin : (tree square squareEdge n).Finite := by
    apply (Set.finite_Icc ((0, -(n : ℤ)) : Site) ((n : ℤ), (n : ℤ))).subset
    intro p hp
    have h := bounds n p hp
    unfold square at h
    change (0 ≤ p.1 ∧ -(n : ℤ) ≤ p.2) ∧ p.1 ≤ (n : ℤ) ∧ p.2 ≤ (n : ℤ)
    omega
  have eq : tree triangle yEdge n = shear '' tree square squareEdge n := by
    ext r
    obtain ⟨q, rfl⟩ := shear.surjective r
    simp only [corresponding, Set.mem_image, shear.injective.eq_iff, exists_eq_right]
  rw [eq]
  exact ⟨fin, fin.image _, (Set.ncard_image_of_injective _ shear.injective).symm⟩
