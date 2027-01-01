import OMAStatements.S_mo_266593_c2
open Polynomial WeierstrassCurve OMA.S_mo_266593_c2
namespace Specialization266593
noncomputable section
variable (L : Type) [Field L]

abbrev g := algebraMap (E L).CoordinateRing (E L).FunctionField
def embed := (g L).comp ((AdjoinRoot.mk (E L).polynomial).comp (C.comp C))

lemma injX : Function.Injective
    (algebraMap L[X] (E L).CoordinateRing) :=
  FaithfulSMul.algebraMap_injective _ _

lemma injG : Function.Injective (g L) := IsFractionRing.injective _ _

lemma rel : V L ^ 2 + V L = U L ^ 3 := by
  let f := AdjoinRoot.mk (E L).polynomial
  have h : f (E L).polynomial = 0 := AdjoinRoot.mk_self
  have hp : (E L).polynomial = (X : L[X][X]) ^ 2 + X - C (X ^ 3) := by
    simp [Affine.polynomial, E]
  have he := (congrArg f hp).symm.trans h
  rw [map_sub, map_add, map_pow, map_pow C, map_pow, sub_eq_zero] at he
  exact he

lemma distinct (a : L) : U L ≠ constCoord a := by
  intro he
  have h : (X : L[X]) = C a := injX L he
  simpa using congrArg natDegree h

lemma powers : Function.Injective (fun n : ℕ => g L (U L) ^ (2 ^ n : ℕ)) := by
  intro m n h
  have he : (X : L[X]) ^ (2 ^ m : ℕ) = X ^ (2 ^ n : ℕ) := by
    apply injX L
    rw [map_pow, map_pow]
    apply injG L
    rw [map_pow, map_pow]
    exact h
  apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
  simpa using congrArg natDegree he

lemma disc (i : ZMod 2 →+* L) : (E L).Δ ≠ 0 := by
  have h : i (27 : ZMod 2) ≠ 0 := by
    exact fun h => (by decide : (27 : ZMod 2) ≠ 0) (i.injective (h.trans (map_zero i).symm))
  rw [map_ofNat] at h
  norm_num [E, WeierstrassCurve.Δ, b₂, b₄, b₆]
  exact h

variable {L}
lemma smooth (d : (E L).Δ ≠ 0) {x y : L} (h : y ^ 2 + y = x ^ 3) :
    (E L).Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero d).mp
  simpa [Affine.equation_iff, E] using h

lemma specialize (d : (E L).Δ ≠ 0) (df : (E (E L).FunctionField).Δ ≠ 0)
    (a b : L) (hab : b ^ 2 + b = a ^ 3) :
    (E L).Nonsingular a b ∧ ∃ sp : (E L).CoordinateRing →+* L,
      (∀ c : L, sp (constCoord c) = c) ∧ sp (U L) = a ∧ sp (V L) = b ∧ collision sp := by
  have hp : (E L).polynomial.eval₂ (evalRingHom a) b = 0 := by
    rw [show (E L).polynomial = (X : L[X][X]) ^ 2 + X - C (X ^ 3) by
      simp [Affine.polynomial, E], eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    simp [hab]
  let sp := AdjoinRoot.lift (evalRingHom a) b hp
  have hc (c : L) : sp (constCoord c) = c := by
    unfold constCoord Affine.CoordinateRing.mk sp
    rw [AdjoinRoot.lift_mk, eval₂_C]; simp
  have hu : sp (U L) = a := by
    unfold U Affine.CoordinateRing.mk sp
    rw [AdjoinRoot.lift_mk, eval₂_C]; simp
  have hv : sp (V L) = b := by
    unfold V Affine.CoordinateRing.mk sp
    rw [AdjoinRoot.lift_mk, eval₂_X]
  have hs := smooth d hab
  refine ⟨hs, sp, hc, hu, hv, U L, V L, constCoord a, constCoord b, ?_, ?_, ?_, ?_, ?_⟩
  · apply smooth df
    rw [← map_pow, ← map_add, rel, map_pow]
  · apply smooth df
    change embed L b ^ 2 + embed L b = embed L a ^ 3
    rw [← map_pow, ← map_add, hab, map_pow]
  · rwa [hu, hv]
  · rwa [hc, hc]
  · constructor
    · intro he
      exact distinct L a (injG L (Affine.Point.some.inj he).1)
    · simp only [hu, hv, hc]
end
end Specialization266593

open Specialization266593

theorem OMA.solution : type_of% @OMA.S_mo_266593_c2.main := by
  have d := disc K (embed (ZMod 2))
  have df := disc F ((embed K).comp (embed (ZMod 2)))
  let x : K := g (ZMod 2) (U (ZMod 2))
  let y : K := g (ZMod 2) (V (ZMod 2))
  have hz : (2 : K) = 0 := by
    have h := congrArg (embed (ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    simpa only [map_ofNat, map_zero] using h
  have hxy : y ^ 2 + y = x ^ 3 := by
    unfold x y
    rw [← map_pow, ← map_add, rel, map_pow]
  have hf (n : ℕ) : (y ^ (2 ^ n : ℕ)) ^ 2 + y ^ (2 ^ n : ℕ) =
      (x ^ (2 ^ n : ℕ)) ^ 3 := by
    induction n with
    | zero => simpa using hxy
    | succ n ih =>
      rw [pow_succ (2 : ℕ) n, pow_mul y, pow_mul x]
      have hs := congrArg (fun z : K => z ^ 2) ih
      rw [add_sq, hz, zero_mul, zero_mul, add_zero] at hs
      rw [hs, ← pow_mul _ 3 2, ← pow_mul _ 2 3, Nat.mul_comm 3 2]
  refine ⟨df, d, (Set.infinite_range_of_injective (powers (ZMod 2))).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨_, specialize d df _ _ (hf n)⟩
