import OMAStatements.S_arxiv_2003_06929_c2
import Mathlib

namespace KacT
open OMA.S_arxiv_2003_06929_c2

variable {K : Type} [Field K] {a : Arrows 2}

/-- The representation has a nonzero arrow between the two vertices. -/
def Conn (M : QuiverRep K a ones) : Prop := (∃ k, M 0 1 k 0 0 ≠ 0) ∨ ∃ k, M 1 0 k 0 0 ≠ 0

theorem ext1 {R : Type} {A B : Matrix (Fin 1) (Fin 1) R} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

theorem mul1 {R : Type} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

theorem sc_mul {x y : K} (h : x * y = 1) :
    (Matrix.of fun _ _ => x : Matrix (Fin 1) (Fin 1) K) * Matrix.of (fun _ _ => y) = 1 :=
  ext1 (by rw [mul1]; simpa using h)

theorem indec_iff (M : QuiverRep K a ones) : AbsolutelyIndecomposable M ↔ Conn M := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    unfold Conn at hc
    push Not at hc
    have h0 : ∀ i j, i ≠ j → ∀ k, M i j k 0 0 = 0 := by
      intro i j hij k
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hc.1 k
      · exact hc.2 k
      · exact absurd rfl hij
    rcases h (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> simp) (fun i j k => by
        by_cases hij : i = j
        · subst hij; split_ifs <;> simp
        · have : (M i j k).map (algebraMap K (AlgebraicClosure K)) = 0 := ext1 (by simp [h0 i j hij k])
          rw [this]; simp) with h | h
    · have := congrFun (congrFun (h 0) 0) 0
      simp at this
    · have := congrFun (congrFun (h 1) 0) 0
      simp at this
  · intro hc
    refine ⟨⟨0, one_pos⟩, fun e he hM => ?_⟩
    have h1 : ∀ i, e i 0 0 = 0 ∨ e i 0 0 = 1 := fun i => by
      have := congrFun (congrFun (he i) 0) 0
      rw [mul1] at this
      rcases mul_eq_zero.1 (by linear_combination this : e i 0 0 * (e i 0 0 - 1) = 0) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    have h2 : e 1 0 0 = e 0 0 0 := by
      rcases hc with ⟨k, hk⟩ | ⟨k, hk⟩
      · have := congrFun (congrFun (hM 0 1 k) 0) 0
        rw [mul1, mul1, Matrix.map_apply, mul_comm] at this
        exact mul_left_cancel₀ ((map_ne_zero _).2 hk) this
      · have := congrFun (congrFun (hM 1 0 k) 0) 0
        rw [mul1, mul1, Matrix.map_apply, mul_comm] at this
        exact (mul_left_cancel₀ ((map_ne_zero _).2 hk) this).symm
    rcases h1 0 with h | h
    · left; intro i
      apply ext1
      fin_cases i
      · exact h
      · exact h2.trans h
    · right; intro i
      apply ext1
      fin_cases i
      · exact h
      · exact h2.trans h

theorem iso_iff (M N : QuiverRep K a ones) :
    Isomorphic M N ↔ ∃ g : Fin 2 → Kˣ, ∀ i j k, (g j : K) * M i j k 0 0 = N i j k 0 0 * g i := by
  constructor
  · rintro ⟨g, hg⟩
    have hu : ∀ i, (g i).val 0 0 * (g i).inv 0 0 = 1 := fun i => by
      rw [← mul1, (g i).val_inv]; simp
    refine ⟨fun i => Units.mkOfMulEqOne _ _ (hu i), fun i j k => ?_⟩
    have := congrFun (congrFun (hg i j k) 0) 0
    rwa [mul1, mul1] at this
  · rintro ⟨g, hg⟩
    refine ⟨fun i => ⟨Matrix.of fun _ _ => (g i : K), Matrix.of fun _ _ => (((g i)⁻¹ : Kˣ) : K),
      sc_mul (by simp), sc_mul (by simp)⟩, fun i j k => ext1 ?_⟩
    rw [mul1, mul1]
    exact hg i j k

theorem iso_equiv : Equivalence (fun M N : AbsoluteRep K a ones => Isomorphic M.val N.val) where
  refl M := (iso_iff _ _).2 ⟨fun _ => 1, by simp⟩
  symm {M N} h := by
    obtain ⟨g, hg⟩ := (iso_iff _ _).1 h
    refine (iso_iff _ _).2 ⟨fun i => (g i)⁻¹, fun i j k => ?_⟩
    have h1 := (g j).ne_zero
    have h2 := (g i).ne_zero
    have := hg i j k
    push_cast
    field_simp
    linear_combination -this
  trans {M N L} h h' := by
    obtain ⟨g, hg⟩ := (iso_iff _ _).1 h
    obtain ⟨g', hg'⟩ := (iso_iff _ _).1 h'
    refine (iso_iff _ _).2 ⟨fun i => g' i * g i, fun i j k => ?_⟩
    push_cast
    linear_combination (g' j : K) * hg i j k + (g i : K) * hg' i j k

/-- Rescaling the basis vector at vertex 1 by `t`. -/
def s (t : Kˣ) (i : Fin 2) : Kˣ := if i = 0 then 1 else t

def actR (t : Kˣ) (M : QuiverRep K a ones) : QuiverRep K a ones :=
  fun i j k => fun _ _ => ((s t j * (s t i)⁻¹ : Kˣ) : K) * M i j k 0 0

theorem conn_act {t : Kˣ} {M : QuiverRep K a ones} (h : Conn M) : Conn (actR t M) := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨k, mul_ne_zero (Units.ne_zero _) hk⟩
  · exact Or.inr ⟨k, mul_ne_zero (Units.ne_zero _) hk⟩

theorem card_classes : Nat.card (IsoClasses K a ones) * Nat.card Kˣ = Nat.card (AbsoluteRep K a ones) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun c : IsoClasses K a ones × Kˣ =>
    (⟨actR c.2 c.1.out.1, (indec_iff _).2 (conn_act ((indec_iff _).1 c.1.out.2))⟩ : AbsoluteRep K a ones))
    ⟨?_, ?_⟩)
  · rintro ⟨c, t⟩ ⟨c', t'⟩ h
    have h1 : ∀ i j k, ((s t j * (s t i)⁻¹ : Kˣ) : K) * c.out.1 i j k 0 0 =
        ((s t' j * (s t' i)⁻¹ : Kˣ) : K) * c'.out.1 i j k 0 0 := fun i j k =>
      congrFun (congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val h) i) j) k) 0) 0
    have h2 : c = c' := by
      rw [← Quot.out_eq c, ← Quot.out_eq c']
      refine Quot.sound ((iso_iff _ _).2 ⟨fun i => s t i * (s t' i)⁻¹, fun i j k => ?_⟩)
      have := h1 i j k
      have e1 := (s t i).ne_zero
      have e2 := (s t' i).ne_zero
      have e3 := (s t' j).ne_zero
      push_cast at this ⊢
      field_simp at this ⊢
      linear_combination this
    subst h2
    have h3 : t = t' := by
      rcases (indec_iff _).1 c.out.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have := mul_right_cancel₀ hk (h1 0 1 k)
        simpa [s, Units.ext_iff] using this
      · have := mul_right_cancel₀ hk (h1 1 0 k)
        simpa [s, Units.ext_iff] using this
    rw [h3]
  · intro N
    have h1 : Isomorphic (Quot.mk _ N : IsoClasses K a ones).out.1 N.1 :=
      iso_equiv.quot_mk_eq_iff _ _ |>.1 (Quot.out_eq (Quot.mk _ N : IsoClasses K a ones))
    obtain ⟨g, hg⟩ := (iso_iff _ _).1 h1
    refine ⟨(Quot.mk _ N, g 1 * (g 0)⁻¹), Subtype.ext ?_⟩
    funext i j k
    apply ext1
    have := hg i j k
    have e0 := (g 0).ne_zero
    have e1 := (g 1).ne_zero
    show ((s (g 1 * (g 0)⁻¹) j * (s (g 1 * (g 0)⁻¹) i)⁻¹ : Kˣ) : K) * _ = _
    fin_cases i <;> fin_cases j <;> simp [s] at this ⊢ <;> (try field_simp) <;> first
      | linear_combination this
      | exact mul_left_cancel₀ e0 (by linear_combination this)
      | exact mul_left_cancel₀ e1 (by linear_combination this)

theorem card_abs [Finite K] : Nat.card (AbsoluteRep K a ones) =
    Nat.card K ^ a 0 0 * (Nat.card K ^ a 1 1 * (Nat.card K ^ (a 0 1 + a 1 0) - 1)) := by
  classical
  have := Fintype.ofFinite K
  have hc : Nat.card {v : Fin (a 0 1) ⊕ Fin (a 1 0) → K // v ≠ 0} = Nat.card K ^ (a 0 1 + a 1 0) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  have h00 : Nat.card (Fin (a 0 0) → K) = Nat.card K ^ a 0 0 := by simp
  have h11 : Nat.card (Fin (a 1 1) → K) = Nat.card K ^ a 1 1 := by simp
  rw [← hc, ← h00, ← h11, ← Nat.card_prod, ← Nat.card_prod]
  have hne : ∀ M : QuiverRep K a ones, Conn M ↔
      (Sum.elim (fun k => M 0 1 k 0 0) (fun k => M 1 0 k 0 0) : Fin (a 0 1) ⊕ Fin (a 1 0) → K) ≠ 0 := by
    intro M
    rw [Function.ne_iff]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨Sum.inl k, hk⟩
      · exact ⟨Sum.inr k, hk⟩
    · rintro ⟨k | k, hk⟩
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr ⟨k, hk⟩
  refine Nat.card_congr (Equiv.ofBijective (fun M : AbsoluteRep K a ones =>
    ((fun k => M.1 0 0 k 0 0), (fun k => M.1 1 1 k 0 0), ⟨_, (hne M.1).1 ((indec_iff _).1 M.2)⟩)) ⟨?_, ?_⟩)
  · intro M N h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply Subtype.ext
    funext i j k
    apply ext1
    fin_cases i <;> fin_cases j
    · exact congrFun h1 k
    · exact congrFun h3 (Sum.inl k)
    · exact congrFun h3 (Sum.inr k)
    · exact congrFun h2 k
  · rintro ⟨u, v, ⟨w, hw⟩⟩
    let M : QuiverRep K a ones := fun i j => match i, j with
      | 0, 0 => fun k _ _ => u k
      | 0, 1 => fun k _ _ => w (Sum.inl k)
      | 1, 0 => fun k _ _ => w (Sum.inr k)
      | 1, 1 => fun k _ _ => v k
    have hM : (Sum.elim (fun k => M 0 1 k 0 0) (fun k => M 1 0 k 0 0)) = w := by
      funext k; rcases k with k | k <;> rfl
    refine ⟨⟨M, (indec_iff _).2 ((hne M).2 (by rw [hM]; exact hw))⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext hM))

open Polynomial

noncomputable def G (a : Arrows 2) : ℤ[X] :=
  X ^ (a 0 0 + a 1 1) * ∑ i ∈ Finset.range (a 0 1 + a 1 0), X ^ i

theorem kac_G (a : Arrows 2) : IsKacPolynomial a ones (G a) := by
  intro K _ _
  have h1 := card_classes (K := K) (a := a)
  rw [card_abs, Nat.card_units] at h1
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hq1 : 1 ≤ Nat.card K ^ (a 0 1 + a 1 0) := Nat.one_le_pow _ _ (by omega)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast [Nat.cast_sub hq.le, Nat.cast_sub hq1] at h2
  have h3 : ((Nat.card K : ℤ) - 1) ≠ 0 := by
    have : (1 : ℤ) < Nat.card K := by exact_mod_cast hq
    omega
  apply mul_right_cancel₀ h3
  rw [h2, ← geom_sum_mul]
  simp only [G, eval_mul, eval_pow, eval_X, eval_finsetSum]
  ring

theorem unique_G {a : Arrows 2} {P : ℤ[X]} (hP : IsKacPolynomial a ones P) : P = G a := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.image (f := (Nat.cast : ℕ → ℤ))
    (Nat.cast_injective.injOn))
  rintro _ ⟨p, hp, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  have h1 := hP (ZMod p)
  have h2 := kac_G a (ZMod p)
  rw [Nat.card_zmod] at h1 h2
  exact h1.trans h2.symm

theorem trailing {a : Arrows 2} (h : G a ≠ 0) : (G a).natTrailingDegree = a 0 0 + a 1 1 := by
  have h1 : (∑ i ∈ Finset.range (a 0 1 + a 1 0), X ^ i : ℤ[X]) ≠ 0 := right_ne_zero_of_mul h
  have hm : 0 < a 0 1 + a 1 0 := by
    rcases Nat.eq_zero_or_pos (a 0 1 + a 1 0) with h | h
    · rw [h] at h1; simp at h1
    · exact h
  unfold G
  rw [mul_comm, natTrailingDegree_mul_X_pow h1, natTrailingDegree_eq_zero.2, zero_add]
  right
  simp [coeff_X_pow, hm]

end KacT

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06929_c2.main := by
  intro a
  refine ⟨KacT.kac_G a, fun P hP => ?_⟩
  have h := KacT.unique_G hP
  refine ⟨h, fun h0 => ?_⟩
  subst h
  rw [KacT.trailing h0, Fin.sum_univ_two]
  split_ifs <;> simp_all <;> omega
