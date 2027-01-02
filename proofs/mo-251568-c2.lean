import OMAStatements.S_mo_251568_c2

open OMA.S_mo_251568_c2 SignType
open scoped Matrix

namespace SignSearch

variable {n m k : ℕ} {s : Pattern n m}

private lemma castSign (t : SignType) : sign (t : ℝ) = t := by
  rcases t with _ | _ | _ <;> norm_num [SignType.cast, sign_apply]

private lemma lower {X : Matrix (Fin n) (Fin m) ℝ} (h : realizes s X) :
    signRank s ≤ X.rank :=
  Nat.sInf_le (show X.rank ∈ {r | ∃ A, realizes s A ∧ A.rank = r} from ⟨X, h, rfl⟩)

private lemma attained (s : Pattern n m) : ∃ X, realizes s X ∧ X.rank = signRank s := by
  let A : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => (s i j : ℝ)
  exact Nat.sInf_mem (show Set.Nonempty {r | ∃ X, realizes s X ∧ X.rank = r} from
    ⟨A.rank, A, fun i j => castSign (s i j), rfl⟩)

private lemma rows {X : Matrix (Fin n) (Fin m) ℝ} (h : realizes s X) :
    X.rank ≤ active s := by
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra! hz
  apply hi
  funext j
  exact sign_eq_zero_iff.mp ((h i j).trans (hz j))

private lemma capBound (s : Pattern n m) : signRank s ≤ cap s := by
  obtain ⟨X, h, e⟩ := attained s
  rw [← e]
  refine le_min (rows h) ?_
  rw [← Matrix.rank_transpose]
  exact rows (X := Xᵀ) (s := fun j i => s i j) (fun j i => h i j)

private lemma sound (h : fits s k = true) : signRank s ≤ k := by
  unfold fits at h
  obtain ⟨u, hu⟩ := of_decide_eq_true h
  choose v hv using hu
  let A : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => (decode (u i a) : ℝ)
  let B : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun a j => (decode (v j a) : ℝ)
  refine le_trans (lower (X := A * B) ?_) ((Matrix.rank_mul_le_left A B).trans A.rank_le_width)
  intro i j
  rw [Matrix.mul_apply, ← hv j i]
  change sign (∑ a, (decode (u i a) : ℝ) * decode (v j a)) =
    sign (∑ a, decode (u i a) * decode (v j a))
  rw [← sign_intCast (α := ℝ)]
  push_cast
  rfl

private lemma factor (X : Matrix (Fin n) (Fin m) ℝ) (e : X.rank = k) :
    ∃ (u : Fin n → Fin k → ℝ) (v : Fin m → Fin k → ℝ),
      ∀ i j, X i j = ∑ a, u i a * v j a := by
  rw [Matrix.rank_eq_finrank_span_cols] at e
  let W := Submodule.span ℝ (Set.range X.col)
  let b := Module.finBasisOfFinrankEq ℝ W e
  let c : Fin m → W := fun j => ⟨X.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨fun i a => (b a).val i, fun j a => b.repr (c j) a, fun i j => ?_⟩
  let f : W →ₗ[ℝ] ℝ := (LinearMap.proj i).comp W.subtype
  have h := congrArg f (b.sum_repr (c j))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change (∑ a, b.repr (c j) a * (b a).val i) = X i j at h
  simpa only [mul_comm] using h.symm

private lemma encode {b : ℕ} (z : ℤ) (h : |z| ≤ (b : ℤ)) :
    ∃ t : Coord b, decode t = z := by
  rw [abs_le] at h
  exact ⟨⟨(z + b).toNat, by omega⟩, by simp only [decode]; omega⟩

private lemma witness (u : Fin n → Fin k → ℤ) (v : Fin m → Fin k → ℤ)
    (hu : ∀ i a, |u i a| ≤ ((n + m + 1 : ℕ) : ℤ))
    (hv : ∀ j a, |v j a| ≤ ((n + m + 1 : ℕ) : ℤ))
    (h : ∀ i j, sign (∑ a, (u i a : ℝ) * v j a) = s i j) :
    fits s k = true := by
  choose U hU using fun i a => encode _ (hu i a)
  choose V hV using fun j a => encode _ (hv j a)
  unfold fits
  apply decide_eq_true
  refine ⟨U, fun j => ⟨V j, fun i => ?_⟩⟩
  simp only [hU, hV]
  change sign (∑ a, u i a * v j a) = _
  rw [← sign_intCast (α := ℝ), Int.cast_sum]
  simpa only [Int.cast_mul] using h i j


private noncomputable def idx (T : Finset ℝ) (x : ℝ) : ℤ :=
  (T.filter (· < x)).card

private lemma idx_lt {T : Finset ℝ} {x y : ℝ} (hx : x ∈ T) (h : x < y) :
    idx T x < idx T y := by
  unfold idx
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz, lt_trans hz' h⟩
  · intro hsub
    have := hsub (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact lt_irrefl x (Finset.mem_filter.mp this).2

private lemma idx_sign {T : Finset ℝ} {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) :
    sign ((idx T x : ℝ) - idx T y) = sign (x - y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [sign_neg (sub_neg.mpr (by exact_mod_cast idx_lt hx h)), sign_neg (sub_neg.mpr h)]
  · simp
  · rw [sign_pos (sub_pos.mpr (by exact_mod_cast idx_lt hy h)), sign_pos (sub_pos.mpr h)]

private noncomputable def unitZ (a : ℝ) : ℤ := (sign a : ℤ)

private lemma unit_sign (a : ℝ) : sign (unitZ a : ℝ) = sign a := by
  unfold unitZ
  generalize sign a = t
  cases t <;> norm_num [SignType.cast, sign_apply]

private lemma unit_abs (a : ℝ) : |unitZ a| ≤ 1 := by
  unfold unitZ
  generalize sign a = t
  cases t <;> norm_num [SignType.cast]

private noncomputable def second (T : Finset ℝ) (a b : ℝ) : ℤ :=
  if a = 0 then unitZ b else unitZ a * idx T (b/a)

private lemma second_abs {T : Finset ℝ} (a b : ℝ) {N : ℕ} (ht : T.card ≤ N) :
    |second T a b| ≤ ((N + 1 : ℕ) : ℤ) := by
  unfold second
  split
  · exact (unit_abs b).trans (by omega)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (unit_abs a) (abs_nonneg _)).trans ?_
    rw [one_mul, idx, abs_of_nonneg (by positivity)]
    have := Finset.card_filter_le T (fun x => x < b / a)
    omega

private lemma det_sign {T : Finset ℝ} (a b c d : ℝ)
    (hx : b / a ∈ T) (hy : d / c ∈ T) :
    sign ((second T a b : ℝ) * unitZ c - (unitZ a : ℝ) * second T c d) =
      sign (b*c - a*d) := by
  by_cases ha : a = 0
  · subst a
    have hz : unitZ 0 = 0 := by simp [unitZ]
    simp only [second, if_true, hz, Int.cast_zero, zero_mul, sub_zero, sign_mul, unit_sign]
  by_cases hc : c = 0
  · subst c
    have hz : unitZ 0 = 0 := by simp [unitZ]
    simp only [second, if_true, hz, Int.cast_zero, mul_zero, zero_sub, Left.sign_neg,
      sign_mul, unit_sign]
  simp only [second, if_neg ha, if_neg hc, Int.cast_mul]
  rw [show (unitZ a : ℝ) * idx T (b/a) * unitZ c -
        (unitZ a : ℝ) * ((unitZ c : ℝ) * idx T (d/c)) =
        (unitZ a : ℝ) * unitZ c * ((idx T (b/a) : ℝ) - idx T (d/c)) by ring,
      show b*c - a*d = a*c*(b/a - d/c) by field_simp]
  simp only [sign_mul, unit_sign, idx_sign hx hy]

private lemma two (u : Fin n → Fin 2 → ℝ) (v : Fin m → Fin 2 → ℝ)
    (h : ∀ i j, sign (∑ a, u i a * v j a) = s i j) : fits s 2 = true := by
  let T := (Finset.univ.image fun i => u i 0 / u i 1) ∪
    (Finset.univ.image fun j => -v j 1 / v j 0)
  have ht : T.card ≤ n + m := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  refine witness (fun i => ![second T (u i 1) (u i 0), unitZ (u i 1)])
    (fun j => ![unitZ (v j 0), -second T (v j 0) (-v j 1)]) ?_ ?_ ?_
  · intro i a
    fin_cases a
    · exact second_abs _ _ ht
    · exact (unit_abs _).trans (by omega)
  · intro j a
    fin_cases a
    · exact (unit_abs _).trans (by omega)
    · simpa using second_abs (v j 0) (-v j 1) ht
  · intro i j
    have H := det_sign (T := T) (u i 1) (u i 0) (v j 0) (-v j 1)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [← h i j]
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using H

private lemma small (h : signRank s ≤ 2) : fits s (signRank s) = true := by
  obtain ⟨X, hX, e⟩ := attained s
  obtain ⟨u, v, he⟩ := factor X e
  have H : ∀ i j, sign (∑ a, u i a * v j a) = s i j := fun i j => by
    rw [← he, hX i j]
  clear he e
  generalize signRank s = r at *
  interval_cases r
  · exact witness (fun i a => unitZ (u i a)) (fun j a => unitZ (v j a))
      (fun _ a => Fin.elim0 a) (fun _ a => Fin.elim0 a) (by simpa using H)
  · refine witness (fun i a => unitZ (u i a)) (fun j a => unitZ (v j a))
      (fun _ _ => (unit_abs _).trans (by omega)) (fun _ _ => (unit_abs _).trans (by omega)) ?_
    simpa [-sign_intCast, sign_mul, unit_sign] using H
  · exact two u v H

private lemma bounds (s : Pattern n m) : signRank s ≤ approxRank s ∧ approxRank s ≤ cap s := by
  unfold approxRank
  constructor
  · apply Finset.le_min'
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact capBound s
    · exact sound (Finset.mem_filter.mp hk).2
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private lemma precise (h : signRank s ≤ 2) : approxRank s = signRank s := by
  refine le_antisymm ?_ (bounds s).1
  by_cases hc : signRank s < cap s
  · unfold approxRank
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, small h⟩)
  exact (bounds s).2.trans (le_of_not_gt hc)


/- A basis chosen among the columns covers every nonzero row. -/
private lemma cover {X : Matrix (Fin n) (Fin m) ℝ} (h : realizes s X)
    {d : ℕ} (hd : ∀ j, (Finset.univ.filter fun i => s i j ≠ 0).card ≤ d) :
    active s ≤ d * X.rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ X.col
  let _ := Fintype.ofInjective a ha
  let F : κ → Finset (Fin n) := fun b => Finset.univ.filter fun i => s i (a b) ≠ 0
  have hr : X.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  rw [hr]
  calc
    active s ≤ (Finset.univ.biUnion F).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      by_contra hn
      have hm : X.col j ∈ Submodule.span ℝ (Set.range (X.col ∘ a)) := by
        rw [hspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      apply hj
      rw [← h i j, sign_eq_zero_iff]
      change X.col j i = 0
      generalize X.col j = y at hm ⊢
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        change X i (a b) = 0
        by_contra he
        apply hn
        refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← h i (a b)]
        exact sign_ne_zero.mpr he
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    _ ≤ ∑ b, (F b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : κ, d := Finset.sum_le_sum fun b _ => hd (a b)
    _ = d * Fintype.card κ := by simp [Nat.mul_comm]

end SignSearch

open SignSearch

theorem OMA.solution : type_of% @OMA.S_mo_251568_c2.main := by
  intro n m s
  refine ⟨(bounds s).1, precise, ?_, ?_⟩
  case refine_2 =>
    intro d hd
    obtain ⟨X, h, e⟩ := attained s
    rw [← e]
    apply (bounds s).2.trans
    rcases hd with hc | hr
    · exact (min_le_left _ _).trans (cover h hc)
    · rw [← Matrix.rank_transpose]
      exact (min_le_right _ _).trans (cover (s := fun j i => s i j) (X := Xᵀ)
        (fun j i => h i j) hr)
  by_cases h : signRank s ≤ 2
  · rw [precise h]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  rw [Nat.mul_comm 3]
  exact Nat.mul_le_mul ((bounds s).2.trans (le_max_right _ _)) (by omega)
