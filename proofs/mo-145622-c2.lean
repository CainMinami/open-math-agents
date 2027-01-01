import OMAStatements.S_mo_145622_c2

open Matrix OMA.S_mo_145622_c2

namespace Update
noncomputable section
variable {n : ℕ} (D : Mat n) (b : Fin n → ℕ) (i : Fin n)

def part : Mat n := columnPart D b i * selector i

lemma pivot {M : Mat n} (h : IsUnit M) (a : ℝ) :
    IsUnit (M + a • part D b i) ↔
    (1 + selector i * M⁻¹ * (a • columnPart D b i) : Matrix Unit Unit ℝ) () () ≠ 0 := by
  have hd := (isUnit_iff_isUnit_det M).mp h
  rw [part, ← Matrix.smul_mul, isUnit_iff_isUnit_det, det_add_mul _ _ hd,
    isUnit_iff_ne_zero, mul_ne_zero_iff, and_iff_right hd.ne_zero, det_unique]

lemma singleStep {M : Mat n} (h : IsUnit M) (a : ℝ) (S : Mat n) :
    step D b i a M⁻¹ S ↔ IsUnit (M + a • part D b i) ∧ S = (M + a • part D b i)⁻¹ := by
  unfold step
  dsimp only
  rw [pivot D b i h a]
  apply and_congr_right
  intro hp
  have hu : IsUnit ((1 : Matrix Unit Unit ℝ)⁻¹ +
      selector i * M⁻¹ * (a • columnPart D b i)) := by
    rw [inv_one, isUnit_iff_isUnit_det, det_unique, isUnit_iff_ne_zero]
    exact hp
  have hw := add_mul_mul_inv_eq_sub M (a • columnPart D b i) 1 (selector i) h isUnit_one hu
  rw [Matrix.mul_one, inv_one, Matrix.mul_assoc _ (selector i) M⁻¹] at hw
  rw [part, ← Matrix.smul_mul, hw]

lemma halfStep {M : Mat n} (h : IsUnit M) (a : ℝ)
    (bad : ¬ IsUnit (M + a • part D b i)) :
    IsUnit (M + (a / 2) • part D b i) := by
  rw [pivot D b i h] at bad ⊢
  simp only [Matrix.mul_smul, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, not_ne_iff] at bad ⊢
  linarith

lemma bridge {M N : Mat n} (h : IsUnit M) (k : IsUnit N) (d : ℝ) :
    ∃ a : ℝ, (a = d ∨ a = 0 ∨ a = d / 2) ∧
      IsUnit (M + a • part D b i) ∧ IsUnit (N + (a - d) • part D b i) := by
  by_cases u : IsUnit (M + d • part D b i)
  · exact ⟨d, Or.inl rfl, u, by simpa using k⟩
  by_cases v : IsUnit (N + (-d) • part D b i)
  · exact ⟨0, Or.inr (Or.inl rfl), by simpa using h, by simpa using v⟩
  refine ⟨d / 2, Or.inr (Or.inr rfl), halfStep D b i h d u, ?_⟩
  rw [show d / 2 - d = -d / 2 by ring]
  exact halfStep D b i k (-d) v

lemma sweepSpec (d : ℝ) (l : List (Fin n)) {M : Mat n} (h : IsUnit M) (S : Mat n) :
    sweep D b d l M⁻¹ S ↔
    let N := M + d • (l.map (part D b)).sum
    IsUnit N ∧ S = N⁻¹ := by
  induction l generalizing M S with
  | nil => simp [sweep, h]
  | cons j l ih =>
    simp only [sweep, List.map_cons, List.sum_cons, smul_add]
    let P := part D b j
    let L := d • (l.map (part D b)).sum
    let N := M + (d • P + L)
    have finish (a : ℝ) : M + a • P + L + (d - a) • P = N := by
      unfold N
      rw [sub_smul]
      abel
    constructor
    · rintro ⟨a, _, T, W, ht, hw, hs⟩
      obtain ⟨u, rfl⟩ := (singleStep D b j h a T).mp ht
      obtain ⟨v, rfl⟩ := (ih u W).mp hw
      have out := (singleStep D b j v (d - a) S).mp hs
      change IsUnit (M + a • P + L + (d - a) • P) ∧ S = (M + a • P + L + (d - a) • P)⁻¹ at out
      rw [finish] at out
      exact out
    · rintro ⟨hn, hs⟩
      obtain ⟨a, ha, u, v⟩ := bridge D b j h hn d
      have mid : IsUnit (M + a • P + L) := by
        have e : M + a • P + L = N + (a - d) • P := by
          unfold N
          rw [sub_smul]
          abel
        rw [e]
        exact v
      refine ⟨a, ha, _, _, (singleStep D b j h a _).mpr ⟨u, rfl⟩,
        (ih u _).mpr ⟨mid, rfl⟩, (singleStep D b j mid (d - a) S).mpr ?_⟩
      change IsUnit (M + a • P + L + (d - a) • P) ∧ S = (M + a • P + L + (d - a) • P)⁻¹
      rw [finish]
      exact ⟨hn, hs⟩

lemma allCols (hb : ∀ i j, b i ≠ b j → D i j = 0) (d : ℝ) {M : Mat n}
    (h : IsUnit M) (S : Mat n) :
    sweep D b d Finset.univ.toList M⁻¹ S ↔ IsUnit (M + d • D) ∧ S = (M + d • D)⁻¹ := by
  have e : ∑ j, part D b j = D := by
    ext r c
    rw [Matrix.sum_apply]
    simp [part, Matrix.mul_apply, columnPart, selector]
    intro hne
    exact (hb r c hne).symm
  rw [sweepSpec D b d _ h, Finset.sum_map_toList, e]

lemma rightSpec (M X : Mat n) : IsUnit M ∧ X = M⁻¹ ↔ M * X = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp h)
  · intro h
    exact ⟨isUnit_iff_exists_inv.mpr ⟨X, h⟩, (inv_eq_right_inv h).symm⟩

lemma scale (A B X : Mat n) {s : ℝ} (hs : 0 < s) :
    (A + s⁻¹ • B) * (s • X) = (s • A + B) * X := by
  rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_add, smul_inv_smul₀ hs.ne']

end
end Update

open Update

theorem OMA.solution : type_of% @OMA.S_mo_145622_c2.main := by
  intro n A B block hA hB uA uB hb t ht Y
  dsimp only
  have sym := ((hA.smul t).add hB).inv
  have good : (IsUnit (t • A + B) ∧ Y = (t • A + B)⁻¹ ∧ Y.IsSymm) ↔
      (t • A + B) * Y = 1 := by
    rw [← rightSpec]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.symm ▸ sym⟩⟩
  rw [good]
  refine ⟨?_, ?_, ?_⟩
  · rw [allCols A (fun _ => 0) (by simp) t uB, add_comm B, rightSpec]
  · rw [allCols B block hb _ uA, rightSpec, scale A B Y ht]
  · intro s hs X hx
    rw [← scale A B X hs, ← rightSpec] at hx
    rw [hx.2, allCols B block hb _ hx.1, rightSpec]
    rw [add_assoc, ← add_smul, show s⁻¹ + (t⁻¹ - s⁻¹) = t⁻¹ by abel, scale A B Y ht]
