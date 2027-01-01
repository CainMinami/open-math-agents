import OMAStatements.S_mo_346123_c3

/-!
# The exact distribution via submodule inversion

Source: https://mathoverflow.net/questions/346123
The predicates for the given diagonal and the Smith form follow @yhay81 in edition 2.
The counting argument works over any finite commutative ring. For two matrices with
the same image, first equate the numbers of right factors with image in each given
submodule. Möbius inversion at the top then gives an invertible right factor.
Thus a column submodule determines the equivalence class, and two applications
of inversion give a test for its type using just single-column counts.
-/

open OMA.S_mo_346123_c3

namespace OMA.P_mo_346123_c3

open scoped Classical

variable {R : Type} [CommRing R] {m : ℕ}

theorem number_ne_zero {X : Type} [Fintype X] (P : X → Prop) :
    number P ≠ 0 ↔ ∃ x, P x := by
  simp only [number, Int.ofNat_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]

theorem number_as_sum {X : Type} [Fintype X] (P : X → Prop) :
    number P = ∑ x, if P x then (1 : ℤ) else 0 :=
  (Finset.sum_boole P Finset.univ).symm

theorem number_congr {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) :
    number P = number Q := congrArg number (funext fun x => propext (h x))

theorem number_equiv {X Y : Type} [Fintype X] [Fintype Y]
    {P : X → Prop} {Q : Y → Prop} (e : X ≃ Y) (h : ∀ x, P x ↔ Q (e x)) :
    number P = number Q :=
  (number_as_sum P).trans ((Fintype.sum_equiv e
    (fun x => if P x then (1 : ℤ) else 0) (fun y => if Q y then 1 else 0)
    (fun x => if_congr (h x) rfl rfl)).trans (number_as_sum Q).symm)

theorem number_pi {X : Type} [Fintype X] {m : ℕ} (P : Fin m → X → Prop) :
    number (fun f : Fin m → X => ∀ j, P j (f j)) = ∏ j, number (P j) := by
  simp only [number, ← Fintype.card_subtype, ← Nat.cast_prod]
  exact congrArg (Nat.cast : ℕ → ℤ)
    ((Fintype.card_congr (Equiv.subtypePiEquivPi (p := P))).trans Fintype.card_pi)

theorem number_partition {X L : Type} [Fintype X] [DecidableEq L]
    (P : X → Prop) (f : X → L) (s : Finset L) :
    number (fun x => f x ∈ s ∧ P x) =
      ∑ y ∈ s, number (fun x => f x = y ∧ P x) := by
  simp only [number_as_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P x
  all_goals simp [hx, Finset.sum_ite_eq]

-- Möbius inversion isolates the exact value of a submodule-valued map.
theorem exact_fiber {X R : Type} [Fintype X] [CommRing R] [Fintype R] {m : ℕ}
    (P : X → Prop) (f : X → Space R m) (H : Space R m) :
    invert (fun K => number (fun x => f x ≤ K ∧ P x)) H =
      number (fun x => f x = H ∧ P x) := by
  let _ := spaces R m
  let _ := Fintype.toLocallyFiniteOrder (α := Space R m)
  refine (IncidenceAlgebra.moebius_inversion_bot
    (fun K => number (fun x => f x = K ∧ P x))
    (fun K => number (fun x => f x ≤ K ∧ P x)) (fun K => ?_) H).symm
  simpa only [Finset.mem_Iic] using number_partition P f (Finset.Iic K)

noncomputable def image (A : Mat R m) : Space R m := LinearMap.range A.mulVecLin

theorem image_le_iff (A : Mat R m) (H : Space R m) :
    image A ≤ H ↔ ∀ j, A.col j ∈ H := by
  rw [image, Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem image_mul_le (A B : Mat R m) : image (A * B) ≤ image A := by
  simp only [image, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

-- Inclusion of column spaces is equivalent to right factorization.
theorem exists_factor {A B : Mat R m} (h : image B ≤ image A) :
    ∃ X : Mat R m, A * X = B := by
  have hl : ∀ j, ∃ x, A.mulVecLin x = B.col j := (image_le_iff B (image A)).mp h
  exact ⟨Matrix.of (fun i j => Classical.choose (hl j) i),
    Matrix.ext_col (fun j => Classical.choose_spec (hl j))⟩

theorem image_one : image (1 : Mat R m) = ⊤ := by
  rw [image, Matrix.mulVecLin_one, LinearMap.range_id]

theorem unit_of_image {A : Mat R m} (h : image A = ⊤) : IsUnit A :=
  (exists_factor (A := A) (B := 1) (le_trans le_top h.ge)).elim
    fun _ he => (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse he)

theorem image_mul_unit (A : Mat R m) {U : Mat R m} (hu : IsUnit U) :
    image (A * U) = image A := by
  have hl := image_mul_le (A * U) (↑hu.unit⁻¹ : Mat R m)
  exact le_antisymm (image_mul_le A U) (by simpa only [mul_assoc, hu.mul_val_inv, mul_one] using hl)

theorem image_top_iff {A : Mat R m} : image A = ⊤ ↔ IsUnit A :=
  ⟨unit_of_image, fun hu => by simpa only [one_mul, image_one] using image_mul_unit 1 hu⟩

theorem image_add_le {X Y : Mat R m} {H : Space R m}
    (hx : image X ≤ H) (hy : image Y ≤ H) : image (X+Y) ≤ H :=
  (image_le_iff _ _).mpr fun j =>
    H.add_mem ((image_le_iff _ _).mp hx j) ((image_le_iff _ _).mp hy j)

theorem image_sub_le {X Y : Mat R m} {H : Space R m}
    (hx : image X ≤ H) (hy : image Y ≤ H) : image (X-Y) ≤ H :=
  (image_le_iff _ _).mpr fun j =>
    H.sub_mem ((image_le_iff _ _).mp hx j) ((image_le_iff _ _).mp hy j)

-- A fixed upper bound on the image is preserved by translation between solutions.
theorem translated_number [Fintype R] {A X Y : Mat R m} {H : Space R m}
    (hx : image X ≤ H) (hy : image Y ≤ H) :
    number (fun Z => image Z ≤ H ∧ A * Z = A * X) =
    number (fun Z => image Z ≤ H ∧ A * Z = A * Y) := by
  refine number_equiv (Equiv.addRight (Y - X)) (fun Z => ?_)
  change _ ↔ image (Z + (Y - X)) ≤ H ∧ A * (Z + (Y - X)) = A * Y
  refine and_congr ⟨fun h => image_add_le h (image_sub_le hy hx),
    fun h => by simpa only [add_sub_cancel_right] using image_sub_le h (image_sub_le hy hx)⟩ ?_
  rw [mul_add, mul_sub, add_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]

theorem transfer_solution {A B C : Mat R m} {H : Space R m}
    (h : image C ≤ image B) (hx : ∃ X, image X ≤ H ∧ A * X = B) :
    ∃ Y, image Y ≤ H ∧ A * Y = C := by
  obtain ⟨X,hX,rfl⟩ := hx
  exact (exists_factor h).elim fun Z hz =>
    ⟨X * Z, (image_mul_le _ _).trans hX, (mul_assoc A X Z).symm.trans hz⟩

-- With that bound fixed, solvability and the count depend only on the target image.
theorem equal_number [Fintype R] (A : Mat R m) {B C : Mat R m}
    (h : image B = image C) (H : Space R m) :
    number (fun X => image X ≤ H ∧ A * X = B) =
    number (fun X => image X ≤ H ∧ A * X = C) := by
  by_cases hex : ∃ X, image X ≤ H ∧ A * X = B
  · obtain ⟨Y,hy,rfl⟩ := transfer_solution h.ge hex
    obtain ⟨X,hx,rfl⟩ := hex
    exact translated_number hx hy
  · exact (of_not_not (fun hn => hex ((number_ne_zero _).mp hn))).trans
      (of_not_not (fun hn => hex (transfer_solution h.le ((number_ne_zero _).mp hn)))).symm

/-- Two square matrices over a finite commutative ring that generate the same
column submodule differ by an invertible column operation. -/
theorem right_unit [Fintype R] {A B : Mat R m} (h : image A = image B) :
    ∃ U : Mat R m, IsUnit U ∧ A * U = B := by
  have he := congrArg (fun g => invert g ⊤) (funext (equal_number A h))
  rw [exact_fiber (fun X => A * X = A) image, exact_fiber (fun X => A * X = B) image] at he
  have hn : number (fun X => image X = ⊤ ∧ A * X = A) ≠ 0 :=
    (number_ne_zero _).mpr ⟨1,image_one,mul_one A⟩
  exact ((number_ne_zero _).mp (he.symm ▸ hn : number
    (fun X => image X = ⊤ ∧ A * X = B) ≠ 0)).imp (fun _ hx => ⟨unit_of_image hx.1,hx.2⟩)

-- The first transform counts independent column choices with exact image.
def columns : Mat R m ≃ (Fin m → Vec R m) where
  toFun A := A.col
  invFun f := Matrix.of (fun i j => f j i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem constrained_product [Fintype R] (P : Fin m → Vec R m → Prop) (H : Space R m) :
    (∏ j, number (fun x => x ∈ H ∧ P j x)) =
      number (fun A : Mat R m => image A ≤ H ∧ ∀ j, P j (A.col j)) := by
  rw [← number_pi (X := Vec R m) (fun j x => x ∈ H ∧ P j x)]
  refine (number_equiv columns (fun A => ?_)).symm
  exact (and_congr (image_le_iff A H) Iff.rfl).trans forall_and.symm

theorem gen_eq [Fintype R] (P : Fin m → Vec R m → Prop) (H : Space R m) :
    gen P H = number (fun A : Mat R m => image A = H ∧ ∀ j, P j (A.col j)) :=
  (congrArg (fun g => invert g H) (funext (constrained_product P))).trans
    (exact_fiber (fun A : Mat R m => ∀ j, P j (A.col j)) image H)

theorem col_scaled (s : Vec R m) (A : Mat R m) (j : Fin m) :
    (A * Matrix.diagonal s).col j = s j • A.col j :=
  funext fun i => (Matrix.mul_diagonal s A i j).trans (mul_comm _ _)

-- The second transform detects the orbit of the requested diagonal.
theorem scaled_count [Fintype R] (s : Vec R m) (K : Space R m) :
    gen (fun j x => s j • x ∈ K) ⊤ =
      number (fun A : Mat R m => image (A * Matrix.diagonal s) ≤ K ∧ IsUnit A) := by
  rw [gen_eq]
  exact number_congr fun A => by simp only [image_top_iff, image_le_iff, col_scaled, and_comm]

theorem weight_eq [Fintype R] (s : Vec R m) (H : Space R m) :
    weight s H = number (fun A : Mat R m => image (A * Matrix.diagonal s) = H ∧ IsUnit A) :=
  (congrArg (fun g => invert g H) (funext (scaled_count s))).trans
    (exact_fiber IsUnit (fun A => image (A * Matrix.diagonal s)) H)

theorem weight_ne_zero [Fintype R] (s : Vec R m) (H : Space R m) :
    weight s H ≠ 0 ↔ ∃ U : Mat R m, image (U * Matrix.diagonal s) = H ∧ IsUnit U := by
  rw [weight_eq, number_ne_zero]

theorem weight_iff_equivalence [Fintype R] (s : Vec R m) (A : Mat R m) :
    weight s (image A) ≠ 0 ↔
      ∃ U V : Mat R m, IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = Matrix.diagonal s := by
  rw [weight_ne_zero]
  constructor
  · rintro ⟨U,he,hu⟩
    obtain ⟨V,hv,hv'⟩ := right_unit he.symm
    exact ⟨↑hu.unit⁻¹,V,Matrix.isUnits_det_units _,(Matrix.isUnit_iff_isUnit_det _).mp hv,
      by rw [mul_assoc, hv', ← mul_assoc, hu.val_inv_mul, one_mul]⟩
  · rintro ⟨U,V,hu,hv,he⟩
    have hU := (Matrix.isUnit_iff_isUnit_det _).mpr hu
    refine ⟨↑hU.unit⁻¹, ?_, (hU.unit⁻¹).isUnit⟩
    rw [← he, ← mul_assoc, ← mul_assoc, hU.val_inv_mul, one_mul,
      image_mul_unit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hv)]

theorem lower_iff (d : Vec R m) (A : Mat R m) :
    IsLowerWithDiag A d ↔ ∀ j, column d j (A.col j) :=
  ⟨fun h j => ⟨fun i hij => h.1 i j hij, h.2 j⟩,
    fun h => ⟨fun i j hij => (h j).1 i hij, fun j => (h j).2⟩⟩

theorem smith_iff [Fintype R] (s : Fin m → ℕ)
    (hs : ∀ i j, i ≤ j → s i ∣ s j) (A : Mat R m) :
    HasSmithForm A s ↔ weight (fun j => (s j : R)) (image A) ≠ 0 :=
  (and_iff_right hs).trans (weight_iff_equivalence _ A).symm

-- Assemble the distribution by summing the selected fibres.
theorem number_sum_where {X L : Type} [Fintype X] [Fintype L]
    (P : X → Prop) (f : X → L) (q : L → Prop) [DecidablePred q] :
    number (fun x => q (f x) ∧ P x) =
      ∑ y : L, if q y then number (fun x => f x = y ∧ P x) else 0 := by
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter] using
    number_partition P f (Finset.univ.filter q)

theorem distribution [Fintype R] (d : Vec R m) (s : Fin m → ℕ)
    (hs : ∀ i j, i ≤ j → s i ∣ s j) :
    number (fun A : Mat R m => IsLowerWithDiag A d ∧ HasSmithForm A s) =
      frequency d (fun i => (s i : R)) := by
  let _ := spaces R m
  have h := number_sum_where (fun A : Mat R m => ∀ j, column d j (A.col j))
    image (fun H => weight (fun j => (s j : R)) H ≠ 0)
  simpa only [frequency, gen_eq, lower_iff, smith_iff s hs, and_comm] using h

end OMA.P_mo_346123_c3

theorem OMA.solution : type_of% @OMA.S_mo_346123_c3.main :=
  fun _ _ _ _ d s _ hs => OMA.P_mo_346123_c3.distribution d s hs
