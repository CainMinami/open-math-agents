import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R4
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-
Proof of LatinSquare.oddOrderLatinSquareTransversal.R4.H1
Credit: @para1lel

Odd-order parastrophe-symmetry parity theorem: every Latin square of arbitrary
odd order n isotopic to a row-column symmetric, row-symbol symmetric, or
column-symbol symmetric square has a transversal.
-/

open LatinSquare

private theorem odd_sym_diag_transversal {n : ℕ} (hodd : Odd n) (M : LatinSquare n)
    (hsym : ∀ i j, M.mat i j = M.mat j i) :
    Function.Injective (fun i => M.mat i i) := by
  classical
  suffices hsurj : Function.Surjective (fun i => M.mat i i) from
    Finite.injective_iff_surjective.mpr hsurj
  intro s
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => M.mat p.1 p.2 = s)
  have hS_card : S.card = n := by
    have hbij : S = Finset.univ.image (fun i : Fin n =>
        (i, Classical.choose (Finite.surjective_of_injective (M.row_injective i) s))) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hij
        refine ⟨i, Prod.ext rfl ?_⟩
        exact M.row_injective i ((Classical.choose_spec
          (Finite.surjective_of_injective (M.row_injective i) s)).trans hij.symm)
      · rintro ⟨i', hi'⟩
        cases hi'
        exact Classical.choose_spec (Finite.surjective_of_injective (M.row_injective i) s)
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact congrArg Prod.fst hab
  let D : Finset (Fin n × Fin n) := S.filter (fun p => p.1 = p.2)
  let O : Finset (Fin n × Fin n) := S.filter (fun p => p.1 ≠ p.2)
  have hpart : D.card + O.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun p : Fin n × Fin n => p.1 = p.2)
    rw [hS_card] at this
    exact this
  let Olt : Finset (Fin n × Fin n) := O.filter (fun p => p.1 < p.2)
  let Ogt : Finset (Fin n × Fin n) := O.filter (fun p => p.2 < p.1)
  have hO_union : O = Olt ∪ Ogt := by
    ext p
    simp only [O, Olt, Ogt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hpS, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hpS, hne⟩, h⟩
      · exact Or.inr ⟨⟨hpS, hne⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hO_disj : Disjoint Olt Ogt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hO_eq : Ogt.card = Olt.card := by
    have himg : Ogt = Olt.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [Olt, Ogt, O, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro ⟨⟨hij, hne⟩, hji⟩
        refine ⟨j, i, ⟨⟨?_, hne.symm⟩, hji⟩, rfl, rfl⟩
        rw [hsym j i]; exact hij
      · rintro ⟨a, b, ⟨⟨hab, hne⟩, hlt⟩, rfl, rfl⟩
        refine ⟨⟨?_, hne.symm⟩, hlt⟩
        rw [hsym b a]; exact hab
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
  have hO_even : Even O.card := by
    rw [hO_union, Finset.card_union_of_disjoint hO_disj, hO_eq]
    exact ⟨Olt.card, rfl⟩
  have hD_pos : 0 < D.card := by
    rcases hodd with ⟨m, rfl⟩
    rcases hO_even with ⟨k, hk⟩
    omega
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hD_pos
  have hmemS := (Finset.mem_filter.mp hij).1
  have heq : i = j := (Finset.mem_filter.mp hij).2
  subst heq
  exact ⟨i, (Finset.mem_filter.mp hmemS).2⟩

private def isotope {n : ℕ} (L : LatinSquare n) (π τ γ : Equiv.Perm (Fin n)) : LatinSquare n where
  mat := Matrix.of fun i j => γ (L.mat (π i) (τ j))
  row_injective := fun i a b h => by
    simp only [Matrix.of_apply] at h
    exact τ.injective (L.row_injective (π i) (γ.injective h))
  col_injective := fun j a b h => by
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h
    exact π.injective (L.col_injective (τ j) (γ.injective h))

private theorem transversal_of_isotope {n : ℕ} (L : LatinSquare n) (π τ γ : Equiv.Perm (Fin n))
    (h : ∃ σ, IsTransversal (isotope L π τ γ) σ) : ∃ σ, IsTransversal L σ := by
  rcases h with ⟨σ, hσ, hsym⟩
  refine ⟨fun i => τ (σ (π.symm i)), ?_, ?_⟩
  · intro a b hab
    exact π.symm.injective (hσ (τ.injective hab))
  · intro a b hab
    have h' : (isotope L π τ γ).mat (π.symm a) (σ (π.symm a)) =
        (isotope L π τ γ).mat (π.symm b) (σ (π.symm b)) := by
      simp only [isotope, Matrix.of_apply, Equiv.apply_symm_apply, hab]
    exact π.symm.injective (hsym h')

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R4.H1 := by
  classical
  intro n hodd L hsym
  rcases hsym with ⟨π, τ, hrc⟩ | ⟨π, τ, γ, hrs⟩ | ⟨π, τ, γ, hcs⟩
  · let M := isotope L π τ 1
    have hM_sym : ∀ i j, M.mat i j = M.mat j i := fun i j => by
      simpa only [M, isotope, Matrix.of_apply, Equiv.Perm.coe_one, id_eq] using hrc i j
    apply transversal_of_isotope L π τ 1
    exact ⟨id, Function.injective_id, odd_sym_diag_transversal hodd M hM_sym⟩
  · let M := isotope L π τ γ
    have hM_rs : ∀ i j k, M.mat i j = k ↔ M.mat k j = i := fun i j k => by
      simpa only [M, isotope, Matrix.of_apply] using hrs i j k
    let colOf : Fin n → Fin n → Fin n := fun i k =>
      Classical.choose (Finite.surjective_of_injective (M.row_injective i) k)
    have hcolOf : ∀ i k, M.mat i (colOf i k) = k := fun i k =>
      Classical.choose_spec (Finite.surjective_of_injective (M.row_injective i) k)
    let N : LatinSquare n := {
      mat := Matrix.of colOf
      row_injective := fun i a b hab => by
        simp only [Matrix.of_apply] at hab
        have h1 := hcolOf i a
        have h2 := hcolOf i b
        rw [hab] at h1
        exact h1.symm.trans h2
      col_injective := fun k a b hab => by
        simp only [Matrix.transpose_apply, Matrix.of_apply] at hab
        have h1 := hcolOf a k
        have h2 := hcolOf b k
        rw [hab] at h1
        exact M.col_injective (colOf b k) (h1.trans h2.symm)
    }
    have hN_sym : ∀ i k, N.mat i k = N.mat k i := by
      intro i k
      simp only [N, Matrix.of_apply]
      have h1 : M.mat k (colOf i k) = i := (hM_rs i (colOf i k) k).mp (hcolOf i k)
      have h2 : M.mat k (colOf k i) = i := hcolOf k i
      exact M.row_injective k (h1.trans h2.symm)
    have hdiag : Function.Injective (fun i => colOf i i) :=
      odd_sym_diag_transversal hodd N hN_sym
    apply transversal_of_isotope L π τ γ
    refine ⟨fun i => colOf i i, hdiag, ?_⟩
    intro a b hab
    change M.mat a (colOf a a) = M.mat b (colOf b b) at hab
    rw [hcolOf, hcolOf] at hab
    exact hab
  · let M := isotope L π τ γ
    have hM_cs : ∀ i j k, M.mat i j = k ↔ M.mat i k = j := fun i j k => by
      simpa only [M, isotope, Matrix.of_apply] using hcs i j k
    let rowOf : Fin n → Fin n → Fin n := fun j k =>
      Classical.choose (Finite.surjective_of_injective (M.col_injective j) k)
    have hrowOf : ∀ j k, M.mat (rowOf j k) j = k := fun j k =>
      Classical.choose_spec (Finite.surjective_of_injective (M.col_injective j) k)
    let N : LatinSquare n := {
      mat := Matrix.of rowOf
      row_injective := fun j a b hab => by
        simp only [Matrix.of_apply] at hab
        have h1 := hrowOf j a
        have h2 := hrowOf j b
        rw [hab] at h1
        exact h1.symm.trans h2
      col_injective := fun k a b hab => by
        simp only [Matrix.transpose_apply, Matrix.of_apply] at hab
        have h1 := hrowOf a k
        have h2 := hrowOf b k
        rw [hab] at h1
        exact M.row_injective (rowOf b k) (h1.trans h2.symm)
    }
    have hN_sym : ∀ j k, N.mat j k = N.mat k j := by
      intro j k
      simp only [N, Matrix.of_apply]
      have h1 : M.mat (rowOf j k) k = j := (hM_cs (rowOf j k) j k).mp (hrowOf j k)
      have h2 : M.mat (rowOf k j) k = j := hrowOf k j
      exact M.col_injective k (h1.trans h2.symm)
    have hdiag : Function.Injective (fun j => rowOf j j) :=
      odd_sym_diag_transversal hodd N hN_sym
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j => rowOf j j)
      (Finite.injective_iff_bijective.mp hdiag)
    apply transversal_of_isotope L π τ γ
    refine ⟨e.symm, e.symm.injective, ?_⟩
    intro a b hab
    have ha : M.mat a (e.symm a) = e.symm a := by
      have h := hrowOf (e.symm a) (e.symm a)
      have he : rowOf (e.symm a) (e.symm a) = a := e.apply_symm_apply a
      rwa [he] at h
    have hb : M.mat b (e.symm b) = e.symm b := by
      have h := hrowOf (e.symm b) (e.symm b)
      have he : rowOf (e.symm b) (e.symm b) = b := e.apply_symm_apply b
      rwa [he] at h
    dsimp only at hab
    rw [ha, hb] at hab
    exact e.symm.injective hab
