import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-
Reduction LatinSquare.latinSquareOrder11Transversal.R1.H2.R2 of step
LatinSquare.latinSquareOrder11Transversal.R1.H2
Credit: @para1lel

Structural reduction of the order-11 Ryser transversal problem (for non-group-based
Latin squares) via parastrophe-symmetry parity, Drake's 1977 partial-transversal
lower bound (size >= 9 in order 11), and isotopy normalization onto the leading diagonal:

* H1 (classical, provable): Every Latin square of order 11 isotopic to a row-column,
  row-symbol, or column-symbol symmetric square has a transversal (odd-order parity).
* H2 (classical, provable): Every Latin square of order 11 has a partial transversal
  of size 9 (Drake 1977, 3n/4 bound for n >= 8).
* H3 (open core, zero over-strengthening): Every non-group-based, non-parastrophe-symmetric
  Latin square of order 11 normalized with L.mat i i = i for i < 9, and satisfying either
  the maximal size-9 obstructions (no symbol >= 9 in the bottom-right 2x2 corner and the
  1-swap equality L.mat r x = L.mat x c whenever both entries are >= 9) or the size-10
  near-transversal normalization (L.mat 9 9 = 9 and L.mat 10 10 != 10), has a transversal.
-/

namespace OMA.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R2

open LatinSquare

private def isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11)) : LatinSquare 11 where
  mat := Matrix.of fun i j => γ (L.mat (π i) (τ j))
  row_injective := fun i a b h => by
    simp only [Matrix.of_apply] at h
    exact τ.injective (L.row_injective (π i) (γ.injective h))
  col_injective := fun j a b h => by
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h
    exact π.injective (L.col_injective (τ j) (γ.injective h))

private theorem transversal_of_isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11))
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

private theorem not_groupBased_isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11))
    (hng : ¬ ∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (δ : G ≃ Fin 11),
      ∀ i j, L.mat i j = δ (α i * β j)) :
    ¬ ∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (δ : G ≃ Fin 11),
      ∀ i j, (isotope L π τ γ).mat i j = δ (α i * β j) := by
  rintro ⟨G, inst, α, β, δ, h⟩
  apply hng
  refine ⟨G, inst, π.symm.trans α, τ.symm.trans β, δ.trans γ.symm, fun i j => ?_⟩
  have hij := h (π.symm i) (τ.symm j)
  simp only [isotope, Matrix.of_apply, Equiv.apply_symm_apply] at hij
  simp only [Equiv.trans_apply, ← hij, Equiv.symm_apply_apply]

private theorem not_parastropheSym_isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11))
    (hns : ¬ ((∃ π' τ' : Equiv.Perm (Fin 11), ∀ i j, L.mat (π' i) (τ' j) = L.mat (π' j) (τ' i)) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin 11),
          ∀ i j k, γ' (L.mat (π' i) (τ' j)) = k ↔ γ' (L.mat (π' k) (τ' j)) = i) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin 11),
          ∀ i j k, γ' (L.mat (π' i) (τ' j)) = k ↔ γ' (L.mat (π' i) (τ' k)) = j))) :
    ¬ ((∃ π' τ' : Equiv.Perm (Fin 11),
          ∀ i j, (isotope L π τ γ).mat (π' i) (τ' j) = (isotope L π τ γ).mat (π' j) (τ' i)) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin 11),
          ∀ i j k, γ' ((isotope L π τ γ).mat (π' i) (τ' j)) = k ↔
            γ' ((isotope L π τ γ).mat (π' k) (τ' j)) = i) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin 11),
          ∀ i j k, γ' ((isotope L π τ γ).mat (π' i) (τ' j)) = k ↔
            γ' ((isotope L π τ γ).mat (π' i) (τ' k)) = j)) := by
  intro h
  apply hns
  rcases h with ⟨π', τ', h1⟩ | ⟨π', τ', γ', h2⟩ | ⟨π', τ', γ', h3⟩
  · left
    refine ⟨π'.trans π, τ'.trans τ, fun i j => ?_⟩
    have := h1 i j
    simp only [isotope, Matrix.of_apply] at this
    exact γ.injective this
  · right; left
    refine ⟨π'.trans π, τ'.trans τ, γ.trans γ', fun i j k => ?_⟩
    simpa only [isotope, Matrix.of_apply, Equiv.trans_apply] using h2 i j k
  · right; right
    refine ⟨π'.trans π, τ'.trans τ, γ.trans γ', fun i j k => ?_⟩
    simpa only [isotope, Matrix.of_apply, Equiv.trans_apply] using h3 i j k

private theorem no_partial10_isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11))
    (hno : ¬ ∃ ρ σ : Fin 10 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))) :
    ¬ ∃ ρ σ : Fin 10 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun i => (isotope L π τ γ).mat (ρ i) (σ i)) := by
  rintro ⟨ρ, σ, hρ, hσ, hsym⟩
  apply hno
  refine ⟨fun i => π (ρ i), fun i => τ (σ i), π.injective.comp hρ, τ.injective.comp hσ, ?_⟩
  intro a b hab
  apply hsym
  simp only [isotope, Matrix.of_apply, hab]

private theorem exists_perm_extending {k : ℕ} (hk : k ≤ 11) (f : Fin k → Fin 11)
    (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin 11), ∀ i : Fin k, π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = f i := by
  classical
  let S : Finset (Fin 11) := Finset.univ.filter (fun x : Fin 11 => x.val < k)
  let T : Finset (Fin 11) := Finset.univ.image f
  have hS_card : S.card = k := by
    have hbij : S = Finset.univ.image (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin 11)) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1 := congrArg Fin.val hab; dsimp only at h1; exact Fin.ext h1
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hcompl_card : Fintype.card {x : Fin 11 // x ∉ S} = Fintype.card {x : Fin 11 // x ∉ T} := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11))) (· ∈ S)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11))) (· ∈ T)
    have hS' : (Finset.univ.filter (· ∈ S)).card = S.card := by simp
    have hT' : (Finset.univ.filter (· ∈ T)).card = T.card := by simp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let e : {x : Fin 11 // x ∉ S} ≃ {x : Fin 11 // x ∉ T} := Fintype.equivOfCardEq hcompl_card
  let g : Fin 11 → Fin 11 := fun x =>
    if hx : x.val < k then f ⟨x.val, hx⟩
    else (e ⟨x, by simp [S, hx]⟩).val
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val (hf hab); dsimp only at h1; exact Fin.ext h1
    · exfalso
      have hmem : f ⟨a.val, ha⟩ ∈ T := Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩
      have hnot : (e ⟨b, by simp [S, hb]⟩).val ∉ T := (e ⟨b, by simp [S, hb]⟩).property
      exact hnot (hab ▸ hmem)
    · exfalso
      have hmem : f ⟨b.val, hb⟩ ∈ T := Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, rfl⟩
      have hnot : (e ⟨a, by simp [S, ha]⟩).val ∉ T := (e ⟨a, by simp [S, ha]⟩).property
      exact hnot (hab.symm ▸ hmem)
    · have heq : e ⟨a, by simp [S, ha]⟩ = e ⟨b, by simp [S, hb]⟩ := Subtype.ext hab
      have hsub := e.injective heq
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun i => ?_⟩
  change g ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = f i
  simp only [g, i.isLt, ↓reduceDIte, Fin.eta]

private theorem normalize_partial {k : ℕ} (hk : k ≤ 11) (L : LatinSquare 11)
    (ρ σ : Fin k → Fin 11) (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (hsym : Function.Injective (fun i => L.mat (ρ i) (σ i))) :
    ∃ π τ γ : Equiv.Perm (Fin 11),
      ∀ i : Fin 11, i.val < k → (isotope L π τ γ).mat i i = i := by
  obtain ⟨π, hπ⟩ := exists_perm_extending hk ρ hρ
  obtain ⟨τ, hτ⟩ := exists_perm_extending hk σ hσ
  obtain ⟨δ, hδ⟩ := exists_perm_extending hk (fun i => L.mat (ρ i) (σ i)) hsym
  refine ⟨π, τ, δ.symm, fun i hi => ?_⟩
  simp only [isotope, Matrix.of_apply]
  have hi_eq : (⟨i.val, lt_of_lt_of_le hi hk⟩ : Fin 11) = i := Fin.ext rfl
  have h1 : π i = ρ ⟨i.val, hi⟩ := by simpa [hi_eq] using hπ ⟨i.val, hi⟩
  have h2 : τ i = σ ⟨i.val, hi⟩ := by simpa [hi_eq] using hτ ⟨i.val, hi⟩
  have h3 : δ i = L.mat (ρ ⟨i.val, hi⟩) (σ ⟨i.val, hi⟩) := by simpa [hi_eq] using hδ ⟨i.val, hi⟩
  rw [h1, h2, ← h3, Equiv.symm_apply_apply]

private theorem corner_lt_nine (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < 9 → L.mat i i = i)
    (hno10 : ¬ ∃ ρ σ : Fin 10 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i)))
    (r c : Fin 11) (hr : 9 ≤ r.val) (hc : 9 ≤ c.val) :
    (L.mat r c).val < 9 := by
  by_contra hge
  have hge' : 9 ≤ (L.mat r c).val := Nat.le_of_not_lt hge
  apply hno10
  let ρ : Fin 10 → Fin 11 := fun i => if h : i.val < 9 then ⟨i.val, by omega⟩ else r
  let σ : Fin 10 → Fin 11 := fun i => if h : i.val < 9 then ⟨i.val, by omega⟩ else c
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [ρ] at hab
    split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val hab; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hab; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hab; dsimp only at h1; omega
    · exact Fin.ext (by omega)
  · intro a b hab
    dsimp only [σ] at hab
    split_ifs at hab with ha hb hb
    · have h1 := congrArg Fin.val hab; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hab; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hab; dsimp only at h1; omega
    · exact Fin.ext (by omega)
  · intro a b hab
    have hval : ∀ i : Fin 10, L.mat (ρ i) (σ i) =
        if h : i.val < 9 then (⟨i.val, by omega⟩ : Fin 11) else L.mat r c := by
      intro i
      dsimp only [ρ, σ]
      split_ifs with hi
      · exact hdiag ⟨i.val, by omega⟩ hi
      · rfl
    have hab' := (hval a).symm.trans (hab.trans (hval b))
    split_ifs at hab' with ha hb hb
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · exact Fin.ext (by omega)

private theorem swap_eq_of_no10 (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < 9 → L.mat i i = i)
    (hno10 : ¬ ∃ ρ σ : Fin 10 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i)))
    (x r c : Fin 11) (hx : x.val < 9) (hr : 9 ≤ r.val) (hc : 9 ≤ c.val)
    (hrx : 9 ≤ (L.mat r x).val) (hxc : 9 ≤ (L.mat x c).val) :
    L.mat r x = L.mat x c := by
  by_contra hne
  apply hno10
  let ρ : Fin 10 → Fin 11 := fun i =>
    if h : i.val < 9 then
      if i.val = x.val then r else ⟨i.val, by omega⟩
    else x
  let σ : Fin 10 → Fin 11 := fun i =>
    if h : i.val < 9 then ⟨i.val, by omega⟩ else c
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [ρ] at hab
    split_ifs at hab with ha hax hb hbx hb hbx <;>
      first
      | exact Fin.ext (by omega)
      | (have h1 := congrArg Fin.val hab; dsimp only at h1; omega)
  · intro a b hab
    dsimp only [σ] at hab
    split_ifs at hab with ha hb hb <;>
      first
      | exact Fin.ext (by omega)
      | (have h1 := congrArg Fin.val hab; dsimp only at h1; omega)
  · intro a b hab
    have hval : ∀ i : Fin 10, L.mat (ρ i) (σ i) =
        if h : i.val < 9 then
          if i.val = x.val then L.mat r x else (⟨i.val, by omega⟩ : Fin 11)
        else L.mat x c := by
      intro i
      dsimp only [ρ, σ]
      split_ifs with hi hix
      · have : (⟨i.val, by omega⟩ : Fin 11) = x := Fin.ext hix
        rw [this]
      · exact hdiag ⟨i.val, by omega⟩ hi
      · rfl
    have hab' := (hval a).symm.trans (hab.trans (hval b))
    split_ifs at hab' with ha hax hb hbx hb hbx
    · exact Fin.ext (by omega)
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · exact (hne hab').elim
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · exact (hne hab'.symm).elim
    · have h1 := congrArg Fin.val hab'; dsimp only at h1; omega
    · exact Fin.ext (by omega)

/-- Every Latin square of order 11 isotopic to a row-column, row-symbol, or column-symbol
symmetric Latin square has a transversal. -/
def H1 : Prop :=
  ∀ L : LatinSquare 11,
    ((∃ π τ : Equiv.Perm (Fin 11), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
     (∃ π τ γ : Equiv.Perm (Fin 11),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π k) (τ j)) = i) ∨
     (∃ π τ γ : Equiv.Perm (Fin 11),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π i) (τ k)) = j)) →
    ∃ σ, IsTransversal L σ

/-- Drake's theorem (1977) for order 11: every Latin square of order 11 admits a partial
transversal of size 9. -/
def H2 : Prop :=
  ∀ L : LatinSquare 11,
    ∃ ρ σ : Fin 9 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))

/-- Reduced open core: non-group-based, non-parastrophe-symmetric order-11 Latin squares
normalized around a maximal partial transversal of size 9 (with corner-avoidance and 1-swap
obstructions) or size 10 (near-transversal). -/
def H3 : Prop :=
  ∀ L : LatinSquare 11,
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (γ : G ≃ Fin 11),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ((∃ π τ : Equiv.Perm (Fin 11), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
        (∃ π τ γ : Equiv.Perm (Fin 11),
          ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π k) (τ j)) = i) ∨
        (∃ π τ γ : Equiv.Perm (Fin 11),
          ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π i) (τ k)) = j))) →
    (∀ i : Fin 11, i.val < 9 → L.mat i i = i) →
    (((∀ r c : Fin 11, 9 ≤ r.val → 9 ≤ c.val → (L.mat r c).val < 9) ∧
      (∀ x r c : Fin 11, x.val < 9 → 9 ≤ r.val → 9 ≤ c.val →
        9 ≤ (L.mat r x).val → 9 ≤ (L.mat x c).val → L.mat r x = L.mat x c)) ∨
     (L.mat ⟨9, by decide⟩ ⟨9, by decide⟩ = ⟨9, by decide⟩ ∧
      L.mat ⟨10, by decide⟩ ⟨10, by decide⟩ ≠ ⟨10, by decide⟩)) →
    ∃ σ, IsTransversal L σ

theorem main : H1 → H2 → H3 → OMA.R_LatinSquare_latinSquareOrder11Transversal_R1.H2 := by
  intro h1 h2 h3 L hng
  by_cases hsym :
      (∃ π τ : Equiv.Perm (Fin 11), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
      (∃ π τ γ : Equiv.Perm (Fin 11),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π k) (τ j)) = i) ∨
      (∃ π τ γ : Equiv.Perm (Fin 11),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π i) (τ k)) = j)
  · exact h1 L hsym
  by_cases h10 : ∃ ρ σ : Fin 10 → Fin 11,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))
  · rcases h10 with ⟨ρ, σ, hρ, hσ, hp⟩
    obtain ⟨π, τ, γ, hdiag⟩ := normalize_partial (by decide : 10 ≤ 11) L ρ σ hρ hσ hp
    let L' := isotope L π τ γ
    have hdiag9 : ∀ i : Fin 11, i.val < 9 → L'.mat i i = i := fun i hi => hdiag i (by omega)
    have h9 : L'.mat ⟨9, by decide⟩ ⟨9, by decide⟩ = ⟨9, by decide⟩ :=
      hdiag ⟨9, by decide⟩ (by decide)
    by_cases h10_10 : L'.mat ⟨10, by decide⟩ ⟨10, by decide⟩ = ⟨10, by decide⟩
    · apply transversal_of_isotope L π τ γ
      refine ⟨id, Function.injective_id, ?_⟩
      have hall : ∀ i : Fin 11, (isotope L π τ γ).mat i i = i := by
        intro i
        by_cases hi : i.val < 10
        · exact hdiag i hi
        · have : i = ⟨10, by decide⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
          exact h10_10
      intro a b hab
      dsimp only [id_eq] at hab
      rw [hall a, hall b] at hab
      exact hab
    · apply transversal_of_isotope L π τ γ
      exact h3 L' (not_groupBased_isotope L π τ γ hng)
        (not_parastropheSym_isotope L π τ γ hsym) hdiag9 (Or.inr ⟨h9, h10_10⟩)
  · obtain ⟨ρ, σ, hρ, hσ, hp⟩ := h2 L
    obtain ⟨π, τ, γ, hdiag⟩ := normalize_partial (by decide : 9 ≤ 11) L ρ σ hρ hσ hp
    let L' := isotope L π τ γ
    have hno10' := no_partial10_isotope L π τ γ h10
    apply transversal_of_isotope L π τ γ
    exact h3 L' (not_groupBased_isotope L π τ γ hng)
      (not_parastropheSym_isotope L π τ γ hsym) hdiag
      (Or.inl ⟨corner_lt_nine L' hdiag hno10', swap_eq_of_no10 L' hdiag hno10'⟩)

end OMA.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R2
