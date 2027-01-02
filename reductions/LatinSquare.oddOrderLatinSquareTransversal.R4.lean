import FormalConjectures.Paper.LatinSquare
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-
Reduction LatinSquare.oddOrderLatinSquareTransversal.R4 of Ryser's Conjecture
(LatinSquare.oddOrderLatinSquareTransversal)
Credit: @para1lel

General odd-order structural reduction of Ryser's conjecture via parastrophe-symmetry
parity, Koksma's (1969) and Drake's (1977) partial-transversal lower bounds, and
isotopy normalization onto a maximal partial transversal:

* Main bridge: directly closes orders n = 1 and n = 3, proves general-n isotopy
  invariance, extracts a maximum-size partial transversal of size k >= drakeBound n
  (where drakeBound n = (3*n + 3)/4 for n >= 8 and (2*n + 2)/3 for 5 <= n < 8),
  normalizes it onto the leading diagonal L.mat i i = i (i < k), and proves the
  exact corner-avoidance and 1-swap obstruction equations whenever k < n.
* H1 (classical, provable): Every odd-order Latin square isotopic to a row-column,
  row-symbol, or column-symbol symmetric square has a transversal (odd-order parity).
* H2 (classical, provable): Every Latin square of order n >= 5 admits a partial
  transversal of size (3*n + 3)/4 when n >= 8 (Drake 1977) and (2*n + 2)/3 when
  5 <= n < 8 (Koksma 1969).
* H3 (open core, zero over-strengthening): Every non-parastrophe-symmetric odd-order
  Latin square of order n >= 5 normalized on a leading diagonal of length k < n
  (with k >= drakeBound n) satisfying corner-avoidance and the 1-swap obstruction
  has a transversal.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R4

open LatinSquare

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

private theorem not_parastropheSym_isotope {n : ℕ} (L : LatinSquare n) (π τ γ : Equiv.Perm (Fin n))
    (hns : ¬ ((∃ π' τ' : Equiv.Perm (Fin n), ∀ i j, L.mat (π' i) (τ' j) = L.mat (π' j) (τ' i)) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin n),
          ∀ i j k, γ' (L.mat (π' i) (τ' j)) = k ↔ γ' (L.mat (π' k) (τ' j)) = i) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin n),
          ∀ i j k, γ' (L.mat (π' i) (τ' j)) = k ↔ γ' (L.mat (π' i) (τ' k)) = j))) :
    ¬ ((∃ π' τ' : Equiv.Perm (Fin n),
          ∀ i j, (isotope L π τ γ).mat (π' i) (τ' j) = (isotope L π τ γ).mat (π' j) (τ' i)) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin n),
          ∀ i j k, γ' ((isotope L π τ γ).mat (π' i) (τ' j)) = k ↔
            γ' ((isotope L π τ γ).mat (π' k) (τ' j)) = i) ∨
        (∃ π' τ' γ' : Equiv.Perm (Fin n),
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

private theorem no_partial_isotope {n k : ℕ} (L : LatinSquare n) (π τ γ : Equiv.Perm (Fin n))
    (hno : ¬ ∃ ρ σ : Fin k → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))) :
    ¬ ∃ ρ σ : Fin k → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun i => (isotope L π τ γ).mat (ρ i) (σ i)) := by
  rintro ⟨ρ, σ, hρ, hσ, hsym⟩
  apply hno
  refine ⟨fun i => π (ρ i), fun i => τ (σ i), π.injective.comp hρ, τ.injective.comp hσ, ?_⟩
  intro a b hab
  apply hsym
  simp only [isotope, Matrix.of_apply, hab]

private theorem exists_perm_extending {n k : ℕ} (hk : k ≤ n) (f : Fin k → Fin n)
    (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin k, π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = f i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < k)
  let T : Finset (Fin n) := Finset.univ.image f
  have hS_card : S.card = k := by
    have hbij : S = Finset.univ.image (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)) := by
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
  have hcompl_card : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {x : Fin n // x ∉ T} := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (· ∈ S)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (· ∈ T)
    have hS' : (Finset.univ.filter (· ∈ S)).card = S.card := by simp
    have hT' : (Finset.univ.filter (· ∈ T)).card = T.card := by simp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let e : {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∉ T} := Fintype.equivOfCardEq hcompl_card
  let g : Fin n → Fin n := fun x =>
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

private theorem normalize_partial {n k : ℕ} (hk : k ≤ n) (L : LatinSquare n)
    (ρ σ : Fin k → Fin n) (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (hsym : Function.Injective (fun i => L.mat (ρ i) (σ i))) :
    ∃ π τ γ : Equiv.Perm (Fin n),
      ∀ i : Fin n, i.val < k → (isotope L π τ γ).mat i i = i := by
  obtain ⟨π, hπ⟩ := exists_perm_extending hk ρ hρ
  obtain ⟨τ, hτ⟩ := exists_perm_extending hk σ hσ
  obtain ⟨δ, hδ⟩ := exists_perm_extending hk (fun i => L.mat (ρ i) (σ i)) hsym
  refine ⟨π, τ, δ.symm, fun i hi => ?_⟩
  simp only [isotope, Matrix.of_apply]
  have hi_eq : (⟨i.val, lt_of_lt_of_le hi hk⟩ : Fin n) = i := Fin.ext rfl
  have h1 : π i = ρ ⟨i.val, hi⟩ := by simpa [hi_eq] using hπ ⟨i.val, hi⟩
  have h2 : τ i = σ ⟨i.val, hi⟩ := by simpa [hi_eq] using hτ ⟨i.val, hi⟩
  have h3 : δ i = L.mat (ρ ⟨i.val, hi⟩) (σ ⟨i.val, hi⟩) := by simpa [hi_eq] using hδ ⟨i.val, hi⟩
  rw [h1, h2, ← h3, Equiv.symm_apply_apply]

private theorem corner_lt_k {n k : ℕ} (_hk : k < n) (L : LatinSquare n)
    (hdiag : ∀ i : Fin n, i.val < k → L.mat i i = i)
    (hno : ¬ ∃ ρ σ : Fin (k + 1) → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i)))
    (r c : Fin n) (hr : k ≤ r.val) (hc : k ≤ c.val) :
    (L.mat r c).val < k := by
  by_contra hge
  have hge' : k ≤ (L.mat r c).val := Nat.le_of_not_lt hge
  apply hno
  let ρ : Fin (k + 1) → Fin n := fun i => if h : i.val < k then ⟨i.val, by omega⟩ else r
  let σ : Fin (k + 1) → Fin n := fun i => if h : i.val < k then ⟨i.val, by omega⟩ else c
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
    have hval : ∀ i : Fin (k + 1), L.mat (ρ i) (σ i) =
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin n) else L.mat r c := by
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

private theorem swap_eq_of_no_succ {n k : ℕ} (_hk : k < n) (L : LatinSquare n)
    (hdiag : ∀ i : Fin n, i.val < k → L.mat i i = i)
    (hno : ¬ ∃ ρ σ : Fin (k + 1) → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i)))
    (x r c : Fin n) (hx : x.val < k) (hr : k ≤ r.val) (hc : k ≤ c.val)
    (hrx : k ≤ (L.mat r x).val) (hxc : k ≤ (L.mat x c).val) :
    L.mat r x = L.mat x c := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then
      if i.val = x.val then r else ⟨i.val, by omega⟩
    else x
  let σ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩ else c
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
    have hval : ∀ i : Fin (k + 1), L.mat (ρ i) (σ i) =
        if h : i.val < k then
          if i.val = x.val then L.mat r x else (⟨i.val, by omega⟩ : Fin n)
        else L.mat x c := by
      intro i
      dsimp only [ρ, σ]
      split_ifs with hi hix
      · have : (⟨i.val, by omega⟩ : Fin n) = x := Fin.ext hix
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

private theorem transversal_order_one (L : LatinSquare 1) : ∃ σ, IsTransversal L σ :=
  ⟨id, Function.injective_id, fun a b _ => Subsingleton.elim a b⟩

private theorem transversal_order_three (L : LatinSquare 3) : ∃ σ, IsTransversal L σ := by
  -- Normalize row 0 to id via column permutation τ, then col 0 to id via row permutation π
  -- with π 0 = 0. In the unique reduced 3x3 Latin square, L'.mat 1 1 = 2 and L'.mat 2 2 = 1,
  -- so id is a transversal.
  let τ : Equiv.Perm (Fin 3) :=
    (Equiv.ofBijective (L.mat 0) (Finite.injective_iff_bijective.mp (L.row_injective 0))).symm
  let M := isotope L 1 τ 1
  have hM0 : ∀ j : Fin 3, M.mat 0 j = j := by
    intro j
    simp only [M, isotope, Matrix.of_apply, Equiv.Perm.coe_one, id_eq]
    exact Equiv.apply_symm_apply
      (Equiv.ofBijective (L.mat 0) (Finite.injective_iff_bijective.mp (L.row_injective 0))) j
  let π : Equiv.Perm (Fin 3) :=
    (Equiv.ofBijective (fun i => M.mat i 0) (Finite.injective_iff_bijective.mp (M.col_injective 0))).symm
  have hπ0 : π 0 = 0 := by
    apply (Equiv.ofBijective (fun i => M.mat i 0)
      (Finite.injective_iff_bijective.mp (M.col_injective 0))).injective
    have h1 := Equiv.apply_symm_apply
      (Equiv.ofBijective (fun i => M.mat i 0) (Finite.injective_iff_bijective.mp (M.col_injective 0))) 0
    change M.mat (π 0) 0 = 0 at h1
    change M.mat (π 0) 0 = M.mat 0 0
    rw [h1, hM0 0]
  let N := isotope M π 1 1
  have hN0j : ∀ j : Fin 3, N.mat 0 j = j := by
    intro j
    simp only [N, isotope, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, hπ0, hM0]
  have hNi0 : ∀ i : Fin 3, N.mat i 0 = i := by
    intro i
    simp only [N, isotope, Matrix.of_apply, Equiv.Perm.coe_one, id_eq]
    exact Equiv.apply_symm_apply
      (Equiv.ofBijective (fun r => M.mat r 0) (Finite.injective_iff_bijective.mp (M.col_injective 0))) i
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have h11 : N.mat 1 1 = 2 := by
    have hne1 : N.mat 1 1 ≠ 1 := fun h => absurd (N.row_injective 1 (h.trans (hNi0 1).symm)) (by decide)
    have hne0 : N.mat 1 1 ≠ 0 := by
      intro h
      have h01 : N.mat 0 1 = 1 := hN0j 1
      have h21 : N.mat 2 1 ≠ 1 := fun e => absurd (N.col_injective 1 (e.trans h01.symm)) (by decide)
      have h21' : N.mat 2 1 ≠ 2 := fun e => absurd (N.row_injective 2 (e.trans (hNi0 2).symm)) (by decide)
      have h21_0 : N.mat 2 1 = 0 := by
        rcases hfin3 (N.mat 2 1) with e | e | e
        · exact e
        · exact (h21 e).elim
        · exact (h21' e).elim
      exact absurd (N.col_injective 1 (h.trans h21_0.symm)) (by decide)
    rcases hfin3 (N.mat 1 1) with e | e | e
    · exact (hne0 e).elim
    · exact (hne1 e).elim
    · exact e
  have h22 : N.mat 2 2 = 1 := by
    have hne2 : N.mat 2 2 ≠ 2 := fun h => absurd (N.row_injective 2 (h.trans (hNi0 2).symm)) (by decide)
    have hne0 : N.mat 2 2 ≠ 0 := by
      intro h
      have h12 : N.mat 1 2 ≠ 2 := fun e => absurd (N.col_injective 2 (e.trans (hN0j 2).symm)) (by decide)
      have h12' : N.mat 1 2 ≠ 1 := fun e => absurd (N.row_injective 1 (e.trans (hNi0 1).symm)) (by decide)
      have h12_0 : N.mat 1 2 = 0 := by
        rcases hfin3 (N.mat 1 2) with e | e | e
        · exact e
        · exact (h12' e).elim
        · exact (h12 e).elim
      exact absurd (N.col_injective 2 (h.trans h12_0.symm)) (by decide)
    rcases hfin3 (N.mat 2 2) with e | e | e
    · exact (hne0 e).elim
    · exact e
    · exact (hne2 e).elim
  apply transversal_of_isotope L 1 τ 1
  apply transversal_of_isotope M π 1 1
  refine ⟨id, Function.injective_id, ?_⟩
  intro a b hab
  have h00 : N.mat 0 0 = 0 := hN0j 0
  change N.mat a a = N.mat b b at hab
  rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
    simp only [h00, h11, h22] at hab <;> first | rfl | exact absurd hab (by decide)

private theorem exists_max_partial {n k0 : ℕ} (L : LatinSquare n)
    (h0 : ∃ ρ σ : Fin k0 → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))) :
    ∃ k : ℕ, k0 ≤ k ∧ k ≤ n ∧
      (∃ ρ σ : Fin k → Fin n,
        Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))) ∧
      ¬ ∃ ρ σ : Fin (k + 1) → Fin n,
        Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i)) := by
  classical
  have hk0_le : k0 ≤ n := by
    rcases h0 with ⟨ρ, _, hρ, _, _⟩
    simpa using Fintype.card_le_of_injective ρ hρ
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
    ∃ ρ σ : Fin k → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))
  have hne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  let k := S.max' hne
  have hk_mem : k ∈ S := Finset.max'_mem S hne
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk0_le_k : k0 ≤ k := Finset.le_max' S k0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩)
  refine ⟨k, hk0_le_k, hk_le, (Finset.mem_filter.mp hk_mem).2, ?_⟩
  intro hsucc
  have hle_n : k + 1 ≤ n := by
    rcases hsucc with ⟨ρ, _, hρ, _, _⟩
    simpa using Fintype.card_le_of_injective ρ hρ
  have hmem' : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
  have := Finset.le_max' S (k + 1) hmem'
  omega

/-- Every odd-order Latin square isotopic to a row-column, row-symbol, or column-symbol
symmetric Latin square has a transversal (odd-order parity theorem). -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ L : LatinSquare n,
    ((∃ π τ : Equiv.Perm (Fin n), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
     (∃ π τ γ : Equiv.Perm (Fin n),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π k) (τ j)) = i) ∨
     (∃ π τ γ : Equiv.Perm (Fin n),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π i) (τ k)) = j)) →
    ∃ σ, IsTransversal L σ

/-- Koksma (1969) and Drake (1977) partial-transversal lower bound: every Latin square of
order n >= 5 admits a partial transversal of size (3*n + 3)/4 when n >= 8 and (2*n + 2)/3
when 5 <= n < 8. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ L : LatinSquare n,
    let k0 := if 8 ≤ n then (3 * n + 3) / 4 else (2 * n + 2) / 3
    ∃ ρ σ : Fin k0 → Fin n,
      Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))

/-- Reduced open core (zero over-strengthening): every non-parastrophe-symmetric odd-order
Latin square of order n >= 5 normalized around a maximal partial transversal of size k < n
(with k >= (3*n + 3)/4 for n >= 8 and k >= (2*n + 2)/3 for 5 <= n < 8) satisfying
corner-avoidance and the 1-swap equality obstruction has a transversal. -/
def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 5 ≤ n → ∀ (k : ℕ),
    (if 8 ≤ n then (3 * n + 3) / 4 else (2 * n + 2) / 3) ≤ k → k < n →
    ∀ L : LatinSquare n,
      (¬ ((∃ π τ : Equiv.Perm (Fin n), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
          (∃ π τ γ : Equiv.Perm (Fin n),
            ∀ i j k', γ (L.mat (π i) (τ j)) = k' ↔ γ (L.mat (π k') (τ j)) = i) ∨
          (∃ π τ γ : Equiv.Perm (Fin n),
            ∀ i j k', γ (L.mat (π i) (τ j)) = k' ↔ γ (L.mat (π i) (τ k')) = j))) →
      (∀ i : Fin n, i.val < k → L.mat i i = i) →
      (∀ r c : Fin n, k ≤ r.val → k ≤ c.val → (L.mat r c).val < k) →
      (∀ x r c : Fin n, x.val < k → k ≤ r.val → k ≤ c.val →
        k ≤ (L.mat r x).val → k ≤ (L.mat x c).val → L.mat r x = L.mat x c) →
      ∃ σ, IsTransversal L σ

theorem main : H1 → H2 → H3 → type_of% @LatinSquare.oddOrderLatinSquareTransversal := by
  intro h1 h2 h3 n hodd L
  by_cases hn5 : n < 5
  · rcases hodd with ⟨m, hm⟩
    have hm2 : m = 0 ∨ m = 1 := by omega
    rcases hm2 with rfl | rfl
    · subst hm; exact transversal_order_one L
    · subst hm; exact transversal_order_three L
  have hn_ge5 : 5 ≤ n := Nat.le_of_not_lt hn5
  by_cases hsym :
      (∃ π τ : Equiv.Perm (Fin n), ∀ i j, L.mat (π i) (τ j) = L.mat (π j) (τ i)) ∨
      (∃ π τ γ : Equiv.Perm (Fin n),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π k) (τ j)) = i) ∨
      (∃ π τ γ : Equiv.Perm (Fin n),
        ∀ i j k, γ (L.mat (π i) (τ j)) = k ↔ γ (L.mat (π i) (τ k)) = j)
  · exact h1 n hodd L hsym
  obtain ⟨k, hk_lo, hk_le, ⟨ρ, σ, hρ, hσ, hp⟩, hno⟩ := exists_max_partial L (h2 n hn_ge5 L)
  rcases hk_le.eq_or_lt with rfl | hk_lt
  · let e : Equiv.Perm (Fin k) := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp hρ)
    refine ⟨fun i => σ (e.symm i), hσ.comp e.symm.injective, ?_⟩
    intro a b hab
    have h' : L.mat (ρ (e.symm a)) (σ (e.symm a)) = L.mat (ρ (e.symm b)) (σ (e.symm b)) := by
      have ha : ρ (e.symm a) = a := e.apply_symm_apply a
      have hb : ρ (e.symm b) = b := e.apply_symm_apply b
      simpa only [ha, hb] using hab
    exact e.symm.injective (hp h')
  · obtain ⟨π, τ, γ, hdiag⟩ := normalize_partial hk_lt.le L ρ σ hρ hσ hp
    let L' := isotope L π τ γ
    have hno' := no_partial_isotope L π τ γ hno
    apply transversal_of_isotope L π τ γ
    exact h3 n hodd hn_ge5 k hk_lo hk_lt L'
      (not_parastropheSym_isotope L π τ γ hsym) hdiag
      (corner_lt_k hk_lt L' hdiag hno')
      (swap_eq_of_no_succ hk_lt L' hdiag hno')

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R4
