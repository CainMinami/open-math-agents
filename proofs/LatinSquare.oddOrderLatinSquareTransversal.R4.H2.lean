import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R4
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
Proof of LatinSquare.oddOrderLatinSquareTransversal.R4.H2
Credit: @para1lel

Unified proof of Koksma's theorem (1969, k >= (2n + 2)/3 for all n >= 5) and
Drake's theorem (1977, k >= (3n + 3)/4 for all n >= 8) for partial transversals
in Latin squares of arbitrary order n >= 5.

Proof sketch: By induction on k, assuming a maximal partial transversal of size k
normalized to L.mat i i = i for i < k, with d = n - k:
- If d >= 2 and 3 * k < 2 * n, then |A_a| + |B_a| <= d for every a < k, so
  summing gives 2 d^2 <= k d, hence 2 d <= k, contradicting 3 k < 2 n (Koksma).
- If d >= 3 and 4 * k < 3 * n, then |A_a| + |B_a| + |M_a| <= d for every a < k,
  so summing gives 3 d^2 <= k d, hence 3 d <= k, contradicting 4 k < 3 n (Drake).
-/

open LatinSquare

private def isotope {n : ℕ} (L : LatinSquare n) (π τ γ : Equiv.Perm (Fin n)) : LatinSquare n where
  mat := Matrix.of fun i j => γ (L.mat (π i) (τ j))
  row_injective := fun i a b h => by
    simp only [Matrix.of_apply] at h
    exact τ.injective (L.row_injective (π i) (γ.injective h))
  col_injective := fun j a b h => by
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h
    exact π.injective (L.col_injective (τ j) (γ.injective h))

private def HasPartial {n : ℕ} (L : LatinSquare n) (k : ℕ) : Prop :=
  ∃ ρ σ : Fin k → Fin n,
    Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))

private theorem hasPartial_of_isotope {n k : ℕ} {L : LatinSquare n}
    {π τ γ : Equiv.Perm (Fin n)} (h : HasPartial (isotope L π τ γ) k) : HasPartial L k := by
  rcases h with ⟨ρ, σ, hρ, hσ, hsym⟩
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
    (hp : HasPartial L k) :
    ∃ π τ γ : Equiv.Perm (Fin n),
      ∀ i : Fin n, i.val < k → (isotope L π τ γ).mat i i = i := by
  rcases hp with ⟨ρ, σ, hρ, hσ, hsym⟩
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
    (hno : ¬ HasPartial L (k + 1))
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
    (hno : ¬ HasPartial L (k + 1))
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

private theorem corner_forces_A_eq {n k : ℕ} (_hk : k < n) (L : LatinSquare n)
    (hdiag : ∀ i : Fin n, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (a r0 c0 r : Fin n) (ha : a.val < k) (hr0 : k ≤ r0.val) (hc0 : k ≤ c0.val)
    (hM : L.mat r0 c0 = a) (hr : k ≤ r.val) (hra : k ≤ (L.mat r a).val) :
    r = r0 := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then
      if i.val = a.val then r0 else ⟨i.val, by omega⟩
    else r
  let σ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then
      if i.val = a.val then c0 else ⟨i.val, by omega⟩
    else a
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only [ρ] at hxy
    split_ifs at hxy with hx hxa hy hya hy hya
    · exact Fin.ext (by omega)
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact (hne hxy.symm).elim
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact (hne hxy).elim
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact Fin.ext (by omega)
  · intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hxa hy hya hy hya <;>
      first
      | exact Fin.ext (by omega)
      | (have h1 := congrArg Fin.val hxy; dsimp only at h1; omega)
  · intro x y hxy
    have hval : ∀ i : Fin (k + 1), L.mat (ρ i) (σ i) =
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin n) else L.mat r a := by
      intro i
      dsimp only [ρ, σ]
      split_ifs with hi hia
      · rw [hM]; exact Fin.ext hia.symm
      · exact hdiag ⟨i.val, by omega⟩ hi
      · rfl
    have hxy' := (hval x).symm.trans (hxy.trans (hval y))
    split_ifs at hxy' with hx hy hy
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; omega
    · exact Fin.ext (by omega)

private theorem corner_forces_B_eq {n k : ℕ} (_hk : k < n) (L : LatinSquare n)
    (hdiag : ∀ i : Fin n, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (a r0 c0 c : Fin n) (ha : a.val < k) (hr0 : k ≤ r0.val) (hc0 : k ≤ c0.val)
    (hM : L.mat r0 c0 = a) (hc : k ≤ c.val) (hac : k ≤ (L.mat a c).val) :
    c = c0 := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then
      if i.val = a.val then r0 else ⟨i.val, by omega⟩
    else a
  let σ : Fin (k + 1) → Fin n := fun i =>
    if h : i.val < k then
      if i.val = a.val then c0 else ⟨i.val, by omega⟩
    else c
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only [ρ] at hxy
    split_ifs at hxy with hx hxa hy hya hy hya <;>
      first
      | exact Fin.ext (by omega)
      | (have h1 := congrArg Fin.val hxy; dsimp only at h1; omega)
  · intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hxa hy hya hy hya
    · exact Fin.ext (by omega)
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact (hne hxy.symm).elim
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact (hne hxy).elim
    · have h1 := congrArg Fin.val hxy; dsimp only at h1; omega
    · exact Fin.ext (by omega)
  · intro x y hxy
    have hval : ∀ i : Fin (k + 1), L.mat (ρ i) (σ i) =
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin n) else L.mat a c := by
      intro i
      dsimp only [ρ, σ]
      split_ifs with hi hia
      · rw [hM]; exact Fin.ext hia.symm
      · exact hdiag ⟨i.val, by omega⟩ hi
      · rfl
    have hxy' := (hval x).symm.trans (hxy.trans (hval y))
    split_ifs at hxy' with hx hy hy
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; exact Fin.ext h1
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; omega
    · have h1 := congrArg Fin.val hxy'; dsimp only at h1; omega
    · exact Fin.ext (by omega)

private theorem no_max_below_bound {n k : ℕ} (hk_lt : k < n)
    (hcond : (2 ≤ n - k ∧ 3 * k < 2 * n) ∨ (3 ≤ n - k ∧ 4 * k < 3 * n))
    (L : LatinSquare n)
    (hdiag : ∀ i : Fin n, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1)) : False := by
  classical
  let d := n - k
  have hd2 : 2 ≤ d := by rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  let I : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < k)
  let O : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => k ≤ x.val)
  have hI_card : I.card = k := by
    have hbij : I = Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin n)) := by
      ext x
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; have h1 := congrArg Fin.val hab; dsimp only at h1; exact Fin.ext h1
  have hO_card : O.card = d := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun x : Fin n => x.val < k)
    have hOeq : O = Finset.univ.filter (fun x : Fin n => ¬ x.val < k) := by
      ext x; simp [O]
    rw [← hOeq] at hpart
    have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    change I.card + O.card = (Finset.univ : Finset (Fin n)).card at hpart
    omega
  let A : Fin n → Finset (Fin n) := fun a =>
    O.filter (fun r => k ≤ (L.mat r a).val)
  let B : Fin n → Finset (Fin n) := fun a =>
    O.filter (fun c => k ≤ (L.mat a c).val)
  let M : Fin n → Finset (Fin n × Fin n) := fun a =>
    (O ×ˢ O).filter (fun p => L.mat p.1 p.2 = a)
  have hsumM : ∑ a ∈ I, (M a).card = d * d := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := O ×ˢ O) (t := I) (f := fun p : Fin n × Fin n => L.mat p.1 p.2)
    have hmaps : ∀ p ∈ O ×ˢ O, L.mat p.1 p.2 ∈ I := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        corner_lt_k hk_lt L hdiag hno p.1 p.2 (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2⟩
    have h1 := hfib hmaps
    rw [Finset.card_product, hO_card] at h1
    exact h1.symm
  have hsumA : ∑ a ∈ I, (A a).card = d * d := by
    let P : Finset (Fin n × Fin n) := (O ×ˢ I).filter (fun p => k ≤ (L.mat p.1 p.2).val)
    have hP_card : P.card = d * d := by
      have hbij : P = (O ×ˢ O).image (fun q : Fin n × Fin n =>
          (q.1, Classical.choose (Finite.surjective_of_injective (L.row_injective q.1) q.2))) := by
        ext ⟨r, c⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
          Prod.mk.injEq]
        constructor
        · intro ⟨⟨hrO, hcI⟩, hrc⟩
          refine ⟨r, L.mat r c, ⟨hrO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩⟩, rfl, ?_⟩
          exact L.row_injective r (Classical.choose_spec
            (Finite.surjective_of_injective (L.row_injective r) (L.mat r c)))
        · rintro ⟨r', s, ⟨hrO, hsO⟩, rfl, rfl⟩
          have hspec : L.mat r' (Classical.choose (Finite.surjective_of_injective (L.row_injective r') s)) = s :=
            Classical.choose_spec (Finite.surjective_of_injective (L.row_injective r') s)
          have hs_ge : k ≤ s.val := (Finset.mem_filter.mp hsO).2
          have hr_ge : k ≤ r'.val := (Finset.mem_filter.mp hrO).2
          have hc_lt : (Classical.choose (Finite.surjective_of_injective (L.row_injective r') s)).val < k := by
            by_contra hcge
            have := corner_lt_k hk_lt L hdiag hno r'
              (Classical.choose (Finite.surjective_of_injective (L.row_injective r') s))
              hr_ge (Nat.le_of_not_lt hcge)
            rw [hspec] at this
            omega
          refine ⟨⟨hrO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt⟩⟩, ?_⟩
          rw [hspec]; exact hs_ge
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_product, hO_card]
      · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
        simp only [Prod.mk.injEq] at hpq
        rcases hpq with ⟨rfl, h2⟩
        have hp_spec := Classical.choose_spec (Finite.surjective_of_injective (L.row_injective p1) p2)
        have hq_spec := Classical.choose_spec (Finite.surjective_of_injective (L.row_injective p1) q2)
        rw [h2] at hp_spec
        exact Prod.ext rfl (hp_spec.symm.trans hq_spec)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := P) (t := I) (f := Prod.snd) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
    rw [hP_card] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have himg : P.filter (fun p => p.2 = a) = (A a).image (fun r => (r, a)) := by
      ext ⟨r, c⟩
      simp only [P, A, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hrO, _⟩, hrc⟩, rfl⟩
        exact ⟨r, ⟨hrO, hrc⟩, rfl, rfl⟩
      · rintro ⟨r', ⟨hrO, hrc⟩, rfl, rfl⟩
        exact ⟨⟨⟨hrO, ha⟩, hrc⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective]
    intro r1 r2 h; exact congrArg Prod.fst h
  have hsumB : ∑ a ∈ I, (B a).card = d * d := by
    let Q : Finset (Fin n × Fin n) := (I ×ˢ O).filter (fun p => k ≤ (L.mat p.1 p.2).val)
    have hQ_card : Q.card = d * d := by
      have hbij : Q = (O ×ˢ O).image (fun q : Fin n × Fin n =>
          (Classical.choose (Finite.surjective_of_injective (L.col_injective q.1) q.2), q.1)) := by
        ext ⟨r, c⟩
        simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
          Prod.mk.injEq]
        constructor
        · intro ⟨⟨hrI, hcO⟩, hrc⟩
          refine ⟨c, L.mat r c, ⟨hcO, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩⟩, ?_, rfl⟩
          exact L.col_injective c (Classical.choose_spec
            (Finite.surjective_of_injective (L.col_injective c) (L.mat r c)))
        · rintro ⟨c', s, ⟨hcO, hsO⟩, rfl, rfl⟩
          have hspec : L.mat (Classical.choose (Finite.surjective_of_injective (L.col_injective c') s)) c' = s :=
            Classical.choose_spec (Finite.surjective_of_injective (L.col_injective c') s)
          have hs_ge : k ≤ s.val := (Finset.mem_filter.mp hsO).2
          have hc_ge : k ≤ c'.val := (Finset.mem_filter.mp hcO).2
          have hr_lt : (Classical.choose (Finite.surjective_of_injective (L.col_injective c') s)).val < k := by
            by_contra hrge
            have := corner_lt_k hk_lt L hdiag hno
              (Classical.choose (Finite.surjective_of_injective (L.col_injective c') s)) c'
              (Nat.le_of_not_lt hrge) hc_ge
            rw [hspec] at this
            omega
          refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, hcO⟩, ?_⟩
          rw [hspec]; exact hs_ge
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_product, hO_card]
      · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
        simp only [Prod.mk.injEq] at hpq
        rcases hpq with ⟨h2, rfl⟩
        have hp_spec := Classical.choose_spec (Finite.surjective_of_injective (L.col_injective p1) p2)
        have hq_spec := Classical.choose_spec (Finite.surjective_of_injective (L.col_injective p1) q2)
        rw [h2] at hp_spec
        exact Prod.ext rfl (hp_spec.symm.trans hq_spec)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Q) (t := I) (f := Prod.fst) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [hQ_card] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have himg : Q.filter (fun p => p.1 = a) = (B a).image (fun c => (a, c)) := by
      ext ⟨r, c⟩
      simp only [Q, B, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, hcO⟩, hrc⟩, rfl⟩
        exact ⟨c, ⟨hcO, hrc⟩, rfl, rfl⟩
      · rintro ⟨c', ⟨hcO, hrc⟩, rfl, rfl⟩
        exact ⟨⟨⟨ha, hcO⟩, hrc⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective]
    intro c1 c2 h; exact congrArg Prod.snd h
  have hAB_le : ∀ a ∈ I, (A a).card + (B a).card ≤ d := by
    intro a haI
    have ha : a.val < k := (Finset.mem_filter.mp haI).2
    have hA_le : (A a).card ≤ d := by
      rw [← hO_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hB_le : (B a).card ≤ d := by
      rw [← hO_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hA0 : (A a).card = 0
    · omega
    by_cases hB0 : (B a).card = 0
    · omega
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
    have hA_sub : A a ⊆ {r0} := by
      intro r hr
      rw [Finset.mem_singleton]
      have hr' := Finset.mem_filter.mp hr
      have hr0' := Finset.mem_filter.mp hr0
      have hc0' := Finset.mem_filter.mp hc0
      have e1 := swap_eq_of_no_succ hk_lt L hdiag hno a r c0 ha
        (Finset.mem_filter.mp hr'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr'.2 hc0'.2
      have e2 := swap_eq_of_no_succ hk_lt L hdiag hno a r0 c0 ha
        (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr0'.2 hc0'.2
      exact L.col_injective a (e1.trans e2.symm)
    have hB_sub : B a ⊆ {c0} := by
      intro c hc
      rw [Finset.mem_singleton]
      have hc' := Finset.mem_filter.mp hc
      have hr0' := Finset.mem_filter.mp hr0
      have hc0' := Finset.mem_filter.mp hc0
      have e1 := swap_eq_of_no_succ hk_lt L hdiag hno a r0 c ha
        (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc'.1).2 hr0'.2 hc'.2
      have e2 := swap_eq_of_no_succ hk_lt L hdiag hno a r0 c0 ha
        (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr0'.2 hc0'.2
      exact L.row_injective a (e1.symm.trans e2)
    have hA1 : (A a).card ≤ 1 := Finset.card_le_card hA_sub
    have hB1 : (B a).card ≤ 1 := Finset.card_le_card hB_sub
    omega
  rcases hcond with ⟨_, hk_koksma⟩ | ⟨hd3, hk_drake⟩
  · have hsum_le : ∑ a ∈ I, ((A a).card + (B a).card) ≤ ∑ _a ∈ I, d :=
      Finset.sum_le_sum hAB_le
    rw [Finset.sum_add_distrib, hsumA, hsumB, Finset.sum_const, hI_card, smul_eq_mul] at hsum_le
    have : 2 * d * d ≤ k * d := by nlinarith
    have : 2 * d ≤ k := Nat.le_of_mul_le_mul_right this (by omega : 0 < d)
    omega
  · have hpt : ∀ a ∈ I, (A a).card + (B a).card + (M a).card ≤ d := by
      intro a haI
      have ha : a.val < k := (Finset.mem_filter.mp haI).2
      have hM_le : (M a).card ≤ d := by
        rw [← hO_card]
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p hp q hq hfst
          have hpM := (Finset.mem_filter.mp hp).2
          have hqM := (Finset.mem_filter.mp hq).2
          have h1 : p.1 = q.1 := hfst
          rw [← h1] at hqM
          exact Prod.ext h1 (L.row_injective p.1 (hpM.trans hqM.symm))
      by_cases hM0 : (M a).card = 0
      · rw [hM0, add_zero]; exact hAB_le a haI
      · by_cases hM1 : (M a).card = 1
        · obtain ⟨⟨r0, c0⟩, hp⟩ := Finset.card_pos.mp (by omega : 0 < (M a).card)
          have hp' := Finset.mem_filter.mp hp
          have hpO := Finset.mem_product.mp hp'.1
          have hA_sub : A a ⊆ {r0} := by
            intro r hr
            rw [Finset.mem_singleton]
            have hr' := Finset.mem_filter.mp hr
            exact corner_forces_A_eq hk_lt L hdiag hno a r0 c0 r ha
              (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
              (Finset.mem_filter.mp hr'.1).2 hr'.2
          have hB_sub : B a ⊆ {c0} := by
            intro c hc
            rw [Finset.mem_singleton]
            have hc' := Finset.mem_filter.mp hc
            exact corner_forces_B_eq hk_lt L hdiag hno a r0 c0 c ha
              (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
              (Finset.mem_filter.mp hc'.1).2 hc'.2
          have hA1 : (A a).card ≤ 1 := Finset.card_le_card hA_sub
          have hB1 : (B a).card ≤ 1 := Finset.card_le_card hB_sub
          omega
        · have hM2 : 1 < (M a).card := by omega
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hM2
          have hp' := Finset.mem_filter.mp hp
          have hq' := Finset.mem_filter.mp hq
          have hpO := Finset.mem_product.mp hp'.1
          have hqO := Finset.mem_product.mp hq'.1
          have hr_ne : p.1 ≠ q.1 := by
            intro h1
            apply hpq
            exact Prod.ext h1 (L.row_injective p.1 (hp'.2.trans (h1 ▸ hq'.2).symm))
          have hc_ne : p.2 ≠ q.2 := by
            intro h2
            apply hpq
            exact Prod.ext (L.col_injective p.2 (hp'.2.trans (h2 ▸ hq'.2).symm)) h2
          have hA0 : A a = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro r hr
            have hr' := Finset.mem_filter.mp hr
            have e1 := corner_forces_A_eq hk_lt L hdiag hno a p.1 p.2 r ha
              (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
              (Finset.mem_filter.mp hr'.1).2 hr'.2
            have e2 := corner_forces_A_eq hk_lt L hdiag hno a q.1 q.2 r ha
              (Finset.mem_filter.mp hqO.1).2 (Finset.mem_filter.mp hqO.2).2 hq'.2
              (Finset.mem_filter.mp hr'.1).2 hr'.2
            exact hr_ne (e1.symm.trans e2)
          have hB0 : B a = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            have hc' := Finset.mem_filter.mp hc
            have e1 := corner_forces_B_eq hk_lt L hdiag hno a p.1 p.2 c ha
              (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
              (Finset.mem_filter.mp hc'.1).2 hc'.2
            have e2 := corner_forces_B_eq hk_lt L hdiag hno a q.1 q.2 c ha
              (Finset.mem_filter.mp hqO.1).2 (Finset.mem_filter.mp hqO.2).2 hq'.2
              (Finset.mem_filter.mp hc'.1).2 hc'.2
            exact hc_ne (e1.symm.trans e2)
          rw [hA0, hB0]
          simpa using hM_le
    have hsum_le : ∑ a ∈ I, ((A a).card + (B a).card + (M a).card) ≤ ∑ _a ∈ I, d :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumA, hsumB, hsumM,
      Finset.sum_const, hI_card, smul_eq_mul] at hsum_le
    have : 3 * d * d ≤ k * d := by nlinarith
    have : 3 * d ≤ k := Nat.le_of_mul_le_mul_right this (by omega : 0 < d)
    omega

private theorem hasPartial_step {n k : ℕ} (hk_lt : k < n)
    (hcond : (2 ≤ n - k ∧ 3 * k < 2 * n) ∨ (3 ≤ n - k ∧ 4 * k < 3 * n))
    (L : LatinSquare n) (hp : HasPartial L k) : HasPartial L (k + 1) := by
  by_contra hno
  obtain ⟨π, τ, γ, hdiag⟩ := normalize_partial hk_lt.le L hp
  have hno' : ¬ HasPartial (isotope L π τ γ) (k + 1) :=
    fun h => hno (hasPartial_of_isotope h)
  exact no_max_below_bound hk_lt hcond (isotope L π τ γ) hdiag hno'

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R4.H2 := by
  intro n hn L
  dsimp only
  set k0 := if 8 ≤ n then (3 * n + 3) / 4 else (2 * n + 2) / 3
  have hk0_spec : ∀ k < k0, k < n ∧ ((2 ≤ n - k ∧ 3 * k < 2 * n) ∨ (3 ≤ n - k ∧ 4 * k < 3 * n)) := by
    intro k hk
    dsimp only [k0] at hk
    split_ifs at hk with hn8
    · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  have hind : ∀ m : ℕ, m ≤ k0 → HasPartial L m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ j ih =>
      intro hjm
      obtain ⟨hj_lt, hj_cond⟩ := hk0_spec j (by omega)
      exact hasPartial_step hj_lt hj_cond L (ih (by omega))
  exact hind k0 le_rfl
