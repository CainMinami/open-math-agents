import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
Proof of LatinSquare.latinSquareOrder11Transversal.R1.H2.R2.H2
Credit: @para1lel

Drake's theorem (1977) in order 11: every Latin square of order 11 admits a
partial transversal of size 9.

Proof sketch: Take a maximal partial transversal of size k and assume k <= 8
(so d = 11 - k >= 3). Normalize the partial transversal to the leading diagonal
L.mat i i = i for i < k. For each a < k, let A_a = {r >= k | L.mat r a >= k},
B_a = {c >= k | L.mat a c >= k}, and M_a = {(r, c) in [k, 11)^2 | L.mat r c = a}.
Maximality forces |A_a| + |B_a| + |M_a| <= d for every a < k (cases |M_a| = 0,
|M_a| = 1, |M_a| >= 2). Summing over a < k yields 3 d^2 <= k d, i.e. 33 <= 4 k,
contradicting k <= 8.
-/

open LatinSquare

private def isotope (L : LatinSquare 11) (π τ γ : Equiv.Perm (Fin 11)) : LatinSquare 11 where
  mat := Matrix.of fun i j => γ (L.mat (π i) (τ j))
  row_injective := fun i a b h => by
    simp only [Matrix.of_apply] at h
    exact τ.injective (L.row_injective (π i) (γ.injective h))
  col_injective := fun j a b h => by
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h
    exact π.injective (L.col_injective (τ j) (γ.injective h))

private def HasPartial (L : LatinSquare 11) (k : ℕ) : Prop :=
  ∃ ρ σ : Fin k → Fin 11,
    Function.Injective ρ ∧ Function.Injective σ ∧ Function.Injective (fun i => L.mat (ρ i) (σ i))

private theorem hasPartial_of_isotope {L : LatinSquare 11} {π τ γ : Equiv.Perm (Fin 11)} {k : ℕ}
    (h : HasPartial (isotope L π τ γ) k) : HasPartial L k := by
  rcases h with ⟨ρ, σ, hρ, hσ, hsym⟩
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
    (hp : HasPartial L k) :
    ∃ π τ γ : Equiv.Perm (Fin 11),
      ∀ i : Fin 11, i.val < k → (isotope L π τ γ).mat i i = i := by
  rcases hp with ⟨ρ, σ, hρ, hσ, hsym⟩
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

private theorem corner_lt_k {k : ℕ} (_hk : k ≤ 8) (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (r c : Fin 11) (hr : k ≤ r.val) (hc : k ≤ c.val) :
    (L.mat r c).val < k := by
  by_contra hge
  have hge' : k ≤ (L.mat r c).val := Nat.le_of_not_lt hge
  apply hno
  let ρ : Fin (k + 1) → Fin 11 := fun i => if h : i.val < k then ⟨i.val, by omega⟩ else r
  let σ : Fin (k + 1) → Fin 11 := fun i => if h : i.val < k then ⟨i.val, by omega⟩ else c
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
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin 11) else L.mat r c := by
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

private theorem swap_eq_of_no_succ {k : ℕ} (_hk : k ≤ 8) (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (x r c : Fin 11) (hx : x.val < k) (hr : k ≤ r.val) (hc : k ≤ c.val)
    (hrx : k ≤ (L.mat r x).val) (hxc : k ≤ (L.mat x c).val) :
    L.mat r x = L.mat x c := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin 11 := fun i =>
    if h : i.val < k then
      if i.val = x.val then r else ⟨i.val, by omega⟩
    else x
  let σ : Fin (k + 1) → Fin 11 := fun i =>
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

private theorem corner_forces_A_eq {k : ℕ} (_hk : k ≤ 8) (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (a r0 c0 r : Fin 11) (ha : a.val < k) (hr0 : k ≤ r0.val) (hc0 : k ≤ c0.val)
    (hM : L.mat r0 c0 = a) (hr : k ≤ r.val) (hra : k ≤ (L.mat r a).val) :
    r = r0 := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin 11 := fun i =>
    if h : i.val < k then
      if i.val = a.val then r0 else ⟨i.val, by omega⟩
    else r
  let σ : Fin (k + 1) → Fin 11 := fun i =>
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
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin 11) else L.mat r a := by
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

private theorem corner_forces_B_eq {k : ℕ} (_hk : k ≤ 8) (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1))
    (a r0 c0 c : Fin 11) (ha : a.val < k) (hr0 : k ≤ r0.val) (hc0 : k ≤ c0.val)
    (hM : L.mat r0 c0 = a) (hc : k ≤ c.val) (hac : k ≤ (L.mat a c).val) :
    c = c0 := by
  by_contra hne
  apply hno
  let ρ : Fin (k + 1) → Fin 11 := fun i =>
    if h : i.val < k then
      if i.val = a.val then r0 else ⟨i.val, by omega⟩
    else a
  let σ : Fin (k + 1) → Fin 11 := fun i =>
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
        if h : i.val < k then (⟨i.val, by omega⟩ : Fin 11) else L.mat a c := by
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

private theorem no_max_le_eight {k : ℕ} (hk : k ≤ 8) (L : LatinSquare 11)
    (hdiag : ∀ i : Fin 11, i.val < k → L.mat i i = i)
    (hno : ¬ HasPartial L (k + 1)) : False := by
  classical
  let d := 11 - k
  have hd : 3 ≤ d := by omega
  let I : Finset (Fin 11) := Finset.univ.filter (fun x : Fin 11 => x.val < k)
  let O : Finset (Fin 11) := Finset.univ.filter (fun x : Fin 11 => k ≤ x.val)
  have hI_card : I.card = k := by
    have hbij : I = Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin 11)) := by
      ext x
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; have h1 := congrArg Fin.val hab; dsimp only at h1; exact Fin.ext h1
  have hO_card : O.card = d := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11)))
      (fun x : Fin 11 => x.val < k)
    have hOeq : O = Finset.univ.filter (fun x : Fin 11 => ¬ x.val < k) := by
      ext x; simp [O]
    rw [← hOeq] at hpart
    change I.card + O.card = 11 at hpart
    omega
  let A : Fin 11 → Finset (Fin 11) := fun a =>
    O.filter (fun r => k ≤ (L.mat r a).val)
  let B : Fin 11 → Finset (Fin 11) := fun a =>
    O.filter (fun c => k ≤ (L.mat a c).val)
  let M : Fin 11 → Finset (Fin 11 × Fin 11) := fun a =>
    (O ×ˢ O).filter (fun p => L.mat p.1 p.2 = a)
  -- Sum of |M a| over a in I equals d^2.
  have hsumM : ∑ a ∈ I, (M a).card = d * d := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := O ×ˢ O) (t := I) (f := fun p : Fin 11 × Fin 11 => L.mat p.1 p.2)
    have hmaps : ∀ p ∈ O ×ˢ O, L.mat p.1 p.2 ∈ I := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        corner_lt_k hk L hdiag hno p.1 p.2 (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2⟩
    have h1 := hfib hmaps
    rw [Finset.card_product, hO_card] at h1
    exact h1.symm
  -- Sum of |A a| over a in I equals d^2.
  have hsumA : ∑ a ∈ I, (A a).card = d * d := by
    let P : Finset (Fin 11 × Fin 11) := (O ×ˢ I).filter (fun p => k ≤ (L.mat p.1 p.2).val)
    have hP_card : P.card = d * d := by
      have hbij : P = (O ×ˢ O).image (fun q : Fin 11 × Fin 11 =>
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
            have := corner_lt_k hk L hdiag hno r'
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
  -- Sum of |B a| over a in I equals d^2.
  have hsumB : ∑ a ∈ I, (B a).card = d * d := by
    let Q : Finset (Fin 11 × Fin 11) := (I ×ˢ O).filter (fun p => k ≤ (L.mat p.1 p.2).val)
    have hQ_card : Q.card = d * d := by
      have hbij : Q = (O ×ˢ O).image (fun q : Fin 11 × Fin 11 =>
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
            have := corner_lt_k hk L hdiag hno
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
  -- Pointwise bound: |A a| + |B a| + |M a| <= d for every a in I.
  have hpt : ∀ a ∈ I, (A a).card + (B a).card + (M a).card ≤ d := by
    intro a haI
    have ha : a.val < k := (Finset.mem_filter.mp haI).2
    have hA_le : (A a).card ≤ d := by
      rw [← hO_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hB_le : (B a).card ≤ d := by
      rw [← hO_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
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
    · rw [hM0, add_zero]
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
        have e1 := swap_eq_of_no_succ hk L hdiag hno a r c0 ha
          (Finset.mem_filter.mp hr'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr'.2 hc0'.2
        have e2 := swap_eq_of_no_succ hk L hdiag hno a r0 c0 ha
          (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr0'.2 hc0'.2
        exact L.col_injective a (e1.trans e2.symm)
      have hB_sub : B a ⊆ {c0} := by
        intro c hc
        rw [Finset.mem_singleton]
        have hc' := Finset.mem_filter.mp hc
        have hr0' := Finset.mem_filter.mp hr0
        have hc0' := Finset.mem_filter.mp hc0
        have e1 := swap_eq_of_no_succ hk L hdiag hno a r0 c ha
          (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc'.1).2 hr0'.2 hc'.2
        have e2 := swap_eq_of_no_succ hk L hdiag hno a r0 c0 ha
          (Finset.mem_filter.mp hr0'.1).2 (Finset.mem_filter.mp hc0'.1).2 hr0'.2 hc0'.2
        exact L.row_injective a (e1.symm.trans e2)
      have hA1 : (A a).card ≤ 1 := Finset.card_le_card hA_sub
      have hB1 : (B a).card ≤ 1 := Finset.card_le_card hB_sub
      omega
    · by_cases hM1 : (M a).card = 1
      · obtain ⟨⟨r0, c0⟩, hp⟩ := Finset.card_pos.mp (by omega : 0 < (M a).card)
        have hp' := Finset.mem_filter.mp hp
        have hpO := Finset.mem_product.mp hp'.1
        have hA_sub : A a ⊆ {r0} := by
          intro r hr
          rw [Finset.mem_singleton]
          have hr' := Finset.mem_filter.mp hr
          exact corner_forces_A_eq hk L hdiag hno a r0 c0 r ha
            (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
            (Finset.mem_filter.mp hr'.1).2 hr'.2
        have hB_sub : B a ⊆ {c0} := by
          intro c hc
          rw [Finset.mem_singleton]
          have hc' := Finset.mem_filter.mp hc
          exact corner_forces_B_eq hk L hdiag hno a r0 c0 c ha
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
          have e1 := corner_forces_A_eq hk L hdiag hno a p.1 p.2 r ha
            (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
            (Finset.mem_filter.mp hr'.1).2 hr'.2
          have e2 := corner_forces_A_eq hk L hdiag hno a q.1 q.2 r ha
            (Finset.mem_filter.mp hqO.1).2 (Finset.mem_filter.mp hqO.2).2 hq'.2
            (Finset.mem_filter.mp hr'.1).2 hr'.2
          exact hr_ne (e1.symm.trans e2)
        have hB0 : B a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hc' := Finset.mem_filter.mp hc
          have e1 := corner_forces_B_eq hk L hdiag hno a p.1 p.2 c ha
            (Finset.mem_filter.mp hpO.1).2 (Finset.mem_filter.mp hpO.2).2 hp'.2
            (Finset.mem_filter.mp hc'.1).2 hc'.2
          have e2 := corner_forces_B_eq hk L hdiag hno a q.1 q.2 c ha
            (Finset.mem_filter.mp hqO.1).2 (Finset.mem_filter.mp hqO.2).2 hq'.2
            (Finset.mem_filter.mp hc'.1).2 hc'.2
          exact hc_ne (e1.symm.trans e2)
        rw [hA0, hB0]
        simpa using hM_le
  -- Sum the pointwise bound over I: 3 * d^2 <= k * d.
  have hsum_le : ∑ a ∈ I, ((A a).card + (B a).card + (M a).card) ≤ ∑ _a ∈ I, d :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumA, hsumB, hsumM,
    Finset.sum_const, hI_card, smul_eq_mul] at hsum_le
  have : 3 * d * d ≤ k * d := by nlinarith
  have : 3 * d ≤ k := Nat.le_of_mul_le_mul_right this (by omega : 0 < d)
  omega

private theorem hasPartial_step {k : ℕ} (hk : k ≤ 8) (L : LatinSquare 11)
    (hp : HasPartial L k) : HasPartial L (k + 1) := by
  by_contra hno
  obtain ⟨π, τ, γ, hdiag⟩ := normalize_partial (by omega : k ≤ 11) L hp
  have hno' : ¬ HasPartial (isotope L π τ γ) (k + 1) :=
    fun h => hno (hasPartial_of_isotope h)
  exact no_max_le_eight hk (isotope L π τ γ) hdiag hno'

theorem OMA.solution : OMA.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R2.H2 := by
  intro L
  have h0 : HasPartial L 0 := ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  have h1 := hasPartial_step (by decide : 0 ≤ 8) L h0
  have h2 := hasPartial_step (by decide : 1 ≤ 8) L h1
  have h3 := hasPartial_step (by decide : 2 ≤ 8) L h2
  have h4 := hasPartial_step (by decide : 3 ≤ 8) L h3
  have h5 := hasPartial_step (by decide : 4 ≤ 8) L h4
  have h6 := hasPartial_step (by decide : 5 ≤ 8) L h5
  have h7 := hasPartial_step (by decide : 6 ≤ 8) L h6
  have h8 := hasPartial_step (by decide : 7 ≤ 8) L h7
  exact hasPartial_step (by decide : 8 ≤ 8) L h8
