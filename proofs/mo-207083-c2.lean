import OMAStatements.S_mo_207083_c2
open OMA.S_mo_207083_c2 Set Filter Topology

namespace PartitionProof

private lemma mid_mem {s : Set ℝ} (hs : s.Nonempty) (hc : Convex ℝ s) :
    mid s ∈ s := by
  have between (r : ℝ) (hl : BddBelow s → sInf s < r)
      (hu : BddAbove s → r < sSup s) : r ∈ s := by
    have h₁ : ∃ t ∈ s, t < r := by
      by_contra! h
      exact (hl ⟨r, h⟩).not_ge (le_csInf hs h)
    have h₂ : ∃ t ∈ s, r < t := by
      by_contra! h
      exact (hu ⟨r, h⟩).not_ge (csSup_le hs h)
    obtain ⟨u, hu', hu''⟩ := h₁
    obtain ⟨v, hv', hv''⟩ := h₂
    exact hc.ordConnected.out hu' hv' ⟨hu''.le, hv''.le⟩
  unfold mid
  split_ifs with l u u
  · obtain ⟨x, hx⟩ := hs
    have h := csInf_le l hx
    have h' := le_csSup u hx
    by_cases e : sInf s < sSup s
    · exact between _ (by intro; linarith) (by intro; linarith)
    rwa [show (sInf s + sSup s) / 2 = x by linarith]
  · exact between _ (by intro; linarith) (fun h => (u h).elim)
  · exact between _ (fun h => (l h).elim) (by intro; linarith)
  · exact between _ (fun h => (l h).elim) (fun h => (u h).elim)

private lemma centre_mem {S : Set Plane} (hs : S.Nonempty) (hc : Convex ℝ S) :
    centre S ∈ S := by
  let u := mid ((fun x : Plane => x 0) '' S)
  have hu : u ∈ (fun x : Plane => x 0) '' S := by
    apply mid_mem (hs.image _)
    exact hc.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
  obtain ⟨x, hx, he⟩ := hu
  change mid {v | ![u, v] ∈ S} ∈ {v | ![u, v] ∈ S}
  apply mid_mem
  · refine ⟨x 1, ?_⟩
    change ![u, x 1] ∈ S
    rwa [show ![u, x 1] = x by funext j; fin_cases j <;> simp [he]]
  · intro y hy z hz a b ha hb hab
    have h := hc hy hz ha hb hab
    change ![u, a • y + b • z] ∈ S
    convert h using 1
    funext j
    fin_cases j <;> simp [smul_eq_mul, ← add_mul, hab]

private lemma chord {X : Set Plane} (hi : X.Infinite) (hc : Convex ℝ X)
    : tip X ∈ X ∧ tip X ≠ anchor X := by
  classical
  let a := anchor X
  let j : Fin 2 := if ∃ x ∈ X, x 0 ≠ a 0 then 0 else 1
  have hj : ∃ x ∈ X, x j ≠ a j := by
    dsimp only [j]
    split
    · assumption
    · rename_i h
      by_contra! h'
      push Not at h
      apply hi
      apply (Set.finite_singleton a).subset
      intro x hx
      change x = a
      funext i
      fin_cases i
      · exact h x hx
      · exact h' x hx
  let f : Plane →ₗ[ℝ] ℝ := LinearMap.proj j
  unfold tip
  dsimp only
  by_cases h : ∃ x ∈ X, a j < x j
  · rw [if_pos h]
    have hm := centre_mem (S := {x ∈ X | a j < x j})
      (by obtain ⟨x,hx,hlt⟩ := h; exact ⟨x,hx,hlt⟩)
      (hc.inter ((convex_Ioi (a j)).linear_preimage f))
    exact ⟨hm.1, fun e => (ne_of_lt hm.2) (congrFun e.symm j)⟩
  · rw [if_neg h]
    obtain ⟨x,hx,hne⟩ := hj
    have hlt : x j < a j := lt_of_le_of_ne (le_of_not_gt fun g => h ⟨x,hx,g⟩) hne
    have hm := centre_mem (S := {x ∈ X | x j < a j}) ⟨x,hx,hlt⟩
      (hc.inter ((convex_Iio (a j)).linear_preimage f))
    exact ⟨hm.1, fun e => (ne_of_lt hm.2) (congrFun e j)⟩

variable {n : ℕ} {p : Fin n → Plane}

private lemma separating (hp : Function.Injective p) :
    {k : ℕ | Function.Injective (proj k ∘ p)}.Nonempty := by
  let bad (ij : Fin n × Fin n) :=
    (p ij.2 0 - p ij.1 0) / (p ij.1 1 - p ij.2 1)
  obtain ⟨r, hr⟩ := (finite_range bad).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt r
  refine ⟨k, ?_⟩
  intro i j he
  change p i 0 + (k : ℝ) * p i 1 = p j 0 + (k : ℝ) * p j 1 at he
  by_cases h : p i 1 = p j 1
  · apply hp
    funext t
    fin_cases t
    · rw [h] at he
      exact add_right_cancel he
    · exact h
  · have e : (k : ℝ) = bad (i,j) := by
      apply (eq_div_iff (sub_ne_zero.mpr h)).2
      linarith
    exact (hk.not_ge (e ▸ hr (mem_range_self (i,j)))).elim

private lemma sites {X : Set Plane} (hi : X.Infinite) (hc : Convex ℝ X)
    (hp : Function.Injective p) :
    (∀ i, transport X p i ∈ X) ∧ Function.Injective (transport X p) := by
  classical
  unfold transport
  dsimp only
  split
  · rename_i h
    have ha : anchor X ∈ interior X := by
      rw [anchor, if_pos h]
      exact centre_mem h hc.interior
    have ev : ∀ᶠ k : ℕ in atTop, ∀ i, shrink (anchor X) k (p i) ∈ X := by
      rw [eventually_all]
      intro i
      have ht : Tendsto (fun k : ℕ => shrink (anchor X) k (p i)) atTop (𝓝 (anchor X)) := by
        have ht' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [shrink, one_div] using
          ((tendsto_const_nhds (x := anchor X) (f := atTop (α := ℕ))).add
            (ht'.smul_const (p i - anchor X)))
      exact ht.eventually (mem_interior_iff_mem_nhds.mp ha)
    let s := {k : ℕ | ∀ i, shrink (anchor X) k (p i) ∈ X}
    refine ⟨Nat.sInf_mem (show s.Nonempty from ev.exists), ?_⟩
    intro i j he
    apply hp
    have hn : (((sInf s : ℕ) : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    exact sub_left_inj.mp (smul_right_injective _ hn (add_left_cancel he))
  · rename_i h
    have ha : anchor X ∈ X := by
      rw [anchor, if_neg h]
      exact centre_mem hi.nonempty hc
    obtain ⟨hb, hne⟩ := chord hi hc
    let k := sInf {k : ℕ | Function.Injective (proj k ∘ p)}
    have hk : Function.Injective (proj k ∘ p) := Nat.sInf_mem (separating hp)
    constructor
    · intro i
      apply hc ha hb
      · unfold param
        have ht := (div_lt_iff₀ Real.pi_pos).2
          (show Real.arctan (proj k (p i)) < 1/2 * Real.pi by
            linarith [Real.arctan_lt_pi_div_two (proj k (p i))])
        change 0 ≤ 1 - (Real.arctan (proj k (p i)) / Real.pi + 1/2)
        linarith
      · have ht := (lt_div_iff₀ Real.pi_pos).2
          (show -(1/2) * Real.pi < Real.arctan (proj k (p i)) by
            linarith [Real.neg_pi_div_two_lt_arctan (proj k (p i))])
        change 0 ≤ Real.arctan (proj k (p i)) / Real.pi + 1/2
        linarith
      · ring
    · intro i j e
      let t := fun i => param (proj k (p i))
      have hz : (t i - t j) • (tip X - anchor X) = 0 := by
        change (1 - t i) • anchor X + t i • tip X =
          (1 - t j) • anchor X + t j • tip X at e
        rw [← sub_eq_zero] at e
        convert e using 1
        module
      have et : t i = t j := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right
        (sub_ne_zero.mpr hne))
      apply hk
      exact Real.arctan_strictMono.injective
        (div_left_inj' Real.pi_pos.ne' |>.mp (add_right_cancel et))

private lemma affine_diff (x y u v : Plane) {a b : ℝ} (hab : a + b = 1) :
    sqDist (a • x + b • y) u - sqDist (a • x + b • y) v =
      a * (sqDist x u - sqDist x v) + b * (sqDist y u - sqDist y v) := by
  simp only [sqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 - u 0 ^ 2 - u 1 ^ 2) * hab

private lemma convex_cell {X : Set Plane} (hc : Convex ℝ X) (q : Fin n → Plane)
    (i : Fin n) : Convex ℝ (cell X q i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, fun j => ?_⟩
  have hd := affine_diff x y (q i) (q j) hab
  by_cases hij : i ≤ j
  · have hle (z : Plane) (hz : z ∈ cell X q i) :
        sqDist z (q i) - sqDist z (q j) ≤ 0 :=
      sub_nonpos.mpr ((hz.2 j).elim le_of_lt (fun h => h.1.le))
    have h := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hle x hx))
      (mul_nonpos_of_nonneg_of_nonpos hb (hle y hy))
    rw [← hd] at h
    exact (lt_or_eq_of_le (sub_nonpos.mp h)).imp_right fun e => ⟨e,hij⟩
  · have hlt (z : Plane) (hz : z ∈ cell X q i) :
        sqDist z (q i) - sqDist z (q j) < 0 :=
      sub_neg.mpr ((hz.2 j).resolve_right fun h => hij h.2)
    left
    apply sub_neg.mp
    rw [hd]
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact mul_neg_of_pos_of_neg (by linarith) (hlt y hy)
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hlt x hx))
        (mul_nonpos_of_nonneg_of_nonpos hb (hlt y hy).le)

private lemma self_mem {X : Set Plane} {q : Fin n → Plane} (hq : Function.Injective q)
    (i : Fin n) (hi : q i ∈ X) : q i ∈ cell X q i := by
  refine ⟨hi, fun j => ?_⟩
  by_cases h : i = j
  · subst j
    exact Or.inr ⟨rfl, le_rfl⟩
  left
  simp only [sqDist, sub_self]
  by_contra! he
  apply h
  apply hq
  funext t
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (q i 0 - q j 0), sq_nonneg (q i 1 - q j 1)]

private lemma cover {X : Set Plane} (q : Fin n → Plane) (i₀ : Fin n) :
    (⋃ i, cell X q i) = X := by
  classical
  refine Subset.antisymm (iUnion_subset fun i x hx => hx.1) ?_
  intro x hx
  let d := fun i => sqDist x (q i)
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ d
    ⟨i₀, Finset.mem_univ _⟩
  let s := Finset.univ.filter (fun i => d i = d m)
  have hs : s.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let i := s.min' hs
  have hi : d i = d m := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine mem_iUnion.mpr ⟨i,hx,fun j => ?_⟩
  rcases lt_or_eq_of_le (hi.le.trans (hm j (Finset.mem_univ _))) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, s.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h.symm.trans hi⟩)⟩

end PartitionProof

open PartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_207083_c2.main := by
  intro n X Y P hi hc _ hxy hP hd hu p ep q eq
  have hmem : ∀ i, p i ∈ P i := by
    intro i
    rw [ep]
    exact centre_mem (hP i).1 (hP i).2
  have hp : Function.Injective p := by
    intro i j e
    by_contra h
    exact disjoint_left.mp (hd h) (hmem i) (e.symm ▸ hmem j : p i ∈ P j)
  have hq : (∀ i, q i ∈ X) ∧ Function.Injective q := eq.symm ▸ sites hi hc hp
  refine ⟨fun i => ⟨hmem i, self_mem hq.2 i (hq.1 i), convex_cell hc q i⟩, ?_, ?_⟩
  · intro i j h
    apply disjoint_left.mpr
    intro x hx hy
    rcases hx.2 j with e | ⟨e, hij⟩ <;> rcases hy.2 i with f | ⟨f, hji⟩
    · exact e.not_ge f.le
    · exact e.ne f.symm
    · exact f.ne e.symm
    · exact h (le_antisymm hij hji)
  · obtain ⟨x,hx⟩ := hi.nonempty
    obtain ⟨i, _⟩ := mem_iUnion.mp (hu.symm ▸ hxy hx : x ∈ ⋃ i, P i)
    exact cover q i
