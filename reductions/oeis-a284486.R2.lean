import OMAStatements.S_oeis_a284486

-- Reduction oeis-a284486.R2 of A284486: The lexicographically earliest table read by antidiagonals such that any value appears at most twice on any straight line (of any 
-- Credit: @PythonProgrammer77
-- Builds on @para1lel, #251940, and the signed-height idea of @thatoneguy006.
-- The new estimate first reduces the ratio of perpendicular distances.
-- Every divisor permits only O(D + N/D) targets per endpoint.
-- With D about sqrt N, the cost of discarding a band of radius r
-- is O(sqrt N * sum_{b=1}^r tau(b)), where tau counts divisors.

namespace OMA.R_oeis_a284486_R2

open OMA.S_oeis_a284486

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251940 (by @para1lel)


private theorem different_coordinates {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    P.1 ≠ Q.1 ∨ P.2 ≠ Q.2 := by
  by_contra! h
  exact hne (Prod.ext h.1 h.2)

private theorem precedes_total {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    Precedes P Q ∨ Precedes Q P := by
  have h := different_coordinates hne
  unfold Precedes
  omega

private theorem precedes_trans {P Q R : ℕ × ℕ} (hP : Precedes P Q)
    (hQ : Precedes Q R) : Precedes P R := by
  unfold Precedes at *
  omega

private theorem precedes_ne {P Q : ℕ × ℕ} (h : Precedes P Q) : P ≠ Q := by
  rintro rfl
  simp [Precedes] at h

private theorem line_rebase {P Q A B R : ℕ × ℕ} (hPQ : P ≠ Q) (hAB : A ≠ B)
    (hA : Collinear3 P Q A) (hB : Collinear3 P Q B) :
    Collinear3 A B R ↔ Collinear3 P Q R := by
  have coordinates {X Y : ℕ × ℕ} (h : X ≠ Y) :
      (Y.1 : ℤ) - X.1 ≠ 0 ∨ (Y.2 : ℤ) - X.2 ≠ 0 := by
    have h' := different_coordinates h
    omega
  unfold Collinear3 at *
  constructor
  · intro h
    rcases coordinates hAB with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((Q.1 : ℤ) - P.1) * h + ((R.1 : ℤ) - A.1) * hB +
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((Q.2 : ℤ) - P.2) * h + ((R.2 : ℤ) - A.2) * hB +
        ((B.2 : ℤ) - R.2) * hA
  · intro h
    rcases coordinates hPQ with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((B.1 : ℤ) - A.1) * h - ((R.1 : ℤ) - A.1) * hB -
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((B.2 : ℤ) - A.2) * h - ((R.2 : ℤ) - A.2) * hB -
        ((B.2 : ℤ) - R.2) * hA

private theorem chosen_available {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P : ℕ × ℕ} (hP : IsCell P) :
    1 ≤ T P.1 P.2 ∧ ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
      Precedes A P ∧ Precedes B P ∧ T A.1 A.2 = T P.1 P.2 ∧
      T B.1 B.2 = T P.1 P.2 ∧ Collinear3 P A B := by
  let candidates : Set ℕ := {v | 1 ≤ v ∧ ¬ ∃ A B : ℕ × ℕ,
    A ≠ B ∧ IsCell A ∧ IsCell B ∧ Precedes A P ∧ Precedes B P ∧
      T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 P A B}
  let indices := (Finset.range (P.1 + P.2 + 1)).product (Finset.range (P.1 + P.2 + 1))
  let top := indices.sup (fun A => T A.1 A.2)
  have hne : candidates.Nonempty := by
    refine ⟨top + 1, by omega, ?_⟩
    rintro ⟨A, B, _, _, _, hAP, _, hA, _, _⟩
    have hmem : A ∈ indices := by
      apply Finset.mem_product.mpr
      unfold Precedes at hAP
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : T A.1 A.2 ≤ top := Finset.le_sup (f := fun X => T X.1 X.2) hmem
    omega
  have hchosen : T P.1 P.2 = sInf candidates := hT P hP
  exact hchosen ▸ Nat.sInf_mem hne

private theorem no_three {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P Q A B C : ℕ × ℕ} (hPQ : P ≠ Q)
    (hA : A ∈ lineCells P Q) (hB : B ∈ lineCells P Q) (hC : C ∈ lineCells P Q)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (v : ℕ)
    (hvA : T A.1 A.2 = v) (hvB : T B.1 B.2 = v) (hvC : T C.1 C.2 = v) : False := by
  have forbidden {X Y Z : ℕ × ℕ} (hX : X ∈ lineCells P Q) (hY : Y ∈ lineCells P Q)
      (hZ : Z ∈ lineCells P Q) (hYZ : Y ≠ Z) (hYX : Precedes Y X) (hZX : Precedes Z X)
      (hvX : T X.1 X.2 = v) (hvY : T Y.1 Y.2 = v) (hvZ : T Z.1 Z.2 = v) : False :=
    (chosen_available hT hX.1).2 ⟨Y, Z, hYZ, hY.1, hZ.1, hYX, hZX,
      hvY.trans hvX.symm, hvZ.trans hvX.symm,
      (line_rebase hPQ (precedes_ne hYX).symm hX.2 hY.2).mpr hZ.2⟩
  rcases precedes_total hAB with hAB' | hBA'
  · rcases precedes_total hBC with hBC' | hCB'
    · exact forbidden hC hA hB hAB (precedes_trans hAB' hBC') hBC' hvC hvA hvB
    · exact forbidden hB hA hC hAC hAB' hCB' hvB hvA hvC
  · rcases precedes_total hAC with hAC' | hCA'
    · exact forbidden hC hA hB hAB hAC' (precedes_trans hBA' hAC') hvC hvA hvB
    · exact forbidden hA hB hC hBC hBA' hCA' hvA hvB hvC

/-- Every color class on a lattice line is finite and has size at most two. -/
theorem line_color_bound {T : ℕ → ℕ → ℕ} (hT : IsTable T) {P Q : ℕ × ℕ}
    (hPQ : P ≠ Q) (v : ℕ) :
    let S := {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}
    S.Finite ∧ S.ncard ≤ 2 := by
  classical
  intro S
  by_cases h : ∃ A ∈ S, ∃ B ∈ S, A ≠ B
  · obtain ⟨A, hA, B, hB, hAB⟩ := h
    have hS : S = {A, B} := by
      ext C
      constructor
      · intro hC
        by_contra hnot
        have hCA : C ≠ A := fun he => hnot (by simp [he])
        have hCB : C ≠ B := fun he => hnot (by simp [he])
        exact no_three hT hPQ hA.1 hB.1 hC.1 hAB hCA.symm hCB.symm v hA.2 hB.2 hC.2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact hA
        · exact hB
    rw [hS, Set.ncard_pair hAB]
    exact ⟨Set.Finite.insert A (Set.finite_singleton B), le_rfl⟩
  · have hs : S.Subsingleton := fun A hA B hB => by
      by_contra hAB
      exact h ⟨A, hA, B, hB, hAB⟩
    exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).mpr hs).trans (by decide)⟩



private lemma ratio {a b u v N D : ℕ} (h : a*u = b*v) (ha : 0 < a) (hb : 0 < b)
    (hv : v ≤ N) (hd : 0 < D) :
    ∃ g ∈ b.divisors, (∃ j ≤ D, a=g*j) ∨ (∃ j ≤ N/D, u=b/g*j) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ga : g ∣ a := Nat.gcd_dvd_left a b
  have gb : g ∣ b := Nat.gcd_dvd_right a b
  refine ⟨g, Nat.mem_divisors.mpr ⟨gb, hb.ne'⟩, ?_⟩
  rcases le_or_gt (a / g) D with small | large
  · exact Or.inl ⟨a / g, small, (Nat.mul_div_cancel' ga).symm⟩
  have eq : a / g * u = b / g * v := by
    apply Nat.mul_left_cancel hg
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' ga, ← Nat.mul_assoc, Nat.mul_div_cancel' gb, h]
  have cp : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg
  have du : b / g ∣ u := cp.symm.dvd_of_dvd_mul_left ⟨v, eq⟩
  let j := u / (b / g)
  have uj : u = b / g * j := (Nat.mul_div_cancel' du).symm
  have jv : j * (a / g) = v := by
    apply Nat.mul_left_cancel (Nat.div_pos (Nat.le_of_dvd hb gb) hg)
    rw [← Nat.mul_assoc, ← uj, Nat.mul_comm u, eq]
  exact Or.inr ⟨j, (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left j large.le).trans (jv.le.trans hv)), uj⟩

private theorem budget {α β : Type} (F : Finset α) (I : Finset β) (c : β → ℕ)
    (R : α → β → Prop) (cover : ∀ x ∈ F, ∃ y ∈ I, R x y)
    (bound : ∀ y ∈ I, ∀ E : Finset α, E ⊆ F → (∀ x ∈ E, R x y) → E.card ≤ c y) :
    F.card ≤ ∑ y ∈ I, c y := by
  classical
  let f (y : β) := F.filter fun x => R x y
  calc
    _ ≤ (I.biUnion f).card := Finset.card_le_card (by
      intro x hx
      obtain ⟨y,hy,h⟩ := cover x hx
      exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨hx,h⟩⟩)
    _ ≤ ∑ y ∈ I, (f y).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun y hy =>
      bound y hy _ (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)

private theorem budget_const {α β : Type} (F : Finset α) (I : Finset β) (c : ℕ)
    (R : α → β → Prop) (cover : ∀ x ∈ F, ∃ y ∈ I, R x y)
    (bound : ∀ y ∈ I, ∀ E : Finset α, E ⊆ F → (∀ x ∈ E, R x y) → E.card ≤ c) :
    F.card ≤ I.card * c := by
  simpa using budget F I (fun _ => c) R cover bound

private theorem signed {z : ℤ} {d j L : ℕ} (h : z.natAbs = d*j) (hj : j ≤ L) :
    ∃ t ∈ Finset.Icc (-(L:ℤ)) L, z = (d:ℤ)*t := by
  rcases Int.natAbs_eq_iff.mp h with h|h
  · exact ⟨j, Finset.mem_Icc.mpr (by omega), by rw [h]; push_cast; rfl⟩
  · exact ⟨-(j:ℤ), Finset.mem_Icc.mpr (by omega), by rw [h]; push_cast; ring⟩

private theorem signed_ratio {a b u v : ℤ} {N D : ℕ} (h : a*u = b*v) (hb : b ≠ 0)
    (hv : v.natAbs ≤ N) (hd : 0 < D) :
    ∃ g ∈ b.natAbs.divisors,
       (∃ j ∈ Finset.Icc (-(D:ℤ)) D, a = (g:ℤ)*j) ∨
       (∃ j ∈ Finset.Icc (-((N/D:ℕ):ℤ)) ((N/D:ℕ):ℤ), u = (↑(b.natAbs/g):ℤ)*j) := by
  have eq := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul] at eq
  by_cases hz : a = 0
  · exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩,
      Or.inl ⟨0, Finset.mem_Icc.mpr (by omega), by simp [hz]⟩⟩
  obtain ⟨g,hg,h'⟩ := ratio eq (by omega) (by omega) hv hd
  refine ⟨g,hg,?_⟩
  rcases h' with ⟨j,hj,e⟩ | ⟨j,hj,e⟩
  · exact Or.inl (signed e hj)
  · exact Or.inr (signed e hj)

private theorem axis (P Q : ℕ × ℕ) (hpq : P ≠ Q) :
    ∃ c : (ℕ × ℕ) → ℤ, (∀ X, 0 ≤ c X ∧ c X ≤ (X.1:ℤ)+X.2) ∧
      (∀ X ∈ lineCells P Q, ∀ Y ∈ lineCells P Q, c X = c Y → X = Y) ∧
      ∀ R ∈ lineCells P Q, ∀ A B, Collinear3 R A B →
        ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) A - (fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B) * (c R - c B) = (fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B * (c B - c A) := by
  rcases different_coordinates hpq with dx|dy
  · refine ⟨fun X => X.1, fun X => by simp, ?_, ?_⟩
    · rintro X ⟨_,hx⟩ Y ⟨_,hy⟩ eq
      unfold Collinear3 at hx hy
      change (X.1:ℤ) = Y.1 at eq
      have hd : (Q.1:ℤ)-P.1 ≠ 0 := by omega
      have : (X.2:ℤ)-Y.2 = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hd
        linear_combination hx - hy + ((Q.2:ℤ)-P.2)*eq
      exact Prod.ext (by omega) (by omega)
    · rintro R ⟨_,hr⟩ A B hc
      unfold Collinear3 at hr hc
      linear_combination ((Q.1:ℤ)-P.1)*hc + ((A.1:ℤ)-B.1)*hr
  · refine ⟨fun X => X.2, fun X => by simp, ?_, ?_⟩
    · rintro X ⟨_,hx⟩ Y ⟨_,hy⟩ eq
      unfold Collinear3 at hx hy
      change (X.2:ℤ) = Y.2 at eq
      have hd : (Q.2:ℤ)-P.2 ≠ 0 := by omega
      have : (X.1:ℤ)-Y.1 = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hd
        linear_combination hy - hx + ((Q.1:ℤ)-P.1)*eq
      exact Prod.ext (by omega) (by omega)
    · rintro R ⟨_,hr⟩ A B hc
      unfold Collinear3 at hr hc
      linear_combination ((Q.2:ℤ)-P.2)*hc + ((A.2:ℤ)-B.2)*hr

private theorem level_cap {T : ℕ → ℕ → ℕ} (hT : IsTable T) {P Q : ℕ × ℕ}
    (hpq : P ≠ Q) (v : ℕ) (z : ℤ) (S : Finset (ℕ × ℕ))
    (hs : ∀ X ∈ S, IsCell X ∧ T X.1 X.2 = v ∧ (fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) X = z) :
    S.card ≤ 2 := by
  by_cases h : 1 < S.card
  · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp h
    have dir : (Q.1 : ℤ) - P.1 ≠ 0 ∨ (Q.2 : ℤ) - P.2 ≠ 0 := by
      by_contra! he
      apply hpq
      apply Prod.ext <;> omega
    have level (Y : ℕ × ℕ) (hY : Y ∈ S) :
        ((Q.1 : ℤ) - P.1) * ((Y.2 : ℤ) - P.2) -
        ((Q.2 : ℤ) - P.2) * ((Y.1 : ℤ) - P.1) = z := (hs Y hY).2.2
    have sub : (S : Set (ℕ × ℕ)) ⊆ {X | X ∈ lineCells A B ∧ T X.1 X.2 = v} := by
      intro X hX
      refine ⟨⟨(hs X hX).1, ?_⟩, (hs X hX).2.1⟩
      unfold Collinear3
      rcases dir with hx | hy
      · apply (mul_eq_zero.mp ?_).resolve_left hx
        linear_combination ((B.1 : ℤ) - A.1) * (level X hX) -
          ((X.1 : ℤ) - A.1) * (level B hB) - ((B.1 : ℤ) - X.1) * (level A hA)
      · apply (mul_eq_zero.mp ?_).resolve_left hy
        linear_combination ((B.2 : ℤ) - A.2) * (level X hX) -
          ((X.2 : ℤ) - A.2) * (level B hB) - ((B.2 : ℤ) - X.2) * (level A hA)
    obtain ⟨finite, cap⟩ := line_color_bound hT hAB v
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard sub finite).trans cap
  · omega

private theorem interval_budget {α : Type} (F : Finset α) (L c : ℕ)
    (R : α → ℤ → Prop) (cover : ∀ x ∈ F, ∃ j ∈ Finset.Icc (-(L:ℤ)) L, R x j)
    (bound : ∀ j : ℤ, ∀ E : Finset α, E ⊆ F → (∀ x ∈ E, R x j) → E.card ≤ c) :
    F.card ≤ (2*L+1)*c := by
  have h := budget_const F _ c R cover (fun j _ => bound j)
  rw [Int.card_Icc] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

private theorem band_cap {T : ℕ → ℕ → ℕ} (hT : IsTable T) {P Q : ℕ × ℕ}
    (hpq : P ≠ Q) (v : ℕ) {N D r : ℕ} (hD : 0 < D) (F : Finset (ℕ × ℕ))
    (blocks : ∀ R ∈ F, ∃ A B : ℕ × ℕ, R ∈ lineCells P Q ∧ R.1 + R.2 ≤ N ∧
      A ≠ B ∧ IsCell A ∧ IsCell B ∧ Precedes A R ∧ Precedes B R ∧
      T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 R A B ∧
      (fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B ≠ 0 ∧ ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B).natAbs ≤ r) :
    F.card ≤ ∑ b ∈ Finset.Icc (-(r:ℤ)) (r:ℤ),
      2 * (b.natAbs.divisors.card * ((2*D+1)*2 + (2*(N/D)+1))) := by
  classical
  choose! A B spec using blocks
  let H := (fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1))
  obtain ⟨c, cb, ci, rel⟩ := axis P Q hpq
  have rat (R) (hr : R ∈ F) : ∃ g ∈ (H (B R)).natAbs.divisors,
      (∃ j ∈ Finset.Icc (-(D:ℤ)) D, H (A R) - H (B R) = (g:ℤ)*j) ∨
      (∃ j ∈ Finset.Icc (-((N/D:ℕ):ℤ)) ((N/D:ℕ):ℤ),
          c R - c (B R) = (↑((H (B R)).natAbs/g):ℤ)*j) := by
    obtain ⟨hR, hN, _, _, _, ha, hb, _, _, hc, hz, _⟩ := spec R hr
    apply signed_ratio (rel R hR _ _ hc) hz _ hD
    have ba := cb (A R)
    have bb := cb (B R)
    unfold Precedes at ha hb
    omega
  have unique (R) (hr : R ∈ F) (S) (hs : S ∈ F)
      (ea : A R = A S) (eb : B R = B S) : R = S := by
    by_contra hd
    obtain ⟨hR, _, hab, _, _, _, _, _, _, cr, hz, _⟩ := spec R hr
    obtain ⟨hS, _, _, _, _, _, _, _, _, cs, _, _⟩ := spec S hs
    rw [← ea, ← eb] at cs
    have ca : Collinear3 (A R) (B R) R := by
      unfold Collinear3 at cr ⊢
      linear_combination cr
    have cd : Collinear3 (A R) (B R) S := by
      unfold Collinear3 at cs ⊢
      linear_combination cs
    apply hz
    apply (line_rebase hpq hd hR.2 hS.2 (R := B R)).mp
    apply (line_rebase hab hd ca cd).mpr
    unfold Collinear3
    ring
  apply budget F (Finset.Icc (-(r:ℤ)) (r:ℤ))
    (fun b => 2 * (b.natAbs.divisors.card * ((2*D+1)*2 + (2*(N/D)+1))))
    (fun R b => H (B R) = b)
  · intro R hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := spec R hr
    change (H (B R)).natAbs ≤ r at hm
    exact ⟨H (B R), Finset.mem_Icc.mpr (by omega), rfl⟩
  intro z _ S sub level
  have bs : (S.image B).card ≤ 2 := by
    apply level_cap hT hpq v z
    intro Y hY
    obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨_, _, _, _, hc, _, _, _, hv, _, _, _⟩ := spec R (sub hr)
    exact ⟨hc, hv, level R hr⟩
  refine le_trans (budget_const S (S.image B) _ (fun R b => B R = b)
    (fun R h => ⟨_, Finset.mem_image_of_mem B h, rfl⟩) ?_) (Nat.mul_le_mul_right _ bs)
  intro b _ U subU same
  let small (R) (g : ℕ) := ∃ j ∈ Finset.Icc (-(D:ℤ)) D, H (A R) - z = (g:ℤ)*j
  let large (R) (g : ℕ) := ∃ j ∈ Finset.Icc (-((N/D:ℕ):ℤ)) ((N/D:ℕ):ℤ),
    c R - c b = (↑(z.natAbs/g):ℤ)*j
  apply budget_const U z.natAbs.divisors _ (fun R g => small R g ∨ large R g)
  · intro R h
    have e := rat R (sub (subU h))
    rw [level R (subU h), same R h] at e
    exact e
  intro g _ V subV cover
  let I := V.filter fun R => small R g
  let J := V.filter fun R => large R g
  have total : V.card ≤ I.card + J.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le I J)
    intro R hr
    exact Finset.mem_union.mpr ((cover R hr).imp
      (fun h => Finset.mem_filter.mpr ⟨hr, h⟩) (fun h => Finset.mem_filter.mpr ⟨hr, h⟩))
  refine total.trans (Nat.add_le_add ?_ ?_)
  · apply interval_budget I D 2 (fun R j => H (A R) - z = (g:ℤ)*j)
      (fun _ h => (Finset.mem_filter.mp h).2)
    intro j W sw hw
    have inside : W ⊆ U := fun _ h => subV (Finset.mem_filter.mp (sw h)).1
    have inj : Set.InjOn A W := fun R hr S hs ea =>
      unique R (sub (subU (inside hr))) S (sub (subU (inside hs))) ea
        ((same R (inside hr)).trans (same S (inside hs)).symm)
    rw [← Finset.card_image_of_injOn inj]
    apply level_cap hT hpq v (z+(g:ℤ)*j)
    intro Y hY
    obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨_, _, _, hc, _, _, _, hv, _, _, _, _⟩ := spec R (sub (subU (inside hr)))
    refine ⟨hc, hv, ?_⟩
    change H (A R) = z + (g:ℤ)*j
    have := hw R hr
    omega
  · rw [← Nat.mul_one (2*(N/D)+1)]
    apply interval_budget J (N/D) 1 (fun R j => c R - c b = (↑(z.natAbs/g):ℤ)*j)
      (fun _ h => (Finset.mem_filter.mp h).2)
    intro j W sw hw
    have inside : W ⊆ F := fun _ h => sub (subU (subV (Finset.mem_filter.mp (sw h)).1))
    apply Finset.card_le_one.mpr
    intro R hr S hs
    exact ci R (spec R (inside hr)).1 S (spec S (inside hs)).1
      (sub_left_inj.mp ((hw R hr).trans (hw S hs).symm))

/-- On a deficient row or column, find more late targets than the band can cover.
Each earlier off-line secant through a target must meet the band at an endpoint. -/
def H1 : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ P Q : ℕ × ℕ,
    P ≠ Q → (P.1 = Q.1 ∨ P.2 = Q.2) → (lineCells P Q).Infinite →
    ∀ v : ℕ, 1 ≤ v → {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}.Subsingleton →
    ∀ N : ℕ, ∃ M D r : ℕ, ∃ E : Finset (ℕ × ℕ), 0 < D ∧ N ≤ r ∧
      (∑ b ∈ Finset.Icc (-(r:ℤ)) (r:ℤ),
        2 * (b.natAbs.divisors.card * ((2*D+1)*2 + (2*(M/D)+1)))) < E.card ∧
      ∀ R ∈ E, R ∈ lineCells P Q ∧ N < R.1 + R.2 ∧ R.1 + R.2 ≤ M ∧
        ∀ A B : ℕ × ℕ, A ≠ B → IsCell A → IsCell B →
          A ∉ lineCells P Q → B ∉ lineCells P Q → Precedes A R → Precedes B R →
          T A.1 A.2 = v → T B.1 B.2 = v → Collinear3 R A B →
          ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) A).natAbs ≤ r ∨ ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B).natAbs ≤ r

/-- The same condition on an infinite line that is neither a row nor a column. -/
def H2 : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ P Q : ℕ × ℕ,
    P.1 ≠ Q.1 → P.2 ≠ Q.2 → (lineCells P Q).Infinite →
    ∀ v : ℕ, 1 ≤ v → {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}.Subsingleton →
    ∀ N : ℕ, ∃ M D r : ℕ, ∃ E : Finset (ℕ × ℕ), 0 < D ∧ N ≤ r ∧
      (∑ b ∈ Finset.Icc (-(r:ℤ)) (r:ℤ),
        2 * (b.natAbs.divisors.card * ((2*D+1)*2 + (2*(M/D)+1)))) < E.card ∧
      ∀ R ∈ E, R ∈ lineCells P Q ∧ N < R.1 + R.2 ∧ R.1 + R.2 ≤ M ∧
        ∀ A B : ℕ × ℕ, A ≠ B → IsCell A → IsCell B →
          A ∉ lineCells P Q → B ∉ lineCells P Q → Precedes A R → Precedes B R →
          T A.1 A.2 = v → T B.1 B.2 = v → Collinear3 R A B →
          ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) A).natAbs ≤ r ∨ ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B).natAbs ≤ r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284486.main := by
  classical
  intro haxis hnonaxis T hT P Q _ _ hPQ hinf v hv
  obtain ⟨C, hC, hCv⟩ := hv
  have hvpos : 1 ≤ v := hCv ▸ (chosen_available hT hC).1
  let S := {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}
  change S.ncard = 2
  have hbound : S.Finite ∧ S.ncard ≤ 2 := line_color_bound hT hPQ v
  obtain ⟨hSfinite, hSle⟩ := hbound
  by_contra hneq
  have hSsub : S.Subsingleton := (Set.ncard_le_one hSfinite).mp (by omega)
  let U := {R | R ∈ lineCells P Q ∧ T R.1 R.2 ≤ v}
  have hU : U.Finite := by
    refine ((Set.finite_Iic v).biUnion (t := fun w =>
      {R | R ∈ lineCells P Q ∧ T R.1 R.2 = w}) (fun w _ =>
        (line_color_bound hT hPQ w).1)).subset ?_
    intro R hR
    exact Set.mem_iUnion₂.mpr ⟨T R.1 R.2, hR.2, hR.1, rfl⟩
  obtain ⟨N, hN⟩ := (hU.image (fun R => R.1 + R.2)).bddAbove
  have batch : ∃ M D r : ℕ, ∃ E : Finset (ℕ × ℕ), 0 < D ∧ N ≤ r ∧
      (∑ b ∈ Finset.Icc (-(r:ℤ)) (r:ℤ),
        2 * (b.natAbs.divisors.card * ((2*D+1)*2 + (2*(M/D)+1)))) < E.card ∧
      ∀ R ∈ E, R ∈ lineCells P Q ∧ N < R.1 + R.2 ∧ R.1 + R.2 ≤ M ∧
        ∀ A B : ℕ × ℕ, A ≠ B → IsCell A → IsCell B →
          A ∉ lineCells P Q → B ∉ lineCells P Q → Precedes A R → Precedes B R →
          T A.1 A.2 = v → T B.1 B.2 = v → Collinear3 R A B →
          ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) A).natAbs ≤ r ∨ ((fun X : ℕ × ℕ => ((Q.1 : ℤ) - P.1) * ((X.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((X.1 : ℤ) - P.1)) B).natAbs ≤ r := by
    by_cases h : P.1 = Q.1 ∨ P.2 = Q.2
    · exact haxis T hT P Q hPQ h hinf v hvpos hSsub N
    · exact hnonaxis T hT P Q (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
        hinf v hvpos hSsub N
  obtain ⟨M, D, r, E, hD, _, large, hE⟩ := batch
  apply large.not_ge
  apply band_cap hT hPQ v hD E
  intro R hRE
  obtain ⟨hR, hRN, hRM, near⟩ := hE R hRE
  have blocked : ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
      Precedes A R ∧ Precedes B R ∧ T A.1 A.2 = v ∧ T B.1 B.2 = v ∧
      Collinear3 R A B := by
    by_contra hunblocked
    have hvalue : T R.1 R.2 ≤ v := by
      rw [hT R hR.1]
      exact csInf_le' ⟨hvpos, hunblocked⟩
    exact hRN.not_ge (hN ⟨R, ⟨hR, hvalue⟩, rfl⟩)
  obtain ⟨A, B, hAB, hA, hB, hAR, hBR, hAv, hBv, hcol⟩ := blocked
  have off_line {X Y : ℕ × ℕ} (hXY : X ≠ Y) (hXR : Precedes X R) (hY : IsCell Y)
      (hXv : T X.1 X.2 = v) (hYv : T Y.1 Y.2 = v)
      (hcol : Collinear3 R X Y) : X ∉ lineCells P Q := by
    intro hX
    have hY' : Y ∈ lineCells P Q :=
      ⟨hY, (line_rebase hPQ (precedes_ne hXR).symm hR.2 hX.2).mp hcol⟩
    exact hXY (hSsub ⟨hX, hXv⟩ ⟨hY', hYv⟩)
  have hflip : Collinear3 R B A := by
    unfold Collinear3 at hcol ⊢
    linear_combination -hcol
  have offA := off_line hAB hAR hB hAv hBv hcol
  have offB := off_line hAB.symm hBR hA hBv hAv hflip
  rcases near A B hAB hA hB offA offB hAR hBR hAv hBv hcol with ha | hb
  · exact ⟨B, A, hR, hRM, hAB.symm, hB, hA, hBR, hAR, hBv, hAv, hflip,
      fun he => offA ⟨hA, he⟩, ha⟩
  · exact ⟨A, B, hR, hRM, hAB, hA, hB, hAR, hBR, hAv, hBv, hcol,
      fun he => offB ⟨hB, he⟩, hb⟩

end OMA.R_oeis_a284486_R2
