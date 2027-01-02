import OMAReductions.R_opg_lovasz_path_removal_conjecture_R3_H3_R1

-- Credit: @Qwert-ly

/-!
# A minimum degree lemma for vertex connectivity

Choose a smallest induced subgraph satisfying a strict density inequality,
counting each edge in both orientations. Minimality forces large internal
degrees and excludes every vertex separator of size less than k.

This proof has been reviewed statically. Lean compilation was not run.
-/

namespace OMA

open scoped Classical BigOperators

section

variable {V : Type} (G : SimpleGraph V)

private noncomputable def nbrsIn (C : Finset V) (v : V) : Finset V :=
  C.filter fun w => G.Adj v w

private noncomputable def arcsIn (C : Finset V) : Finset (V × V) :=
  (C ×ˢ C).filter fun p => G.Adj p.1 p.2

private theorem arcs_sum (C : Finset V) :
    (arcsIn G C).card = ∑ v ∈ C, (nbrsIn G C v).card := by
  calc
    _ = ∑ _p ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2), (1 : ℕ) := by
      simp [arcsIn]
    _ = ∑ v ∈ C, ∑ _w ∈ C.filter (fun w => G.Adj v w), (1 : ℕ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
    _ = _ := by simp [nbrsIn]

private theorem arcs_erase_le (C : Finset V) (v : V) :
    (arcsIn G C).card ≤ (arcsIn G (C.erase v)).card +
      ((nbrsIn G C v).card + (nbrsIn G C v).card) := by
  let N := nbrsIn G C v
  have hsub : arcsIn G C ⊆ arcsIn G (C.erase v) ∪
      ((({v} : Finset V) ×ˢ N) ∪ (N ×ˢ ({v} : Finset V))) := by
    rintro ⟨x, y⟩ hp
    simp only [arcsIn, N, nbrsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_erase] at hp ⊢
    obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
    by_cases hxv : x = v
    · subst x
      exact Or.inr (Or.inl ⟨rfl, hy, hxy⟩)
    by_cases hyv : y = v
    · subst y
      exact Or.inr (Or.inr ⟨⟨hx, hxy.symm⟩, rfl⟩)
    exact Or.inl ⟨⟨⟨hxv, hx⟩, hyv, hy⟩, hxy⟩
  calc
    _ ≤ (arcsIn G (C.erase v) ∪
        ((({v} : Finset V) ×ˢ N) ∪ (N ×ˢ ({v} : Finset V)))).card :=
      Finset.card_le_card hsub
    _ ≤ (arcsIn G (C.erase v)).card +
        ((({v} : Finset V) ×ˢ N).card + (N ×ˢ ({v} : Finset V)).card) :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add le_rfl (Finset.card_union_le _ _))
    _ = _ := by simp [N]

private theorem no_split {k : ℕ} {C : Finset V}
    (hd : 4 * k * (C.card - k) < (arcsIn G C).card)
    (hmin : ∀ X : Finset V, X ⊆ C → 2 * k ≤ X.card → X.card < C.card →
      (arcsIn G X).card ≤ 4 * k * (X.card - k))
    (hdeg : ∀ v ∈ C, 2 * k < (nbrsIn G C v).card)
    (X Y : Finset V) (hX : X ⊆ C) (hY : Y ⊆ C)
    (hi : (X ∩ Y).card < k)
    (ha : ∃ a ∈ C, a ∉ Y) (hb : ∃ b ∈ C, b ∉ X)
    (hcover : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y →
      (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)) : False := by
  obtain ⟨a, haC, haY⟩ := ha
  obtain ⟨b, hbC, hbX⟩ := hb
  have hx : 2 * k ≤ X.card := by
    apply (hdeg a haC).le.trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyC, hay⟩ := Finset.mem_filter.mp hy
    exact ((hcover a haC y hyC hay).resolve_right fun h => haY h.1).2
  have hy : 2 * k ≤ Y.card := by
    apply (hdeg b hbC).le.trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyC, hby⟩ := Finset.mem_filter.mp hy
    exact ((hcover b hbC y hyC hby).resolve_left fun h => hbX h.1).2
  have ex := hmin X hX hx (Finset.card_lt_card ⟨hX, fun h => hbX (h hbC)⟩)
  have ey := hmin Y hY hy (Finset.card_lt_card ⟨hY, fun h => haY (h haC)⟩)
  have hsum : X.card + Y.card ≤ C.card + (X ∩ Y).card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset hX hY)) le_rfl
  have hsub : arcsIn G C ⊆ arcsIn G X ∪ arcsIn G Y := by
    rintro ⟨x, y⟩ hp
    simp only [arcsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union] at hp ⊢
    rcases hcover x hp.1.1 y hp.1.2 hp.2 with h | h
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨h, hp.2⟩
  apply (not_le_of_gt hd)
  calc
    _ ≤ (arcsIn G X ∪ arcsIn G Y).card := Finset.card_le_card hsub
    _ ≤ (arcsIn G X).card + (arcsIn G Y).card := Finset.card_union_le _ _
    _ ≤ 4 * k * (X.card - k) + 4 * k * (Y.card - k) := Nat.add_le_add ex ey
    _ = 4 * k * (X.card - k + (Y.card - k)) := by rw [Nat.mul_add]
    _ ≤ 4 * k * (C.card - k) := Nat.mul_le_mul_left _ (by omega)

end

private theorem solution_aux :
    OMA.R_opg_lovasz_path_removal_conjecture_R3_H3_R1.H1 := by
  intro k hk V _ G U hU hdeg
  let W := U.toFinset
  have hW (v : V) (hv : v ∈ W) : 4 * k ≤ (nbrsIn G W v).card := by
    have he : G.neighborSet v ∩ U = (↑(nbrsIn G W v) : Set V) := by
      ext y
      change (G.Adj v y ∧ y ∈ U) ↔ y ∈ nbrsIn G W v
      simp [nbrsIn, W, and_comm]
    have h := hdeg v (by simpa [W] using hv)
    rw [he, Set.ncard_coe_finset] at h
    exact h
  have hsize : 4 * k ≤ W.card := by
    obtain ⟨v, hv⟩ := hU
    exact (hW v (by simpa [W] using hv)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hden : 4 * k * (W.card - k) < (arcsIn G W).card := by
    rw [arcs_sum]
    calc
      _ < 4 * k * W.card := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = ∑ _v ∈ W, 4 * k := by
        rw [Nat.mul_comm (4 * k)]
        simp
      _ ≤ _ := Finset.sum_le_sum hW
  let P (n : ℕ) : Prop := ∃ C : Finset V, C ⊆ W ∧ C.card = n ∧
    2 * k ≤ n ∧ 4 * k * (n - k) < (arcsIn G C).card
  have hex : ∃ n, P n := ⟨W.card, W, Finset.Subset.refl _, rfl, by omega, hden⟩
  obtain ⟨C, hCW, hcard, hs, hd⟩ := Nat.find_spec hex
  rw [← hcard] at hs hd
  have hmin (X : Finset V) (hX : X ⊆ C) (hx : 2 * k ≤ X.card)
      (hlt : X.card < C.card) : (arcsIn G X).card ≤ 4 * k * (X.card - k) := by
    apply le_of_not_gt
    intro he
    have hp : P X.card := ⟨X, hX.trans hCW, rfl, hx, he⟩
    have hm := Nat.find_min' hex hp
    omega
  have hlarge : 2 * k < C.card := by
    by_contra! h
    have heq : C.card = 2 * k := by omega
    have hu : (arcsIn G C).card ≤ (C ×ˢ C).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, heq] at hu
    rw [heq, show 2 * k - k = k by omega] at hd
    exact (not_le_of_gt hd) (hu.trans_eq (by ring))
  have hN (v : V) (hv : v ∈ C) : 2 * k < (nbrsIn G C v).card := by
    by_contra! h
    have hc : (C.erase v).card = C.card - 1 := Finset.card_erase_of_mem hv
    have he := hmin (C.erase v) (Finset.erase_subset _ _) (by omega) (by omega)
    have hl := arcs_erase_le G C v
    have hsplit : C.card - k = (C.erase v).card - k + 1 := by omega
    rw [hsplit, Nat.mul_add, Nat.mul_one] at hd
    omega
  refine ⟨(C : Set V), ?_, ?_, ?_⟩
  · intro v hv
    exact Set.mem_toFinset.mp (hCW hv)
  · change k < Nat.card ↥C
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  intro S hS
  let D : Finset V := S.image fun x => x.val
  have hD : D.card < k := lt_of_le_of_lt Finset.card_image_le hS
  let R : Set ↥(C : Set V) := (↑S : Set ↥(C : Set V))ᶜ
  let H := (G.induce (C : Set V)).induce R
  change H.Connected
  have outside (x : R) : x.val.val ∉ D := by
    intro hx
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hx
    have he : w = x.val := Subtype.ext hwx
    rw [he] at hw
    exact x.property hw
  have liftV (x : V) (hx : x ∈ C) (hxd : x ∉ D) :
      ∃ w : R, w.val.val = x := by
    let z : ↥(C : Set V) := ⟨x, hx⟩
    have hz : z ∉ S := fun h => hxd (Finset.mem_image.mpr ⟨z, h, rfl⟩)
    exact ⟨⟨z, hz⟩, rfl⟩
  have hne : Nonempty R := by
    by_contra h
    have hsub : C ⊆ D := by
      intro x hx
      by_contra hxd
      obtain ⟨w, _⟩ := liftV x hx hxd
      exact h ⟨w⟩
    have hc := Finset.card_le_card hsub
    omega
  have _ : Nonempty R := hne
  refine ⟨fun a b => ?_⟩
  by_contra hab
  let Q (x : V) : Prop := ∃ w : R, w.val.val = x ∧ H.Reachable a w
  have qa : Q a.val.val := ⟨a, rfl, ⟨SimpleGraph.Walk.nil⟩⟩
  have qb : ¬ Q b.val.val := by
    rintro ⟨w, hw, hr⟩
    have he : w = b := Subtype.ext (Subtype.ext hw)
    rw [he] at hr
    exact hab hr
  have nextQ (x y : V) (hy : y ∈ C) (hyD : y ∉ D)
      (hxy : G.Adj x y) (qx : Q x) : Q y := by
    obtain ⟨u, rfl, hu⟩ := qx
    obtain ⟨v, rfl⟩ := liftV y hy hyD
    have huv : H.Adj u v := hxy
    exact ⟨v, rfl, hu.trans huv.reachable⟩
  let X := C.filter fun x => x ∈ D ∨ Q x
  let Y := C.filter fun x => x ∈ D ∨ ¬ Q x
  have hi : (X ∩ Y).card < k := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hD
    intro x hx
    simp only [X, Y, Finset.mem_inter, Finset.mem_filter] at hx
    by_contra hxd
    exact (hx.2.2.resolve_left hxd) (hx.1.2.resolve_left hxd)
  refine no_split G hd hmin hN X Y (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hi
    ⟨a.val.val, a.val.property, ?_⟩ ⟨b.val.val, b.val.property, ?_⟩ ?_
  · intro h
    exact ((Finset.mem_filter.mp h).2.resolve_left (outside a)) qa
  · intro h
    exact qb ((Finset.mem_filter.mp h).2.resolve_left (outside b))
  intro x hx y hy hxy
  simp only [X, Y, Finset.mem_filter]
  by_cases qx : Q x
  · refine Or.inl ⟨⟨hx, Or.inr qx⟩, hy, ?_⟩
    by_cases hyD : y ∈ D
    · exact Or.inl hyD
    exact Or.inr (nextQ x y hy hyD hxy qx)
  by_cases qy : Q y
  · refine Or.inl ⟨⟨hx, ?_⟩, hy, Or.inr qy⟩
    left
    by_contra hxD
    exact qx (nextQ y x hx hxD hxy.symm qy)
  exact Or.inr ⟨⟨hx, Or.inr qx⟩, hy, Or.inr qy⟩

end OMA

theorem OMA.solution : OMA.R_opg_lovasz_path_removal_conjecture_R3_H3_R1.H1 := OMA.solution_aux
