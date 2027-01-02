import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R2

-- Proof of step H1 of opg-are-different-notions-of-the-crossing-number-the-same.R2
-- Credit: @bigdegenenergy

namespace OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open Set AffineMap

private lemma key {V : Type} (G : SimpleGraph V) (h : cr G ≤ 1) : cr G = pcr G := by
  by_cases hn : ∃ D : Drawing G, D.Good
  · obtain ⟨D, hD⟩ := hn
    obtain ⟨A, hA, (a : cr G = _)⟩ := Nat.sInf_mem (s := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2}) ⟨_, D, hD, rfl⟩
    obtain ⟨B, hB, (b : pcr G = _)⟩ := Nat.sInf_mem (s := {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}) ⟨_, D, hD, rfl⟩
    have sub (D : Drawing G) : D.crossingPairs ⊆ (fun p => (p.1, p.2.1)) '' D.crossings :=
      fun p ⟨ha, hb, hab, x, hx⟩ => ⟨(p.1, p.2, x), ⟨ha, hb, hab, hx⟩, rfl⟩
    have h1 : pcr G ≤ A.crossingPairs.ncard / 2 := Nat.sInf_le ⟨A, hA, rfl⟩
    have h2 := (ncard_le_ncard (sub A) (hA.image _)).trans (ncard_image_le hA)
    have h3 : cr G ≤ B.crossings.ncard / 2 := Nat.sInf_le ⟨B, hB, rfl⟩
    rcases le_or_gt B.crossingPairs.ncard 1 with h0 | h0
    · have : B.crossings = ∅ := eq_empty_of_forall_notMem fun ⟨u, v, x⟩ ⟨hu, hv, huv, hx⟩ =>
        huv (congrArg Prod.fst ((ncard_le_one ((hB.image _).subset (sub B))).1 h0
          (u, v) ⟨hu, hv, huv, x, hx⟩ (v, u) ⟨hv, hu, huv.symm, x, hx.symm⟩))
      rw [this, ncard_empty] at h3
      omega
    · omega
  · simp [cr, pcr, not_exists.1 hn]

private def o {R : Type} [CommRing R] (a b p : Fin 2 → R) : R :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private def z (i : Fin 5) : Fin 2 → ℤ := ![![0, 5, 2, 2, 3] i, ![0, 0, 5, 2, 1] i]

private def q (i : Fin 5) : P := WithLp.toLp 2 fun k => z i k

private abbrev w (a b c : Fin 5) : ℤ := o (z a) (z b) (z c)

private abbrev S (a b c d : Fin 5) : Prop := w c d a * w c d b < 0 ∨ w c d a = 0 ∧ w c d b = 0

private lemma col : ∀ a b c : Fin 5, a ≠ b → S c c a b → c = a ∨ c = b := by decide

private lemma dec : ∀ a b c d : Fin 5, a ≠ b → c ≠ d → S a b c d → S c d a b → s(a, b) ≠ s(c, d) →
    (s(a, b) = s(1, 3) ∨ s(a, b) = s(2, 4)) ∧ s(c, d) = Sym2.map ![0, 2, 1, 4, 3] s(a, b) := by decide

private lemma E {a b c d : Fin 5} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : lineMap (q a) (q b) s = lineMap (q c) (q d) t) :
    S a b c d ∧ (1 - s) * w c d a + s * w c d b = 0 := by
  have e : (1 - s) * w c d a + s * w c d b = 0 := by
    have := congrArg (fun p : P => o (R := ℝ) (q c) (q d) p) h
    simp [o, q, lineMap_apply_module] at this ⊢
    linear_combination this
  refine ⟨?_, e⟩
  have : (w c d a : ℝ) * w c d b < 0 ∨ (w c d a : ℝ) = 0 ∧ (w c d b : ℝ) = 0 := by
    rcases eq_or_ne (w c d a : ℝ) 0 with h0 | h0
    · simp_all [hs.1.ne']
    · left
      nlinarith [mul_pos (sub_pos.2 hs.2) (mul_self_pos.2 h0), congrArg (· * (w c d a : ℝ)) e, hs.1]
  exact_mod_cast this

private lemma le5 {V : Type} [Fintype V] (G : SimpleGraph V) (hc : Fintype.card V ≤ 5) : cr G ≤ 1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 5) (by simpa)
  have hq : Function.Injective q := (WithLp.toLp_injective 2).comp
    (Int.cast_injective.comp_left.comp (by decide : Function.Injective z))
  let D : Drawing G :=
    { pos := fun v => q (f v)
      pos_inj := hq.comp f.injective
      arc := fun d => .segment (q (f d.fst)) (q (f d.snd))
      arc_inj := fun d => (lineMap_injective ℝ (hq.ne (f.injective.ne d.adj.ne))).comp Subtype.val_injective
      arc_symm := fun _ => (Path.segment_symm _ _).symm
      arc_avoids := fun d t ht ⟨v, hv⟩ => by
        have hab := f.injective.ne d.adj.ne
        rcases col _ _ (f v) hab (E ht (a := f v) (b := f v) (t := t) (by simpa using hv)).1 with h | h <;> simp only [h] at hv
        · exact ht.1.ne' ((lineMap_eq_left_iff.1 hv.symm).resolve_left (hq.ne hab))
        · exact ht.2.ne ((lineMap_eq_right_iff.1 hv.symm).resolve_left (hq.ne hab)) }
  have key : ∀ p ∈ D.crossings, (Sym2.map f p.1 = s(1, 3) ∨ Sym2.map f p.1 = s(2, 4)) ∧
      Sym2.map f p.2.1 = Sym2.map ![0, 2, 1, 4, 3] (Sym2.map f p.1) ∧ p.2.2 = !₂[29 / 10, 7 / 5] := by
    rintro ⟨_, _, x⟩ ⟨-, -, hne, hx, hy⟩
    obtain ⟨d, rfl, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨d', rfl, t, ht, h⟩ := mem_iUnion₂.1 hy
    have e := E hs (c := f d'.fst) (d := f d'.snd) (t := t) h.symm
    obtain ⟨h1, h2⟩ := dec _ _ _ _ (f.injective.ne d.adj.ne) (f.injective.ne d'.adj.ne) e.1 (E ht h).1
      fun e => hne (Sym2.map.injective f.injective e)
    refine ⟨h1, h2, ?_⟩
    change lineMap (q (f d.fst)) (q (f d.snd)) (s : ℝ) = _
    ext i
    replace e := e.2
    rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> rcases Sym2.eq_iff.1 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases Sym2.eq_iff.1 h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp [ha, hb, hc, hd, w, o, z] at e <;>
      fin_cases i <;> simp [q, ha, hb, z, lineMap_apply_module] <;> linarith
  have hi : InjOn (fun p => Sym2.map f p.1) D.crossings := fun p hp r hr h => by
    obtain ⟨-, u, v⟩ := key p hp
    obtain ⟨-, u', v'⟩ := key r hr
    have inj := Sym2.map.injective f.injective
    exact Prod.ext (inj h) (Prod.ext (inj (by simp_all)) (v.trans v'.symm))
  have hm : MapsTo (fun p => Sym2.map f p.1) D.crossings {s(1, 3), s(2, 4)} := fun p hp => (key p hp).1
  have := (ncard_le_ncard_of_injOn _ hm hi).trans_eq (ncard_pair (show s((1 : Fin 5), 3) ≠ s(2, 4) by decide))
  have h : cr G ≤ D.crossings.ncard / 2 := Nat.sInf_le ⟨D, .of_injOn hm hi (toFinite _), rfl⟩
  omega

end OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1

theorem OMA.solution : OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2.H1 := by
  exact fun V _ G h => OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1.key G
    (h.elim (OMA.Proof_opg_are_different_notions_of_the_crossing_number_the_same_R2_H1.le5 G) id)
