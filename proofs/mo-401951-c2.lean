import OMAStatements.S_mo_401951_c2
open Equiv Fintype OMA.S_mo_401951_c2
variable {n : ℕ}

private def increasing (p : Perm (Fin n)) (a b : Fin n) :=
  ∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, i < j → p.symm i < p.symm j

private theorem full (p : Perm (Fin n)) (a b : Fin n) :
    greene p a b 1 (Finset.Icc a b).card ↔ increasing p a b := by
  constructor
  · rintro ⟨S, hs, hc, f, hf, h⟩
    have e := Finset.eq_of_subset_of_card_le hs hc
    subst S
    intro i hi j hj lt
    exact h i hi j hj lt (by have := hf i hi; have := hf j hj; omega)
  · intro h
    exact ⟨_, Finset.Subset.refl _, le_rfl, fun _ => 0, fun _ _ => Nat.zero_lt_one,
      fun i hi j hj lt _ => h i hi j hj lt⟩

private theorem characterize (s m : Shape n) (p : Perm (Fin n)) :
    interval s m p ↔ standard s p ∧ weak p m.word := by
  constructor
  · rintro ⟨st, _, x, y, hx, hy, hxy⟩
    refine ⟨st, ?_⟩
    intro a b lt h
    have e := ((m.reading a b).mp h).resolve_left (not_lt.mpr (m.sorted lt.le))
    have inc : increasing m.word a b := by
      have eq (i) (hi : i ∈ Finset.Icc a b) : m.row i = m.row b :=
        le_antisymm (m.sorted (Finset.mem_Icc.mp hi).2)
          (e.1 ▸ m.sorted (Finset.mem_Icc.mp hi).1 : m.row b ≤ m.row i)
      intro i hi j hj ij
      exact (m.reading i j).mpr (.inr ⟨(eq i hi).trans (eq j hj).symm, ij⟩)
    have iy := (full y a b).mp ((hy a b 1 _).mp ((full _ a b).mpr inc))
    have ix : increasing x a b := fun i hi j hj ij => hxy i j ij (iy i hi j hj ij)
    have ip := (full p a b).mp ((hx a b 1 _).mpr ((full _ a b).mpr ix))
    exact ip a (Finset.left_mem_Icc.mpr lt.le) b (Finset.right_mem_Icc.mpr lt.le) lt
  · rintro ⟨st, h⟩
    have r (q : Perm (Fin n)) : sameP q q := fun _ _ _ _ => Iff.rfl
    exact ⟨st, ⟨_, _, r _, r _, fun _ _ l _ => l⟩, ⟨_, _, r _, r _, h⟩⟩

private def Lift (w v : Fin n → Fin n) (p : Perm (Fin n)) : Prop :=
  (∀ i, v (p i) = w i) ∧
  ∀ b, ∃ o : Fiber w b ≃o Fiber v b, ∀ x : Fiber w b, p x.val = (o x).val

private theorem ordered (m : Shape n) (p : Perm (Fin n)) :
    weak p m.word ↔ Lift (m.row ∘ p) m.row p := by
  constructor
  · intro h
    refine ⟨fun _ => rfl, fun b => ?_⟩
    let e : Fiber (m.row ∘ p) b ≃ Fiber m.row b := p.subtypeEquiv fun _ => .rfl
    have he : StrictMono e := by
      intro i j ij
      change p i.val < p j.val
      rcases lt_trichotomy (p i.val) (p j.val) with l|l|l
      · exact l
      · exact (ne_of_lt (show i.val < j.val from ij) (p.injective l)).elim
      · have eq : m.row (p j.val) = m.row (p i.val) := j.property.trans i.property.symm
        have rev := h _ _ l ((m.reading _ _).mpr (.inr ⟨eq, l⟩))
        simp only [symm_apply_apply] at rev
        exact (not_lt.mpr (show i.val ≤ j.val from ij.le) rev).elim
    exact ⟨⟨e, he.le_iff_le⟩, fun _ => rfl⟩
  · intro l a b lt h
    have eq := ((m.reading a b).mp h).resolve_left (not_lt.mpr (m.sorted lt.le))
    obtain ⟨o, k⟩ := l.2 (m.row b)
    let i : Fiber (m.row ∘ p) (m.row b) := ⟨p.symm a, by simpa using eq.1⟩
    let j : Fiber (m.row ∘ p) (m.row b) := ⟨p.symm b, by simp⟩
    change i < j
    apply o.lt_iff_lt.mp
    change (o i).val < (o j).val
    rw [← k, ← k]
    simpa [i,j] using lt

-- Fibrewise standardization as in the parent proof.
private theorem uniqueLift (w : Fin n → Fin n) (m : Shape n) (h : content m w) :
    ∃! p, Lift w m.row p :=
  let f b := (orderIsoFinOfCardEq (Fiber w b) (h b)).symm.trans (orderIsoFinOfCardEq _ rfl)
  ⟨ofFiberEquiv (f · |>.toEquiv), ⟨fun i => (f _ ⟨i, rfl⟩).2, fun b => ⟨f b, by rintro ⟨_, rfl⟩; rfl⟩⟩,
   fun q l => ext fun i => let ⟨o, k⟩ := l.2 (w i); (k ⟨i, rfl⟩).trans (Subsingleton.elim o (f _) ▸ rfl)⟩

theorem OMA.solution : type_of% @OMA.S_mo_401951_c2.main := by
  classical
  intro n s m
  have C (i j) (d : down s i j) : j < i := by
    simpa using (s.reading (s.word j) (s.word i)).mpr (.inl d.1)
  have T (p : Perm (Fin n)) (l : Lift (m.row ∘ p) m.row p) :
      standard s p ↔ semi s (m.row ∘ p) := by
    have K i j (h : i < j) : p i < p j ↔ m.row (p i) ≤ m.row (p j) :=
      ⟨(m.sorted ·.le), fun e => e.lt_or_eq.elim m.sorted.reflect_lt fun e =>
        let ⟨o, k⟩ := l.2 _
        (k ⟨i, e⟩).trans_lt (.trans_eq (o.strictMono h) (k ⟨j, rfl⟩).symm)⟩
    constructor
    · intro st
      refine ⟨fun i j a => (K i j a.2).mp (st i j (.inl a)), ?_⟩
      intro i j d
      exact lt_of_not_ge fun ge => (st i j (.inr d)).not_gt ((K j i (C i j d)).mpr ge)
    · rintro ⟨a,d⟩ i j (r|r)
      · exact (K i j r.2).mpr (a i j r)
      · exact m.sorted.reflect_lt (d i j r)
  have c (p : Perm (Fin n)) : content m (m.row ∘ p) := fun _ =>
    card_congr (p.subtypeEquiv fun _ => .rfl)
  have I (p : Perm (Fin n)) : interval s m p ↔ standard s p ∧ Lift (m.row ∘ p) m.row p :=
    (characterize s m p).trans (and_congr_right fun _ => ordered m p)
  let f : {p // interval s m p} → {w // content m w ∧ semi s w} := fun p =>
    ⟨m.row ∘ p.val, c _, (T _ ((I _).mp p.property).2).mp ((I _).mp p.property).1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      have eq : m.row ∘ a.val = m.row ∘ b.val := congrArg Subtype.val e
      exact Subtype.ext ((uniqueLift _ m (c b.val)).unique
        (eq ▸ ((I _).mp a.property).2) ((I _).mp b.property).2)
    · rintro ⟨w, cw, sw⟩
      obtain ⟨p, l, _⟩ := uniqueLift w m cw
      have eq : m.row ∘ p = w := funext l.1
      subst w
      exact ⟨⟨p, (I _).mpr ⟨(T p l).mpr sw, l⟩⟩, rfl⟩
  exact (Fintype.sum_equiv (Equiv.ofBijective f bij) _ _ (fun _ => rfl)).symm
