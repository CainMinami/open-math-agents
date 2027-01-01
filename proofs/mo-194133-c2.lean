import OMAStatements.S_mo_194133_c2
import Mathlib

namespace MO194133

open OMA.S_mo_194133_c2

variable {X Y : Type}

lemma trace_eq_iff (S : Set X) (P Q : Setoid X) :
    trace S P = trace S Q ↔ ∀ x ∈ S, ∀ y ∈ S, (P x y ↔ Q x y) := by
  have key : ∀ P Q : Setoid X, trace S P = trace S Q → ∀ x ∈ S, ∀ y ∈ S, P x y → Q x y := by
    intro P Q h x hx y hy hxy
    have h1 : S ∩ {z | P z y} ∈ trace S P :=
      ⟨⟨_, P.mem_classes y, rfl⟩, fun h0 => by
        have : x ∈ S ∩ {z | P z y} := ⟨hx, hxy⟩
        rw [Set.mem_singleton_iff.1 h0] at this; exact this⟩
    rw [h] at h1
    obtain ⟨⟨R, ⟨a, rfl⟩, hR⟩, -⟩ := h1
    have hx' : x ∈ S ∩ {z | Q z a} := hR ▸ ⟨hx, hxy⟩
    have hy' : y ∈ S ∩ {z | Q z a} := hR ▸ ⟨hy, P.refl y⟩
    exact Q.trans hx'.2 (Q.symm hy'.2)
  have key2 : ∀ P Q : Setoid X, (∀ x ∈ S, ∀ y ∈ S, (P x y ↔ Q x y)) → trace S P ⊆ trace S Q := by
    rintro P Q h A ⟨⟨R, ⟨a, rfl⟩, rfl⟩, hne⟩
    obtain ⟨x, hxS, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    refine ⟨⟨_, Q.mem_classes x, ?_⟩, hne⟩
    ext z
    refine and_congr_right fun hz => ?_
    exact ⟨fun hza => (h z hz x hxS).1 (P.trans hza (P.symm hx)),
      fun hzx => P.trans ((h z hz x hxS).2 hzx) hx⟩
  refine ⟨fun h x hx y hy => ⟨key P Q h x hx y hy, key Q P h.symm x hx y hy⟩, fun h => ?_⟩
  exact (key2 P Q h).antisymm (key2 Q P fun x hx y hy => (h x hx y hy).symm)

lemma rel_iff (Z : Filter X) (P Q : Setoid X) :
    PartEq Z P Q ↔ ∃ S ∈ Z, ∀ x ∈ S, ∀ y ∈ S, (P x y ↔ Q x y) := by
  exact exists_congr fun S => and_congr_right fun _ => trace_eq_iff S P Q

lemma rel_equiv (Z : Filter X) : Equivalence (PartEq Z) where
  refl P := ⟨Set.univ, Filter.univ_mem, rfl⟩
  symm := fun ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩
  trans := by
    intro P Q R h1 h2
    rw [rel_iff] at *
    obtain ⟨S, hS, h⟩ := h1
    obtain ⟨T, hT, h'⟩ := h2
    exact ⟨S ∩ T, Filter.inter_mem hS hT, fun x hx y hy =>
      (h x hx.1 y hy.1).trans (h' x hx.2 y hy.2)⟩

lemma mk_eq {Z : Filter X} {P Q : Setoid X} :
    (Quot.mk (PartEq Z) P = Quot.mk (PartEq Z) Q) ↔ PartEq Z P Q := by
  rw [Quot.eq, (rel_equiv Z).eqvGen_iff]

lemma rel_inf {Z : Filter X} {P Q P' Q' : Setoid X} (h1 : PartEq Z P P') (h2 : PartEq Z Q Q') :
    PartEq Z (P ⊓ Q) (P' ⊓ Q') := by
  rw [rel_iff] at *
  obtain ⟨S, hS, h⟩ := h1
  obtain ⟨T, hT, h'⟩ := h2
  exact ⟨S ∩ T, Filter.inter_mem hS hT, fun x hx y hy =>
    and_congr (h x hx.1 y hy.1) (h' x hx.2 y hy.2)⟩

/-- It suffices to give a map on partitions which respects and reflects the relations, is onto up to the
relation, and preserves meets up to the relation. -/
lemma piso_of_map {Z : Filter X} {W : Filter Y} (F : Setoid X → Setoid Y)
    (h1 : ∀ P Q, PartEq Z P Q ↔ PartEq W (F P) (F Q)) (h2 : ∀ P', ∃ P, PartEq W (F P) P')
    (h3 : ∀ P Q, PartEq W (F (P ⊓ Q)) (F P ⊓ F Q)) : PIso Z W := by
  let g : PZ Z → PZ W := Quot.map F fun P Q h => (h1 P Q).1 h
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨P⟩ ⟨Q⟩ h
      exact mk_eq.2 ((h1 P Q).2 (mk_eq.1 h))
    · rintro ⟨P'⟩
      obtain ⟨P, hP⟩ := h2 P'
      exact ⟨Quot.mk _ P, mk_eq.2 hP⟩
  refine ⟨Equiv.ofBijective g hg, fun P Q P' Q' hP hQ => ?_⟩
  exact mk_eq.2 ((rel_equiv W).trans (h3 P Q) (rel_inf (mk_eq.1 hP) (mk_eq.1 hQ)))

lemma piso_symm {Z : Filter X} {W : Filter Y} (h : PIso Z W) : PIso W Z := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun P Q P' Q' hP hQ => ?_⟩
  exact (Equiv.symm_apply_eq e).2 (he P' Q' P Q ((Equiv.symm_apply_eq e).1 hP).symm
    ((Equiv.symm_apply_eq e).1 hQ).symm).symm

lemma part1 (Z : Filter X) (W : Filter Y) (h : FIso Z W) : PIso Z W := by
  obtain ⟨f, rfl, S, hS, hf⟩ := h
  refine piso_symm (piso_of_map (fun P => Setoid.comap f P) ?_ ?_ ?_)
  · intro P Q
    rw [rel_iff, rel_iff]
    constructor
    · rintro ⟨T, hT, h⟩
      exact ⟨f ⁻¹' T, hT, fun x hx y hy => h _ hx _ hy⟩
    · rintro ⟨T, hT, h⟩
      refine ⟨f '' T, Filter.image_mem_map hT, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact h x hx y hy
  · intro Q
    let P : Setoid Y :=
      { r := fun a b => a = b ∨ ∃ x ∈ S, ∃ y ∈ S, f x = a ∧ f y = b ∧ Q x y
        iseqv :=
          { refl := fun a => Or.inl rfl
            symm := by
              rintro a b (rfl | ⟨x, hx, y, hy, h1, h2, h3⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨y, hy, x, hx, h2, h1, Q.symm h3⟩
            trans := by
              rintro a b c (rfl | ⟨x, hx, y, hy, h1, h2, h3⟩) (rfl | ⟨x', hx', y', hy', h1', h2', h3'⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨x', hx', y', hy', h1', h2', h3'⟩
              · exact Or.inr ⟨x, hx, y, hy, h1, h2, h3⟩
              · have : y = x' := hf hy hx' (h2.trans h1'.symm)
                subst this
                exact Or.inr ⟨x, hx, y', hy', h1, h2', Q.trans h3 h3'⟩ } }
    refine ⟨P, (rel_iff _ _ _).2 ⟨S, hS, fun x hx y hy => ⟨?_, fun h => ?_⟩⟩⟩
    · rintro (h | ⟨x', hx', y', hy', h1, h2, h3⟩)
      · rw [hf hx hy h]
      · rwa [← hf hx' hx h1, ← hf hy' hy h2]
    · exact Or.inr ⟨x, hx, y, hy, rfl, rfl, h⟩
  · intro P Q
    exact (rel_equiv Z).refl _

lemma not_rel_top_bot {U : Ultrafilter X} (hU : Nonprincipal U) :
    ¬ PartEq (U : Filter X) ⊤ ⊥ := by
  rw [rel_iff]
  rintro ⟨S, hS, h⟩
  obtain ⟨x, hx⟩ := U.nonempty_of_mem hS
  refine hU x (Filter.mem_of_superset hS fun y hy => ?_)
  exact (h y hy x hx).1 trivial

lemma rel_top_iff {U : Ultrafilter X} {P : Setoid X} :
    PartEq (U : Filter X) P ⊤ ↔ ∃ R ∈ P.classes, R ∈ U := by
  rw [rel_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨x, hx⟩ := U.nonempty_of_mem hS
    exact ⟨_, P.mem_classes x, Filter.mem_of_superset hS fun y hy => (h y hy x hx).2 trivial⟩
  · rintro ⟨_, ⟨a, rfl⟩, hR⟩
    exact ⟨_, hR, fun x hx y hy => ⟨fun _ => trivial, fun _ => P.trans hx (P.symm hy)⟩⟩

lemma rel_bot_iff {U : Ultrafilter X} {P : Setoid X} :
    PartEq (U : Filter X) P ⊥ ↔ ∃ S ∈ U, ∀ R ∈ P.classes, (S ∩ R).Subsingleton := by
  rw [rel_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, ?_⟩
    rintro _ ⟨a, rfl⟩ x hx y hy
    exact (h x hx.1 y hy.1).1 (P.trans hx.2 (P.symm hy.2))
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, fun x hx y hy => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
    · exact h _ (P.mem_classes y) ⟨hx, hxy⟩ ⟨hy, P.refl y⟩
    · have : x = y := hxy
      rw [this]

lemma selective_iff {U : Ultrafilter X} :
    Selective U ↔ ∀ P, PartEq (U : Filter X) P ⊤ ∨ PartEq (U : Filter X) P ⊥ := by
  simp only [Selective, rel_top_iff, rel_bot_iff]

lemma part2 (U : Ultrafilter X) (hU : Nonprincipal U) :
    Nat.card (PZ (U : Filter X)) = 2 ↔ Selective U := by
  have hne : (Quot.mk _ ⊤ : PZ (U : Filter X)) ≠ Quot.mk _ ⊥ :=
    fun h => not_rel_top_bot hU (mk_eq.1 h)
  rw [selective_iff]
  refine (Nat.card_eq_two_iff' (α := PZ (U : Filter X)) (Quot.mk _ ⊤)).trans ?_
  constructor
  · rintro ⟨b, -, hb⟩ P
    by_cases hP : PartEq (U : Filter X) P ⊤
    · exact Or.inl hP
    · have h1 := hb (Quot.mk _ P) fun h => hP (mk_eq.1 h)
      have h2 := hb (Quot.mk _ ⊥) hne.symm
      exact Or.inr (mk_eq.1 (h1.trans h2.symm))
  · intro h
    refine ⟨Quot.mk _ ⊥, hne.symm, ?_⟩
    rintro ⟨P⟩ hP
    exact mk_eq.2 ((h P).resolve_left fun h => hP (mk_eq.2 h))

lemma part3 (U : Ultrafilter X) (V : Ultrafilter Y) (hU : Nonprincipal U) (hV : Nonprincipal V)
    (sU : Selective U) (sV : Selective V) : PIso (U : Filter X) (V : Filter Y) := by
  classical
  rw [selective_iff] at sU sV
  have eU := rel_equiv (U : Filter X)
  have eV := rel_equiv (V : Filter Y)
  have nU := not_rel_top_bot hU
  have nV := not_rel_top_bot hV
  have tt : ∀ {P}, PartEq (U : Filter X) P ⊥ → ¬ PartEq (U : Filter X) P ⊤ := fun h h' =>
    nU (eU.trans (eU.symm h') h)
  refine piso_of_map (fun P => if PartEq (U : Filter X) P ⊤ then ⊤ else ⊥) ?_ ?_ ?_
  · intro P Q
    rcases sU P with hP | hP <;> rcases sU Q with hQ | hQ
    · simp only [if_pos hP, if_pos hQ]
      exact ⟨fun _ => eV.refl _, fun _ => eU.trans hP (eU.symm hQ)⟩
    · simp only [if_pos hP, if_neg (tt hQ)]
      exact ⟨fun h => (tt hQ (eU.trans (eU.symm h) hP)).elim, fun h => (nV h).elim⟩
    · simp only [if_neg (tt hP), if_pos hQ]
      exact ⟨fun h => (tt hP (eU.trans h hQ)).elim, fun h => (nV (eV.symm h)).elim⟩
    · simp only [if_neg (tt hP), if_neg (tt hQ)]
      exact ⟨fun _ => eV.refl _, fun _ => eU.trans hP (eU.symm hQ)⟩
  · intro P'
    rcases sV P' with h | h
    · exact ⟨⊤, by rw [if_pos (eU.refl _)]; exact eV.symm h⟩
    · exact ⟨⊥, by rw [if_neg (tt (eU.refl _))]; exact eV.symm h⟩
  · intro P Q
    rcases sU P with hP | hP <;> rcases sU Q with hQ | hQ
    · have : PartEq (U : Filter X) (P ⊓ Q) ⊤ := by simpa using rel_inf hP hQ
      simp only [if_pos hP, if_pos hQ, if_pos this, inf_idem]
      exact eV.refl _
    · have : PartEq (U : Filter X) (P ⊓ Q) ⊥ := by simpa using rel_inf hP hQ
      simp only [if_pos hP, if_neg (tt hQ), if_neg (tt this), inf_bot_eq]
      exact eV.refl _
    · have : PartEq (U : Filter X) (P ⊓ Q) ⊥ := by simpa using rel_inf hP hQ
      simp only [if_pos hQ, if_neg (tt hP), if_neg (tt this), bot_inf_eq]
      exact eV.refl _
    · have : PartEq (U : Filter X) (P ⊓ Q) ⊥ := by simpa using rel_inf hP hQ
      simp only [if_neg (tt hQ), if_neg (tt hP), if_neg (tt this), bot_inf_eq]
      exact eV.refl _

end MO194133

theorem OMA.solution : type_of% @OMA.S_mo_194133_c2.main :=
  ⟨fun _ _ => MO194133.part1, fun _ => MO194133.part2, fun _ _ => MO194133.part3⟩
