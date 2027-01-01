import OMAStatements.S_mo_253145_c2

namespace OMA.S_mo_253145_c2
open scoped Classical
variable {n : ℕ} {r e : Reln n}

def trim (r : Reln n) : Reln n := fun x y => r x y ∧ InteriorEdge r x y

lemma endpoints (h : Covered e) (x y : Fin n) (hx : ¬ InteriorEdge e x y) :
    (∃ b, e x b) ∧ (∃ a, e a y) := by
  constructor
  · obtain ⟨a,b,c,u,v,ha|hb|hc⟩ := h x
    · exact ha.symm ▸ (show ∃ z, e a z from ⟨b,u⟩)
    · subst x
      exact ⟨c,v⟩
    · subst x
      exact (hx (.inl ⟨b,v⟩)).elim
  · obtain ⟨a,b,c,u,v,ha|hb|hc⟩ := h y
    · subst y
      exact (hx (.inr ⟨b,u⟩)).elim
    · subst y
      exact ⟨a,u⟩
    · subst y
      exact ⟨b,v⟩

lemma trimmed (h : Valid r) : Diagram (trim r) := by
  refine ⟨?_, fun a b c d u v w => h.2.2.2 a b c d u.1 v.1 w.1, ?_⟩
  · intro x
    obtain ⟨a,b,c,u,v,t⟩ := h.2.2.1 x
    exact ⟨a,b,c,⟨u,.inr ⟨c,v⟩⟩,⟨v,.inl ⟨a,u⟩⟩,t⟩
  · intro x y u
    rcases u.2 with ⟨a,v⟩ | ⟨b,v⟩
    · exact .inl ⟨a,v,.inr ⟨y,u.1⟩⟩
    · exact .inr ⟨b,v,.inl ⟨x,u.1⟩⟩

abbrev Bits (e : Reln n) := {p // FreePair e p} → Bool

def build (e : Reln n) (f : Bits e) : Reln n := fun x y =>
  e x y ∨ Via e x y ∨ ∃ h : FreePair e (x,y), f ⟨(x,y),h⟩ = true

variable {f : Bits e}

lemma guardEdge (h : Diagram e) {x y : Fin n} (u : build e f x y)
    (i : InteriorEdge e x y) : e x y := by
  rcases u with u | ⟨b,v,w⟩ | ⟨p,_⟩
  · exact u
  · rcases i with ⟨a,t⟩ | ⟨c,t⟩
    · exact (h.2.1 a x b y t v w).elim
    · exact (h.2.1 x b y c v w t).elim
  · exact (p.1 i).elim

lemma incident (h : Diagram e) {x y : Fin n} (u : build e f x y) :
    (∃ b, e x b) ∧ (∃ a, e a y) := by
  by_cases i : InteriorEdge e x y
  · have v := guardEdge h u i
    exact ⟨⟨y,v⟩,⟨x,v⟩⟩
  exact endpoints h.1 x y i

lemma consecutive (h : Diagram e) {x y z : Fin n}
    (u : build e f x y) (v : build e f y z) : e x y ∧ e y z :=
  ⟨guardEdge h u (.inr (incident h v).1), guardEdge h v (.inl (incident h u).2)⟩

lemma built (h : Diagram e) (f : Bits e) : Valid (build e f) := by
  have s : Short (build e f) := by
    intro a b c d u v w
    exact h.2.1 a b c d (consecutive h u v).1 (consecutive h u v).2 (consecutive h v w).2
  refine ⟨fun x u => s x x x x u u u, ?_, ?_, s⟩
  · intro x y z u v
    exact .inr (.inl ⟨y,consecutive h u v⟩)
  · intro x
    obtain ⟨a,b,c,u,v,t⟩ := h.1 x
    exact ⟨a,b,c,.inl u,.inl v,t⟩

lemma recover (h : Diagram e) (f : Bits e) : trim (build e f) = e := by
  funext x y
  apply propext
  constructor
  · rintro ⟨u,⟨a,v⟩ | ⟨b,v⟩⟩
    · exact (consecutive h v u).2
    · exact (consecutive h u v).1
  · intro u
    refine ⟨.inl u,?_⟩
    rcases h.2.2 x y u with ⟨a,v⟩ | ⟨b,v⟩
    · exact .inl ⟨a,.inl v⟩
    · exact .inr ⟨b,.inl v⟩

lemma readBit (h : Diagram e) (f : Bits e) (p : {p // FreePair e p}) :
    build e f p.val.1 p.val.2 ↔ f p = true := by
  constructor
  · rintro (u | v | ⟨_,t⟩)
    · exact (p.property.1 (h.2.2 _ _ u)).elim
    · exact (p.property.2 v).elim
    · exact t
  · exact fun t => .inr (.inr ⟨p.property,t⟩)

abbrev Code (n : ℕ) := Σ e : {e : Reln n // Diagram e}, Bits e.val

def decode (c : Code n) : {r : Reln n // Valid r} :=
  ⟨build c.1.val c.2, built c.1.property c.2⟩

lemma bij : Function.Bijective (decode (n := n)) := by
  constructor
  · rintro ⟨⟨e,h⟩,f⟩ ⟨⟨d,k⟩,g⟩ eq
    have t : build e f = build d g := congrArg Subtype.val eq
    have ed : e = d := (recover h f).symm.trans ((congrArg trim t).trans (recover k g))
    subst d
    have fg : f = g := by
      funext p
      have q := readBit h f p
      rw [t, readBit h g] at q
      exact Bool.eq_iff_iff.mpr q.symm
    subst g
    rfl
  · rintro ⟨r,h⟩
    let f : Bits (trim r) := fun p => decide (r p.val.1 p.val.2)
    refine ⟨⟨⟨trim r,trimmed h⟩,f⟩, Subtype.ext ?_⟩
    change build (trim r) f = r
    funext x y
    apply propext
    constructor
    · rintro (u | ⟨b,u,v⟩ | ⟨p,t⟩)
      · exact u.1
      · exact h.2.1 x b y u.1 v.1
      · exact of_decide_eq_true t
    · intro u
      by_cases i : InteriorEdge r x y
      · exact .inl ⟨u,i⟩
      by_cases v : Via (trim r) x y
      · exact .inr (.inl v)
      have j : ¬ InteriorEdge (trim r) x y := by
        rintro (⟨a,t⟩ | ⟨b,t⟩)
        · exact i (.inl ⟨a,t.1⟩)
        · exact i (.inr ⟨b,t.1⟩)
      exact .inr (.inr ⟨⟨j,v⟩,decide_eq_true u⟩)

end OMA.S_mo_253145_c2

open OMA.S_mo_253145_c2 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_253145_c2.main := by
  intro n
  rw [← Fintype.card_congr (Equiv.ofBijective decode (bij (n := n)))]
  simp only [Code, Bits, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool]
