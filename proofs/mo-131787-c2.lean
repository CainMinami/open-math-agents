import OMAStatements.S_mo_131787_c2

open OMA.S_mo_131787_c2

namespace Comb
variable {L : Type} (r : L → ℕ) (p : L → Prop)

def table (i j : L) : Set L :=
  {x | min (r i) (r j) ≤ r x ∧ (i = j → p i → x = i)}

lemma valid (hr : Function.Injective r) : GeneratedTree (table r p) := by
  have entries : ∀ i j, i ∈ table r p i j ∧ j ∈ table r p i j :=
    fun i j => ⟨⟨min_le_left _ _, fun _ _ => rfl⟩,
      ⟨min_le_right _ _, fun e _ => e.symm⟩⟩
  refine ⟨entries, ?_, ?_, ?_⟩
  · intro i j a b hi hj x hx
    refine ⟨(le_min hi.1 hj.1).trans hx.1, ?_⟩
    intro e h
    have u := hi.2 e h
    have v := hj.2 e h
    exact (hx.2 (u.trans v.symm) (u.symm ▸ h : p i)).trans u
  · intro i j a b x hx hy
    by_cases h : i = j ∧ p i
    · left
      intro y h'
      exact (show y = x from (h'.2 h.1 h.2).trans (hx.2 h.1 h.2).symm).symm ▸ hy
    by_cases g : a = b ∧ p a
    · right
      intro y h'
      exact (show y = x from (h'.2 g.1 g.2).trans (hy.2 g.1 g.2).symm).symm ▸ hx
    rcases le_total (min (r i) (r j)) (min (r a) (r b)) with ht | ht
    · exact Or.inr fun y z => ⟨ht.trans z.1, fun e w => (h ⟨e,w⟩).elim⟩
    · exact Or.inl fun y z => ⟨ht.trans z.1, fun e w => (g ⟨e,w⟩).elim⟩
  · intro i j e
    change table r p i i = table r p j j at e
    have hi : i ∈ table r p j j := e ▸ (entries i i).1
    have hj : j ∈ table r p i i := e.symm ▸ (entries j j).1
    exact hr (le_antisymm (by simpa using hj.1) (by simpa using hi.1))

variable {n : ℕ}

def rank (s : Equiv.Perm (Fin n)) : Option (Fin n) → ℕ
  | none => n
  | some i => (s i).val

lemma distinct (s : Equiv.Perm (Fin n)) : Function.Injective (rank s) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact ((s j).isLt.ne (Eq.symm h)).elim
  · exact ((s i).isLt.ne h).elim
  · exact congrArg some (s.injective (Fin.ext h))

def leaf (b : Fin n → Bool) : Option (Fin n) → Prop
  | none => False
  | some i => b i = true

def encode (z : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    {C : Option (Fin n) → Option (Fin n) → Set (Option (Fin n)) // GeneratedTree C} :=
  ⟨table (rank z.1) (leaf z.2), valid _ _ (distinct _)⟩

lemma recover : Function.Injective (encode (n := n)) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ h
  have e : table (rank s) (leaf b) = table (rank t) (leaf c) :=
    congrArg Subtype.val h
  have ord (i j : Fin n) : s i ≤ s j ↔ t i ≤ t j := by
    have m := Set.ext_iff.mp (congrFun (congrFun e (some i)) none) (some j)
    change (min (s i).val n ≤ (s j).val ∧
      (some i = none → b i = true → some j = some i)) ↔
      (min (t i).val n ≤ (t j).val ∧
      (some i = none → c i = true → some j = some i)) at m
    rw [min_eq_left (s i).isLt.le, min_eq_left (t i).isLt.le] at m
    exact ⟨fun u => (m.mp ⟨u, fun h' => nomatch h'⟩).1,
      fun u => (m.mpr ⟨u, fun h' => nomatch h'⟩).1⟩
  have hm : StrictMono (fun x => t (s.symm x)) := by
    intro x y hxy
    apply lt_of_not_ge
    rw [← ord]
    simpa using hxy.not_ge
  apply Prod.ext
  · change s = t
    ext i : 1
    have hi := le_antisymm (hm.id_le (s i)) (hm.le_id (s i))
    simpa using hi
  · change b = c
    funext i
    have m := Set.ext_iff.mp (congrFun (congrFun e (some i)) (some i)) none
    change (min (s i).val (s i).val ≤ n ∧
      (some i = some i → b i = true → none = some i)) ↔
      (min (t i).val (t i).val ≤ n ∧
      (some i = some i → c i = true → none = some i)) at m
    cases hb : b i <;> cases hc : c i <;>
      simp [hb, hc, (s i).isLt.le, (t i).isLt.le] at m ⊢

end Comb

theorem OMA.solution : type_of% @OMA.S_mo_131787_c2.main := by
  intro n
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using
    Nat.card_le_card_of_injective (Comb.encode (n := n)) Comb.recover
