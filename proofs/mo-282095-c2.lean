import OMAStatements.S_mo_282095_c2
import Mathlib

namespace KaylesW3
open OMA.S_mo_282095_c2

private lemma mem_remove {V : Type} (G : SimpleGraph V) (R : Finset V) (v w : V) :
    w ∈ remove G R v ↔ w ∈ R ∧ w ≠ v ∧ ¬ G.Adj v w := by
  classical
  simp only [remove, Finset.mem_filter, Finset.mem_erase]
  tauto

private lemma remove_card {V : Type} (G : SimpleGraph V) (R : Finset V) (v : V) (h : v ∈ R) :
    (remove G R v).card < R.card := by
  apply Finset.card_lt_card
  refine ⟨fun w hw => ((mem_remove G R v w).1 hw).1, fun hs => ?_⟩
  exact ((mem_remove G R v v).1 (hs h)).2.1 rfl

private lemma grundy_nonempty {V : Type} (G : SimpleGraph V) (R : Finset V) :
    {n : ℕ | ∀ v : {v // v ∈ R}, grundy G (remove G R v.1) ≠ n}.Nonempty := by
  obtain ⟨n, hn⟩ := (Set.finite_range
    (fun v : {v // v ∈ R} => grundy G (remove G R v.1))).infinite_compl.nonempty
  exact ⟨n, fun v hv => hn ⟨v, hv⟩⟩

private lemma grundy_ne {V : Type} (G : SimpleGraph V) (R : Finset V) (v : V) (h : v ∈ R) :
    grundy G (remove G R v) ≠ grundy G R := by
  have := Nat.sInf_mem (grundy_nonempty G R)
  rw [grundy.eq_1 G R]
  exact this ⟨v, h⟩

private lemma exists_of_lt {V : Type} (G : SimpleGraph V) (R : Finset V) (n : ℕ)
    (h : n < grundy G R) : ∃ v ∈ R, grundy G (remove G R v) = n := by
  rw [grundy.eq_1 G R] at h
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_setOf_eq, not_forall, not_not] at this
  obtain ⟨v, hv⟩ := this
  exact ⟨v.1, v.2, hv⟩

private lemma grundy_eq {V : Type} (G : SimpleGraph V) (R : Finset V) (n : ℕ)
    (h1 : ∀ v ∈ R, grundy G (remove G R v) ≠ n)
    (h2 : ∀ m < n, ∃ v ∈ R, grundy G (remove G R v) = m) : grundy G R = n := by
  rcases lt_trichotomy (grundy G R) n with h | h | h
  · obtain ⟨v, hv, e⟩ := h2 _ h
    exact absurd e (grundy_ne G R v hv)
  · exact h
  · obtain ⟨v, hv, e⟩ := exists_of_lt G R n h
    exact absurd e (h1 v hv)

private lemma playable_insert {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : V) :
    playable G (insert v S) = remove G (playable G S) v := by
  ext w
  rw [mem_remove]
  simp only [playable, Legal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp, not_or]
  tauto

private lemma wins_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    MoverWins G S ↔ ∃ v, Legal G S v ∧ ¬ MoverWins G (insert v S) := by
  rw [MoverWins.eq_1 G S]
  simp only [exists_prop]
  constructor <;> rintro ⟨v, h, h'⟩ <;> refine ⟨v, h, ?_⟩ <;> convert h'

private lemma compl_lt {V : Type} [Fintype V] [DecidableEq V] {S : Finset V} {v : V} (h : v ∉ S) :
    (insert v S)ᶜ.card < Sᶜ.card :=
  Finset.card_lt_card (Finset.compl_ssubset_compl.2 (Finset.ssubset_insert h))

private lemma wins_grundy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (S : Finset V), Sᶜ.card = n → (MoverWins G S ↔ grundy G (playable G S) ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    rw [wins_iff]
    have mem : ∀ v, v ∈ playable G S ↔ Legal G S v := by simp [playable]
    constructor
    · rintro ⟨v, hv, h⟩ h0
      rw [ih _ (hS ▸ compl_lt hv.1) _ rfl, playable_insert, not_not] at h
      exact grundy_ne G _ v ((mem v).2 hv) (h.trans h0.symm)
    · intro h
      obtain ⟨v, hv, e⟩ := exists_of_lt G _ 0 (Nat.pos_of_ne_zero h)
      have hv' := (mem v).1 hv
      refine ⟨v, hv', ?_⟩
      rw [ih _ (hS ▸ compl_lt hv'.1) _ rfl, playable_insert, not_not]
      exact e

private lemma remove_union {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hd : Disjoint A B) (hn : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (v : V) (hv : v ∈ A) :
    remove G (A ∪ B) v = remove G A v ∪ B := by
  ext w
  simp only [mem_remove, Finset.mem_union]
  have h1 : w ∈ B → w ≠ v := fun h e => Finset.disjoint_left.1 hd hv (e ▸ h)
  have h2 := hn v hv w
  tauto

private lemma grundy_union {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (A B : Finset V), A.card + B.card = n → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → grundy G (A ∪ B) = grundy G A ^^^ grundy G B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hc hd hn
    have hn' : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a := fun b hb a ha h => hn a ha b hb h.symm
    have sub : ∀ (R : Finset V) v, remove G R v ⊆ R := fun R v w hw => ((mem_remove G R v w).1 hw).1
    have mA : ∀ v ∈ A, grundy G (remove G (A ∪ B) v) = grundy G (remove G A v) ^^^ grundy G B := by
      intro v hv
      rw [remove_union G A B hd hn v hv]
      exact ih _ (by have := remove_card G A v hv; omega) _ _ rfl
        (Finset.disjoint_of_subset_left (sub A v) hd) (fun a ha => hn a (sub A v ha))
    have mB : ∀ v ∈ B, grundy G (remove G (A ∪ B) v) = grundy G A ^^^ grundy G (remove G B v) := by
      intro v hv
      rw [Finset.union_comm, remove_union G B A hd.symm hn' v hv, Finset.union_comm]
      exact ih _ (by have := remove_card G B v hv; omega) _ _ rfl
        (Finset.disjoint_of_subset_right (sub B v) hd) (fun a ha b hb => hn a ha b (sub B v hb))
    apply grundy_eq
    · intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · rw [mA v h]
        exact fun e => grundy_ne G A v h (Nat.xor_left_injective e)
      · rw [mB v h]
        exact fun e => grundy_ne G B v h (Nat.xor_right_injective e)
    · intro m hm
      rcases Nat.lt_xor_cases hm with h | h
      · obtain ⟨v, hv, e⟩ := exists_of_lt G A _ h
        exact ⟨v, Finset.mem_union_left _ hv, by rw [mA v hv, e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
      · obtain ⟨v, hv, e⟩ := exists_of_lt G B _ h
        refine ⟨v, Finset.mem_union_right _ hv, ?_⟩
        rw [mB v hv, e, Nat.xor_comm m, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma mirror {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (σ : G ≃g G)
    (hσ : ∀ v, σ (σ v) = v) : ∀ (n : ℕ) (S : Finset V), Sᶜ.card = n → (∀ v ∈ S, σ v ∈ S) →
      (∀ v, Legal G S v → σ v ≠ v ∧ ¬ G.Adj v (σ v)) → ¬ MoverWins G S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hc hl hw
    obtain ⟨v, hv, h⟩ := (wins_iff G S).1 hw
    obtain ⟨h1, h2⟩ := hl v hv
    have leg : Legal G (insert v S) (σ v) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_insert, not_or]
        refine ⟨h1, fun hh => hv.1 ?_⟩
        have := hc _ hh
        rwa [hσ] at this
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact h2
        · intro ha
          have := (σ.map_adj_iff).2 ha
          rw [hσ] at this
          exact hv.2 _ (hc u hu) this
    apply h
    rw [wins_iff]
    refine ⟨σ v, leg, ?_⟩
    refine ih _ ?_ _ rfl ?_ ?_
    · exact hS ▸ (compl_lt leg.1).trans (compl_lt hv.1)
    · intro w hw
      simp only [Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | hw
      · right; left; exact hσ v
      · left; rfl
      · right; right; exact hc w hw
    · intro w hw
      refine hl w ⟨fun h => hw.1 (by simp [h]), fun u hu => hw.2 u (by simp [hu])⟩

private lemma centre {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (σ : G ≃g G) (c : V)
    (hσ : ∀ v, σ (σ v) = v) (hc : σ c = c)
    (h : ∀ v, v ≠ c → ¬ G.Adj c v → σ v ≠ v ∧ ¬ G.Adj v (σ v)) : MoverWins G ∅ := by
  rw [wins_iff]
  refine ⟨c, ⟨by simp, by simp⟩, mirror G σ hσ _ _ rfl ?_ ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hv ⊢
    rw [hv, hc]
  · intro v hv
    exact h v (fun e => hv.1 (by simp [e])) (hv.2 c (by simp))

private def revIso (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    omega

end KaylesW3

open KaylesW3 in
theorem OMA.solution : type_of% @OMA.S_mo_282095_c2.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ G S
    exact wins_grundy G _ S rfl
  · intro V _ G A B hd hn
    exact grundy_union G _ A B rfl hd hn
  · intro V _ G σ hσ h
    exact mirror G σ hσ _ _ rfl (by simp) (fun v _ => h v)
  · intro V _ G σ c hσ hc h
    exact centre G σ c hσ hc h
  · intro k
    have e : ∀ v : Fin (2 * k + 1), ((revIso (2 * k + 1) v : Fin (2 * k + 1)) : ℕ) = 2 * k - v := by
      intro v
      change ((Fin.rev v : Fin _) : ℕ) = _
      rw [Fin.val_rev]; omega
    refine centre _ (revIso (2 * k + 1)) ⟨k, by omega⟩ ?_ ?_ ?_
    · intro v; apply Fin.ext; rw [e, e]; omega
    · apply Fin.ext; rw [e]; simp only; omega
    · intro v hv _
      have hv' : (v : ℕ) ≠ k := fun h => hv (Fin.ext h)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h
        rw [e] at this; omega
      · rw [SimpleGraph.pathGraph_adj, e] at h; omega
