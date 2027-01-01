import OMAStatements.S_arxiv_2303_08771_c2
import Mathlib

namespace Y3_08771
open OMA.S_arxiv_2303_08771_c2

lemma bip {V : Type} (G : SimpleGraph V) (A : Set V) (hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A)) {k : ℕ} (d : Fin k)
    (g : V → Fin k) (hg : Set.InjOn g A) : ∃ c : Sym2 V → Fin k, StronglyWoody G c := by
  classical
  let c : Sym2 V → Fin k := fun e => if h : ∃ a ∈ A, a ∈ e then g h.choose else d
  have hc : ∀ u v, G.Adj u v → u ∈ A → c s(u, v) = g u := by
    intro u v h hu
    have hex : ∃ a ∈ A, a ∈ s(u, v) := ⟨u, hu, Sym2.mem_mk_left u v⟩
    have hs := hex.choose_spec
    have : hex.choose = u := by
      rcases Sym2.mem_iff.1 hs.2 with h' | h'
      · exact h'
      · exact absurd (h' ▸ hs.1) ((hA u v h).1 hu)
    simp only [c, dif_pos hex, this]
  have hc' : ∀ u v, G.Adj u v → v ∈ A → c s(u, v) = g v := fun u v h hv => by
    rw [Sym2.eq_swap]; exact hc v u h.symm hv
  refine ⟨c, fun u v p hp hl huv => ?_⟩
  rintro ⟨i, hi⟩
  match p, hp, hl, hi with
  | .nil, _, hl, _ => simp at hl
  | .cons _ .nil, _, hl, _ => simp at hl
  | .cons (v := a) h1 (.cons (v := b) h2 .nil), _, _, _ =>
    have e1 := hA _ _ h1; have e2 := hA _ _ h2; have e3 := hA _ _ huv
    tauto
  | .cons (v := a) h1 (.cons (v := b) h2 (.cons (v := z) h3 q)), hp, _, hi =>
    have e1 := hA _ _ h1; have e2 := hA _ _ h2; have e3 := hA _ _ h3
    have c1 := hi s(u, a) (by simp)
    have c2 := hi s(a, b) (by simp)
    have c3 := hi s(b, z) (by simp)
    have hn := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    by_cases hu : u ∈ A
    · have hb : b ∈ A := by tauto
      rw [hc _ _ h1 hu] at c1
      rw [hc' _ _ h2 hb] at c2
      exact hn.1.2.1 (hg hu hb (c1.trans c2.symm))
    · have ha : a ∈ A := by tauto
      have hz : z ∈ A := by tauto
      rw [hc _ _ h2 ha] at c2
      rw [hc' _ _ h3 hz] at c3
      have := hg ha hz (c2.trans c3.symm)
      subst this
      exact hn.2.1.2 (SimpleGraph.Walk.start_mem_support q)

/-- the last vertex of the ordering has all its neighbours before it -/
lemma last {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {k : ℕ} (h : HasOrder G k) :
    ∃ v, {u | G.Adj v u}.ncard < k := by
  obtain ⟨f, hf, hk⟩ := h
  obtain ⟨v, hv⟩ := Finite.exists_max f
  refine ⟨v, ?_⟩
  have : {u | G.Adj v u} = {u | G.Adj v u ∧ f u < f v} := by
    ext u
    refine ⟨fun h => ⟨h, lt_of_le_of_ne (hv u) fun e => h.ne (hf e).symm⟩, fun h => h.1⟩
  rw [this]; exact (hk v).2

lemma kmn (m n k : ℕ) (h : HasOrder (completeBipartiteGraph (Fin m) (Fin n)) k) :
      ∃ c : Sym2 (Fin m ⊕ Fin n) → Fin k, StronglyWoody (completeBipartiteGraph (Fin m) (Fin n)) c := by
  rcases isEmpty_or_nonempty (Fin m ⊕ Fin n) with he | he
  · have : IsEmpty (Sym2 (Fin m ⊕ Fin n)) := ⟨fun e => by induction e with | _ a b => exact he.elim a⟩
    exact ⟨fun e => this.elim e, fun u => he.elim u⟩
  obtain ⟨v, hv⟩ := last _ h
  have hk : 0 < k := by omega
  rcases v with v | v
  · have e : {u | (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inl v) u} = Set.range Sum.inr := by
      ext u; rcases u with u | u <;> simp
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin] at hv
    refine bip _ (Set.range Sum.inr) ?_ ⟨0, hk⟩ (fun u => ⟨(Sum.elim (fun _ => 0) (fun j : Fin n => j.1) u), ?_⟩) ?_
    · rintro (u | u) (w | w) <;> simp
    · rcases u with u | u
      · exact hk
      · exact u.2.trans hv
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      simp only [Sum.elim_inr, Fin.mk.injEq] at hab
      rw [Fin.ext hab]
  · have e : {u | (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inr v) u} = Set.range Sum.inl := by
      ext u; rcases u with u | u <;> simp
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_fin] at hv
    refine bip _ (Set.range Sum.inl) ?_ ⟨0, hk⟩ (fun u => ⟨(Sum.elim (fun j : Fin m => j.1) (fun _ => 0) u), ?_⟩) ?_
    · rintro (u | u) (w | w) <;> simp
    · rcases u with u | u
      · exact u.2.trans hv
      · exact hk
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      simp only [Sum.elim_inl, Fin.mk.injEq] at hab
      rw [Fin.ext hab]

lemma kn (n k : ℕ) (h : HasOrder (⊤ : SimpleGraph (Fin n)) k) : ∃ c : Sym2 (Fin n) → Fin k, StronglyWoody ⊤ c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Sym2 (Fin 0)) := ⟨fun e => by induction e with | _ a b => exact a.elim0⟩
    exact ⟨fun e => this.elim e, fun u => u.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v, hv⟩ := last _ h
  have hk : n ≤ k := by
    have e : {u | (⊤ : SimpleGraph (Fin n)).Adj v u} = {v}ᶜ := by ext u; simp [eq_comm]
    rw [e, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at hv
    omega
  refine ⟨fun e => Fin.castLE hk (Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ e), fun u w p hp hl huw => ?_⟩
  rintro ⟨i, hi⟩
  match p, hp, hl, hi with
  | .nil, _, hl, _ => simp at hl
  | .cons _ .nil, _, hl, _ => simp at hl
  | .cons (v := a) h1 (.cons (v := b) h2 q), hp, _, hi =>
    have c1 := hi s(u, a) (by simp)
    have c2 := hi s(a, b) (by simp)
    have hc := Fin.castLE_injective hk (c1.trans c2.symm)
    simp only [Sym2.lift_mk] at hc
    rw [add_comm a b] at hc
    have hub := add_right_cancel hc
    subst hub
    have hn := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    exact hn.1.2 (SimpleGraph.Walk.start_mem_support q)

lemma low (n k : ℕ) (h3 : 3 ≤ n) (ho : Odd n) (c : Sym2 (Fin n) → Fin k) (hc : StronglyWoody ⊤ c) : n ≤ k := by
  have key : ∀ u a b : Fin n, u ≠ a → a ≠ b → u ≠ b → c s(u, a) ≠ c s(a, b) := by
    intro u a b h1 h2 h3 he
    refine hc u b (.cons (v := a) (by simpa using h1) (.cons (by simpa using h2) .nil)) ?_ (by simp) (by simpa using h3)
      ⟨c s(a, b), ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, h1, h2, h3]
    · simp [he]
  by_contra hlt
  have surj : ∀ v (i : Fin k), ∃ w, w ≠ v ∧ c s(v, w) = i := by
    intro v i
    let F : {w : Fin n // w ≠ v} → Fin k := fun w => c s(v, w.1)
    have hF : Function.Injective F := by
      intro a b hab
      by_contra hne
      refine key a.1 v b.1 a.2 b.2.symm (fun h => hne (Subtype.ext h)) ?_
      rw [Sym2.eq_swap]; exact hab
    have hcard : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have hle := Fintype.card_le_of_injective F hF
    rw [hcard, Fintype.card_fin] at hle
    have hb := (Fintype.bijective_iff_injective_and_card F).2 ⟨hF, by rw [hcard, Fintype.card_fin]; omega⟩
    obtain ⟨w, hw⟩ := hb.2 i
    exact ⟨w.1, w.2, hw⟩
  have hk : 0 < k := (c s(⟨0, by omega⟩, ⟨0, by omega⟩)).pos
  choose f hf1 hf2 using fun v => surj v ⟨0, hk⟩
  have inv : ∀ v, f (f v) = v := by
    intro v
    by_contra hne
    exact key v (f v) (f (f v)) (hf1 v).symm (hf1 (f v)).symm (fun h => hne h.symm) ((hf2 v).trans (hf2 (f v)).symm)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 := Equiv.Perm.card_fixedPoints_modEq (f := (f : Function.End (Fin n))) (p := 2) (n := 1) (by
    funext v; exact inv v)
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]; exact ⟨fun v => hf1 v.1 v.2⟩
  rw [Fintype.card_fin] at h2
  have h2' : n ≡ 0 [MOD 2] := by rw [← h0]; convert! h2
  obtain ⟨r, hr⟩ := ho
  have := Nat.ModEq.dvd h2'
  omega

end Y3_08771

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_08771_c2.main := by
  refine ⟨Y3_08771.kmn, Y3_08771.kn, Y3_08771.low, fun V G A hA h => ?_⟩
  classical
  have hp := hA.card_pos
  refine Y3_08771.bip G (A : Set V) (fun u v huv => by simpa using h u v huv) ⟨0, hp⟩
    (fun u => if hu : u ∈ A then A.equivFin ⟨u, hu⟩ else ⟨0, hp⟩) ?_
  intro a ha b hb hab
  have ha' : a ∈ A := ha
  have hb' : b ∈ A := hb
  simp only [dif_pos ha', dif_pos hb'] at hab
  exact congrArg Subtype.val (A.equivFin.injective hab)
