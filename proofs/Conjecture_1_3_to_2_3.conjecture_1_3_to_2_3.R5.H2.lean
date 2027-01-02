import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5
import Mathlib

/-
# Proof of H2 (Exact classification of ordinal-indecomposable twin-free posets for n = 3 and n = 4)

Every ordinal-indecomposable, twin-free, non-total partial order:
- on `Fin 3` is order-isomorphic to `C_2 + C_1` (`0 < 1`, isolated `2`), which has 3 linear
  extensions with `Pr(2 < 0) = 1/3`;
- on `Fin 4` is order-isomorphic to one of `C_3 + C_1` (`Pr = 2/4`), `2 + 2` (`Pr = 3/6`), or
  the `N`-poset (`Pr = 3/5`).
We prove the isomorphism transfer lemma and verify the four concrete canonical models directly.
-/

private lemma transfer_balanced {n : ℕ} (R R' : Fin n → Fin n → Prop)
    [DecidableRel R] [DecidableRel R'] (e : Fin n ≃ Fin n)
    (he : ∀ a b : Fin n, R (e a) (e b) ↔ R' a b)
    (hbal : let E' : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter (fun σ => ∀ a b : Fin n, R' a b → (σ a).val ≤ (σ b).val)
      ∃ x y : Fin n,
        E'.card ≤ 3 * (E'.filter (fun σ => (σ x).val < (σ y).val)).card ∧
        3 * (E'.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E'.card) :
    let E : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin n,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  dsimp only at hbal ⊢
  rcases hbal with ⟨x, y, hlo, hhi⟩
  let E : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
  let E' : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => ∀ a b : Fin n, R' a b → (σ a).val ≤ (σ b).val)
  have hmem : ∀ σ : Equiv.Perm (Fin n), σ ∈ E ↔ e.trans σ ∈ E' := by
    intro σ
    simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h a b hab
      exact h (e a) (e b) ((he a b).mpr hab)
    · intro h a b hab
      have hab' : R' (e.symm a) (e.symm b) := (he (e.symm a) (e.symm b)).mp (by simpa using hab)
      simpa using h (e.symm a) (e.symm b) hab'
  have hcardE : E.card = E'.card := by
    refine Finset.card_bij (fun σ _ => e.trans σ) ?_ ?_ ?_
    · intro σ hσ; exact (hmem σ).mp hσ
    · intro σ1 _ σ2 _ heq
      ext z
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ (e.symm z)) heq
      have h2 : σ1 z = σ2 z := by simpa using h1
      exact congrArg Fin.val h2
    · intro τ hτ
      refine ⟨e.symm.trans τ, ?_, ?_⟩
      · rw [hmem]
        have : e.trans (e.symm.trans τ) = τ := by ext z; simp
        rw [this]; exact hτ
      · ext z; simp
  have hcardF :
      (E.filter (fun σ => (σ (e x)).val < (σ (e y)).val)).card =
        (E'.filter (fun σ => (σ x).val < (σ y).val)).card := by
    refine Finset.card_bij (fun σ _ => e.trans σ) ?_ ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσE, hlt⟩
      exact Finset.mem_filter.mpr ⟨(hmem σ).mp hσE, hlt⟩
    · intro σ1 _ σ2 _ heq
      ext z
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ (e.symm z)) heq
      have h2 : σ1 z = σ2 z := by simpa using h1
      exact congrArg Fin.val h2
    · intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτE, hlt⟩
      have hback : e.trans (e.symm.trans τ) = τ := by ext z; simp
      refine ⟨e.symm.trans τ, ?_, hback⟩
      refine Finset.mem_filter.mpr ⟨(hmem _).mpr (by rw [hback]; exact hτE), ?_⟩
      simpa using hlt
  refine ⟨e x, e y, ?_, ?_⟩
  · change E.card ≤ 3 * (E.filter (fun σ => (σ (e x)).val < (σ (e y)).val)).card
    rw [hcardE, hcardF]; exact hlo
  · change 3 * (E.filter (fun σ => (σ (e x)).val < (σ (e y)).val)).card ≤ 2 * E.card
    rw [hcardE, hcardF]; exact hhi

private def R_C2C1 (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 1)
private instance : DecidableRel R_C2C1 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def R_C3C1 (a b : Fin 4) : Prop := a = b ∨ (a.val < b.val ∧ b.val < 3)
private instance : DecidableRel R_C3C1 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def R_22 (a b : Fin 4) : Prop := a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)
private instance : DecidableRel R_22 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def R_N (a b : Fin 4) : Prop :=
  a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)
private instance : DecidableRel R_N := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma balanced_R_C2C1 :
    let E : Finset (Equiv.Perm (Fin 3)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 3, R_C2C1 a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 3,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  refine ⟨2, 0, ?_⟩
  decide

private lemma balanced_R_C3C1 :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R_C3C1 a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  refine ⟨3, 1, ?_⟩
  decide

private lemma balanced_R_22 :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R_22 a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  refine ⟨0, 1, ?_⟩
  decide

private lemma balanced_R_N :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R_N a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  refine ⟨0, 1, ?_⟩
  decide

private lemma no_global_min {n : ℕ} (R : Fin n → Fin n → Prop) (hn : 2 ≤ n)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ¬ (∀ a ∈ A, ∀ b ∉ A, R a b))
    (m : Fin n) : ¬ (∀ b : Fin n, R m b) := by
  intro hall
  have hne : ({m} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    omega
  exact hcut {m} (Finset.singleton_nonempty m) hne (fun a ha b _ => by
    rw [Finset.mem_singleton.mp ha]; exact hall b)

private lemma no_global_max {n : ℕ} (R : Fin n → Fin n → Prop) (hn : 2 ≤ n)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ¬ (∀ a ∈ A, ∀ b ∉ A, R a b))
    (M : Fin n) : ¬ (∀ a : Fin n, R a M) := by
  intro hall
  let A : Finset (Fin n) := Finset.univ.erase M
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ M), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hAnu : A ≠ Finset.univ := by
    intro h
    have hM : M ∈ A := h ▸ Finset.mem_univ M
    exact (Finset.mem_erase.mp hM).1 rfl
  exact hcut A hAne hAnu (fun a _ b hb => by
    have hbM : b = M := by
      by_contra hne
      exact hb (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    subst hbM; exact hall a)

private lemma mk_equiv3 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  let f : Fin 3 → Fin 3 := fun i => match i with | 0 => a | 1 => b | 2 => c
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact (hab hij).elim
    · exact (hac hij).elim
    · exact (hab hij.symm).elim
    · exact (hbc hij).elim
    · exact (hac hij.symm).elim
    · exact (hbc hij.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

private lemma mk_equiv4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Fin 4 ≃ Fin 4, e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d := by
  let f : Fin 4 → Fin 4 := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact (hab hij).elim
    · exact (hac hij).elim
    · exact (had hij).elim
    · exact (hab hij.symm).elim
    · exact (hbc hij).elim
    · exact (hbd hij).elim
    · exact (hac hij.symm).elim
    · exact (hbc hij.symm).elim
    · exact (hcd hij).elim
    · exact (had hij.symm).elim
    · exact (hbd hij.symm).elim
    · exact (hcd hij.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl, rfl⟩

private lemma solve_n3 (R : Fin 3 → Fin 3 → Prop) [DecidableRel R]
    (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hanti : ∀ a b, R a b → R b a → a = b)
    (hnt : ∃ a b : Fin 3, ¬ R a b ∧ ¬ R b a)
    (hcut : ∀ A : Finset (Fin 3), A.Nonempty → A ≠ Finset.univ → ¬ (∀ a ∈ A, ∀ b ∉ A, R a b))
    (hnotwin : ∀ x y : Fin 3, x ≠ y → ¬ R x y → ¬ R y x →
      ∃ z : Fin 3, z ≠ x ∧ z ≠ y ∧ ¬ ((R z x ↔ R z y) ∧ (R x z ↔ R y z))) :
    let E : Finset (Equiv.Perm (Fin 3)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 3, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 3,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  -- Must have at least one strict relation a < b (else all incomparable -> twins)
  have hex_rel : ∃ a b : Fin 3, a ≠ b ∧ R a b := by
    rcases hnt with ⟨x, y, hxy, hyx⟩
    have hne : x ≠ y := fun h => hxy (h ▸ hrefl x)
    obtain ⟨z, hzx, hzy, hdiff⟩ := hnotwin x y hne hxy hyx
    by_cases h1 : R z x
    · exact ⟨z, x, hzx, h1⟩
    · by_cases h2 : R z y
      · exact ⟨z, y, hzy, h2⟩
      · by_cases h3 : R x z
        · exact ⟨x, z, hzx.symm, h3⟩
        · by_cases h4 : R y z
          · exact ⟨y, z, hzy.symm, h4⟩
          · exfalso; exact hdiff ⟨by tauto, by tauto⟩
  rcases hex_rel with ⟨a, b, hab, hRab⟩
  -- Pick the third element c distinct from a and b
  have hex_c : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    have hlt : ({a, b} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  rcases hex_c with ⟨c, hca, hcb⟩
  have hba : ¬ R b a := fun h => hab (hanti a b hRab h)
  have hall3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
    intro x
    by_contra h
    push Not at h
    have hsub : ({a, b, c, x} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hc4 : ({a, b, c, x} : Finset (Fin 3)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact h.2.2.symm
      · simp [hcb.symm, h.2.1.symm]
      · simp [hab, hca.symm, h.1.symm]
    have hle := Finset.card_le_card hsub
    simp only [hc4, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hnot_ac : ¬ R a c := by
    intro hac
    apply no_global_min R (by omega) hcut a
    intro x
    rcases hall3 x with rfl | rfl | rfl
    · exact hrefl x
    · exact hRab
    · exact hac
  have hnot_cb : ¬ R c b := by
    intro hcb'
    apply no_global_max R (by omega) hcut b
    intro x
    rcases hall3 x with rfl | rfl | rfl
    · exact hRab
    · exact hrefl x
    · exact hcb'
  have hnot_ca : ¬ R c a := by
    intro hca'
    exact hnot_cb (htrans c a b hca' hRab)
  have hnot_bc : ¬ R b c := by
    intro hbc'
    exact hnot_ac (htrans a b c hRab hbc')
  obtain ⟨e, he0, he1, he2⟩ := mk_equiv3 a b c hab hca.symm hcb.symm
  apply transfer_balanced R R_C2C1 e _ balanced_R_C2C1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, R_C2C1, hrefl, hRab, hba, hnot_ac, hnot_ca, hnot_bc, hnot_cb]

private lemma finish_N (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (hrefl : ∀ a, R a a)
    (p q r s : Fin 4)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hn_pq : ¬ R p q) (hn_qp : ¬ R q p) (hn_rs : ¬ R r s) (hn_sr : ¬ R s r)
    (hn_rp : ¬ R r p) (hn_rq : ¬ R r q) (hn_sp : ¬ R s p) (hn_sq : ¬ R s q)
    (hpr' : R p r) (hps' : R p s) (hn_qr' : ¬ R q r) (hqs' : R q s) :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  obtain ⟨e, he0, he1, he2, he3⟩ := mk_equiv4 p q r s hpq hpr hps hqr hqs hrs
  apply transfer_balanced R R_N e _ balanced_R_N
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, he3, R_N, hrefl, hpr', hps', hn_qr', hqs',
      hn_pq, hn_qp, hn_rs, hn_sr, hn_rp, hn_rq, hn_sp, hn_sq]

private lemma finish_22 (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (hrefl : ∀ a, R a a)
    (p q r s : Fin 4)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hn_pq : ¬ R p q) (hn_qp : ¬ R q p) (hn_rs : ¬ R r s) (hn_sr : ¬ R s r)
    (hn_rp : ¬ R r p) (hn_rq : ¬ R r q) (hn_sp : ¬ R s p) (hn_sq : ¬ R s q)
    (hpr' : R p r) (hn_ps' : ¬ R p s) (hn_qr' : ¬ R q r) (hqs' : R q s) :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  obtain ⟨e, he0, he1, he2, he3⟩ := mk_equiv4 p q r s hpq hpr hps hqr hqs hrs
  apply transfer_balanced R R_22 e _ balanced_R_22
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he0, he1, he2, he3, R_22, hrefl, hpr', hn_ps', hn_qr', hqs',
      hn_pq, hn_qp, hn_rs, hn_sr, hn_rp, hn_rq, hn_sp, hn_sq]

private lemma solve_n4 (R : Fin 4 → Fin 4 → Prop) [DecidableRel R]
    (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hanti : ∀ a b, R a b → R b a → a = b)
    (hnt : ∃ a b : Fin 4, ¬ R a b ∧ ¬ R b a)
    (hcut : ∀ A : Finset (Fin 4), A.Nonempty → A ≠ Finset.univ → ¬ (∀ a ∈ A, ∀ b ∉ A, R a b))
    (hnotwin : ∀ x y : Fin 4, x ≠ y → ¬ R x y → ¬ R y x →
      ∃ z : Fin 4, z ≠ x ∧ z ≠ y ∧ ¬ ((R z x ↔ R z y) ∧ (R x z ↔ R y z))) :
    let E : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ => ∀ a b : Fin 4, R a b → (σ a).val ≤ (σ b).val)
    ∃ x y : Fin 4,
      E.card ≤ 3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ∧
      3 * (E.filter (fun σ => (σ x).val < (σ y).val)).card ≤ 2 * E.card := by
  have hall4_of_distinct : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro a b c d hab hac had hbc hbd hcd x
    by_contra h
    push Not at h
    have hc : ({a, b, c, d, x} : Finset (Fin 4)).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair]
      · exact h.2.2.2.symm
      · simp [hcd, h.2.2.1.symm]
      · simp [hbc, hbd, h.2.1.symm]
      · simp [hab, hac, had, h.1.symm]
    have hle := Finset.card_le_card (Finset.subset_univ ({a, b, c, d, x} : Finset (Fin 4)))
    simp only [hc, Finset.card_univ, Fintype.card_fin] at hle
    omega
  -- Case 1: there exists a 3-element chain a < b < c
  by_cases hchain3 : ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ R a b ∧ R b c
  · rcases hchain3 with ⟨a, b, c, hab, hbc, hRab, hRbc⟩
    have hRac : R a c := htrans a b c hRab hRbc
    have hac : a ≠ c := fun h => hab (hanti a b hRab (h ▸ hRbc))
    have hlt : ({a, b, c} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rcases hd with ⟨hda, hdb, hdc⟩
    have had : a ≠ d := fun h => hda h.symm
    have hbd : b ≠ d := fun h => hdb h.symm
    have hcd : c ≠ d := fun h => hdc h.symm
    have hall := hall4_of_distinct a b c d hab hac had hbc hbd hcd
    have hnot_ad : ¬ R a d := by
      intro had'
      apply no_global_min R (by omega) hcut a
      intro x; rcases hall x with rfl | rfl | rfl | rfl
      · exact hrefl x
      · exact hRab
      · exact hRac
      · exact had'
    have hnot_dc : ¬ R d c := by
      intro hdc'
      apply no_global_max R (by omega) hcut c
      intro x; rcases hall x with rfl | rfl | rfl | rfl
      · exact hRac
      · exact hRbc
      · exact hrefl x
      · exact hdc'
    have hnot_da : ¬ R d a := fun h => hnot_dc (htrans d a c h hRac)
    have hnot_db : ¬ R d b := fun h => hnot_dc (htrans d b c h hRbc)
    have hnot_bd : ¬ R b d := fun h => hnot_ad (htrans a b d hRab h)
    have hnot_cd : ¬ R c d := fun h => hnot_ad (htrans a c d hRac h)
    have hnot_ba : ¬ R b a := fun h => hab (hanti a b hRab h)
    have hnot_cb : ¬ R c b := fun h => hbc (hanti b c hRbc h)
    have hnot_ca : ¬ R c a := fun h => hac (hanti a c hRac h)
    obtain ⟨e, he0, he1, he2, he3⟩ := mk_equiv4 a b c d hab hac had hbc hbd hcd
    apply transfer_balanced R R_C3C1 e _ balanced_R_C3C1
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he0, he1, he2, he3, R_C3C1, hrefl, hRab, hRbc, hRac,
        hnot_ba, hnot_cb, hnot_ca, hnot_ad, hnot_bd, hnot_cd, hnot_da, hnot_db, hnot_dc]
  · -- Case 2: No 3-element chain (height <= 2)
    push Not at hchain3
    -- Must have at least one strict relation a < c
    have hex_rel : ∃ a c : Fin 4, a ≠ c ∧ R a c := by
      rcases hnt with ⟨x, y, hxy, hyx⟩
      have hne : x ≠ y := fun h => hxy (h ▸ hrefl x)
      obtain ⟨z, hzx, hzy, hdiff⟩ := hnotwin x y hne hxy hyx
      by_cases h1 : R z x
      · exact ⟨z, x, hzx, h1⟩
      · by_cases h2 : R z y
        · exact ⟨z, y, hzy, h2⟩
        · by_cases h3 : R x z
          · exact ⟨x, z, hzx.symm, h3⟩
          · by_cases h4 : R y z
            · exact ⟨y, z, hzy.symm, h4⟩
            · exfalso; exact hdiff ⟨by tauto, by tauto⟩
    -- Define lower elements L = {x | ∃ y ≠ x, R x y} and upper elements U = {y | ∃ x ≠ y, R x y}
    let L : Finset (Fin 4) := Finset.univ.filter (fun x => ∃ y : Fin 4, x ≠ y ∧ R x y)
    let U : Finset (Fin 4) := Finset.univ.filter (fun y => ∃ x : Fin 4, x ≠ y ∧ R x y)
    have hdisjLU : Disjoint L U := by
      rw [Finset.disjoint_filter]
      rintro x _ ⟨y, hxy, hRxy⟩ ⟨z, hzx, hRzx⟩
      exact hchain3 z x y hzx hxy hRzx hRxy
    -- Every pair in L is incomparable, every pair in U is incomparable
    have hL_anti : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ R x y := by
      intro x hx y hy hxy hRxy
      rcases (Finset.mem_filter.mp hy).2 with ⟨z, hyz, hRyz⟩
      exact hchain3 x y z hxy hyz hRxy hRyz
    have hU_anti : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R x y := by
      intro x hx y hy hxy hRxy
      rcases (Finset.mem_filter.mp hx).2 with ⟨z, hzx, hRzx⟩
      exact hchain3 z x y hzx hxy hRzx hRxy
    -- Any element outside L ∪ U is isolated
    have hiso : ∀ w : Fin 4, w ∉ L → w ∉ U → ∀ z : Fin 4, z ≠ w → ¬ R z w ∧ ¬ R w z := by
      intro w hwL hwU z hzw
      constructor
      · intro hRzw; exact hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzw, hRzw⟩)
      · intro hRwz; exact hwL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzw.symm, hRwz⟩)
    -- No two isolated elements (would be twins!)
    have hLU_ge3 : 3 ≤ (L ∪ U).card := by
      by_contra hlt3
      have hcomp : (Finset.univ \ (L ∪ U)).card ≥ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L ∪ U))
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨w1, hw1, w2, hw2, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ (L ∪ U)).card)
      have hw1' := (Finset.mem_sdiff.mp hw1).2
      have hw2' := (Finset.mem_sdiff.mp hw2).2
      rw [Finset.mem_union, not_or] at hw1' hw2'
      have h1 := hiso w1 hw1'.1 hw1'.2
      have h2 := hiso w2 hw2'.1 hw2'.2
      obtain ⟨z, hzw1, hzw2, hdiff⟩ := hnotwin w1 w2 hwne (h1 w2 hwne.symm).2 (h1 w2 hwne.symm).1
      exact hdiff ⟨by simp [(h1 z hzw1).1, (h2 z hzw2).1], by simp [(h1 z hzw1).2, (h2 z hzw2).2]⟩
    -- Neither L nor U can have size 1 (else either global min/max or twin pair!)
    have hL_ge2 : 2 ≤ L.card := by
      have hL_pos : 1 ≤ L.card := by
        rcases hex_rel with ⟨a, c, hac, hRac⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hac, hRac⟩⟩
      by_contra hLlt
      have hL1 : L.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hL1
      have hU_ge2 : 2 ≤ U.card := by
        rw [Finset.card_union_of_disjoint hdisjLU] at hLU_ge3; omega
      obtain ⟨u1, hu1, u2, hu2, hune⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      have ha_u1 : R a u1 := by
        rcases (Finset.mem_filter.mp hu1).2 with ⟨x, hxu1, hRxu1⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u1, hxu1, hRxu1⟩
        rw [ha, Finset.mem_singleton] at hxL
        exact hxL ▸ hRxu1
      have ha_u2 : R a u2 := by
        rcases (Finset.mem_filter.mp hu2).2 with ⟨x, hxu2, hRxu2⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u2, hxu2, hRxu2⟩
        rw [ha, Finset.mem_singleton] at hxL
        exact hxL ▸ hRxu2
      -- u1 and u2 are twins!
      obtain ⟨z, hzu1, hzu2, hdiff⟩ := hnotwin u1 u2 hune (hU_anti u1 hu1 u2 hu2 hune)
        (hU_anti u2 hu2 u1 hu1 hune.symm)
      have hzu1_out : ¬ R u1 z := fun h =>
        (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzu1.symm, h⟩) hu1
      have hzu2_out : ¬ R u2 z := fun h =>
        (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzu2.symm, h⟩) hu2
      by_cases hza : z = a
      · subst hza; exact hdiff ⟨by simp [ha_u1, ha_u2], by simp [hzu1_out, hzu2_out]⟩
      · have hz_not_L : z ∉ L := by rw [ha, Finset.mem_singleton]; exact hza
        have hz1 : ¬ R z u1 := fun h => hz_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u1, hzu1, h⟩)
        have hz2 : ¬ R z u2 := fun h => hz_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u2, hzu2, h⟩)
        exact hdiff ⟨by simp [hz1, hz2], by simp [hzu1_out, hzu2_out]⟩
    have hU_ge2 : 2 ≤ U.card := by
      have hU_pos : 1 ≤ U.card := by
        rcases hex_rel with ⟨a, c, hac, hRac⟩
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hac, hRac⟩⟩
      by_contra hUlt
      have hU1 : U.card = 1 := by omega
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hU1
      obtain ⟨l1, hl1, l2, hl2, hlne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hl1_c : R l1 c := by
        rcases (Finset.mem_filter.mp hl1).2 with ⟨y, hl1y, hRl1y⟩
        have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, l1, hl1y, hRl1y⟩
        rw [hc, Finset.mem_singleton] at hyU
        exact hyU ▸ hRl1y
      have hl2_c : R l2 c := by
        rcases (Finset.mem_filter.mp hl2).2 with ⟨y, hl2y, hRl2y⟩
        have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, l2, hl2y, hRl2y⟩
        rw [hc, Finset.mem_singleton] at hyU
        exact hyU ▸ hRl2y
      obtain ⟨z, hzl1, hzl2, hdiff⟩ := hnotwin l1 l2 hlne (hL_anti l1 hl1 l2 hl2 hlne)
        (hL_anti l2 hl2 l1 hl1 hlne.symm)
      have hz_in1 : ¬ R z l1 := fun h =>
        (Finset.disjoint_left.mp hdisjLU) hl1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzl1, h⟩)
      have hz_in2 : ¬ R z l2 := fun h =>
        (Finset.disjoint_left.mp hdisjLU) hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzl2, h⟩)
      by_cases hzc : z = c
      · subst hzc; exact hdiff ⟨by simp [hz_in1, hz_in2], by simp [hl1_c, hl2_c]⟩
      · have hz_not_U : z ∉ U := by rw [hc, Finset.mem_singleton]; exact hzc
        have hz1 : ¬ R l1 z := fun h => hz_not_U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l1, hzl1.symm, h⟩)
        have hz2 : ¬ R l2 z := fun h => hz_not_U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l2, hzl2.symm, h⟩)
        exact hdiff ⟨by simp [hz_in1, hz_in2], by simp [hz1, hz2]⟩
    -- Now L.card = 2 and U.card = 2!
    have hLU_le4 : L.card + U.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisjLU]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have hL2 : L.card = 2 := by omega
    have hU2 : U.card = 2 := by omega
    obtain ⟨a, b, hab, hLeq⟩ := Finset.card_eq_two.mp hL2
    obtain ⟨c, d, hcd, hUeq⟩ := Finset.card_eq_two.mp hU2
    have haL : a ∈ L := hLeq ▸ Finset.mem_insert_self _ _
    have hbL : b ∈ L := hLeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcU : c ∈ U := hUeq ▸ Finset.mem_insert_self _ _
    have hdU : d ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hac : a ≠ c := fun h => (Finset.disjoint_left.mp hdisjLU) haL (h ▸ hcU)
    have had : a ≠ d := fun h => (Finset.disjoint_left.mp hdisjLU) haL (h ▸ hdU)
    have hbc : b ≠ c := fun h => (Finset.disjoint_left.mp hdisjLU) hbL (h ▸ hcU)
    have hbd : b ≠ d := fun h => (Finset.disjoint_left.mp hdisjLU) hbL (h ▸ hdU)
    have hno_ab : ¬ R a b := hL_anti a haL b hbL hab
    have hno_ba : ¬ R b a := hL_anti b hbL a haL hab.symm
    have hno_cd : ¬ R c d := hU_anti c hcU d hdU hcd
    have hno_dc : ¬ R d c := hU_anti d hdU c hcU hcd.symm
    have hno_ca : ¬ R c a := fun h =>
      (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hac.symm, h⟩) hcU
    have hno_cb : ¬ R c b := fun h =>
      (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbc.symm, h⟩) hcU
    have hno_da : ¬ R d a := fun h =>
      (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, had.symm, h⟩) hdU
    have hno_db : ¬ R d b := fun h =>
      (Finset.disjoint_left.mp hdisjLU) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbd.symm, h⟩) hdU
    -- Each of a, b is below at least one of c, d; each of c, d is above at least one of a, b
    have ha_out : R a c ∨ R a d := by
      rcases (Finset.mem_filter.mp haL).2 with ⟨y, hay, hRay⟩
      have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hay, hRay⟩
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hyU
      rcases hyU with rfl | rfl <;> tauto
    have hb_out : R b c ∨ R b d := by
      rcases (Finset.mem_filter.mp hbL).2 with ⟨y, hby, hRby⟩
      have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hby, hRby⟩
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hyU
      rcases hyU with rfl | rfl <;> tauto
    have hc_in : R a c ∨ R b c := by
      rcases (Finset.mem_filter.mp hcU).2 with ⟨x, hxc, hRxc⟩
      have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hxc, hRxc⟩
      rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl <;> tauto
    have hd_in : R a d ∨ R b d := by
      rcases (Finset.mem_filter.mp hdU).2 with ⟨x, hxd, hRxd⟩
      have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hxd, hRxd⟩
      rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hxL
      rcases hxL with rfl | rfl <;> tauto
    -- Cannot have all four edges (else L + U is an ordinal cut!)
    have hnot_all4 : ¬ (R a c ∧ R a d ∧ R b c ∧ R b d) := by
      rintro ⟨h1, h2, h3, h4⟩
      have hLne : L.Nonempty := ⟨a, haL⟩
      have hLnu : L ≠ Finset.univ := fun h => by
        have : c ∈ L := h ▸ Finset.mem_univ c
        exact (Finset.disjoint_left.mp hdisjLU) this hcU
      apply hcut L hLne hLnu
      intro x hx y hy
      have hyU : y ∈ U := by
        have hall := hall4_of_distinct a b c d hab hac had hbc hbd hcd y
        rw [hLeq, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rcases hall with rfl | rfl | rfl | rfl
        · exact (hy.1 rfl).elim
        · exact (hy.2 rfl).elim
        · exact hcU
        · exact hdU
      rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hyU
      rcases hx with rfl | rfl <;> rcases hyU with rfl | rfl <;> assumption
    -- Case split on the 4 Boolean relations R a c, R a d, R b c, R b d
    by_cases h1 : R a c <;> by_cases h2 : R a d <;> by_cases h3 : R b c <;> by_cases h4 : R b d
    · exact (hnot_all4 ⟨h1, h2, h3, h4⟩).elim
    · exact finish_N R hrefl a b d c hab had hac hbd hbc hcd.symm
        hno_ab hno_ba hno_dc hno_cd hno_da hno_db hno_ca hno_cb h2 h1 h4 h3
    · exact finish_N R hrefl a b c d hab hac had hbc hbd hcd
        hno_ab hno_ba hno_cd hno_dc hno_ca hno_cb hno_da hno_db h1 h2 h3 h4
    · exact (hb_out.elim h3 h4).elim
    · exact finish_N R hrefl b a d c hab.symm hbd hbc had hac hcd.symm
        hno_ba hno_ab hno_dc hno_cd hno_db hno_da hno_cb hno_ca h4 h3 h2 h1
    · exact (hd_in.elim h2 h4).elim
    · exact finish_22 R hrefl a b c d hab hac had hbc hbd hcd
        hno_ab hno_ba hno_cd hno_dc hno_ca hno_cb hno_da hno_db h1 h2 h3 h4
    · exact (hb_out.elim h3 h4).elim
    · exact finish_N R hrefl b a c d hab.symm hbc hbd hac had hcd
        hno_ba hno_ab hno_cd hno_dc hno_cb hno_ca hno_db hno_da h3 h4 h1 h2
    · exact finish_22 R hrefl a b d c hab had hac hbd hbc hcd.symm
        hno_ab hno_ba hno_dc hno_cd hno_da hno_db hno_ca hno_cb h2 h1 h4 h3
    · exact (hc_in.elim h1 h3).elim
    · exact (hb_out.elim h3 h4).elim
    · exact (ha_out.elim h1 h2).elim
    · exact (ha_out.elim h1 h2).elim
    · exact (ha_out.elim h1 h2).elim
    · exact (ha_out.elim h1 h2).elim

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5.H2 := by
  intro n hn R _ hrefl htrans hanti hnt hcut hnotwin
  rcases hn with rfl | rfl
  · exact solve_n3 R hrefl htrans hanti hnt hcut hnotwin
  · exact solve_n4 R hrefl htrans hanti hnt hcut hnotwin
