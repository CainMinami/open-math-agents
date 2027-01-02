import OMAStatements.S_mo_395525_c2

namespace OMA_mo_395525_c2_Proof

open OMA.S_mo_395525_c2

private lemma shortlex_iff {α : Type*} (r : α → α → Prop) (a b : List α) :
    List.Shortlex r a b ↔ a.length < b.length ∨ (a.length = b.length ∧ List.Lex r a b) := by
  simp [List.Shortlex, InvImage, Prod.lex_def]

private lemma lex_trans {α : Type*} {r : α → α → Prop} [IsTrans α r] :
    ∀ {a b c : List α}, List.Lex r a b → List.Lex r b c → List.Lex r a c
  | _, _, _, List.Lex.nil, h2 => by cases h2 with | rel _ => exact List.Lex.nil | cons _ => exact List.Lex.nil
  | _, _, _, List.Lex.rel h1, List.Lex.rel h2 => List.Lex.rel (_root_.trans h1 h2)
  | _, _, _, List.Lex.rel h1, List.Lex.cons _ => List.Lex.rel h1
  | _, _, _, List.Lex.cons _, List.Lex.rel h2 => List.Lex.rel h2
  | _, _, _, List.Lex.cons h1, List.Lex.cons h2 => List.Lex.cons (lex_trans h1 h2)

private lemma lex_trichot {α : Type*} {r : α → α → Prop} [Std.Trichotomous r] :
    ∀ {a b : List α}, a.length = b.length → List.Lex r a b ∨ a = b ∨ List.Lex r b a
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: as, b :: bs, hlen => by
    rcases trichotomous_of r a b with hlt | rfl | hgt
    · exact Or.inl (List.Lex.rel hlt)
    · rcases lex_trichot (r := r) (by simpa using hlen) with h1 | rfl | h2
      · exact Or.inl (List.Lex.cons h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h2))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))

private lemma lex_wf_fixed_len {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) :
    ∀ k : ℕ, WellFounded (fun a b : {l : List α // l.length = k} => List.Lex r a.1 b.1)
  | 0 => ⟨fun ⟨l, hl⟩ => by
      have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      exact ⟨_, fun ⟨m, hm⟩ h => by
        have : m = [] := List.eq_nil_of_length_eq_zero hm
        subst this; cases h⟩⟩
  | k + 1 => by
    have ih := lex_wf_fixed_len hwf k
    let f : {l : List α // l.length = k + 1} → α × {l : List α // l.length = k} :=
      fun ⟨l, hl⟩ => match l, hl with
        | a :: as, hl => (a, ⟨as, by simpa using hl⟩)
    have hsub : Subrelation
        (fun a b : {l : List α // l.length = k + 1} => List.Lex r a.1 b.1)
        (InvImage (Prod.Lex r (fun a b : {l : List α // l.length = k} => List.Lex r a.1 b.1)) f) := by
      rintro ⟨l1, h1⟩ ⟨l2, h2⟩ h
      cases l1 with
      | nil => simp at h1
      | cons a as =>
        cases l2 with
        | nil => simp at h2
        | cons b bs =>
          cases h with
          | rel hlt => exact Prod.Lex.left _ _ hlt
          | cons hrest => exact Prod.Lex.right _ hrest
    exact hsub.wf (InvImage.wf f (hwf.prod_lex ih))

private lemma isWellOrder_shortlex {α : Type*} {r : α → α → Prop} (hwo : IsWellOrder α r) :
    IsWellOrder (List α) (List.Shortlex r) := by
  have := hwo
  have : Std.Trichotomous (List.Shortlex r) := ⟨fun a b h1 h2 => by
    rw [shortlex_iff] at h1 h2
    rcases lt_trichotomy a.length b.length with hlt | heq | hgt
    · exact absurd (Or.inl hlt) h1
    · rcases lex_trichot (r := r) heq with hl1 | rfl | hl2
      · exact absurd (Or.inr ⟨heq, hl1⟩) h1
      · rfl
      · exact absurd (Or.inr ⟨heq.symm, hl2⟩) h2
    · exact absurd (Or.inl hgt) h2⟩
  have : IsTrans (List α) (List.Shortlex r) := ⟨fun a b c h1 h2 => by
    rw [shortlex_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨hl1, hlex1⟩ <;> rcases h2 with h2 | ⟨hl2, hlex2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (hl2 ▸ h1)
    · exact Or.inl (hl1.symm ▸ h2)
    · exact Or.inr ⟨hl1.trans hl2, lex_trans hlex1 hlex2⟩⟩
  have hwf : WellFounded (List.Shortlex r) := by
    have hwf_len : ∀ k : ℕ, ∀ l : List α, l.length = k → Acc (List.Shortlex r) l := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        have hwfk := lex_wf_fixed_len hwo.wf k
        intro l hl
        have hacc : ∀ x : {l : List α // l.length = k}, Acc (List.Shortlex r) x.1 := by
          intro x
          induction x using hwfk.induction with
          | h x ihx =>
            refine ⟨x.1, fun y hy => ?_⟩
            rw [shortlex_iff] at hy
            rcases hy with hlt | ⟨heq, hlex⟩
            · exact ihk y.length (x.2 ▸ hlt) y rfl
            · exact ihx ⟨y, heq.trans x.2⟩ hlex
        exact hacc ⟨l, hl⟩
    exact ⟨fun l => hwf_len l.length l rfl⟩
  have : IsWellFounded (List α) (List.Shortlex r) := ⟨hwf⟩
  exact {}

private lemma isWellOrder_invImage {α β : Type*} {r : β → β → Prop} (hwo : IsWellOrder β r)
    {f : α → β} (hf : Function.Injective f) : IsWellOrder α (InvImage r f) := by
  have := hwo
  have : Std.Trichotomous (InvImage r f) := ⟨fun a b h1 h2 => by
    rcases trichotomous_of r (f a) (f b) with hlt | heq | hgt
    · exact absurd hlt h1
    · exact hf heq
    · exact absurd hgt h2⟩
  have : IsTrans α (InvImage r f) := ⟨fun _ _ _ h1 h2 => _root_.trans h1 h2⟩
  have : IsWellFounded α (InvImage r f) := ⟨InvImage.wf f hwo.wf⟩
  exact {}

private lemma splitOn_intercalate {α : Type*} [BEq α] [LawfulBEq α] (i : α) (l : List α) :
    List.intercalate [i] (l.splitOn i) = l := by
  simp [List.intercalate_splitOn]

private lemma splitOn_injective {α : Type*} [BEq α] [LawfulBEq α] (i : α) :
    Function.Injective (List.splitOn i : List α → List (List α)) := fun a b h => by
  have := congrArg (List.intercalate [i]) h
  simpa [splitOn_intercalate] using this

private lemma isWellOrder_compareBlocks {n : ℕ} (L : List (Fin n)) :
    IsWellOrder (List (Fin n)) (compareBlocks L) := by
  induction L with
  | nil => exact isWellOrder_shortlex inferInstance
  | cons i rest ih =>
    exact isWellOrder_invImage (isWellOrder_shortlex ih) (splitOn_injective i)

private lemma isWellOrder_wordLT {n : ℕ} : IsWellOrder (List (Fin n)) (@wordLT n) :=
  isWellOrder_compareBlocks _

private lemma splitOn_cons_eq {α : Type*} [BEq α] [LawfulBEq α] (i : α) (l : List α) :
    (i :: l).splitOn i = [] :: l.splitOn i := by
  simp [List.splitOn, List.splitOnP_cons_eq_if_modifyHead]

private lemma splitOn_cons_ne {α : Type*} [BEq α] [LawfulBEq α] {i x : α} (hx : x ≠ i) (l : List α) :
    (x :: l).splitOn i = match l.splitOn i with | [] => [[x]] | h :: t => (x :: h) :: t := by
  have hbeq : (x == i) = false := beq_false_of_ne hx
  simp only [List.splitOn, List.splitOnP_cons_eq_if_modifyHead, hbeq, Bool.false_eq_true, ↓reduceIte]
  cases h : List.splitOnP (fun x => x == i) l with
  | nil => exact absurd h (List.splitOnP_ne_nil _ _)
  | cons a as => rfl

private lemma splitOn_sublist_case {α : Type*} [DecidableEq α] (i : α) :
    ∀ {a b : List α}, a.Sublist b →
      (a.splitOn i).length < (b.splitOn i).length ∨
        ((a.splitOn i).length = (b.splitOn i).length ∧
          List.Forall₂ List.Sublist (a.splitOn i) (b.splitOn i)) := by
  intro a b hsub
  induction hsub with
  | slnil => exact Or.inr ⟨rfl, by simp [List.splitOn]⟩
  | @cons l₁ l₂ x h ih =>
    by_cases hx : x = i
    · subst hx
      rw [splitOn_cons_eq]
      rcases ih with hlt | ⟨heq, hfa⟩
      · exact Or.inl (by simp; omega)
      · exact Or.inl (by simp; omega)
    · rw [splitOn_cons_ne hx]
      rcases ih with hlt | ⟨heq, hfa⟩
      · refine Or.inl ?_
        cases h1 : l₁.splitOn i <;> cases h2 : l₂.splitOn i <;> simp_all
      · refine Or.inr ⟨?_, ?_⟩
        · cases h1 : l₁.splitOn i <;> cases h2 : l₂.splitOn i <;> simp_all
        · cases h1 : l₁.splitOn i with
          | nil => simp [h1] at hfa
          | cons u us =>
            cases h2 : l₂.splitOn i with
            | nil => simp [h1, h2] at hfa
            | cons v vs =>
              rw [h1, h2] at hfa
              cases hfa with
              | cons huv hrest =>
                exact List.Forall₂.cons (List.Sublist.cons x huv) hrest
  | @cons_cons l₁ l₂ x h ih =>
    by_cases hx : x = i
    · subst hx
      rw [splitOn_cons_eq, splitOn_cons_eq]
      rcases ih with hlt | ⟨heq, hfa⟩
      · exact Or.inl (by simp; omega)
      · exact Or.inr ⟨by simp [heq], List.Forall₂.cons List.Sublist.slnil hfa⟩
    · rw [splitOn_cons_ne hx, splitOn_cons_ne hx]
      rcases ih with hlt | ⟨heq, hfa⟩
      · refine Or.inl ?_
        cases h1 : l₁.splitOn i <;> cases h2 : l₂.splitOn i <;> simp_all
      · refine Or.inr ⟨?_, ?_⟩
        · cases h1 : l₁.splitOn i <;> cases h2 : l₂.splitOn i <;> simp_all
        · cases h1 : l₁.splitOn i with
          | nil => simp [h1] at hfa
          | cons u us =>
            cases h2 : l₂.splitOn i with
            | nil => simp [h1, h2] at hfa
            | cons v vs =>
              rw [h1, h2] at hfa
              cases hfa with
              | cons huv hrest =>
                exact List.Forall₂.cons (List.Sublist.cons_cons x huv) hrest

private lemma lex_of_forall₂_ne {α : Type*} {r : α → α → Prop}
    {p : α → α → Prop} (hp : ∀ x y, p x y → x ≠ y → r x y) :
    ∀ {xs ys : List α}, List.Forall₂ p xs ys → xs ≠ ys → List.Lex r xs ys
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, List.Forall₂.cons hxy hrest, hne => by
    by_cases heq : x = y
    · subst heq
      exact List.Lex.cons (lex_of_forall₂_ne hp hrest fun h => hne (congrArg _ h))
    · exact List.Lex.rel (hp x y hxy heq)

private lemma compareBlocks_of_sublist {n : ℕ} (L : List (Fin n)) :
    ∀ {a b : List (Fin n)}, a.Sublist b → a ≠ b → compareBlocks L a b := by
  induction L with
  | nil =>
    intro a b hsub hne
    rw [compareBlocks, shortlex_iff]
    left
    have hle := hsub.length_le
    by_contra hge
    have heq : a.length = b.length := by omega
    exact hne (hsub.eq_of_length heq)
  | cons i rest ih =>
    intro a b hsub hne
    change List.Shortlex (compareBlocks rest) (a.splitOn i) (b.splitOn i)
    rw [shortlex_iff]
    rcases splitOn_sublist_case i hsub with hlt | ⟨heq, hfa⟩
    · exact Or.inl hlt
    · right
      refine ⟨heq, lex_of_forall₂_ne (fun x y hxy hne' => ih hxy hne') hfa ?_⟩
      intro hsplit
      exact hne (splitOn_injective i hsplit)

private lemma wordLT_of_sublist {n : ℕ} {a b : List (Fin n)} (hsub : a.Sublist b) (hne : a ≠ b) :
    wordLT a b :=
  compareBlocks_of_sublist _ hsub hne

end OMA_mo_395525_c2_Proof

open OMA.S_mo_395525_c2 OMA_mo_395525_c2_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_395525_c2.main := by
  constructor
  · intro r C G _ s
    have hwo : IsWellOrder (List (Fin r)) wordLT := isWellOrder_wordLT
    have := hwo
    have hex_uniq : ∀ w : G, ∃! a, Normal s w a := by
      intro w
      have hne : {a : List (Fin r) | ReducedFor s w a}.Nonempty := by
        obtain ⟨a, ha1, ha2⟩ := s.exists_isReduced w
        exact ⟨a, ha1, ha2.symm⟩
      let a0 := hwo.wf.min {a | ReducedFor s w a} hne
      have ha0_mem : ReducedFor s w a0 := hwo.wf.min_mem {a | ReducedFor s w a} hne
      have ha0_min : ∀ b, ReducedFor s w b → ¬ wordLT b a0 := fun b hb =>
        hwo.wf.not_lt_min {a | ReducedFor s w a} hb
      refine ⟨a0, ⟨ha0_mem, ha0_min⟩, fun b ⟨hb_mem, hb_min⟩ => ?_⟩
      rcases trichotomous_of wordLT b a0 with h1 | h2 | h3
      · exact absurd h1 (ha0_min b hb_mem)
      · exact h2
      · exact absurd h3 (hb_min a0 ha0_mem)
    let nf : G → List (Fin r) := fun w => (hex_uniq w).choose
    have hnf_spec : ∀ w, Normal s w (nf w) := fun w => (hex_uniq w).choose_spec.1
    have hnf_uniq : ∀ w a, Normal s w a → a = nf w := fun w a ha => (hex_uniq w).choose_spec.2 a ha
    have hnf_inj : Function.Injective nf := fun u v huv => by
      have hu := (hnf_spec u).1.2
      have hv := (hnf_spec v).1.2
      rw [← hu, ← hv, huv]
    have hdel_iff : ∀ u v, deletionLT s u v ↔ wordLT (nf u) (nf v) := by
      intro u v
      constructor
      · rintro ⟨a, b, ha, hb, hlt⟩
        rw [hnf_uniq u a ha, hnf_uniq v b hb] at hlt
        exact hlt
      · intro hlt
        exact ⟨nf u, nf v, hnf_spec u, hnf_spec v, hlt⟩
    refine ⟨hex_uniq, ?_, ?_⟩
    · have : deletionLT s = InvImage wordLT nf := by
        ext u v; exact hdel_iff u v
      rw [this]
      exact isWellOrder_invImage hwo hnf_inj
    · intro u v ⟨huv, hsub⟩
      rw [hdel_iff]
      obtain ⟨a, ha_red, ha_sub⟩ := hsub (nf v) (hnf_spec v).1
      have hne_ab : a ≠ nf v := fun h => huv (by rw [← ha_red.2, h, (hnf_spec v).1.2])
      have hlt_ab : wordLT a (nf v) := wordLT_of_sublist ha_sub hne_ab
      rcases trichotomous_of wordLT (nf u) a with h1 | h2 | h3
      · exact _root_.trans h1 hlt_ab
      · exact h2 ▸ hlt_ab
      · exact absurd h3 ((hnf_spec u).2 a ha_red)
  · dsimp only
    set s := (CoxeterMatrix.A 3).toCoxeterSystem
    set u := s.simple 0 * s.simple 1
    set v := s.simple 2
    let rep : Fin 3 → Equiv.Perm (Fin 4)
      | 0 => Equiv.swap 0 1
      | 1 => Equiv.swap 1 2
      | 2 => Equiv.swap 2 3
    have hrep_rel : ∀ i j : Fin 3, (rep i * rep j) ^ ((CoxeterMatrix.A 3).M i j) = 1 := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    let φ : (CoxeterMatrix.A 3).Group →* Equiv.Perm (Fin 4) := s.lift ⟨rep, hrep_rel⟩
    have hsimple_inj : ∀ i j : Fin 3, s.simple i = s.simple j → i = j := by
      intro i j hij
      have hφ : rep i = rep j := by
        have := congrArg φ hij
        dsimp only [φ] at this
        have hi := s.lift_apply_simple hrep_rel i
        have hj := s.lift_apply_simple hrep_rel j
        exact hi.symm.trans (this.trans hj)
      fin_cases i <;> fin_cases j <;> simp_all [rep] <;> exact absurd hφ (by decide)
    have hlu : s.length u = 2 := by
      have hmul := s.length_simple_mul (s.simple 1) 0
      rw [s.length_simple 1] at hmul
      change s.length u = 2 ∨ s.length u + 1 = 1 at hmul
      rcases hmul with h2 | h0
      · exact h2
      · have hu0 : s.length u = 0 := by omega
        have hu1 : u = 1 := s.length_eq_zero_iff.mp hu0
        have h01 : s.simple 0 = s.simple 1 := by
          have := congrArg (· * s.simple 1) hu1
          simpa [u, mul_assoc] using this
        exact absurd (hsimple_inj 0 1 h01) (by decide)
    have hlv : s.length v = 1 := s.length_simple 2
    refine ⟨?_, by omega⟩
    have hwp_u : s.wordProd [0, 1] = u := by simp [CoxeterSystem.wordProd, u]
    have hwp_v : s.wordProd [2] = v := by simp [CoxeterSystem.wordProd, v]
    have hred_u : ReducedFor s u [0, 1] := ⟨by simp [CoxeterSystem.IsReduced, hwp_u, hlu], hwp_u⟩
    have hred_v : ReducedFor s v [2] := ⟨by simp [CoxeterSystem.IsReduced, hwp_v, hlv], hwp_v⟩
    have hwo : IsWellOrder (List (Fin 3)) wordLT := isWellOrder_wordLT
    have := hwo
    have hnorm_v : Normal s v [2] := by
      refine ⟨hred_v, fun b ⟨hb_red, hb_prod⟩ => ?_⟩
      have hblen : b.length = 1 := by
        have := hb_red
        rw [CoxeterSystem.IsReduced, hb_prod, hlv] at this
        exact this.symm
      rcases List.length_eq_one_iff.mp hblen with ⟨i, rfl⟩
      have hi : i = 2 := hsimple_inj i 2 (by simpa [CoxeterSystem.wordProd, v] using hb_prod)
      subst hi
      exact hwo.wf.irrefl.irrefl [2]
    let a0 := hwo.wf.min {a | ReducedFor s u a} ⟨[0, 1], hred_u⟩
    have ha0_norm : Normal s u a0 :=
      ⟨hwo.wf.min_mem {a | ReducedFor s u a} ⟨[0, 1], hred_u⟩,
       fun b hb => hwo.wf.not_lt_min {a | ReducedFor s u a} hb⟩
    have h01_lt_2 : wordLT ([0, 1] : List (Fin 3)) [2] := by
      unfold wordLT
      rw [show (List.finRange 3).reverse = [2, 1, 0] by decide]
      change List.Shortlex _ (([0, 1] : List (Fin 3)).splitOn (2 : Fin 3)) (([2] : List (Fin 3)).splitOn (2 : Fin 3))
      rw [shortlex_iff]
      left
      decide
    refine ⟨a0, [2], ha0_norm, hnorm_v, ?_⟩
    rcases trichotomous_of wordLT a0 [0, 1] with h1 | h2 | h3
    · exact _root_.trans h1 h01_lt_2
    · exact h2 ▸ h01_lt_2
    · exact absurd h3 (ha0_norm.2 [0, 1] hred_u)
