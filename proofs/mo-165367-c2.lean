import OMAStatements.S_mo_165367_c2

open OMA.S_mo_165367_c2

private theorem recordEdges (D : Diagram) (s : List Diagram)
    (h : (D :: s).IsChain ReidemeisterStep) :
    (D :: s).IsChain (fun A B => ReidemeisterStep A B ∧ witnessed (D :: s) A B) := by
  induction s generalizing D with
  | nil => simp
  | cons E s ih =>
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.mp h
    refine List.isChain_cons_cons.mpr ⟨⟨h₁, [], s, rfl⟩, ?_⟩
    apply (ih E h₂).imp
    rintro A B ⟨hab, l, r, e⟩
    exact ⟨hab, D :: l, r, congrArg (List.cons D) e⟩

private theorem shorten {α : Type} {R : α → α → Prop} (P : α → Prop)
    (a : α) (s : List α) (h : (a :: s).IsChain R) (hp : ∀ x ∈ a :: s, P x) :
    ∃ t : List α, (a :: t).IsChain R ∧ (a :: t).getLast? = (a :: s).getLast? ∧
      (a :: t).Nodup ∧ ∀ x ∈ a :: t, P x := by
  classical
  induction s generalizing a with
  | nil => exact ⟨[], by simp, rfl, by simp, hp⟩
  | cons b s ih =>
    obtain ⟨hab, hs⟩ := List.isChain_cons_cons.mp h
    obtain ⟨t, ht, he, hn, hb⟩ := ih b hs (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.getLast?_cons_cons]
    by_cases ha : a ∈ b :: t
    · obtain ⟨l, u, eq⟩ := List.mem_iff_append.mp ha
      have suf : a :: u <:+ b :: t := ⟨l, eq.symm⟩
      refine ⟨u, ht.suffix suf, ?_, hn.sublist suf.sublist, fun x hx => hb x (suf.subset hx)⟩
      rw [← he, eq, List.getLast?_append_of_ne_nil _ (by simp)]
    · refine ⟨b :: t, List.isChain_cons_cons.mpr ⟨hab, ht⟩, ?_,
        List.nodup_cons.mpr ⟨ha, hn⟩, ?_⟩
      · rw [List.getLast?_cons_cons, he]
      · simpa only [List.forall_mem_cons] using And.intro (hp a (by simp)) hb

private theorem count (K : ℕ) (hk : 2 ≤ K) (l : List Diagram)
    (hn : l.Nodup) (hb : ∀ x ∈ l, x.1 ≤ K) : l.length ≤ (2*K)^(2*K) := by
  classical
  let T := Σ n : Fin (K+1), {r : Raw n.val // plane r}
  let enc : {x // x ∈ l} → T := fun x => ⟨⟨x.val.1, Nat.lt_succ_of_le (hb _ x.property)⟩, x.val.2⟩
  let dec : T → Diagram := fun y => ⟨y.1.val, y.2⟩
  have inj : Function.Injective enc := fun _ _ e => Subtype.ext (congrArg dec e)
  have hlen := ((List.nodup_attach.mpr hn).map_on
    (f := enc) (fun _ _ _ _ e => inj e)).length_le_card
  simp only [List.length_map, List.length_attach] at hlen
  refine hlen.trans ?_
  unfold T
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (K+1), (K*4)^K := by
      apply Finset.sum_le_sum
      intro i _
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Raw, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool]
      have hi : i.val ≤ K := Nat.le_of_lt_succ i.isLt
      calc
        _ ≤ i.val ^ i.val * 4 ^ i.val := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
        _ = (i.val * 4) ^ i.val := (mul_pow ..).symm
        _ ≤ (K*4)^i.val := Nat.pow_le_pow_left (by omega) _
        _ ≤ (K*4)^K := Nat.pow_le_pow_right (by omega) hi
    _ = (K+1) * (K*4)^K := by simp
    _ ≤ K^K * (K*4)^K := by
      apply Nat.mul_le_mul_right
      exact le_trans (show K+1 ≤ K^2 by nlinarith) (Nat.pow_le_pow_right (by omega) hk)
    _ = (2*K)^(2*K) := by
      rw [← mul_pow, show K * (K * 4) = (2*K)^2 by ring, pow_mul]

private theorem zero_unique (A B : Diagram) (ha : A.1 = 0) (hb : B.1 = 0) : A = B := by
  rcases A with ⟨a, u⟩
  rcases B with ⟨b, v⟩
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  exact congrArg (fun x : {r : Raw 0 // plane r} => (⟨0, x⟩ : Diagram)) (Subsingleton.elim u v)

private theorem smallMove {A B : Diagram} (h : localMove A B) (ha : A.1 ≤ 1)
    : A.1 ≠ B.1 := by
  obtain ⟨_, _, _, _, _, _, hm, _⟩ := h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_165367_c2.main := by
  intro K D s hs hb hend
  by_cases hk : 2 ≤ K
  · obtain ⟨t, ht, he, hn, hbt⟩ := shorten (fun x : Diagram => x.1 ≤ K) D s (recordEdges D s hs) hb
    exact ⟨t, ht, he, hn, count K hk _ hn hbt⟩
  obtain ⟨Z, hz⟩ : ∃ Z, (D :: s).getLast? = some Z := by
    exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  have hZ := hend Z hz
  have hd := hb D (by simp)
  by_cases hd0 : D.1 = 0
  · refine ⟨[], by simp, ?_, by simp, ?_⟩
    · rw [hz, zero_unique D Z hd0 hZ]
      rfl
    · interval_cases K <;> decide
  cases s with
  | nil =>
    have e : D = Z := by simpa using hz
    exact (hd0 (e ▸ hZ)).elim
  | cons E s =>
    have hE := hb E (by simp)
    have h := (List.isChain_cons_cons.mp hs).1
    have ne : D.1 ≠ E.1 := h.elim (fun h => smallMove h (by omega))
      (fun h => (smallMove h (by omega)).symm)
    refine ⟨[E], List.isChain_cons_cons.mpr ⟨⟨h, [], s, rfl⟩, by simp⟩, ?_, ?_, ?_⟩
    · rw [hz, zero_unique E Z (by omega) hZ]
      rfl
    · simp [show D ≠ E from fun e => ne (congrArg Sigma.fst e)]
    · rw [show K = 1 by omega]
      norm_num
