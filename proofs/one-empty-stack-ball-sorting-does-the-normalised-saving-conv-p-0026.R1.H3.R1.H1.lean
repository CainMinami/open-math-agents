import OMAReductions.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1

-- Step one-empty-stack-ball-sorting-does-the-normalised-saving-conv-p-0026.R1.H3.R1.H1: hypothesis H1 of reduction one-empty-stack-ball-sorting-does-the-normalised-saving-conv-p-0026.R1.H3.R1
-- Credit: @CainMinami

namespace OMA.P0026H1

open OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026

-- ============================================================================
-- Section 1: ReachLe and bulk moves
-- ============================================================================

def ReachLe (n k : ℕ) (s t : Config n) : Prop :=
  ∃ m ≤ k, ReachIn n m s t

lemma reachIn_trans {n k₁ k₂ : ℕ} {s u t : Config n}
    (h₁ : ReachIn n k₁ s u) (h₂ : ReachIn n k₂ u t) :
    ReachIn n (k₁ + k₂) s t := by
  induction k₁ generalizing s with
  | zero =>
    change s = u at h₁
    subst h₁
    simpa using h₂
  | succ k ih =>
    obtain ⟨v, hmv, hrest⟩ := h₁
    rw [Nat.succ_add]
    exact ⟨v, hmv, ih hrest⟩

lemma reachLe_refl {n : ℕ} (s : Config n) : ReachLe n 0 s s :=
  ⟨0, le_rfl, rfl⟩

lemma reachLe_single {n : ℕ} {s t : Config n} (h : Move n s t) : ReachLe n 1 s t :=
  ⟨1, le_rfl, ⟨t, h, rfl⟩⟩

lemma reachLe_trans {n k₁ k₂ : ℕ} {s u t : Config n}
    (h₁ : ReachLe n k₁ s u) (h₂ : ReachLe n k₂ u t) :
    ReachLe n (k₁ + k₂) s t := by
  obtain ⟨m₁, hm₁, r₁⟩ := h₁
  obtain ⟨m₂, hm₂, r₂⟩ := h₂
  exact ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, reachIn_trans r₁ r₂⟩

lemma reachLe_mono {n k₁ k₂ : ℕ} {s t : Config n}
    (hk : k₁ ≤ k₂) (h : ReachLe n k₁ s t) : ReachLe n k₂ s t := by
  obtain ⟨m, hm, r⟩ := h
  exact ⟨m, hm.trans hk, r⟩

lemma T_le_of_reachLe {n k : ℕ} {t : Config n}
    (hr : ReachLe n k (init n) t) (hg : Goal n t) : T n ≤ k := by
  obtain ⟨m, hm, r⟩ := hr
  exact (Nat.sInf_le (s := {k | ∃ t, ReachIn n k (init n) t ∧ Goal n t}) ⟨t, r, hg⟩).trans hm

lemma move_of_append {n : ℕ} {s : Config n} {i j : Fin (n + 1)}
    (hij : i ≠ j) {L : List (Fin (n + 1))} {c : Fin (n + 1)}
    (hi : s i = L ++ [c]) (hj : (s j).length < n + 1) :
    Move n s (Function.update (Function.update s i L) j (s j ++ [c])) := by
  refine ⟨i, j, hij, ?_, hj, ?_⟩
  · rw [hi]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  · have hdl : (s i).dropLast = L := by rw [hi, List.dropLast_concat]
    have hgl : (s i).getLast! = c := by
      rw [hi]
      induction L with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simp [List.getLast!]
    rw [hdl, hgl]

lemma bulk_move {n : ℕ} {s : Config n} {i j : Fin (n + 1)}
    (hij : i ≠ j) (L X : List (Fin (n + 1)))
    (hi : s i = L ++ X) (hj : (s j).length + X.length ≤ n + 1) :
    ReachLe n X.length s (Function.update (Function.update s i L) j (s j ++ X.reverse)) := by
  induction X using List.reverseRecOn generalizing s with
  | nil =>
    simp only [List.append_nil, List.length_nil, List.reverse_nil] at hi ⊢
    rw [← hi, Function.update_eq_self, Function.update_eq_self]
    exact reachLe_refl s
  | append_singleton X' c ih =>
    have hi' : s i = (L ++ X') ++ [c] := by simpa [List.append_assoc] using hi
    have hj1 : (s j).length < n + 1 := by simp only [List.length_append, List.length_singleton] at hj; omega
    have hm := move_of_append hij hi' hj1
    set u := Function.update (Function.update s i (L ++ X')) j (s j ++ [c])
    have hui : u i = L ++ X' := by simp [u, hij]
    have huj : u j = s j ++ [c] := by simp [u]
    have hj2 : (u j).length + X'.length ≤ n + 1 := by
      rw [huj]; simp only [List.length_append, List.length_singleton] at hj ⊢; omega
    have hrest := ih hui hj2
    have hstep := reachLe_trans (reachLe_single hm) hrest
    have hlen : 1 + X'.length = (X' ++ [c]).length := by simp [Nat.add_comm]
    rw [hlen] at hstep
    convert hstep using 1
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [u, List.reverse_append, List.append_assoc]
    · by_cases hki : k = i
      · subst hki; simp [u, hij]
      · simp [u, hkj, hki]

-- ============================================================================
-- Section 2: General multi-stack permutation lemma (perm_idxs)
-- ============================================================================

def filterMask {α : Type*} : List α → List Bool → Bool → List α
  | [], _, _ => []
  | _, [], _ => []
  | x :: xs, b :: bs, target =>
      if b = target then x :: filterMask xs bs target else filterMask xs bs target

lemma filterMask_append {α : Type*} (L₁ L₂ : List α) (M₁ M₂ : List Bool) (t : Bool)
    (h : L₁.length = M₁.length) :
    filterMask (L₁ ++ L₂) (M₁ ++ M₂) t = filterMask L₁ M₁ t ++ filterMask L₂ M₂ t := by
  induction L₁ generalizing M₁ with
  | nil =>
    cases M₁ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases M₁ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, filterMask]
      split_ifs <;> simp [ih bs h]

lemma filterMask_length_add {α : Type*} (L : List α) (M : List Bool) (h : L.length = M.length) :
    (filterMask L M false).length + (filterMask L M true).length = L.length := by
  induction L generalizing M with
  | nil => cases M <;> simp [filterMask] at h ⊢
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b <;> simp [filterMask] <;> have := ih bs h <;> omega

lemma filterMask_length_eq_count {α : Type*} (L : List α) (M : List Bool) (t : Bool)
    (h : L.length = M.length) :
    (filterMask L M t).length = M.count t := by
  induction L generalizing M with
  | nil => cases M <;> simp [filterMask] at h ⊢
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [filterMask, List.count_cons]
      by_cases hbt : b = t
      · subst hbt; simp [ih bs h]
      · simp [hbt, beq_false_of_ne hbt, ih bs h]

lemma filterMask_map {α β : Type*} (f : α → β) (L : List α) (M : List Bool) (t : Bool) :
    filterMask (L.map f) M t = (filterMask L M t).map f := by
  induction L generalizing M with
  | nil => cases M <;> rfl
  | cons x xs ih =>
    cases M with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, filterMask]
      split_ifs <;> simp [ih bs]

lemma filterMask_map_bool {α : Type*} (p : α → Bool) (L : List α) (t : Bool) :
    filterMask L (L.map p) t = L.filter (fun x => p x == t) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, filterMask, List.filter_cons]
    by_cases h : p x = t
    · simp [h, ih]
    · simp [h, beq_false_of_ne h, ih]

lemma filterMask_perm_append {α : Type*} (L : List α) (M : List Bool) (h : L.length = M.length) :
    (filterMask L M false ++ filterMask L M true).Perm L := by
  induction L generalizing M with
  | nil => cases M <;> simp [filterMask] at h ⊢
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b
      · simp only [filterMask, ↓reduceIte, Bool.false_eq_true, List.cons_append]
        exact (ih bs h).cons x
      · simp only [filterMask, Bool.true_eq_false, ↓reduceIte]
        exact List.perm_middle.trans ((ih bs h).cons x)

lemma distribute_by_mask {n : ℕ} {e a w : Fin (n + 1)}
    (hea : e ≠ a) (hew : e ≠ w) (haw : a ≠ w) :
    ∀ (L : List (Fin (n + 1))) (M : List Bool) (s : Config n),
      L.length = M.length →
      s a = L →
      (s e).length + (filterMask L M false).length ≤ n + 1 →
      (s w).length + (filterMask L M true).length ≤ n + 1 →
      ReachLe n L.length s
        (Function.update (Function.update (Function.update s a [])
          e (s e ++ (filterMask L M false).reverse))
          w (s w ++ (filterMask L M true).reverse)) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro M s hLM ha _ _
    cases M with
    | nil =>
      simp only [List.length_nil, filterMask, List.reverse_nil, List.append_nil]
      rw [← ha, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
      exact reachLe_refl s
    | cons _ _ => simp at hLM
  | append_singleton L' x ih =>
    intro M s hLM ha he hw
    have hMne : M ≠ [] := by intro h; simp [h] at hLM
    have hM0 : M = M.dropLast ++ [M.getLast hMne] := (List.dropLast_append_getLast hMne).symm
    generalize M.dropLast = M' at hM0
    generalize M.getLast hMne = b at hM0
    subst hM0
    have hL'M' : L'.length = M'.length := by simp at hLM; exact hLM
    rw [filterMask_append L' [x] M' [b] false hL'M'] at he ⊢
    rw [filterMask_append L' [x] M' [b] true hL'M'] at hw ⊢
    cases b
    · simp only [filterMask, ↓reduceIte, Bool.false_eq_true, List.append_nil,
                 List.length_append, List.length_singleton] at he hw ⊢
      have he1 : (s e).length < n + 1 := by omega
      have hm := move_of_append hea.symm ha he1
      set u := Function.update (Function.update s a L') e (s e ++ [x])
      have hua : u a = L' := by simp [u, hea.symm]
      have hue : u e = s e ++ [x] := by simp [u]
      have huw : u w = s w := by simp [u, hew.symm, haw.symm]
      have hrest := ih M' u hL'M' hua (by rw [hue]; simp; omega) (by rw [huw]; omega)
      have hstep := reachLe_trans (reachLe_single hm) hrest
      have hlen : 1 + L'.length = L'.length + 1 := by omega
      rw [hlen] at hstep
      convert hstep using 1
      funext k
      by_cases hkw : k = w
      · subst hkw; simp [u, hew.symm, haw.symm]
      · by_cases hke : k = e
        · subst hke; simp [u, hew, List.reverse_append, List.append_assoc]
        · by_cases hka : k = a
          · subst hka; simp [u, hea.symm, haw]
          · simp [u, hkw, hke, hka]
    · simp only [filterMask, ↓reduceIte, Bool.true_eq_false, List.append_nil,
                 List.length_append, List.length_singleton] at he hw ⊢
      have hw1 : (s w).length < n + 1 := by omega
      have hm := move_of_append haw ha hw1
      set u := Function.update (Function.update s a L') w (s w ++ [x])
      have hua : u a = L' := by simp [u, haw]
      have hue : u e = s e := by simp [u, hew, hea]
      have huw : u w = s w ++ [x] := by simp [u]
      have hrest := ih M' u hL'M' hua (by rw [hue]; omega) (by rw [huw]; simp; omega)
      have hstep := reachLe_trans (reachLe_single hm) hrest
      have hlen : 1 + L'.length = L'.length + 1 := by omega
      rw [hlen] at hstep
      convert hstep using 1
      funext k
      by_cases hkw : k = w
      · subst hkw; simp [u, List.reverse_append, List.append_assoc]
      · by_cases hke : k = e
        · subst hke; simp [u, hew, hea]
        · by_cases hka : k = a
          · subst hka; simp [u, haw, hea.symm]
          · simp [u, hkw, hke, hka]

lemma partition_one_stack {n : ℕ} {s : Config n} {e a w : Fin (n + 1)}
    (hea : e ≠ a) (hew : e ≠ w) (haw : a ≠ w)
    (he : s e = []) (ha : (s a).length = n + 1) (hw : (s w).length = n + 1)
    (M : List Bool) (hM : M.length = n + 1) :
    ReachLe n (4 * (n + 1)) s
      (Function.update s a (filterMask (s a) M false ++ filterMask (s a) M true)) := by
  set F := filterMask (s a) M false
  set T := filterMask (s a) M true
  have hFT : F.length + T.length = n + 1 := by
    rw [filterMask_length_add (s a) M (by omega), ha]
  set W := (s w).take F.length
  set Y := (s w).drop F.length
  have hsw : s w = W ++ Y := (List.take_append_drop F.length (s w)).symm
  have hW : W.length = F.length := by simp [W]; omega
  have hY : Y.length = T.length := by simp [Y]; omega
  have h1 := bulk_move hew.symm W Y hsw (by rw [he]; simp; omega)
  set s1 := Function.update (Function.update s w W) e (s e ++ Y.reverse)
  have hs1e : s1 e = Y.reverse := by simp [s1, he]
  have hs1w : s1 w = W := by simp [s1, hew.symm]
  have hs1a : s1 a = s a := by simp [s1, hea.symm, haw]
  have h2 := distribute_by_mask hea hew haw (s a) M s1 (by omega) hs1a
    (by rw [hs1e]; show Y.reverse.length + F.length ≤ n + 1; simp; omega)
    (by rw [hs1w]; show W.length + T.length ≤ n + 1; omega)
  set s2 := Function.update (Function.update (Function.update s1 a [])
    e (s1 e ++ F.reverse)) w (s1 w ++ T.reverse)
  have hs2a : s2 a = [] := by simp [s2, hea.symm, haw]
  have hs2e : s2 e = Y.reverse ++ F.reverse := by simp [s2, hew, hs1e]
  have hs2w : s2 w = W ++ T.reverse := by simp [s2, hs1w]
  have h3 := bulk_move hea Y.reverse F.reverse hs2e (by rw [hs2a]; simp; omega)
  set s3 := Function.update (Function.update s2 e Y.reverse) a (s2 a ++ F.reverse.reverse)
  have hs3a : s3 a = F := by simp [s3, hs2a]
  have hs3e : s3 e = Y.reverse := by simp [s3, hea]
  have hs3w : s3 w = W ++ T.reverse := by simp [s3, haw.symm, hew.symm, hs2w]
  have h4 := bulk_move haw.symm W T.reverse hs3w (by rw [hs3a]; simp; omega)
  set s4 := Function.update (Function.update s3 w W) a (s3 a ++ T.reverse.reverse)
  have hs4a : s4 a = F ++ T := by simp [s4, hs3a]
  have hs4e : s4 e = Y.reverse := by simp [s4, hea, hew, hs3e]
  have hs4w : s4 w = W := by simp [s4, haw.symm]
  have h5 := bulk_move hew [] Y.reverse (by simpa using hs4e) (by rw [hs4w]; simp; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans h1 h2) h3) h4) h5
  have hbd : Y.length + (s a).length + F.reverse.length + T.reverse.length + Y.reverse.length ≤ 4 * (n + 1) := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hkw : k = w
  · subst hkw; simp [s4, s3, s2, s1, hsw, hew.symm, haw.symm]
  · by_cases hke : k = e
    · subst hke; simp [s4, s3, s2, s1, he, hew, hea]
    · by_cases hka : k = a
      · subst hka; simp [s4, s3, s2, s1, haw, hea.symm]
      · simp [s4, s3, s2, s1, hkw, hke, hka]

lemma radix_sort_gen {n : ℕ} {e a w : Fin (n + 1)}
    (hea : e ≠ a) (hew : e ≠ w) (haw : a ≠ w) :
    ∀ (b : ℕ) {α : Type*} (val : α → Fin (n + 1)) (key : α → ℕ)
      (s : Config n) (L : List α),
      s e = [] → (s w).length = n + 1 → L.map val = s a → L.length = n + 1 →
      (∀ x ∈ L, key x < 2 ^ b) →
      ∃ L' : List α, L'.Perm L ∧ (L'.map key).Pairwise (· ≤ ·) ∧
        ReachLe n (4 * (n + 1) * b) s (Function.update s a (L'.map val)) := by
  intro b
  induction b with
  | zero =>
    intro α val key s L _ _ hmap _ hlt
    refine ⟨L, List.Perm.refl L, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      simp only [List.getElem_map]
      have hi0 := hlt _ (List.getElem_mem (by simpa using hi))
      have hj0 := hlt _ (List.getElem_mem (by simpa using hj))
      simp only [pow_zero] at hi0 hj0
      omega
    · rw [hmap, Function.update_eq_self]
      simpa using reachLe_refl s
  | succ b ih =>
    intro α val key s L he hw hmap hlen hlt
    obtain ⟨L₁, hperm1, hpw1, hr1⟩ :=
      ih val (fun x => key x % 2 ^ b) s L he hw hmap hlen (fun x _ => Nat.mod_lt _ (by positivity))
    set s1 := Function.update s a (L₁.map val)
    have hs1e : s1 e = [] := by simp [s1, hea, he]
    have hs1w : (s1 w).length = n + 1 := by simp [s1, haw.symm, hw]
    have hs1a : (s1 a).length = n + 1 := by simp [s1, hperm1.length_eq, hlen]
    set M := L₁.map (fun x => decide (2 ^ b ≤ key x))
    have hM : M.length = n + 1 := by simp [M, hperm1.length_eq, hlen]
    have hr2 := partition_one_stack hea hew haw hs1e hs1a hs1w M hM
    set L_lo := filterMask L₁ M false
    set L_hi := filterMask L₁ M true
    set L₂ := L_lo ++ L_hi
    have hperm2 : L₂.Perm L₁ := filterMask_perm_append L₁ M (by simp [M])
    have hlo_eq : L_lo = L₁.filter (fun x => decide (2 ^ b ≤ key x) == false) :=
      filterMask_map_bool (fun x => decide (2 ^ b ≤ key x)) L₁ false
    have hhi_eq : L_hi = L₁.filter (fun x => decide (2 ^ b ≤ key x) == true) :=
      filterMask_map_bool (fun x => decide (2 ^ b ≤ key x)) L₁ true
    have hpw2 : (L₂.map key).Pairwise (· ≤ ·) := by
      rw [List.map_append, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        have hsub := hpw1.sublist ((hlo_eq ▸ List.filter_sublist).map _)
        rw [List.pairwise_map] at hsub
        refine List.Pairwise.imp_of_mem ?_ hsub
        intro x y hx hy hxy
        rw [hlo_eq, List.mem_filter] at hx hy
        have hxlt : key x < 2 ^ b := by simpa using hx.2
        have hylt : key y < 2 ^ b := by simpa using hy.2
        rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hxy
        exact hxy
      · rw [List.pairwise_map]
        have hsub := hpw1.sublist ((hhi_eq ▸ List.filter_sublist).map _)
        rw [List.pairwise_map] at hsub
        refine List.Pairwise.imp_of_mem ?_ hsub
        intro x y hx hy hxy
        rw [hhi_eq, List.mem_filter] at hx hy
        have hxge : 2 ^ b ≤ key x := by simpa using hx.2
        have hyge : 2 ^ b ≤ key y := by simpa using hy.2
        have hxlt : key x < 2 ^ (b + 1) := hlt x (hperm1.subset hx.1)
        have hylt : key y < 2 ^ (b + 1) := hlt y (hperm1.subset hy.1)
        have hpow2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
        have hxk : key x = 2 ^ b + key x % 2 ^ b := by
          rw [Nat.mod_eq_sub_mod hxge, Nat.mod_eq_of_lt (by omega)]; omega
        have hyk : key y = 2 ^ b + key y % 2 ^ b := by
          rw [Nat.mod_eq_sub_mod hyge, Nat.mod_eq_of_lt (by omega)]; omega
        omega
      · intro u hu v hv
        rw [List.mem_map] at hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨y, hy, rfl⟩ := hv
        rw [hlo_eq, List.mem_filter] at hx
        rw [hhi_eq, List.mem_filter] at hy
        have hxlt : key x < 2 ^ b := by simpa using hx.2
        have hyge : 2 ^ b ≤ key y := by simpa using hy.2
        omega
    refine ⟨L₂, hperm2.trans hperm1, hpw2, ?_⟩
    have hr := reachLe_trans hr1 hr2
    have hmul : 4 * (n + 1) * b + 4 * (n + 1) = 4 * (n + 1) * (b + 1) := by ring
    rw [hmul] at hr
    convert hr using 1
    funext k
    by_cases hka : k = a
    · subst hka
      simp only [s1, Function.update_self, L₂, L_lo, L_hi, List.map_append]
      rw [filterMask_map, filterMask_map]
    · simp [s1, hka]

lemma exists_indexed_perm {α : Type*} :
    ∀ (l₂ l₁ : List α) (k : ℕ), l₁.Perm l₂ →
      ∃ L : List (α × ℕ), L.map Prod.fst = l₁ ∧ L.Perm (l₂.zipIdx k) := by
  intro l₂
  induction l₂ with
  | nil =>
    intro l₁ k h
    rw [List.perm_nil] at h
    exact ⟨[], by simp [h], by simp⟩
  | cons x xs ih =>
    intro l₁ k h
    have hx : x ∈ l₁ := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    have hpq : (p ++ q).Perm xs := by
      have h1 : (x :: (p ++ q)).Perm (x :: xs) := List.perm_middle.symm.trans h
      exact (List.perm_cons x).mp h1
    obtain ⟨L', hL'fst, hL'perm⟩ := ih (p ++ q) (k + 1) hpq
    set Lp := L'.take p.length
    set Lq := L'.drop p.length
    have hL' : L' = Lp ++ Lq := (List.take_append_drop p.length L').symm
    refine ⟨Lp ++ (x, k) :: Lq, ?_, ?_⟩
    · have h1 : Lp.map Prod.fst = p := by
        have := congrArg (List.take p.length) hL'fst
        rw [← List.map_take, List.take_left] at this
        exact this
      have h2 : Lq.map Prod.fst = q := by
        have := congrArg (List.drop p.length) hL'fst
        rw [← List.map_drop, List.drop_left] at this
        exact this
      simp [h1, h2]
    · simp only [List.zipIdx_cons]
      exact List.perm_middle.trans ((hL' ▸ hL'perm).cons (x, k))

lemma eq_of_perm_sorted {α : Type*} :
    ∀ (B A : List (α × ℕ)),
      A.Perm B → (A.map Prod.snd).Pairwise (· ≤ ·) → (B.map Prod.snd).Pairwise (· < ·) →
      A = B := by
  intro B
  induction B with
  | nil =>
    intro A h _ _
    exact List.perm_nil.mp h
  | cons b bs ih =>
    intro A h hA hB
    cases A with
    | nil => exact absurd (List.perm_nil.mp h.symm) (List.cons_ne_nil _ _)
    | cons a as =>
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
                 and_imp, forall_apply_eq_imp_iff₂] at hA hB
      have hab : a = b := by
        have ha_mem : a ∈ b :: bs := h.mem_iff.mp List.mem_cons_self
        have hb_mem : b ∈ a :: as := h.mem_iff.mpr List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · rfl
        · exfalso
          have h1 : b.2 < a.2 := hB.1 a ha_bs
          rcases List.mem_cons.mp hb_mem with rfl | hb_as
          · omega
          · have h2 : a.2 ≤ b.2 := hA.1 b hb_as
            omega
      subst hab
      congr 1
      exact ih as ((List.perm_cons a).mp h) hA.2 hB.2

def bitLen (m : ℕ) : ℕ := Nat.log 2 m + 1

lemma lt_two_pow_bitLen (m : ℕ) : m < 2 ^ bitLen m := by
  unfold bitLen
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

lemma map_fst_zipIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ), (l.zipIdx k).map Prod.fst = l := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x xs ih => intro k; simp [List.zipIdx_cons, ih]

lemma map_snd_zipIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ), (l.zipIdx k).map Prod.snd = List.range' k l.length := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x xs ih => intro k; simp [List.zipIdx_cons, List.range'_succ, ih]

lemma sort_one_stack {n : ℕ} {s : Config n} {e a w : Fin (n + 1)}
    (hea : e ≠ a) (hew : e ≠ w) (haw : a ≠ w)
    (he : s e = []) (ha : (s a).length = n + 1) (hw : (s w).length = n + 1)
    (target : List (Fin (n + 1))) (hperm : target.Perm (s a)) :
    ReachLe n (4 * (n + 1) * bitLen (n + 1)) s (Function.update s a target) := by
  obtain ⟨L, hLfst, hLperm⟩ := exists_indexed_perm target (s a) 0 hperm.symm
  have hLlen : L.length = n + 1 := by
    have := congrArg List.length hLfst
    simpa [ha] using this
  have hlt : ∀ p ∈ L, p.2 < 2 ^ bitLen (n + 1) := by
    intro p hp
    have hp' := hLperm.subset hp
    have h2 := List.mem_zipIdx hp'
    have htlen : target.length = n + 1 := by rw [hperm.length_eq, ha]
    have hbd := lt_two_pow_bitLen (n + 1)
    omega
  obtain ⟨L', hL'perm, hL'pw, hr⟩ :=
    radix_sort_gen hea hew haw (bitLen (n + 1)) Prod.fst Prod.snd s L he hw hLfst hLlen hlt
  have hzip_pw : ((target.zipIdx 0).map Prod.snd).Pairwise (· < ·) := by
    rw [map_snd_zipIdx]
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp; omega
  have hEq : L' = target.zipIdx 0 :=
    eq_of_perm_sorted (target.zipIdx 0) L' (hL'perm.trans hLperm) hL'pw hzip_pw
  have hfst : L'.map Prod.fst = target := by
    rw [hEq, map_fst_zipIdx]
  rw [hfst] at hr
  exact hr

lemma exchange_two_idxs {n : ℕ} {s : Config n} {e a b : Fin (n + 1)}
    (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b)
    (he : s e = []) (ha : (s a).length = n + 1) (hb : (s b).length = n + 1)
    (ma mb : List Bool) (hma : ma.length = n + 1) (hmb : mb.length = n + 1)
    (hcnt : ma.count true = mb.count true) :
    ReachLe n (11 * (n + 1)) s
      (Function.update (Function.update s a
        (filterMask (s a) ma false ++ (filterMask (s b) mb true).reverse))
        b (filterMask (s b) mb false ++ filterMask (s a) ma true)) := by
  set Af := filterMask (s a) ma false
  set At := filterMask (s a) ma true
  set Bf := filterMask (s b) mb false
  set Bt := filterMask (s b) mb true
  have hAt : At.length = ma.count true := filterMask_length_eq_count (s a) ma true (by omega)
  have hBt : Bt.length = mb.count true := filterMask_length_eq_count (s b) mb true (by omega)
  have hAf : Af.length + At.length = n + 1 := by
    rw [filterMask_length_add (s a) ma (by omega), ha]
  have hBf : Bf.length + Bt.length = n + 1 := by
    rw [filterMask_length_add (s b) mb (by omega), hb]
  have h1 := partition_one_stack hea heb hab he ha hb ma hma
  set s1 := Function.update s a (Af ++ At)
  have hs1e : s1 e = [] := by simp [s1, hea, he]
  have hs1a : (s1 a).length = n + 1 := by simp [s1]; omega
  have hs1b : (s1 b).length = n + 1 := by simp [s1, hab.symm, hb]
  have hs1b_eq : s1 b = s b := by simp [s1, hab.symm]
  have h2_raw := partition_one_stack heb hea hab.symm hs1e hs1b hs1a mb hmb
  set s2 := Function.update s1 b (Bf ++ Bt)
  have h2 : ReachLe n (4 * (n + 1)) s1 s2 := by
    simpa [s2, hs1b_eq, Bf, Bt] using h2_raw
  have hs2a : s2 a = Af ++ At := by simp [s2, s1, hab]
  have hs2b : s2 b = Bf ++ Bt := by simp [s2, s1]
  have hs2e : s2 e = [] := by simp [s2, s1, heb, hea, he]
  have h3 := bulk_move hea.symm Af At hs2a (by rw [hs2e]; simp; omega)
  set s3 := Function.update (Function.update s2 a Af) e (s2 e ++ At.reverse)
  have hs3a : s3 a = Af := by simp [s3, hea.symm]
  have hs3b : s3 b = Bf ++ Bt := by simp [s3, heb.symm, hab.symm, hs2b]
  have hs3e : s3 e = At.reverse := by simp [s3, hs2e]
  have h4 := bulk_move hab.symm Bf Bt hs3b (by rw [hs3a]; omega)
  set s4 := Function.update (Function.update s3 b Bf) a (s3 a ++ Bt.reverse)
  have hs4a : s4 a = Af ++ Bt.reverse := by simp [s4, hs3a]
  have hs4b : s4 b = Bf := by simp [s4, hab.symm]
  have hs4e : s4 e = At.reverse := by simp [s4, hea, heb, hs3e]
  have h5 := bulk_move heb [] At.reverse (by simpa using hs4e) (by rw [hs4b]; simp; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans h1 h2) h3) h4) h5
  have hbd : 4 * (n + 1) + 4 * (n + 1) + At.length + Bt.length + At.reverse.length ≤ 11 * (n + 1) := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hkb : k = b
  · subst hkb; simp [s4, s3, s2, s1, heb, hab.symm]
  · by_cases hke : k = e
    · subst hke; simp [s4, s3, s2, s1, he, hea, heb]
    · by_cases hka : k = a
      · subst hka; simp [s4, s3, s2, s1, hab, hea.symm]
      · simp [s4, s3, s2, s1, hkb, hke, hka]

lemma exists_mask_of_multiset_add {α : Type*} :
    ∀ (L : List α) (M₁ M₂ : Multiset α), (L : Multiset α) = M₁ + M₂ →
      ∃ M : List Bool, M.length = L.length ∧
        (filterMask L M false : Multiset α) = M₁ ∧
        (filterMask L M true : Multiset α) = M₂ := by
  intro L
  induction L with
  | nil =>
    intro M₁ M₂ h
    have h0 : M₁ + M₂ = 0 := h.symm
    rw [add_eq_zero] at h0
    exact ⟨[], rfl, by simp [filterMask, h0.1], by simp [filterMask, h0.2]⟩
  | cons x xs ih =>
    intro M₁ M₂ h
    have hx : x ∈ M₁ + M₂ := by rw [← h]; exact Multiset.mem_coe.mpr List.mem_cons_self
    rcases Multiset.mem_add.mp hx with hx1 | hx2
    · obtain ⟨M₁', rfl⟩ := Multiset.exists_cons_of_mem hx1
      have h' : (xs : Multiset α) = M₁' + M₂ := by
        have : x ::ₘ (xs : Multiset α) = x ::ₘ (M₁' + M₂) := by
          simpa [Multiset.cons_add] using h
        exact (Multiset.cons_inj_right x).mp this
      obtain ⟨M, hMlen, h1, h2⟩ := ih M₁' M₂ h'
      refine ⟨false :: M, by simp [hMlen], ?_, ?_⟩
      · simp only [filterMask, ↓reduceIte, ← Multiset.cons_coe, h1]
      · simp only [filterMask, Bool.false_eq_true, ↓reduceIte, h2]
    · obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hx2
      have h' : (xs : Multiset α) = M₁ + M₂' := by
        have : x ::ₘ (xs : Multiset α) = x ::ₘ (M₁ + M₂') := by
          simpa [Multiset.add_cons] using h
        exact (Multiset.cons_inj_right x).mp this
      obtain ⟨M, hMlen, h1, h2⟩ := ih M₁ M₂' h'
      refine ⟨true :: M, by simp [hMlen], ?_, ?_⟩
      · simp only [filterMask, Bool.true_eq_false, ↓reduceIte, h1]
      · simp only [filterMask, ↓reduceIte, ← Multiset.cons_coe, h2]

lemma exists_submask {α : Type*} (p : α → Bool) :
    ∀ (L : List α) (r : ℕ), r ≤ L.countP p →
      ∃ M : List Bool, M.length = L.length ∧ M.count true = r ∧
        ∀ x ∈ filterMask L M true, p x = true := by
  intro L
  induction L with
  | nil =>
    intro r hr
    simp at hr
    subst hr
    exact ⟨[], rfl, rfl, by simp [filterMask]⟩
  | cons x xs ih =>
    intro r hr
    cases r with
    | zero =>
      refine ⟨List.replicate (xs.length + 1) false, by simp, ?_, ?_⟩
      · simp [List.count_replicate]
      · intro y hy
        have hnil : filterMask (x :: xs) (List.replicate (xs.length + 1) false) true = [] := by
          have : (filterMask (x :: xs) (List.replicate (xs.length + 1) false) true).length = 0 := by
            rw [filterMask_length_eq_count _ _ _ (by simp), List.count_replicate]
            simp
          exact List.eq_nil_of_length_eq_zero this
        simp [hnil] at hy
    | succ r' =>
      by_cases hpx : p x = true
      · rw [List.countP_cons, if_pos hpx] at hr
        obtain ⟨M, hMlen, hMcnt, hMmem⟩ := ih r' (by omega)
        refine ⟨true :: M, by simp [hMlen], by simp [hMcnt], ?_⟩
        intro y hy
        simp only [filterMask, ↓reduceIte, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hpx
        · exact hMmem y hy
      · rw [List.countP_cons, if_neg hpx] at hr
        obtain ⟨M, hMlen, hMcnt, hMmem⟩ := ih (r' + 1) hr
        refine ⟨false :: M, by simp [hMlen], by simp [hMcnt], ?_⟩
        intro y hy
        simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at hy
        exact hMmem y hy

lemma split_by_tags {n : ℕ} {e : Fin (n + 1)} :
    ∀ (m : ℕ) (left right : List (Fin (n + 1))) (s : Config n)
      (tag : Fin (n + 1) → List (Fin (n + 1) × Bool)),
      left.length + right.length = m →
      (left ++ right).Nodup →
      e ∉ left ++ right →
      s e = [] →
      (∀ i ∈ left ++ right, (tag i).map Prod.fst = s i ∧ (tag i).length = n + 1) →
      (left.map (fun i => (tag i).countP (fun p => p.2 == true))).sum =
      (right.map (fun j => (tag j).countP (fun p => p.2 == false))).sum →
      ∃ s' tag',
        ReachLe n (11 * m * (n + 1)) s s' ∧
        (∀ k, k ∉ left ++ right → s' k = s k) ∧
        s' e = [] ∧
        (∀ i ∈ left ++ right, (tag' i).map Prod.fst = s' i ∧ (tag' i).length = n + 1) ∧
        Multiset.ofList ((left ++ right).flatMap tag') =
          Multiset.ofList ((left ++ right).flatMap tag) ∧
        (∀ i ∈ left, ∀ p ∈ tag' i, p.2 = false) ∧
        (∀ j ∈ right, ∀ p ∈ tag' j, p.2 = true) := by
  intro m
  induction m with
  | zero =>
    intro left right s tag hm _ _ he htag _
    have hl : left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr : right = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl; subst hr
    exact ⟨s, tag, by simpa using reachLe_refl s, fun _ _ => rfl, he, htag, rfl, by simp, by simp⟩
  | succ m ih =>
    intro left right s tag hm hnodup henot he htag hbal
    cases left with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at hbal
      refine ⟨s, tag, reachLe_mono (Nat.zero_le _) (reachLe_refl s), fun _ _ => rfl, he, htag, rfl, by simp, ?_⟩
      intro j hj p hp
      have hcnt0 : (tag j).countP (fun q => q.2 == false) = 0 := by
        have hmem : (tag j).countP (fun q => q.2 == false) ∈ right.map (fun j => (tag j).countP (fun q => q.2 == false)) :=
          List.mem_map_of_mem hj
        have hle := List.le_sum_of_mem hmem
        omega
      have hfalse := List.countP_eq_zero.mp hcnt0 p hp
      cases hp2 : p.2 <;> simp [hp2] at hfalse ⊢
    | cons a ls =>
      cases right with
      | nil =>
        simp only [List.map_nil, List.sum_nil] at hbal
        refine ⟨s, tag, reachLe_mono (Nat.zero_le _) (reachLe_refl s), fun _ _ => rfl, he, htag, rfl, ?_, by simp⟩
        intro i hi p hp
        have hcnt0 : (tag i).countP (fun q => q.2 == true) = 0 := by
          have hmem : (tag i).countP (fun q => q.2 == true) ∈ (a :: ls).map (fun i => (tag i).countP (fun q => q.2 == true)) :=
            List.mem_map_of_mem hi
          have hle := List.le_sum_of_mem hmem
          omega
        have hfalse := List.countP_eq_zero.mp hcnt0 p hp
        cases hp2 : p.2 <;> simp [hp2] at hfalse ⊢
      | cons b rs =>
        have ha_mem : a ∈ (a :: ls) ++ (b :: rs) := by simp
        have hb_mem : b ∈ (a :: ls) ++ (b :: rs) := by simp
        have hea : e ≠ a := fun h => henot (h ▸ ha_mem)
        have heb : e ≠ b := fun h => henot (h ▸ hb_mem)
        have hab : a ≠ b := by
          rw [List.nodup_append] at hnodup
          exact fun h => hnodup.2.2 a List.mem_cons_self b List.mem_cons_self h
        have ha_len : (s a).length = n + 1 := by
          have := (htag a ha_mem).1; rw [← this, List.length_map]; exact (htag a ha_mem).2
        have hb_len : (s b).length = n + 1 := by
          have := (htag b hb_mem).1; rw [← this, List.length_map]; exact (htag b hb_mem).2
        set wa := (tag a).countP (fun p => p.2 == true)
        set wb := (tag b).countP (fun p => p.2 == false)
        set r := min wa wb
        obtain ⟨ma, hma_len, hma_cnt, hma_ok⟩ :=
          exists_submask (fun p : Fin (n + 1) × Bool => p.2 == true) (tag a) r (min_le_left _ _)
        obtain ⟨mb, hmb_len, hmb_cnt, hmb_ok⟩ :=
          exists_submask (fun p : Fin (n + 1) × Bool => p.2 == false) (tag b) r (min_le_right _ _)
        have hma_n : ma.length = n + 1 := by rw [hma_len, (htag a ha_mem).2]
        have hmb_n : mb.length = n + 1 := by rw [hmb_len, (htag b hb_mem).2]
        have hex := exchange_two_idxs hea heb hab he ha_len hb_len ma mb hma_n hmb_n (by omega)
        set s1 := Function.update (Function.update s a
          (filterMask (s a) ma false ++ (filterMask (s b) mb true).reverse))
          b (filterMask (s b) mb false ++ filterMask (s a) ma true)
        set ta1 := filterMask (tag a) ma false ++ (filterMask (tag b) mb true).reverse
        set tb1 := filterMask (tag b) mb false ++ filterMask (tag a) ma true
        set tag1 := Function.update (Function.update tag a ta1) b tb1
        have hta1_fst : ta1.map Prod.fst = s1 a := by
          simp only [s1, ta1, Function.update_of_ne hab, Function.update_self, List.map_append,
                     List.map_reverse, ← filterMask_map, (htag a ha_mem).1, (htag b hb_mem).1]
        have htb1_fst : tb1.map Prod.fst = s1 b := by
          simp only [s1, tb1, Function.update_self, List.map_append, ← filterMask_map,
                     (htag a ha_mem).1, (htag b hb_mem).1]
        have hta1_len : ta1.length = n + 1 := by
          have h1 := filterMask_length_add (tag a) ma hma_len.symm
          have h2 := filterMask_length_eq_count (tag a) ma true hma_len.symm
          have h3 := filterMask_length_eq_count (tag b) mb true hmb_len.symm
          simp only [ta1, List.length_append, List.length_reverse]
          have := (htag a ha_mem).2
          omega
        have htb1_len : tb1.length = n + 1 := by
          have h1 := filterMask_length_add (tag b) mb hmb_len.symm
          have h2 := filterMask_length_eq_count (tag a) ma true hma_len.symm
          have h3 := filterMask_length_eq_count (tag b) mb true hmb_len.symm
          simp only [tb1, List.length_append]
          have := (htag b hb_mem).2
          omega
        have htag1_ok : ∀ i ∈ (a :: ls) ++ (b :: rs), (tag1 i).map Prod.fst = s1 i ∧ (tag1 i).length = n + 1 := by
          intro i hi
          by_cases hib : i = b
          · subst hib; simp [tag1, htb1_fst, htb1_len]
          · by_cases hia : i = a
            · subst hia; simp [tag1, hab, hta1_fst, hta1_len]
            · simp [tag1, s1, hib, hia, htag i hi]
        have hperm_ab : (ta1 ++ tb1).Perm (tag a ++ tag b) := by
          have hp1 : (filterMask (tag a) ma false ++ filterMask (tag a) ma true).Perm (tag a) :=
            filterMask_perm_append (tag a) ma hma_len.symm
          have hp2 : (filterMask (tag b) mb false ++ filterMask (tag b) mb true).Perm (tag b) :=
            filterMask_perm_append (tag b) mb hmb_len.symm
          have hrev : (filterMask (tag b) mb true).reverse.Perm (filterMask (tag b) mb true) :=
            List.reverse_perm _
          rw [← Multiset.coe_eq_coe] at hp1 hp2 hrev ⊢
          simp only [ta1, tb1, ← Multiset.coe_add] at hp1 hp2 ⊢
          rw [hrev]
          calc
            Multiset.ofList (filterMask (tag a) ma false) + Multiset.ofList (filterMask (tag b) mb true) +
                (Multiset.ofList (filterMask (tag b) mb false) + Multiset.ofList (filterMask (tag a) ma true))
              = (Multiset.ofList (filterMask (tag a) ma false) + Multiset.ofList (filterMask (tag a) ma true)) +
                (Multiset.ofList (filterMask (tag b) mb false) + Multiset.ofList (filterMask (tag b) mb true)) := by ac_rfl
            _ = Multiset.ofList (tag a) + Multiset.ofList (tag b) := by rw [hp1, hp2]
        have hta1_cnt : ta1.countP (fun p => p.2 == true) = wa - r := by
          have h1 : (filterMask (tag b) mb true).reverse.countP (fun p => p.2 == true) = 0 := by
            rw [List.countP_reverse, List.countP_eq_zero]
            intro p hp
            have := hmb_ok p hp
            cases hp2 : p.2 <;> simp [hp2] at this ⊢
          have h2 : (filterMask (tag a) ma true).countP (fun p => p.2 == true) = r := by
            rw [List.countP_eq_length.mpr hma_ok, filterMask_length_eq_count _ _ _ hma_len.symm, hma_cnt]
          have h3 : (filterMask (tag a) ma false).countP (fun p => p.2 == true) +
              (filterMask (tag a) ma true).countP (fun p => p.2 == true) = wa := by
            rw [← List.countP_append]
            exact (filterMask_perm_append (tag a) ma hma_len.symm).countP_eq _
          simp only [ta1, List.countP_append, h1, add_zero]
          omega
        have htb1_cnt : tb1.countP (fun p => p.2 == false) = wb - r := by
          have h1 : (filterMask (tag a) ma true).countP (fun p => p.2 == false) = 0 := by
            rw [List.countP_eq_zero]
            intro p hp
            have := hma_ok p hp
            cases hp2 : p.2 <;> simp [hp2] at this ⊢
          have h2 : (filterMask (tag b) mb true).countP (fun p => p.2 == false) = r := by
            rw [List.countP_eq_length.mpr hmb_ok, filterMask_length_eq_count _ _ _ hmb_len.symm, hmb_cnt]
          have h3 : (filterMask (tag b) mb false).countP (fun p => p.2 == false) +
              (filterMask (tag b) mb true).countP (fun p => p.2 == false) = wb := by
            rw [← List.countP_append]
            exact (filterMask_perm_append (tag b) mb hmb_len.symm).countP_eq _
          simp only [tb1, List.countP_append, h1, add_zero]
          omega
        have hs1e : s1 e = [] := by simp [s1, hea, heb, he]
        have ha_not_ls : a ∉ ls := (List.nodup_cons.mp (List.nodup_append.mp hnodup).1).1
        have ha_not_rs : a ∉ rs := fun h =>
          (List.nodup_append.mp hnodup).2.2 a List.mem_cons_self a (List.mem_cons_of_mem b h) rfl
        have hb_not_ls : b ∉ ls := fun h =>
          (List.nodup_append.mp hnodup).2.2 b (List.mem_cons_of_mem a h) b List.mem_cons_self rfl
        have hb_not_rs : b ∉ rs := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
        have hflat1 : (((a :: ls) ++ (b :: rs)).flatMap tag1 : List _).Perm
            (((a :: ls) ++ (b :: rs)).flatMap tag) := by
          have hls_eq : ls.flatMap tag1 = ls.flatMap tag :=
            List.flatMap_congr fun i hi => by
              simp [tag1, show i ≠ b from fun h => hb_not_ls (h ▸ hi),
                    show i ≠ a from fun h => ha_not_ls (h ▸ hi)]
          have hrs_eq : rs.flatMap tag1 = rs.flatMap tag :=
            List.flatMap_congr fun j hj => by
              simp [tag1, show j ≠ b from fun h => hb_not_rs (h ▸ hj),
                    show j ≠ a from fun h => ha_not_rs (h ▸ hj)]
          simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hls_eq, hrs_eq]
          have hta : tag1 a = ta1 := by simp [tag1, hab]
          have htb : tag1 b = tb1 := by simp [tag1]
          rw [hta, htb]
          rw [← Multiset.coe_eq_coe] at hperm_ab ⊢
          simp only [← Multiset.coe_add] at hperm_ab ⊢
          calc
            Multiset.ofList ta1 + (Multiset.ofList (ls.flatMap tag) + (Multiset.ofList tb1 + Multiset.ofList (rs.flatMap tag)))
              = (Multiset.ofList ta1 + Multiset.ofList tb1) + (Multiset.ofList (ls.flatMap tag) + Multiset.ofList (rs.flatMap tag)) := by ac_rfl
            _ = (Multiset.ofList (tag a) + Multiset.ofList (tag b)) + (Multiset.ofList (ls.flatMap tag) + Multiset.ofList (rs.flatMap tag)) := by rw [hperm_ab]
            _ = Multiset.ofList (tag a) + (Multiset.ofList (ls.flatMap tag) + (Multiset.ofList (tag b) + Multiset.ofList (rs.flatMap tag))) := by ac_rfl
        by_cases hcmp : wa ≤ wb
        · have hr_eq : r = wa := min_eq_left hcmp
          have hwa0 : ta1.countP (fun p => p.2 == true) = 0 := by omega
          have hbal1 : (ls.map (fun i => (tag1 i).countP (fun p => p.2 == true))).sum =
              ((b :: rs).map (fun j => (tag1 j).countP (fun p => p.2 == false))).sum := by
            have hls_m : ls.map (fun i => (tag1 i).countP (fun p => p.2 == true)) =
                ls.map (fun i => (tag i).countP (fun p => p.2 == true)) :=
              List.map_congr_left fun i hi => by
                simp [tag1, show i ≠ b from fun h => hb_not_ls (h ▸ hi),
                      show i ≠ a from fun h => ha_not_ls (h ▸ hi)]
            have hrs_m : rs.map (fun j => (tag1 j).countP (fun p => p.2 == false)) =
                rs.map (fun j => (tag j).countP (fun p => p.2 == false)) :=
              List.map_congr_left fun j hj => by
                simp [tag1, show j ≠ b from fun h => hb_not_rs (h ▸ hj),
                      show j ≠ a from fun h => ha_not_rs (h ▸ hj)]
            simp only [List.map_cons, List.sum_cons] at hbal ⊢
            rw [hls_m, hrs_m, show tag1 b = tb1 by simp [tag1], htb1_cnt]
            omega
          have hnodup' : (ls ++ (b :: rs)).Nodup := (List.nodup_cons.mp hnodup).2
          have henot' : e ∉ ls ++ (b :: rs) := fun h => henot (List.mem_cons_of_mem a h)
          obtain ⟨s', tag', hr', hfix', he', htag', hflat', hL', hR'⟩ :=
            ih ls (b :: rs) s1 tag1 (by simp at hm ⊢; omega) hnodup' henot' hs1e
              (fun i hi => htag1_ok i (List.mem_cons_of_mem a hi)) hbal1
          have ha_not' : a ∉ ls ++ (b :: rs) := by simp [ha_not_ls, hab, ha_not_rs]
          set tag'' := Function.update tag' a ta1
          refine ⟨s', tag'', ?_, ?_, he', ?_, ?_, ?_, ?_⟩
          · have htot := reachLe_trans hex hr'
            have hmul : 11 * (n + 1) + 11 * m * (n + 1) = 11 * (m + 1) * (n + 1) := by ring
            rwa [hmul] at htot
          · intro k hk
            have hk1 : k ∉ ls ++ (b :: rs) := fun h => hk (List.mem_cons_of_mem a h)
            have hka : k ≠ a := fun h => hk (by simp [h])
            have hkb : k ≠ b := fun h => hk (by simp [h])
            rw [hfix' k hk1]
            simp [s1, hka, hkb]
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hi'
            · simp only [tag'', Function.update_self, hfix' i ha_not']
              exact ⟨hta1_fst, hta1_len⟩
            · have hia : i ≠ a := fun h => ha_not' (h ▸ hi')
              simp only [tag'', Function.update_of_ne hia]
              exact htag' i hi'
          · have hsub_eq : (ls ++ (b :: rs)).flatMap tag'' = (ls ++ (b :: rs)).flatMap tag' :=
              List.flatMap_congr fun i hi => by
                simp [tag'', show i ≠ a from fun h => ha_not' (h ▸ hi)]
            simp only [List.cons_append, List.flatMap_cons, hsub_eq]
            have hta_eq : tag'' a = ta1 := by simp [tag'']
            rw [hta_eq]
            have h1 : Multiset.ofList (ta1 ++ (ls ++ (b :: rs)).flatMap tag') =
                Multiset.ofList (ta1 ++ (ls ++ (b :: rs)).flatMap tag1) := by
              rw [Multiset.coe_eq_coe] at hflat' ⊢
              exact List.Perm.append_left ta1 hflat'
            rw [h1]
            have hta1_eq : tag1 a = ta1 := by simp [tag1, hab]
            rw [← hta1_eq]
            exact Multiset.coe_eq_coe.mpr hflat1
          · intro i hi p hp
            rcases List.mem_cons.mp hi with rfl | hi'
            · simp only [tag'', Function.update_self] at hp
              have h0 := List.countP_eq_zero.mp hwa0 p hp
              cases hp2 : p.2 <;> simp [hp2] at h0 ⊢
            · have hia : i ≠ a := fun h => ha_not_ls (h ▸ hi')
              simp only [tag'', Function.update_of_ne hia] at hp
              exact hL' i hi' p hp
          · intro j hj p hp
            have hja : j ≠ a := fun h => ha_not' (List.mem_append_right ls (h ▸ hj))
            simp only [tag'', Function.update_of_ne hja] at hp
            exact hR' j hj p hp
        · have hr_eq : r = wb := min_eq_right (by omega)
          have hwb0 : tb1.countP (fun p => p.2 == false) = 0 := by omega
          have hbal1 : ((a :: ls).map (fun i => (tag1 i).countP (fun p => p.2 == true))).sum =
              (rs.map (fun j => (tag1 j).countP (fun p => p.2 == false))).sum := by
            have hls_m : ls.map (fun i => (tag1 i).countP (fun p => p.2 == true)) =
                ls.map (fun i => (tag i).countP (fun p => p.2 == true)) :=
              List.map_congr_left fun i hi => by
                simp [tag1, show i ≠ b from fun h => hb_not_ls (h ▸ hi),
                      show i ≠ a from fun h => ha_not_ls (h ▸ hi)]
            have hrs_m : rs.map (fun j => (tag1 j).countP (fun p => p.2 == false)) =
                rs.map (fun j => (tag j).countP (fun p => p.2 == false)) :=
              List.map_congr_left fun j hj => by
                simp [tag1, show j ≠ b from fun h => hb_not_rs (h ▸ hj),
                      show j ≠ a from fun h => ha_not_rs (h ▸ hj)]
            simp only [List.map_cons, List.sum_cons] at hbal ⊢
            rw [hls_m, hrs_m, show tag1 a = ta1 by simp [tag1, hab], hta1_cnt]
            omega
          have hnodup' : ((a :: ls) ++ rs).Nodup := by
            rw [List.nodup_append] at hnodup ⊢
            refine ⟨hnodup.1, (List.nodup_cons.mp hnodup.2.1).2, fun x hx y hy =>
              hnodup.2.2 x hx y (List.mem_cons_of_mem b hy)⟩
          have henot' : e ∉ (a :: ls) ++ rs := by
            intro h; apply henot
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem b h2)
          have hsub_mem : ∀ i ∈ (a :: ls) ++ rs, i ∈ (a :: ls) ++ (b :: rs) := by
            intro i hi
            rcases List.mem_append.mp hi with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem b h2)
          obtain ⟨s', tag', hr', hfix', he', htag', hflat', hL', hR'⟩ :=
            ih (a :: ls) rs s1 tag1 (by simp at hm ⊢; omega) hnodup' henot' hs1e
              (fun i hi => htag1_ok i (hsub_mem i hi)) hbal1
          have hb_not' : b ∉ (a :: ls) ++ rs := by simp [hab.symm, hb_not_ls, hb_not_rs]
          set tag'' := Function.update tag' b tb1
          refine ⟨s', tag'', ?_, ?_, he', ?_, ?_, ?_, ?_⟩
          · have htot := reachLe_trans hex hr'
            have hmul : 11 * (n + 1) + 11 * m * (n + 1) = 11 * (m + 1) * (n + 1) := by ring
            rwa [hmul] at htot
          · intro k hk
            have hk1 : k ∉ (a :: ls) ++ rs := fun h => hk (hsub_mem k h)
            have hka : k ≠ a := fun h => hk (by simp [h])
            have hkb : k ≠ b := fun h => hk (by simp [h])
            rw [hfix' k hk1]
            simp [s1, hka, hkb]
          · intro i hi
            by_cases hib : i = b
            · subst hib
              simp only [tag'', Function.update_self, hfix' i hb_not']
              exact ⟨htb1_fst, htb1_len⟩
            · have hi' : i ∈ (a :: ls) ++ rs := by
                rcases List.mem_append.mp hi with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact absurd rfl hib
                  · exact List.mem_append_right _ h3
              simp only [tag'', Function.update_of_ne hib]
              exact htag' i hi'
          · have hsub_eq1 : (a :: ls).flatMap tag'' = (a :: ls).flatMap tag' :=
              List.flatMap_congr fun i hi => by
                simp [tag'', show i ≠ b from fun h => hb_not' (List.mem_append_left rs (h ▸ hi))]
            have hsub_eq2 : rs.flatMap tag'' = rs.flatMap tag' :=
              List.flatMap_congr fun j hj => by
                simp [tag'', show j ≠ b from fun h => hb_not_rs (h ▸ hj)]
            have htb_eq : tag'' b = tb1 := by simp [tag'']
            have htb1_eq : tag1 b = tb1 := by simp [tag1]
            have hf1 := Multiset.coe_eq_coe.mpr hflat1
            rw [← hf1]
            simp only [List.flatMap_append, List.flatMap_cons, hsub_eq1, hsub_eq2, htb_eq, htb1_eq, ← Multiset.coe_add] at hflat' ⊢
            calc
              Multiset.ofList (tag' a) + Multiset.ofList (ls.flatMap tag') + (Multiset.ofList tb1 + Multiset.ofList (rs.flatMap tag'))
                = Multiset.ofList tb1 + (Multiset.ofList (tag' a) + Multiset.ofList (ls.flatMap tag') + Multiset.ofList (rs.flatMap tag')) := by ac_rfl
              _ = Multiset.ofList tb1 + (Multiset.ofList (tag1 a) + Multiset.ofList (ls.flatMap tag1) + Multiset.ofList (rs.flatMap tag1)) := by rw [hflat']
              _ = Multiset.ofList (tag1 a) + Multiset.ofList (ls.flatMap tag1) + (Multiset.ofList tb1 + Multiset.ofList (rs.flatMap tag1)) := by ac_rfl
          · intro i hi p hp
            have hib : i ≠ b := fun h => hb_not' (List.mem_append_left rs (h ▸ hi))
            simp only [tag'', Function.update_of_ne hib] at hp
            exact hL' i hi p hp
          · intro j hj p hp
            rcases List.mem_cons.mp hj with rfl | hj'
            · simp only [tag'', Function.update_self] at hp
              have h0 := List.countP_eq_zero.mp hwb0 p hp
              cases hp2 : p.2 <;> simp [hp2] at h0 ⊢
            · have hjb : j ≠ b := fun h => hb_not_rs (h ▸ hj')
              simp only [tag'', Function.update_of_ne hjb] at hp
              exact hR' j hj' p hp

lemma route_idxs {n : ℕ} {e : Fin (n + 1)} :
    ∀ (b : ℕ) (w : Fin (n + 1)), e ≠ w →
      ∀ (idxs : List (Fin (n + 1))) (s : Config n) (tgt : Fin (n + 1) → List (Fin (n + 1))),
      idxs.length ≤ 2 ^ b →
      idxs.Nodup →
      e ∉ idxs →
      (idxs.length = 1 → w ∉ idxs) →
      s e = [] →
      (s w).length = n + 1 →
      (∀ i ∈ idxs, (s i).length = n + 1 ∧ (tgt i).length = n + 1) →
      Multiset.ofList (idxs.flatMap s) = Multiset.ofList (idxs.flatMap tgt) →
      ∃ s',
        ReachLe n ((11 * b + 4 * bitLen (n + 1)) * idxs.length * (n + 1)) s s' ∧
        (∀ i ∈ idxs, s' i = tgt i) ∧
        (∀ k, k ∉ idxs → s' k = s k) := by
  intro b
  induction b with
  | zero =>
    intro w hew idxs s tgt hlen _ henot hw_not he hw hlens hms
    cases idxs with
    | nil =>
      exact ⟨s, reachLe_mono (Nat.zero_le _) (reachLe_refl s), by simp, fun _ _ => rfl⟩
    | cons a rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, pow_zero] at hlen; omega)
      subst hrest
      have hea : e ≠ a := fun h => henot (by simp [h])
      have haw : a ≠ w := fun h => hw_not rfl (by simp [h])
      have hperm : (tgt a).Perm (s a) := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Multiset.coe_eq_coe] at hms
        exact hms.symm
      have hr := sort_one_stack hea hew haw he (hlens a List.mem_cons_self).1 hw (tgt a) hperm
      refine ⟨Function.update s a (tgt a), ?_, ?_, ?_⟩
      · refine reachLe_mono ?_ hr
        simp only [List.length_singleton, mul_zero, zero_add, mul_one]
        exact le_of_eq (by ring)
      · intro i hi; simp at hi; subst hi; simp
      · intro k hk; simp at hk; simp [hk]
  | succ b ih =>
    intro w hew idxs s tgt hlen hnodup henot hw_not he hw hlens hms
    by_cases h1 : idxs.length ≤ 1
    · obtain ⟨s', hr', htg', hfix'⟩ :=
        ih w hew idxs s tgt (by omega) hnodup henot hw_not he hw hlens hms
      refine ⟨s', reachLe_mono ?_ hr', htg', hfix'⟩
      have : 11 * b + 4 * bitLen (n + 1) ≤ 11 * (b + 1) + 4 * bitLen (n + 1) := by omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    · set m := idxs.length
      set left := idxs.take (m / 2)
      set right := idxs.drop (m / 2)
      have hsplit : left ++ right = idxs := List.take_append_drop (m / 2) idxs
      have hl_len : left.length = m / 2 := by simp [left, m]; omega
      have hr_len : right.length = m - m / 2 := by simp [right, m]
      have hl_pos : 0 < left.length := by omega
      have hr_pos : 0 < right.length := by omega
      have hnodup_lr : (left ++ right).Nodup := hsplit.symm ▸ hnodup
      have henot_lr : e ∉ left ++ right := hsplit.symm ▸ henot
      set M_L : Multiset (Fin (n + 1)) := Multiset.ofList (left.flatMap tgt)
      set M_R : Multiset (Fin (n + 1)) := Multiset.ofList (right.flatMap tgt)
      have hms_add : ((idxs.flatMap s : List _) : Multiset _) = M_L + M_R := by
        rw [hms, ← hsplit, List.flatMap_append]
        rfl
      obtain ⟨Mflat, hMflat_len, hMflat_L, hMflat_R⟩ :=
        exists_mask_of_multiset_add (idxs.flatMap s) M_L M_R hms_add
      have hflat_len : (idxs.flatMap s).length = m * (n + 1) := by
        have : ∀ l : List (Fin (n + 1)), (∀ i ∈ l, (s i).length = n + 1) →
            (l.flatMap s).length = l.length * (n + 1) := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
                       hl x List.mem_cons_self, ihx (fun y hy => hl y (List.mem_cons_of_mem x hy))]
            ring
        exact this idxs (fun i hi => (hlens i hi).1)
      set zipped := (idxs.flatMap s).zip Mflat
      have hzip_len : zipped.length = m * (n + 1) := by simp [zipped, hflat_len, hMflat_len]
      have hchunk : ∀ (l : List (Fin (n + 1))) (Z : List (Fin (n + 1) × Bool)),
          l.Nodup → (∀ i ∈ l, (s i).length = n + 1) →
          Z.map Prod.fst = l.flatMap s →
          ∃ tag : Fin (n + 1) → List (Fin (n + 1) × Bool),
            (∀ i ∈ l, (tag i).map Prod.fst = s i ∧ (tag i).length = n + 1) ∧
            l.flatMap tag = Z := by
        intro l
        induction l with
        | nil =>
          intro Z _ _ hZ
          have : Z = [] := List.map_eq_nil_iff.mp hZ
          exact ⟨fun _ => [], by simp, by simp [this]⟩
        | cons x xs ihx =>
          intro Z hnd hl hZ
          set Z1 := Z.take (n + 1)
          set Z2 := Z.drop (n + 1)
          have hZ1_fst : Z1.map Prod.fst = s x := by
            have := congrArg (List.take (n + 1)) hZ
            rw [← List.map_take, List.flatMap_cons, List.take_left' (hl x List.mem_cons_self)] at this
            exact this
          have hZ2_fst : Z2.map Prod.fst = xs.flatMap s := by
            have := congrArg (List.drop (n + 1)) hZ
            rw [← List.map_drop, List.flatMap_cons, List.drop_left' (hl x List.mem_cons_self)] at this
            exact this
          have hZ1_len : Z1.length = n + 1 := by
            have := congrArg List.length hZ1_fst
            rw [List.length_map, hl x List.mem_cons_self] at this
            exact this
          obtain ⟨tag2, htag2_ok, htag2_flat⟩ :=
            ihx Z2 (List.nodup_cons.mp hnd).2 (fun y hy => hl y (List.mem_cons_of_mem x hy)) hZ2_fst
          refine ⟨Function.update tag2 x Z1, ?_, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hi'
            · simp [hZ1_fst, hZ1_len]
            · have hix : i ≠ x := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi')
              simp [hix, htag2_ok i hi']
          · have hxs_eq : xs.flatMap (Function.update tag2 x Z1) = xs.flatMap tag2 :=
              List.flatMap_congr fun y hy => by
                simp [show y ≠ x from fun h => (List.nodup_cons.mp hnd).1 (h ▸ hy)]
            rw [List.flatMap_cons, Function.update_self, hxs_eq, htag2_flat]
            exact List.take_append_drop (n + 1) Z
      have hzip_fst : zipped.map Prod.fst = idxs.flatMap s :=
        List.map_fst_zip (by omega)
      obtain ⟨tag, htag_ok, htag_flat⟩ :=
        hchunk idxs zipped hnodup (fun i hi => (hlens i hi).1) hzip_fst
      have htag_ok_lr : ∀ i ∈ left ++ right, (tag i).map Prod.fst = s i ∧ (tag i).length = n + 1 :=
        hsplit.symm ▸ htag_ok
      have hcnt_false_all : (zipped.countP (fun p => p.2 == false)) = left.length * (n + 1) := by
        have h1 : ∀ (L : List (Fin (n + 1))) (M : List Bool), L.length = M.length →
            (L.zip M).countP (fun p => p.2 == false) = (filterMask L M false).length := by
          intro L M hLM
          induction L generalizing M with
          | nil => cases M <;> simp [filterMask] at hLM ⊢
          | cons x xs ihL =>
            cases M with
            | nil => simp at hLM
            | cons b bs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hLM
              cases b <;> simp only [List.zip_cons_cons, List.countP_cons,
                filterMask, Bool.true_eq_false, beq_self_eq_true, beq_iff_eq,
                ↓reduceIte, ihL bs hLM] <;> simp
        rw [h1 _ _ hMflat_len.symm]
        have hcard := congrArg Multiset.card hMflat_L
        simp only [Multiset.coe_card] at hcard
        rw [hcard]
        have : ∀ l : List (Fin (n + 1)), (∀ i ∈ l, (tgt i).length = n + 1) →
            (l.flatMap tgt).length = l.length * (n + 1) := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
                       hl x List.mem_cons_self, ihx (fun y hy => hl y (List.mem_cons_of_mem x hy))]
            ring
        exact this left (fun i hi => (hlens i (hsplit ▸ List.mem_append_left right hi)).2)
      have hbal : (left.map (fun i => (tag i).countP (fun p => p.2 == true))).sum =
          (right.map (fun j => (tag j).countP (fun p => p.2 == false))).sum := by
        have hsum_flat : ∀ (l : List (Fin (n + 1))) (p : Fin (n + 1) × Bool → Bool),
            (l.flatMap tag).countP p = (l.map (fun i => (tag i).countP p)).sum := by
          intro l p
          induction l with
          | nil => simp
          | cons x xs ihx => simp [List.flatMap_cons, List.countP_append, ihx]
        have htot : (left.map (fun i => (tag i).countP (fun p => p.2 == false))).sum +
            (right.map (fun j => (tag j).countP (fun p => p.2 == false))).sum =
            left.length * (n + 1) := by
          rw [← hsum_flat left, ← hsum_flat right, ← List.countP_append, ← List.flatMap_append,
              hsplit, htag_flat, hcnt_false_all]
        have hleft_tot : (left.map (fun i => (tag i).countP (fun p => p.2 == false))).sum +
            (left.map (fun i => (tag i).countP (fun p => p.2 == true))).sum =
            left.length * (n + 1) := by
          have : ∀ l : List (Fin (n + 1)), (∀ i ∈ l, (tag i).length = n + 1) →
              (l.map (fun i => (tag i).countP (fun p => p.2 == false))).sum +
              (l.map (fun i => (tag i).countP (fun p => p.2 == true))).sum =
              l.length * (n + 1) := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              have hlen_x : (tag x).countP (fun p => p.2 == false) +
                  (tag x).countP (fun p => p.2 == true) = (tag x).length := by
                have : ∀ L : List (Fin (n + 1) × Bool),
                    L.countP (fun p => p.2 == false) + L.countP (fun p => p.2 == true) = L.length := by
                  intro L; induction L with
                  | nil => rfl
                  | cons y ys ihy => cases hy : y.2 <;> simp only [List.countP_cons, List.length_cons, hy, beq_self_eq_true, Bool.false_eq_true, Bool.true_eq_false, beq_iff_eq, ↓reduceIte] <;> omega
                exact this (tag x)
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have h1 := hl x List.mem_cons_self
              have h2 := ihx (fun y hy => hl y (List.mem_cons_of_mem x hy))
              rw [Nat.succ_mul]; omega
          exact this left (fun i hi => (htag_ok_lr i (List.mem_append_left right hi)).2)
        omega
      obtain ⟨s1, tag1, hr1, hfix1, hs1e, htag1_ok, hflat1, hL1, hR1⟩ :=
        split_by_tags m left right s tag (by omega) hnodup_lr henot_lr he htag_ok_lr hbal
      have hzip_f : ((zipped.filter (fun p => p.2 == false)).map Prod.fst : Multiset _) = M_L := by
        have h1 : ∀ (L : List (Fin (n + 1))) (M : List Bool), L.length = M.length →
            ((L.zip M).filter (fun p => p.2 == false)).map Prod.fst = filterMask L M false := by
          intro L M hLM
          induction L generalizing M with
          | nil => cases M <;> simp [filterMask] at hLM ⊢
          | cons x xs ihL =>
            cases M with
            | nil => simp at hLM
            | cons b bs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hLM
              cases b <;> simp only [List.zip_cons_cons, List.filter_cons, List.map_cons,
                filterMask, Bool.true_eq_false, beq_self_eq_true, beq_iff_eq,
                ↓reduceIte, ihL bs hLM]
        rw [h1 _ _ hMflat_len.symm, hMflat_L]
      have hzip_t : ((zipped.filter (fun p => p.2 == true)).map Prod.fst : Multiset _) = M_R := by
        have h1 : ∀ (L : List (Fin (n + 1))) (M : List Bool), L.length = M.length →
            ((L.zip M).filter (fun p => p.2 == true)).map Prod.fst = filterMask L M true := by
          intro L M hLM
          induction L generalizing M with
          | nil => cases M <;> simp [filterMask] at hLM ⊢
          | cons x xs ihL =>
            cases M with
            | nil => simp at hLM
            | cons b bs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hLM
              cases b <;> simp only [List.zip_cons_cons, List.filter_cons, List.map_cons,
                filterMask, Bool.false_eq_true, beq_self_eq_true, beq_iff_eq,
                ↓reduceIte, ihL bs hLM]
        rw [h1 _ _ hMflat_len.symm, hMflat_R]
      have hms_L1 : Multiset.ofList (left.flatMap s1) = M_L := by
        have h1 : left.flatMap s1 = (left.flatMap tag1).map Prod.fst := by
          rw [List.map_flatMap]
          exact List.flatMap_congr fun i hi => (htag1_ok i (List.mem_append_left right hi)).1.symm
        have h2 : ((left ++ right).flatMap tag1).filter (fun p => p.2 == false) = left.flatMap tag1 := by
          rw [List.flatMap_append, List.filter_append]
          have hfL : (left.flatMap tag1).filter (fun p => p.2 == false) = left.flatMap tag1 :=
            List.filter_eq_self.mpr fun p hp => by
              rw [List.mem_flatMap] at hp
              obtain ⟨i, hi, hp⟩ := hp
              simp [hL1 i hi p hp]
          have hfR : (right.flatMap tag1).filter (fun p => p.2 == false) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              rw [List.mem_flatMap] at hp
              obtain ⟨j, hj, hp⟩ := hp
              simp [hR1 j hj p hp]
          rw [hfL, hfR, List.append_nil]
        rw [h1, ← h2]
        have hp : ((left ++ right).flatMap tag1).Perm zipped := by
          rw [← htag_flat, ← hsplit]
          exact Multiset.coe_eq_coe.mp hflat1
        have hp_f := (hp.filter (fun p => p.2 == false)).map Prod.fst
        rw [Multiset.coe_eq_coe.mpr hp_f, hzip_f]
      have hms_R1 : Multiset.ofList (right.flatMap s1) = M_R := by
        have h1 : right.flatMap s1 = (right.flatMap tag1).map Prod.fst := by
          rw [List.map_flatMap]
          exact List.flatMap_congr fun j hj => (htag1_ok j (List.mem_append_right left hj)).1.symm
        have h2 : ((left ++ right).flatMap tag1).filter (fun p => p.2 == true) = right.flatMap tag1 := by
          rw [List.flatMap_append, List.filter_append]
          have hfL : (left.flatMap tag1).filter (fun p => p.2 == true) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              rw [List.mem_flatMap] at hp
              obtain ⟨i, hi, hp⟩ := hp
              simp [hL1 i hi p hp]
          have hfR : (right.flatMap tag1).filter (fun p => p.2 == true) = right.flatMap tag1 :=
            List.filter_eq_self.mpr fun p hp => by
              rw [List.mem_flatMap] at hp
              obtain ⟨j, hj, hp⟩ := hp
              simp [hR1 j hj p hp]
          rw [hfL, hfR, List.nil_append]
        rw [h1, ← h2]
        have hp : ((left ++ right).flatMap tag1).Perm zipped := by
          rw [← htag_flat, ← hsplit]
          exact Multiset.coe_eq_coe.mp hflat1
        have hp_t := (hp.filter (fun p => p.2 == true)).map Prod.fst
        rw [Multiset.coe_eq_coe.mpr hp_t, hzip_t]
      obtain ⟨wL, hwL_mem⟩ := List.exists_mem_of_ne_nil right (List.ne_nil_of_length_pos hr_pos)
      obtain ⟨wR, hwR_mem⟩ := List.exists_mem_of_ne_nil left (List.ne_nil_of_length_pos hl_pos)
      have hwL_not_L : wL ∉ left := fun h =>
        (List.nodup_append.mp hnodup_lr).2.2 wL h wL hwL_mem rfl
      have hwR_not_R : wR ∉ right := fun h =>
        (List.nodup_append.mp hnodup_lr).2.2 wR hwR_mem wR h rfl
      have hewL : e ≠ wL := fun h => henot_lr (List.mem_append_right left (h ▸ hwL_mem))
      have hewR : e ≠ wR := fun h => henot_lr (List.mem_append_left right (h ▸ hwR_mem))
      have hs1_lens : ∀ i ∈ left ++ right, (s1 i).length = n + 1 := fun i hi => by
        have := (htag1_ok i hi).1; rw [← this, List.length_map]; exact (htag1_ok i hi).2
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      obtain ⟨s2, hr2, htg2, hfix2⟩ :=
        ih wL hewL left s1 tgt (by omega)
          (List.nodup_append.mp hnodup_lr).1
          (fun h => henot_lr (List.mem_append_left right h))
          (fun _ => hwL_not_L) hs1e
          (hs1_lens wL (List.mem_append_right left hwL_mem))
          (fun i hi => ⟨hs1_lens i (List.mem_append_left right hi),
                        (hlens i (hsplit ▸ List.mem_append_left right hi)).2⟩)
          hms_L1
      have hs2e : s2 e = [] := by rw [hfix2 e (fun h => henot_lr (List.mem_append_left right h)), hs1e]
      have hs2_right : ∀ j ∈ right, s2 j = s1 j := fun j hj =>
        hfix2 j (fun h => (List.nodup_append.mp hnodup_lr).2.2 j h j hj rfl)
      have hs2_wR : (s2 wR).length = n + 1 := by
        rw [htg2 wR hwR_mem]
        exact (hlens wR (hsplit ▸ List.mem_append_left right hwR_mem)).2
      have hms_R2 : ((right.flatMap s2 : List _) : Multiset _) = M_R := by
        rw [List.flatMap_congr hs2_right, hms_R1]
      obtain ⟨s3, hr3, htg3, hfix3⟩ :=
        ih wR hewR right s2 tgt (by omega)
          (List.nodup_append.mp hnodup_lr).2.1
          (fun h => henot_lr (List.mem_append_right left h))
          (fun _ => hwR_not_R) hs2e hs2_wR
          (fun j hj => ⟨by rw [hs2_right j hj]; exact hs1_lens j (List.mem_append_right left hj),
                        (hlens j (hsplit ▸ List.mem_append_right left hj)).2⟩)
          hms_R2
      refine ⟨s3, ?_, ?_, ?_⟩
      · have htot := reachLe_trans (reachLe_trans hr1 hr2) hr3
        refine reachLe_mono ?_ htot
        have hsum_len : left.length + right.length = idxs.length := by omega
        have hcalc : 11 * m * (n + 1) +
            (11 * b + 4 * bitLen (n + 1)) * left.length * (n + 1) +
            (11 * b + 4 * bitLen (n + 1)) * right.length * (n + 1) =
            (11 * (b + 1) + 4 * bitLen (n + 1)) * idxs.length * (n + 1) := by
          have : m = left.length + right.length := by omega
          rw [← hsum_len, this]; ring
        exact le_of_eq hcalc
      · intro i hi
        rw [← hsplit, List.mem_append] at hi
        rcases hi with hL | hR
        · have hi_not_R : i ∉ right := fun h => (List.nodup_append.mp hnodup_lr).2.2 i hL i h rfl
          rw [hfix3 i hi_not_R, htg2 i hL]
        · exact htg3 i hR
      · intro k hk
        have hk_lr : k ∉ left ++ right := hsplit.symm ▸ hk
        rw [hfix3 k (fun h => hk_lr (List.mem_append_right left h)),
            hfix2 k (fun h => hk_lr (List.mem_append_left right h)),
            hfix1 k hk_lr]

-- ============================================================================
-- Corollary: T n upper bound (O(n^2 log n)) and attainability
-- ============================================================================

lemma pop_all_to_zero {n : ℕ} :
    ∀ (l : List (Fin (n + 1))) (s : Config n) (c : Fin (n + 1)),
      l.Nodup → (0 : Fin (n + 1)) ∉ l →
      (∀ i ∈ l, ∃ L, s i = L ++ [c]) →
      (s 0).length + l.length ≤ n + 1 →
      ∃ s', ReachLe n l.length s s' ∧
        s' 0 = s 0 ++ List.replicate l.length c ∧
        (∀ i ∈ l, s' i = (s i).dropLast) ∧
        (∀ k, k ≠ 0 → k ∉ l → s' k = s k) := by
  intro l
  induction l with
  | nil =>
    intro s c _ _ _ _
    exact ⟨s, reachLe_refl s, by simp, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    intro s c hnd h0 hall hlen
    obtain ⟨L, hLa⟩ := hall a List.mem_cons_self
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    have h0lt : (s 0).length < n + 1 := by simp at hlen; omega
    have hm := move_of_append ha0 hLa h0lt
    set s1 := Function.update (Function.update s a L) 0 (s 0 ++ [c])
    have hnot : a ∉ rest := (List.nodup_cons.mp hnd).1
    have h1_rest : ∀ i ∈ rest, s1 i = s i := fun i hi => by
      have hi0 : i ≠ 0 := fun h => h0 (List.mem_cons_of_mem a (h ▸ hi))
      have hia : i ≠ a := fun h => hnot (h ▸ hi)
      simp [s1, hi0, hia]
    obtain ⟨s', hr', h0', hrest', hfix'⟩ :=
      ih s1 c (List.nodup_cons.mp hnd).2 (fun h => h0 (List.mem_cons_of_mem a h))
        (fun i hi => by rw [h1_rest i hi]; exact hall i (List.mem_cons_of_mem a hi))
        (by simp [s1] at hlen ⊢; omega)
    refine ⟨s', ?_, ?_, ?_, ?_⟩
    · have := reachLe_trans (reachLe_single hm) hr'
      rwa [show 1 + rest.length = (a :: rest).length by simp [Nat.add_comm]] at this
    · rw [h0']; simp [s1, List.replicate_succ, List.append_assoc]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [hfix' i ha0 hnot]; simp [s1, ha0, hLa]
      · rw [hrest' i hi', h1_rest i hi']
    · intro k hk0 hk
      have hka : k ≠ a := fun h => hk (by simp [h])
      have hkr : k ∉ rest := fun h => hk (List.mem_cons_of_mem a h)
      rw [hfix' k hk0 hkr]
      simp [s1, hk0, hka]

lemma T_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ t, ReachLe n (16 * n * (n + 1) * bitLen (n + 1)) (init n) t ∧ Goal n t := by
  set idxs : List (Fin (n + 1)) := (List.finRange n).map Fin.succ
  have hst_len : idxs.length = n := by simp [idxs]
  have hst_nd : idxs.Nodup := (List.nodup_finRange n).map (Fin.succ_injective n)
  have h0_not : (0 : Fin (n + 1)) ∉ idxs := by
    simp [idxs]
  set tgt : Fin (n + 1) → List (Fin (n + 1)) := fun i => List.replicate n i ++ [0]
  have hms : Multiset.ofList (idxs.flatMap (init n)) =
      Multiset.ofList (idxs.flatMap tgt) := by
    apply Multiset.ext.mpr
    intro c
    have hcount_init : Multiset.count c (Multiset.ofList (idxs.flatMap (init n))) = n := by
      simp only [Multiset.coe_count, List.count_flatMap]
      change (idxs.map (fun i => List.count c (init n i))).sum = n
      have h1 : idxs.map (fun i => List.count c (init n i)) = List.replicate n 1 := by
        apply List.ext_getElem
        · simp [hst_len]
        · intro k hk1 hk2
          simp only [List.getElem_map, List.getElem_replicate, idxs, List.getElem_finRange]
          simp only [init, Fin.succ_ne_zero, ↓reduceIte]
          rw [(List.nodup_finRange (n + 1)).count, if_pos (List.mem_finRange c)]
      rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
    have hcount_tgt : Multiset.count c (Multiset.ofList (idxs.flatMap tgt)) = n := by
      simp only [Multiset.coe_count, List.count_flatMap]
      change (idxs.map (fun i => List.count c (tgt i))).sum = n
      by_cases hc0 : c = 0
      · subst hc0
        have h1 : idxs.map (fun i => List.count (0 : Fin (n + 1)) (tgt i)) = List.replicate n 1 := by
          apply List.ext_getElem
          · simp [hst_len]
          · intro k hk1 hk2
            simp only [List.getElem_map, List.getElem_replicate, idxs, tgt, List.count_append,
                       List.count_replicate, List.count_singleton, beq_self_eq_true, ↓reduceIte]
            simp
        rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hc0
        have hmem : j.succ ∈ idxs := by simp [idxs]
        have hsum : (idxs.map (fun i => List.count j.succ (tgt i))).sum = n := by
          have h1 : idxs.map (fun i => List.count j.succ (tgt i)) =
              idxs.map (fun i => if i = j.succ then n else 0) := by
            refine List.map_congr_left fun i _ => ?_
            have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp only [tgt, List.count_append, List.count_replicate, List.count_singleton,
                       beq_iff_eq, hne, ↓reduceIte, add_zero]
          rw [h1]
          have h2 : ∀ l : List (Fin (n + 1)), l.Nodup →
              (l.map (fun i => if i = j.succ then n else 0)).sum = if j.succ ∈ l then n else 0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.map_cons, List.sum_cons, List.mem_cons]
              rw [ihx (List.nodup_cons.mp hl).2]
              by_cases hxj : x = j.succ
              · subst hxj; simp [(List.nodup_cons.mp hl).1]
              · simp [hxj, Ne.symm hxj]
          rw [h2 idxs hst_nd, if_pos hmem]
        exact hsum
    rw [hcount_init, hcount_tgt]
  have h1_ne : (0 : Fin (n + 1)) ≠ (1 : Fin (n + 1)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have h1_len : (init n 1).length = n + 1 := by
    simp [init, h1_ne.symm]
  obtain ⟨s1, hr1, htg1, hfix1⟩ :=
    route_idxs (e := 0) (bitLen (n + 1)) 1 h1_ne idxs (init n) tgt
      (by rw [hst_len]; have := lt_two_pow_bitLen (n + 1); omega)
      hst_nd h0_not (by omega)
      (by simp [init]) h1_len
      (fun i hi => by
        have hi0 : i ≠ 0 := fun h => h0_not (h ▸ hi)
        simp [init, tgt, hi0])
      hms
  have hs10 : s1 0 = [] := by rw [hfix1 0 h0_not]; simp [init]
  obtain ⟨s2, hr2, hs20, hs2rest, _⟩ :=
    pop_all_to_zero idxs s1 0 hst_nd h0_not
      (fun i hi => ⟨List.replicate n i, htg1 i hi⟩)
      (by rw [hs10, hst_len]; simp)
  refine ⟨s2, ?_, ?_⟩
  · have htot := reachLe_trans hr1 hr2
    refine reachLe_mono ?_ htot
    rw [hst_len]
    have hbl : 1 ≤ bitLen (n + 1) := by unfold bitLen; omega
    have h1 : n ≤ n * (n + 1) * bitLen (n + 1) := by
      have hpos : 1 ≤ (n + 1) * bitLen (n + 1) := Nat.mul_pos (by omega) hbl
      nlinarith
    have h2 : (11 * bitLen (n + 1) + 4 * bitLen (n + 1)) * n * (n + 1) =
        15 * n * (n + 1) * bitLen (n + 1) := by ring
    have h3 : 16 * n * (n + 1) * bitLen (n + 1) =
        15 * n * (n + 1) * bitLen (n + 1) + n * (n + 1) * bitLen (n + 1) := by ring
    omega
  · refine ⟨Equiv.refl (Fin (n + 1)), fun i => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [hs20, hs10, hst_len]; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      have hj : j.succ ∈ idxs := by simp [idxs]
      rw [hs2rest j.succ hj, htg1 j.succ hj]
      simp [tgt]


-- ============================================================================
-- Section 3: Path representation and augmentation (every stack empties once)
-- ============================================================================

def IsPath (x L : ℕ) (P : ℕ → Config x) : Prop :=
  ∀ t < L, Move x (P t) (P (t + 1))

lemma reachIn_to_path {x L : ℕ} {s t : Config x} (h : ReachIn x L s t) :
    ∃ P : ℕ → Config x, P 0 = s ∧ P L = t ∧ IsPath x L P := by
  induction L generalizing s with
  | zero =>
    change s = t at h
    exact ⟨fun _ => s, rfl, h, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨u, hmv, hrest⟩ := h
    obtain ⟨P', hP0, hPL, hPpath⟩ := ih hrest
    refine ⟨fun k => if k = 0 then s else P' (k - 1), rfl, ?_, ?_⟩
    · simpa using hPL
    · intro k hk
      cases k with
      | zero => simpa [hP0] using hmv
      | succ k' => simpa using hPpath k' (by omega)

lemma move_preserves_invariants {x : ℕ} {s t : Config x}
    (hmv : Move x s t)
    (hlen : ∀ i, (s i).length ≤ x + 1)
    (hsum : ∑ i : Fin (x + 1), (s i).length = x * (x + 1)) :
    (∀ i, (t i).length ≤ x + 1) ∧ ∑ i : Fin (x + 1), (t i).length = x * (x + 1) := by
  obtain ⟨i, j, hij, hi_ne, hj_lt, rfl⟩ := hmv
  have hi_pos : 1 ≤ (s i).length := List.length_pos_of_ne_nil hi_ne
  constructor
  · intro k
    by_cases hkj : k = j
    · subst hkj; simp; omega
    · by_cases hki : k = i
      · subst hki; simp [hij, List.length_dropLast]; have := hlen k; omega
      · simp [hkj, hki, hlen k]
  · have hsum_upd1 : ∑ k : Fin (x + 1), (Function.update s i (s i).dropLast k).length + 1 =
        ∑ k : Fin (x + 1), (s k).length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have heq : ∑ k ∈ Finset.univ.erase i, (Function.update s i (s i).dropLast k).length =
          ∑ k ∈ Finset.univ.erase i, (s k).length := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk]
      simp only [Function.update_self, List.length_dropLast, heq]
      omega
    have hsum_upd2 : ∑ k : Fin (x + 1),
        (Function.update (Function.update s i (s i).dropLast) j (s j ++ [(s i).getLast!]) k).length =
        ∑ k : Fin (x + 1), (Function.update s i (s i).dropLast k).length + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have heq : ∑ k ∈ Finset.univ.erase j,
          (Function.update (Function.update s i (s i).dropLast) j (s j ++ [(s i).getLast!]) k).length =
          ∑ k ∈ Finset.univ.erase j, (Function.update s i (s i).dropLast k).length := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk]
      simp only [Function.update_self, Function.update_of_ne hij.symm, List.length_append,
                 List.length_singleton, heq]
      omega
    omega

lemma init_invariants (x : ℕ) :
    (∀ i, (init x i).length ≤ x + 1) ∧ ∑ i : Fin (x + 1), (init x i).length = x * (x + 1) := by
  constructor
  · intro i
    by_cases hi : i = 0 <;> simp [init, hi]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (x + 1)))]
    have h0 : (init x 0).length = 0 := by simp [init]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (x + 1)), (init x i).length = x * (x + 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase (0 : Fin (x + 1)), (init x i).length = x + 1 := by
        intro i hi
        simp [init, Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
      simp
    omega

lemma path_invariants {x L : ℕ} {P : ℕ → Config x}
    (h0 : P 0 = init x) (hp : IsPath x L P) :
    ∀ t ≤ L, (∀ i, (P t i).length ≤ x + 1) ∧ ∑ i : Fin (x + 1), (P t i).length = x * (x + 1) := by
  intro t
  induction t with
  | zero =>
    intro _; rw [h0]; exact init_invariants x
  | succ t ih =>
    intro ht
    obtain ⟨hl, hs⟩ := ih (by omega)
    exact move_preserves_invariants (hp t (by omega)) hl hs

lemma empty_implies_others_full {x : ℕ} {s : Config x} {i : Fin (x + 1)}
    (hlen : ∀ j, (s j).length ≤ x + 1)
    (hsum : ∑ j : Fin (x + 1), (s j).length = x * (x + 1))
    (hi : s i = []) :
    ∀ j, j ≠ i → (s j).length = x + 1 := by
  intro j hji
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, List.length_nil, zero_add] at hsum
  have hsum_full : ∑ k ∈ Finset.univ.erase i, (x + 1) = x * (x + 1) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; simp
  have heq : ∑ k ∈ Finset.univ.erase i, (s k).length = ∑ k ∈ Finset.univ.erase i, (x + 1) := by omega
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hlen k)).mp heq j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

lemma len_one_has_free_other {x : ℕ} {s : Config x} {i : Fin (x + 1)}
    (_hlen : ∀ j, (s j).length ≤ x + 1)
    (hsum : ∑ j : Fin (x + 1), (s j).length = x * (x + 1))
    (hi : (s i).length = 1) :
    ∃ k, k ≠ i ∧ (s k).length < x + 1 := by
  by_contra h
  push Not at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at hsum
  have hge : x * (x + 1) ≤ ∑ k ∈ Finset.univ.erase i, (s k).length := by
    calc
      x * (x + 1) = ∑ k ∈ Finset.univ.erase i, (x + 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; simp
      _ ≤ ∑ k ∈ Finset.univ.erase i, (s k).length :=
        Finset.sum_le_sum fun k hk => h k (Finset.ne_of_mem_erase hk)
  omega

lemma exists_len_le_one {x L : ℕ} {P : ℕ → Config x}
    (hx : 2 ≤ x) (h0 : P 0 = init x) (hg : Goal x (P L)) (hp : IsPath x L P)
    (i : Fin (x + 1)) : ∃ t ≤ L, (P t i).length ≤ 1 := by
  by_cases hi0 : i = 0
  · subst hi0; exact ⟨0, Nat.zero_le L, by simp [h0, init]⟩
  · by_contra hge
    push Not at hge
    have htake : ∀ t ≤ L, (P t i).take 2 = (P 0 i).take 2 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have ht1 := ih (by omega)
        have hlen_next : 2 ≤ (P (t + 1) i).length := hge (t + 1) ht
        have hlen_cur : 2 ≤ (P t i).length := hge t (by omega)
        obtain ⟨a, b, hab, _, _, hupd⟩ := hp t (by omega)
        rw [← ht1, hupd]
        by_cases hib : i = b
        · subst hib
          simp only [Function.update_self, List.take_append_of_le_length hlen_cur]
        · by_cases hia : i = a
          · subst hia
            rw [hupd] at hlen_next
            simp only [Function.update_of_ne hab, Function.update_self] at hlen_next ⊢
            have h3 : 3 ≤ (P t i).length := by
              rw [List.length_dropLast] at hlen_next; omega
            have hdl : (P t i).dropLast.take 2 = (P t i).take 2 := by
              have hne : P t i ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hsplit := List.dropLast_append_getLast hne
              have hdl_len : 2 ≤ (P t i).dropLast.length := by rw [List.length_dropLast]; omega
              conv_rhs => rw [← hsplit]
              rw [List.take_append_of_le_length hdl_len]
            exact hdl
          · simp [hib, hia]
    have hL := htake L le_rfl
    obtain ⟨σ, hσ⟩ := hg
    rw [h0, hσ i] at hL
    have hinit_i : init x i = List.finRange (x + 1) := by simp [init, hi0]
    rw [hinit_i] at hL
    have heq0 := congrArg (fun l => l[0]?) hL
    have heq1 := congrArg (fun l => l[1]?) hL
    have hl_rep : (List.replicate x (σ i)).take 2 = [σ i, σ i] := by
      rw [List.take_replicate, min_eq_left hx]; rfl
    have hl_fin : (List.finRange (x + 1)).take 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.length_take, List.length_finRange] at hk1
        simp only [List.getElem_take, List.getElem_finRange]
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
    rw [hl_rep, hl_fin] at hL
    have h01 : (⟨0, by omega⟩ : Fin (x + 1)) = ⟨1, by omega⟩ := by
      have e0 : σ i = ⟨0, by omega⟩ := (List.cons.inj hL).1
      have e1 : σ i = ⟨1, by omega⟩ := (List.cons.inj (List.cons.inj hL).2).1
      exact e0.symm.trans e1
    have hval := congrArg Fin.val h01
    simp at hval

lemma splice_one_empty {x L : ℕ} {P : ℕ → Config x}
    (h0 : P 0 = init x) (hp : IsPath x L P) (i : Fin (x + 1))
    (hle1 : ∃ t ≤ L, (P t i).length ≤ 1) :
    ∃ L' P', L' ≤ L + 2 ∧ P' 0 = init x ∧ P' L' = P L ∧ IsPath x L' P' ∧
      (∃ t ≤ L', P' t i = []) ∧
      (∀ t ≤ L, ∃ t' ≤ L', P' t' = P t) := by
  obtain ⟨t, htL, hti⟩ := hle1
  by_cases hemp : P t i = []
  · exact ⟨L, P, by omega, h0, rfl, hp, ⟨t, htL, hemp⟩, fun s hs => ⟨s, hs, rfl⟩⟩
  · have hlen1 : (P t i).length = 1 := by
      have := List.length_pos_of_ne_nil hemp; omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
    obtain ⟨hl, hs⟩ := path_invariants h0 hp t htL
    obtain ⟨k, hki, hklt⟩ := len_one_has_free_other hl hs hlen1
    set mid := Function.update (Function.update (P t) i []) k (P t k ++ [c])
    have hm1 : Move x (P t) mid :=
      move_of_append hki.symm (by simpa using hc) hklt
    have hm2 : Move x mid (P t) := by
      have hmidk : mid k = P t k ++ [c] := by simp [mid]
      have hmidi : mid i = [] := by simp [mid, hki.symm]
      have hilt : (mid i).length < x + 1 := by rw [hmidi]; simp
      have hm := move_of_append hki hmidk hilt
      convert hm using 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [mid, hmidi, hc]
      · by_cases hjk : j = k
        · subst hjk; simp [mid, hki]
        · simp [mid, hji, hjk]
    let P' : ℕ → Config x := fun s =>
      if s ≤ t then P s else if s = t + 1 then mid else P (s - 2)
    refine ⟨L + 2, P', le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [P', h0]
    · have : ¬ (L + 2 ≤ t) := by omega
      have : L + 2 ≠ t + 1 := by omega
      simp [P', ‹¬ (L + 2 ≤ t)›, ‹L + 2 ≠ t + 1›]
    · intro s hs
      by_cases h1 : s < t
      · have h1' : s ≤ t := by omega
        have h2' : s + 1 ≤ t := by omega
        simp only [P', h1', h2', ↓reduceIte]
        exact hp s (by omega)
      · by_cases h2 : s = t
        · subst h2
          simp only [P', le_rfl, ↓reduceIte, show ¬ (s + 1 ≤ s) by omega]
          exact hm1
        · by_cases h3 : s = t + 1
          · subst h3
            simp only [P', show ¬ (t + 1 ≤ t) by omega, show ¬ (t + 1 + 1 ≤ t) by omega,
                       show t + 1 + 1 ≠ t + 1 by omega, ↓reduceIte]
            simpa using hm2
          · have ha : ¬ (s ≤ t) := by omega
            have hb : s ≠ t + 1 := by omega
            have hc' : ¬ (s + 1 ≤ t) := by omega
            have hd : s + 1 ≠ t + 1 := by omega
            simp only [P', ha, hb, hc', hd, ↓reduceIte]
            rw [show s + 1 - 2 = (s - 2) + 1 by omega]
            exact hp (s - 2) (by omega)
    · refine ⟨t + 1, by omega, ?_⟩
      simp [P', show ¬ (t + 1 ≤ t) by omega, mid, hki.symm]
    · intro s hs
      by_cases hst : s ≤ t
      · exact ⟨s, by omega, by simp [P', hst]⟩
      · exact ⟨s + 2, by omega, by simp [P', show ¬ (s + 2 ≤ t) by omega, show s + 2 ≠ t + 1 by omega]⟩

lemma augment_path {x L : ℕ} {P : ℕ → Config x}
    (hx : 2 ≤ x) (h0 : P 0 = init x) (hg : Goal x (P L)) (hp : IsPath x L P) :
    ∃ L' P', L' ≤ L + 2 * (x + 1) ∧ P' 0 = init x ∧ P' L' = P L ∧ IsPath x L' P' ∧
      ∀ i : Fin (x + 1), ∃ t ≤ L', P' t i = [] := by
  suffices h : ∀ (S : Finset (Fin (x + 1))),
      ∃ L' P', L' ≤ L + 2 * S.card ∧ P' 0 = init x ∧ P' L' = P L ∧ IsPath x L' P' ∧
        ∀ i ∈ S, ∃ t ≤ L', P' t i = [] by
    obtain ⟨L', P', hL', h0', hPL', hp', hemp⟩ := h Finset.univ
    rw [Finset.card_fin] at hL'
    exact ⟨L', P', hL', h0', hPL', hp', fun i => hemp i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨L, P, by simp, h0, rfl, hp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨L1, P1, hL1, h01, hPL1, hp1, hemp1⟩ := ih
    have hg1 : Goal x (P1 L1) := hPL1.symm ▸ hg
    have hle1 := exists_len_le_one hx h01 hg1 hp1 a
    obtain ⟨L2, P2, hL2, h02, hPL2, hp2, ha_emp, hpres⟩ := splice_one_empty h01 hp1 a hle1
    refine ⟨L2, P2, ?_, h02, hPL2.trans hPL1, hp2, ?_⟩
    · rw [Finset.card_insert_of_notMem ha]; omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ha_emp
      · obtain ⟨t1, ht1, ht1_emp⟩ := hemp1 i hiS
        obtain ⟨t2, ht2, hP2t⟩ := hpres t1 ht1
        exact ⟨t2, ht2, by rw [hP2t, ht1_emp]⟩

-- ============================================================================
-- Section 4: Event ordering, greedy subgroup splitting, and stash selection
-- ============================================================================

def takeGroup {α : Type*} (S_max t0 : ℕ) (τ : α → ℕ) :
    ℕ → List α → List α × List α
  | 0, rest => ([], rest)
  | _, [] => ([], [])
  | k + 1, e :: es =>
      if τ e - t0 ≤ S_max then
        let p := takeGroup S_max t0 τ k es
        (e :: p.1, p.2)
      else ([], e :: es)

lemma takeGroup_append {α : Type*} (S_max t0 : ℕ) (τ : α → ℕ) :
    ∀ (k : ℕ) (l : List α), (takeGroup S_max t0 τ k l).1 ++ (takeGroup S_max t0 τ k l).2 = l := by
  intro k
  induction k with
  | zero => intro l; rfl
  | succ k ih =>
    intro l
    cases l with
    | nil => rfl
    | cons e es =>
      simp only [takeGroup]
      split_ifs
      · simp [ih es]
      · rfl

lemma takeGroup_len_le {α : Type*} (S_max t0 : ℕ) (τ : α → ℕ) :
    ∀ (k : ℕ) (l : List α), (takeGroup S_max t0 τ k l).1.length ≤ k := by
  intro k
  induction k with
  | zero => intro l; simp [takeGroup]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [takeGroup]
    | cons e es =>
      simp only [takeGroup]
      split_ifs
      · simp; exact ih es
      · simp

lemma takeGroup_span {α : Type*} (S_max t0 : ℕ) (τ : α → ℕ) :
    ∀ (k : ℕ) (l : List α) (x : α), x ∈ (takeGroup S_max t0 τ k l).1 → τ x - t0 ≤ S_max := by
  intro k
  induction k with
  | zero => intro l x hx; simp [takeGroup] at hx
  | succ k ih =>
    intro l x hx
    cases l with
    | nil => simp [takeGroup] at hx
    | cons e es =>
      simp only [takeGroup] at hx
      split_ifs at hx with h
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact ih es x hx'
      · simp at hx

lemma takeGroup_stop {α : Type*} (S_max t0 : ℕ) (τ : α → ℕ) :
    ∀ (k : ℕ) (l : List α) (next : α) (rest' : List α),
      (takeGroup S_max t0 τ k l).2 = next :: rest' →
      (takeGroup S_max t0 τ k l).1.length = k ∨ S_max < τ next - t0 := by
  intro k
  induction k with
  | zero => intro l next rest' _; left; rfl
  | succ k ih =>
    intro l next rest' h
    cases l with
    | nil => simp [takeGroup] at h
    | cons e es =>
      simp only [takeGroup] at h ⊢
      split_ifs at h ⊢ with hle
      · rcases ih es next rest' h with hlen | hgt
        · left; simp [hlen]
        · right; exact hgt
      · right
        have heq := List.cons.inj h
        rw [← heq.1]
        omega

def splitChunkAux {α : Type*} (b S_max : ℕ) (τ : α → ℕ) :
    ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, e :: es =>
      let p := takeGroup S_max (τ e) τ (b - 1) es
      (e :: p.1) :: splitChunkAux b S_max τ fuel p.2

def splitChunk {α : Type*} (b S_max : ℕ) (τ : α → ℕ) (l : List α) : List (List α) :=
  splitChunkAux b S_max τ l.length l

lemma splitChunkAux_props {α : Type*} (b S_max : ℕ) (hb : 1 ≤ b) (τ : α → ℕ) :
    ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel →
      let gs := splitChunkAux b S_max τ fuel l
      gs.flatten = l ∧
      (∀ g ∈ gs, g ≠ [] ∧ g.length ≤ b ∧
        ∀ (hne : g ≠ []) (x : α), x ∈ g → τ x - τ (g.head hne) ≤ S_max) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hl
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [splitChunkAux]
  | succ fuel ih =>
    intro l hl
    cases l with
    | nil => simp [splitChunkAux]
    | cons e es =>
      simp only [splitChunkAux]
      set p := takeGroup S_max (τ e) τ (b - 1) es
      have happ : p.1 ++ p.2 = es := takeGroup_append S_max (τ e) τ (b - 1) es
      have hp2_le : p.2.length ≤ fuel := by
        have := congrArg List.length happ
        simp only [List.length_append, List.length_cons] at this hl
        omega
      obtain ⟨hflat, hall⟩ := ih p.2 hp2_le
      refine ⟨?_, ?_⟩
      · simp [hflat, happ]
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · have hplen : p.1.length ≤ b - 1 := takeGroup_len_le S_max (τ e) τ (b - 1) es
            change (e :: p.1).length ≤ b
            simp only [List.length_cons]
            omega
          · intro _ x hx
            simp only [List.head_cons]
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp
            · exact takeGroup_span S_max (τ e) τ (b - 1) es x hx'
        · exact hall g hg'

lemma splitChunkAux_count {α : Type*} (b S_max : ℕ) (hb : 1 ≤ b) (τ : α → ℕ) :
    ∀ (fuel : ℕ) (l : List α) (L_max : ℕ),
      l.length ≤ fuel →
      (l.map τ).Pairwise (· ≤ ·) →
      (∀ x ∈ l, τ x ≤ L_max) →
      let gs := splitChunkAux b S_max τ fuel l
      (gs.length - 1) ≤
        (if h : l = [] then 0 else l.length / b + (L_max - τ (l.head h)) / (S_max + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l L_max hl _ _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [splitChunkAux]
  | succ fuel ih =>
    intro l L_max hl hpw hle
    cases l with
    | nil => simp [splitChunkAux]
    | cons e es =>
      simp only [splitChunkAux, List.cons_ne_nil, ↓reduceDIte, List.head_cons]
      set p := takeGroup S_max (τ e) τ (b - 1) es
      have happ : p.1 ++ p.2 = es := takeGroup_append S_max (τ e) τ (b - 1) es
      have hp2_le : p.2.length ≤ fuel := by
        have := congrArg List.length happ
        simp only [List.length_append, List.length_cons] at this hl
        omega
      cases hp2 : p.2 with
      | nil =>
        cases fuel <;> simp [splitChunkAux]
      | cons next rest' =>
        have hpw_es : (es.map τ).Pairwise (· ≤ ·) := (List.pairwise_cons.mp (by simpa using hpw)).2
        have hpw_p2 : (p.2.map τ).Pairwise (· ≤ ·) := by
          rw [← happ, List.map_append, List.pairwise_append] at hpw_es
          exact hpw_es.2.1
        have hle_p2 : ∀ x ∈ p.2, τ x ≤ L_max := fun x hx =>
          hle x (List.mem_cons_of_mem e (happ ▸ List.mem_append_right p.1 hx))
        have hnext_ge : τ e ≤ τ next := by
          have hmem : next ∈ es := happ ▸ List.mem_append_right p.1 (hp2 ▸ List.mem_cons_self)
          exact (List.pairwise_cons.mp (by simpa using hpw)).1 (τ next) (List.mem_map_of_mem hmem)
        have hnext_le : τ next ≤ L_max := hle_p2 next (hp2 ▸ List.mem_cons_self)
        have hih := ih p.2 L_max hp2_le hpw_p2 hle_p2
        rw [hp2] at hih
        simp only [List.cons_ne_nil, ↓reduceDIte, List.head_cons] at hih
        have hgs_len : (splitChunkAux b S_max τ fuel (next :: rest')).length ≥ 1 := by
          cases fuel with
          | zero => simp [hp2] at hp2_le
          | succ f => simp [splitChunkAux]
        have hlen_eq : (e :: es).length = p.1.length + 1 + (next :: rest').length := by
          have := congrArg List.length happ
          rw [hp2] at this
          simp only [List.length_cons, List.length_append] at this ⊢
          omega
        rcases takeGroup_stop S_max (τ e) τ (b - 1) es next rest' hp2 with hfull | hspan
        · have hfull' : p.1.length = b - 1 := hfull
          have hdiv1 : (next :: rest').length / b + 1 ≤ (e :: es).length / b := by
            have hstep : (next :: rest').length + b = (e :: es).length := by omega
            rw [← hstep, Nat.add_div_right _ (by omega)]
          have hdiv2 : (L_max - τ next) / (S_max + 1) ≤ (L_max - τ e) / (S_max + 1) :=
            Nat.div_le_div_right (by omega)
          change (splitChunkAux b S_max τ fuel (next :: rest')).length ≤ _
          omega
        · have hspan' : S_max < τ next - τ e := hspan
          have hdiv1 : (next :: rest').length / b ≤ (e :: es).length / b :=
            Nat.div_le_div_right (by omega)
          have hdiv2 : (L_max - τ next) / (S_max + 1) + 1 ≤ (L_max - τ e) / (S_max + 1) := by
            have hsub : L_max - τ next + (S_max + 1) ≤ L_max - τ e := by omega
            calc
              (L_max - τ next) / (S_max + 1) + 1
                = (L_max - τ next + (S_max + 1)) / (S_max + 1) := (Nat.add_div_right _ (by omega)).symm
              _ ≤ (L_max - τ e) / (S_max + 1) := Nat.div_le_div_right hsub
          change (splitChunkAux b S_max τ fuel (next :: rest')).length ≤ _
          omega

-- Stash selection via minLen
def minLen {x : ℕ} (P : ℕ → Config x) (t0 : ℕ) : ℕ → Fin (x + 1) → ℕ
  | 0, j => (P t0 j).length
  | len + 1, j => min (minLen P t0 len j) (P (t0 + len + 1) j).length

lemma minLen_le {x : ℕ} (P : ℕ → Config x) (t0 : ℕ) :
    ∀ (len : ℕ) (j : Fin (x + 1)) (t : ℕ), t0 ≤ t → t ≤ t0 + len →
      minLen P t0 len j ≤ (P t j).length := by
  intro len
  induction len with
  | zero =>
    intro j t h1 h2
    have : t = t0 := by omega
    subst this; exact le_rfl
  | succ len ih =>
    intro j t h1 h2
    simp only [minLen]
    by_cases ht : t ≤ t0 + len
    · exact (min_le_left _ _).trans (ih j t h1 ht)
    · have : t = t0 + len + 1 := by omega
      subst this; exact min_le_right _ _

lemma sum_depth_le {x L : ℕ} {P : ℕ → Config x}
    (h0 : P 0 = init x) (hp : IsPath x L P) (t0 : ℕ) :
    ∀ (len : ℕ), t0 + len ≤ L →
      ∑ j : Fin (x + 1), ((x + 1) - minLen P t0 len j) ≤ (x + 1) + len := by
  intro len
  induction len with
  | zero =>
    intro ht
    obtain ⟨hl, hs⟩ := path_invariants h0 hp t0 (by omega)
    have h1 : ∑ j : Fin (x + 1), ((x + 1) - (P t0 j).length) +
        ∑ j : Fin (x + 1), (P t0 j).length = ∑ _j : Fin (x + 1), (x + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hl j)
    have h2 : ∑ _j : Fin (x + 1), (x + 1) = (x + 1) * (x + 1) := by simp
    have h3 : (x + 1) * (x + 1) = x * (x + 1) + (x + 1) := by ring
    simp only [minLen]
    omega
  | succ len ih =>
    intro ht
    have hprev := ih (by omega)
    obtain ⟨a, b, hab, ha_ne, _, hupd⟩ := hp (t0 + len) (by omega)
    have hstep : ∀ j : Fin (x + 1),
        (x + 1) - minLen P t0 (len + 1) j ≤
          ((x + 1) - minLen P t0 len j) + if j = a then 1 else 0 := by
      intro j
      simp only [minLen, hupd]
      by_cases hjb : j = b
      · subst hjb
        simp only [Function.update_self, List.length_append, List.length_singleton, hab.symm, ↓reduceIte]
        have hle := minLen_le P t0 len j (t0 + len) (by omega) (by omega)
        have hmin : min (minLen P t0 len j) ((P (t0 + len) j).length + 1) = minLen P t0 len j :=
          min_eq_left (by omega)
        rw [hmin]; omega
      · by_cases hja : j = a
        · subst hja
          simp only [Function.update_of_ne hab, Function.update_self, List.length_dropLast, ↓reduceIte]
          have hle := minLen_le P t0 len j (t0 + len) (by omega) (by omega)
          have hpos : 1 ≤ (P (t0 + len) j).length := List.length_pos_of_ne_nil ha_ne
          have h1 : minLen P t0 len j ≤ (P (t0 + len) j).length - 1 + 1 := by omega
          have hmin : minLen P t0 len j ≤ min (minLen P t0 len j) ((P (t0 + len) j).length - 1) + 1 := by
            omega
          omega
        · simp only [Function.update_of_ne hjb, Function.update_of_ne hja, hja, ↓reduceIte]
          have hle := minLen_le P t0 len j (t0 + len) (by omega) (by omega)
          rw [min_eq_left hle]; omega
    calc
      ∑ j : Fin (x + 1), ((x + 1) - minLen P t0 (len + 1) j)
        ≤ ∑ j : Fin (x + 1), (((x + 1) - minLen P t0 len j) + if j = a then 1 else 0) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = (∑ j : Fin (x + 1), ((x + 1) - minLen P t0 len j)) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
      _ ≤ (x + 1) + (len + 1) := by omega

lemma select_stash_stacks {x L : ℕ} {P : ℕ → Config x}
    (h0 : P 0 = init x) (hp : IsPath x L P)
    (t0 len need : ℕ) (ht : t0 + len ≤ L) (hneed : 2 * need ≤ x + 1) :
    ∃ U : List (Fin (x + 1)), U.length = need ∧ U.Nodup ∧
      ∀ u ∈ U, (x + 1) - minLen P t0 len u ≤ 2 + 2 * len / (x + 1) := by
  set B := 2 + 2 * len / (x + 1)
  set good := Finset.univ.filter (fun j : Fin (x + 1) => (x + 1) - minLen P t0 len j ≤ B)
  set bad := Finset.univ.filter (fun j : Fin (x + 1) => ¬ ((x + 1) - minLen P t0 len j ≤ B))
  have hdisj : good.card + bad.card = x + 1 := by
    have hd : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact h2 h1
    have hu : good ∪ bad = Finset.univ := by
      ext j; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hbad_sum : bad.card * (B + 1) ≤ (x + 1) + len := by
    calc
      bad.card * (B + 1) = ∑ _j ∈ bad, (B + 1) := by simp
      _ ≤ ∑ j ∈ bad, ((x + 1) - minLen P t0 len j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot := (Finset.mem_filter.mp hj).2
        omega
      _ ≤ ∑ j : Fin (x + 1), ((x + 1) - minLen P t0 len j) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ (x + 1) + len := sum_depth_le h0 hp t0 len ht
  have hB_mul : 2 * ((x + 1) + len) < (x + 1) * (B + 1) := by
    have hmod := Nat.div_add_mod (2 * len) (x + 1)
    have hlt := Nat.mod_lt (2 * len) (Nat.succ_pos x)
    have h1 : (x + 1) * (2 * len / (x + 1)) + (2 * len) % (x + 1) = 2 * len := hmod
    have h2 : (x + 1) * (B + 1) = 3 * (x + 1) + (x + 1) * (2 * len / (x + 1)) := by
      simp only [B]; ring
    linarith
  have hbad_lt : 2 * bad.card < x + 1 := by
    by_contra h
    push Not at h
    have hmul : (x + 1) * (B + 1) ≤ 2 * (bad.card * (B + 1)) := by
      calc
        (x + 1) * (B + 1) ≤ (2 * bad.card) * (B + 1) := Nat.mul_le_mul_right _ h
        _ = 2 * (bad.card * (B + 1)) := by ring
    omega
  have hgood_ge : need ≤ good.card := by omega
  refine ⟨good.toList.take need, ?_, ?_, ?_⟩
  · simp [List.length_take, Finset.length_toList, hgood_ge]
  · exact (Finset.nodup_toList good).sublist (List.take_sublist _ _)
  · intro u hu
    have hmem : u ∈ good := Finset.mem_toList.mp (List.mem_of_mem_take hu)
    exact (Finset.mem_filter.mp hmem).2

-- ============================================================================
-- Section 5a: The 4 bulk-move micro-gadgets
-- ============================================================================

lemma gadget_event_swap {m d : ℕ} {s : Config m} {i a0 u w : Fin (m + 1)}
    (hia : i ≠ a0) (hiu : i ≠ u) (hiw : i ≠ w) (hau : a0 ≠ u) (haw : a0 ≠ w) (huw : u ≠ w)
    (B A U C T W Y : List (Fin (m + 1)))
    (hB : B.length = d) (hC : C.length = d) (hY : Y.length = d)
    (hi : s i = B) (ha0 : s a0 = A) (hu : s u = U ++ C ++ T) (hw : s w = W ++ Y)
    (hcapA : A.length + d ≤ m + 1)
    (hcapU : U.length + d + T.length ≤ m + 1)
    (hcapW : W.length + d ≤ m + 1)
    (hcapI : d + T.length ≤ m + 1) :
    ReachLe m (2 * T.length + 7 * d) s
      (Function.update (Function.update s i C) u (U ++ B.reverse ++ T)) := by
  have m1 := bulk_move hia [] B (by simpa using hi) (by rw [ha0]; omega)
  set s1 := Function.update (Function.update s i []) a0 (s a0 ++ B.reverse)
  have m2 := bulk_move (s := s1) hiw.symm W Y (by simp [s1, hiw.symm, haw.symm, hw])
    (by simp [s1, hia, hY]; omega)
  set s2 := Function.update (Function.update s1 w W) i (s1 i ++ Y.reverse)
  have m3 := bulk_move (s := s2) haw A B.reverse (by simp [s2, s1, hia.symm, haw, ha0])
    (by simp [s2, hiw.symm, hB]; omega)
  set s3 := Function.update (Function.update s2 a0 A) w (s2 w ++ B.reverse.reverse)
  have m4 := bulk_move (s := s3) hiu.symm (U ++ C) T (by simp [s3, s2, s1, hiu.symm, hau.symm, huw, hu])
    (by simp [s3, s2, s1, hiw, hia, hY]; omega)
  set s4 := Function.update (Function.update s3 u (U ++ C)) i (s3 i ++ T.reverse)
  have m5 := bulk_move (s := s4) hau.symm U C (by simp [s4, hiu.symm])
    (by simp [s4, s3, hia.symm, hau, haw, hC]; omega)
  set s5 := Function.update (Function.update s4 u U) a0 (s4 a0 ++ C.reverse)
  have m6 := bulk_move (s := s5) huw.symm W B (by simp [s5, s4, s3, s2, haw.symm, huw.symm, hiw.symm])
    (by simp [s5, hau.symm, hB]; omega)
  set s6 := Function.update (Function.update s5 w W) u (s5 u ++ B.reverse)
  have m7 := bulk_move (s := s6) hiu Y.reverse T.reverse
    (by simp [s6, s5, s4, s3, s2, s1, hiu, hiw, hia])
    (by simp [s6, s5, hau.symm, hB]; omega)
  set s7 := Function.update (Function.update s6 i Y.reverse) u (s6 u ++ T.reverse.reverse)
  have m8 := bulk_move (s := s7) hiw [] Y.reverse
    (by simp [s7, hiu])
    (by simp [s7, s6, huw.symm, hiw.symm, hY]; omega)
  set s8 := Function.update (Function.update s7 i []) w (s7 w ++ Y.reverse.reverse)
  have m9 := bulk_move (s := s8) hia.symm A C.reverse
    (by simp [s8, s7, s6, s5, s4, s3, hia.symm, hau, haw])
    (by simp [s8, hiw, hC]; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans
    (reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans m1 m2) m3) m4) m5) m6) m7) m8) m9
  have hbd : B.length + Y.length + B.reverse.length + T.length + C.length + B.length +
      T.reverse.length + Y.reverse.length + C.reverse.length ≤ 2 * T.length + 7 * d := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [s8, s7, s6, s5, s4, s3, s2, s1, hiw, hiu, hia, hiw.symm, hia.symm]
  · by_cases hka : k = a0
    · subst hka; simp [s8, s7, s6, s5, s4, s3, s2, s1, hia, hau, haw, hia.symm, hau.symm, ha0]
    · by_cases hkw : k = w
      · subst hkw; simp [s8, s7, s6, s5, s4, s3, s2, s1, hiw, hiw.symm, huw.symm, haw.symm, hw]
      · by_cases hku : k = u
        · subst hku; simp [s8, s7, s6, s5, s4, s3, s2, s1, huw, hiu.symm, huw.symm, hau.symm, List.append_assoc]
        · simp [s8, s7, s6, s5, s4, s3, s2, s1, hki, hka, hkw, hku]

lemma gadget_open_one {m d : ℕ} {s : Config m} {i a u w : Fin (m + 1)}
    (hia : i ≠ a) (hiu : i ≠ u) (hiw : i ≠ w) (hau : a ≠ u) (haw : a ≠ w) (huw : u ≠ w)
    (S Q C U X T W Y : List (Fin (m + 1)))
    (hC : C.length = d) (hX : X.length = d) (hY : Y.length = d)
    (hi : s i = S) (ha : s a = Q ++ C) (hu : s u = U ++ X ++ T) (hw : s w = W ++ Y)
    (hcapI : S.length + T.length + d ≤ m + 1)
    (hcapA : Q.length + d ≤ m + 1)
    (hcapU : U.length + d + T.length ≤ m + 1)
    (hcapW : W.length + d ≤ m + 1) :
    ReachLe m (2 * T.length + 8 * d) s
      (Function.update (Function.update (Function.update s i (S ++ X.reverse)) a Q)
        u (U ++ C.reverse ++ T)) := by
  have m1 := bulk_move hiu.symm (U ++ X) T hu (by rw [hi]; omega)
  set s1 := Function.update (Function.update s u (U ++ X)) i (s i ++ T.reverse)
  have m2 := bulk_move (s := s1) hiw.symm W Y (by simp [s1, hiw.symm, huw.symm, hw])
    (by simp [s1, hi, hY]; omega)
  set s2 := Function.update (Function.update s1 w W) i (s1 i ++ Y.reverse)
  have m3 := bulk_move (s := s2) huw U X (by simp [s2, s1, hiu.symm, huw])
    (by simp [s2, hiw.symm, hX]; omega)
  set s3 := Function.update (Function.update s2 u U) w (s2 w ++ X.reverse)
  have m4 := bulk_move (s := s3) hau Q C (by simp [s3, s2, s1, haw, hia.symm, hau, ha])
    (by simp [s3, huw, hC]; omega)
  set s4 := Function.update (Function.update s3 a Q) u (s3 u ++ C.reverse)
  have m5 := bulk_move (s := s4) hia (S ++ T.reverse) Y.reverse
    (by simp [s4, s3, s2, s1, hiu, hiw, hia, hi, List.append_assoc])
    (by simp [s4, hau, hY]; omega)
  set s5 := Function.update (Function.update s4 i (S ++ T.reverse)) a (s4 a ++ Y.reverse.reverse)
  have m6 := bulk_move (s := s5) hiu S T.reverse
    (by simp [s5, hia])
    (by simp [s5, s4, s3, hau.symm, hiu.symm, huw, hC]; omega)
  set s6 := Function.update (Function.update s5 i S) u (s5 u ++ T.reverse.reverse)
  have m7 := bulk_move (s := s6) hia.symm Q Y
    (by simp [s6, s5, s4, hau, hia.symm])
    (by simp [s6, hiu, hY]; omega)
  set s7 := Function.update (Function.update s6 a Q) i (s6 i ++ Y.reverse)
  have m8 := bulk_move (s := s7) haw.symm W X.reverse
    (by simp [s7, s6, s5, s4, s3, s2, hiw.symm, huw.symm, haw.symm])
    (by simp [s7, hia.symm, hX]; omega)
  set s8 := Function.update (Function.update s7 w W) a (s7 a ++ X.reverse.reverse)
  have m9 := bulk_move (s := s8) hiw S Y.reverse
    (by simp [s8, s7, s6, hia, hiw, hiu])
    (by simp [s8, haw.symm, hY]; omega)
  set s9 := Function.update (Function.update s8 i S) w (s8 w ++ Y.reverse.reverse)
  have m10 := bulk_move (s := s9) hia.symm Q X
    (by simp [s9, s8, s7, haw, hia.symm])
    (by simp [s9, hiw, hX]; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans
    (reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans m1 m2) m3) m4) m5) m6) m7) m8) m9) m10
  have hbd : T.length + Y.length + X.length + C.length + Y.reverse.length + T.reverse.length +
      Y.length + X.reverse.length + Y.reverse.length + X.length ≤ 2 * T.length + 8 * d := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hiw, hia, hiu, hiw.symm, hia.symm]
  · by_cases hka : k = a
    · subst hka; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hau, hia.symm, haw.symm, hau.symm]
    · by_cases hkw : k = w
      · subst hkw; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hiw, huw, hiw.symm, haw.symm, huw.symm, hw]
      · by_cases hku : k = u
        · subst hku; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hiu, hau, huw, hiu.symm, hau.symm, List.append_assoc]
        · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hki, hka, hkw, hku]

lemma gadget_close_one {m d : ℕ} {s : Config m} {i a u w : Fin (m + 1)}
    (hia : i ≠ a) (hiu : i ≠ u) (hiw : i ≠ w) (hau : a ≠ u) (haw : a ≠ w) (huw : u ≠ w)
    (S Q X U L T W Y : List (Fin (m + 1)))
    (hX : X.length = d) (hL : L.length = d) (hY : Y.length = d)
    (hi : s i = S) (ha : s a = Q ++ X) (hu : s u = U ++ L ++ T) (hw : s w = W ++ Y)
    (hcapI : S.length + T.length + d ≤ m + 1)
    (hcapA : Q.length + d ≤ m + 1)
    (hcapU : U.length + d + T.length ≤ m + 1)
    (hcapW : W.length + d ≤ m + 1) :
    ReachLe m (2 * T.length + 6 * d) s
      (Function.update (Function.update (Function.update s i (S ++ L)) a Q)
        u (U ++ X ++ T)) := by
  have m1 := bulk_move hiu.symm (U ++ L) T hu (by rw [hi]; omega)
  set s1 := Function.update (Function.update s u (U ++ L)) i (s i ++ T.reverse)
  have m2 := bulk_move (s := s1) hiw.symm W Y (by simp [s1, hiw.symm, huw.symm, hw])
    (by simp [s1, hi, hY]; omega)
  set s2 := Function.update (Function.update s1 w W) i (s1 i ++ Y.reverse)
  have m3 := bulk_move (s := s2) haw Q X (by simp [s2, s1, hia.symm, haw, hau, ha])
    (by simp [s2, hiw.symm, hX]; omega)
  set s3 := Function.update (Function.update s2 a Q) w (s2 w ++ X.reverse)
  have m4 := bulk_move (s := s3) hau.symm U L (by simp [s3, s2, s1, huw, hiu.symm, hau.symm])
    (by simp [s3, haw, hL]; omega)
  set s4 := Function.update (Function.update s3 u U) a (s3 a ++ L.reverse)
  have m5 := bulk_move (s := s4) huw.symm W X.reverse
    (by simp [s4, s3, s2, haw.symm, huw.symm, hiw.symm])
    (by simp [s4, hau.symm, hX]; omega)
  set s5 := Function.update (Function.update s4 w W) u (s4 u ++ X.reverse.reverse)
  have m6 := bulk_move (s := s5) hiw (S ++ T.reverse) Y.reverse
    (by simp [s5, s4, s3, s2, s1, hiu, hiw, hia, hi, List.append_assoc])
    (by simp [s5, huw.symm, hY]; omega)
  set s6 := Function.update (Function.update s5 i (S ++ T.reverse)) w (s5 w ++ Y.reverse.reverse)
  have m7 := bulk_move (s := s6) hiu S T.reverse
    (by simp [s6, hiw])
    (by simp [s6, s5, s4, huw, hiu.symm, hau.symm, hX]; omega)
  set s7 := Function.update (Function.update s6 i S) u (s6 u ++ T.reverse.reverse)
  have m8 := bulk_move (s := s7) hia.symm Q L.reverse
    (by simp [s7, s6, s5, s4, s3, hau, haw, hia.symm])
    (by simp [s7, hiu, hL]; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans
    (reachLe_trans (reachLe_trans (reachLe_trans m1 m2) m3) m4) m5) m6) m7) m8
  have hbd : T.length + Y.length + X.length + L.length + X.reverse.length + Y.reverse.length +
      T.reverse.length + L.reverse.length ≤ 2 * T.length + 6 * d := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [s7, s6, s5, s4, s3, s2, s1, hiu, hia, hiw.symm]
  · by_cases hka : k = a
    · subst hka; simp [s7, s6, s5, s4, s3, s2, s1, hau, haw, hia.symm, hau.symm]
    · by_cases hkw : k = w
      · subst hkw; simp [s7, s6, s5, s4, s3, s2, s1, haw, huw, hiw.symm, haw.symm, huw.symm, hw]
      · by_cases hku : k = u
        · subst hku; simp [s7, s6, s5, s4, s3, s2, s1, hiu, huw, hiu.symm, hau.symm, huw.symm, List.append_assoc]
        · simp [s7, s6, s5, s4, s3, s2, s1, hki, hka, hkw, hku]

lemma gadget_rotate_under {m : ℕ} {s : Config m} {i a w : Fin (m + 1)}
    (hia : i ≠ a) (hiw : i ≠ w) (haw : a ≠ w)
    (B Low Bot Rem W Y : List (Fin (m + 1)))
    (hY : Y.length = Low.length)
    (hi : s i = B ++ Low) (ha : s a = Bot ++ Rem) (hw : s w = W ++ Y)
    (hcapA : Bot.length + Rem.length + Low.length ≤ m + 1)
    (hcapW : W.length + Low.length ≤ m + 1)
    (hcapI : B.length + Low.length + Rem.length ≤ m + 1) :
    ReachLe m (2 * Rem.length + 5 * Low.length) s
      (Function.update (Function.update s i B) a (Bot ++ Low.reverse ++ Rem)) := by
  have m1 := bulk_move hia B Low hi (by rw [ha]; simp; omega)
  set s1 := Function.update (Function.update s i B) a (s a ++ Low.reverse)
  have m2 := bulk_move (s := s1) hiw.symm W Y (by simp [s1, hiw.symm, haw.symm, hw])
    (by simp [s1, hia, hY]; omega)
  set s2 := Function.update (Function.update s1 w W) i (s1 i ++ Y.reverse)
  have m3 := bulk_move (s := s2) haw (Bot ++ Rem) Low.reverse
    (by simp [s2, s1, hia.symm, haw, ha, List.append_assoc])
    (by simp [s2, hiw.symm]; omega)
  set s3 := Function.update (Function.update s2 a (Bot ++ Rem)) w (s2 w ++ Low.reverse.reverse)
  have m4 := bulk_move (s := s3) hia.symm Bot Rem
    (by simp [s3, haw])
    (by simp [s3, s2, s1, hiw, hia, hY]; omega)
  set s4 := Function.update (Function.update s3 a Bot) i (s3 i ++ Rem.reverse)
  have m5 := bulk_move (s := s4) haw.symm W Low
    (by simp [s4, s3, s2, hiw.symm, haw.symm])
    (by simp [s4, hia.symm]; omega)
  set s5 := Function.update (Function.update s4 w W) a (s4 a ++ Low.reverse)
  have m6 := bulk_move (s := s5) hia (B ++ Y.reverse) Rem.reverse
    (by simp [s5, s4, s3, s2, s1, hia, hiw, List.append_assoc])
    (by simp [s5, s4, hia.symm]; omega)
  set s6 := Function.update (Function.update s5 i (B ++ Y.reverse)) a (s5 a ++ Rem.reverse.reverse)
  have m7 := bulk_move (s := s6) hiw B Y.reverse
    (by simp [s6, hia])
    (by simp [s6, s5, haw.symm, hiw.symm, hY]; omega)
  have hall := reachLe_trans (reachLe_trans (reachLe_trans
    (reachLe_trans (reachLe_trans (reachLe_trans m1 m2) m3) m4) m5) m6) m7
  have hbd : Low.length + Y.length + Low.reverse.length + Rem.length + Low.length +
      Rem.reverse.length + Y.reverse.length ≤ 2 * Rem.length + 5 * Low.length := by
    simp only [List.length_reverse]; omega
  refine reachLe_mono hbd ?_
  convert hall using 1
  funext k
  by_cases hkw : k = w
  · subst hkw; simp [s6, s5, s4, s3, s2, s1, hiw, hiw.symm, haw.symm, hw]
  · by_cases hki : k = i
    · subst hki; simp [s6, s5, s4, s3, s2, s1, hiw, hia, hiw.symm, hia.symm]
    · by_cases hka : k = a
      · subst hka; simp [s6, s5, s4, s3, s2, s1, hia, haw, hia.symm, haw.symm, List.append_assoc]
      · simp [s6, s5, s4, s3, s2, s1, hkw, hki, hka]


-- ============================================================================
-- Section 5b: Embeddings, stashed simulation, and subgroup processing
-- ============================================================================

def core {x d : ℕ} (j : Fin (x + 1)) : Fin (x + d + 1) :=
  ⟨j.val, by omega⟩

def aux {x d : ℕ} (α : Fin d) : Fin (x + d + 1) :=
  ⟨x + 1 + α.val, by omega⟩

def lowCol {x d : ℕ} (r : Fin d) : Fin (x + d + 1) :=
  ⟨r.val, by omega⟩

def highCol {x d : ℕ} (c : Fin (x + 1)) : Fin (x + d + 1) :=
  ⟨d + c.val, by omega⟩

def lowList (x d : ℕ) : List (Fin (x + d + 1)) :=
  (List.finRange d).map (lowCol (x := x) (d := d))

lemma core_inj {x d : ℕ} : Function.Injective (core (x := x) (d := d)) := by
  intro a b h; exact Fin.ext (by simpa [core] using congrArg Fin.val h)

lemma aux_inj {x d : ℕ} : Function.Injective (aux (x := x) (d := d)) := by
  intro a b h
  have := congrArg Fin.val h
  simp [aux] at this
  exact Fin.ext this

lemma core_ne_aux {x d : ℕ} (j : Fin (x + 1)) (α : Fin d) :
    core (d := d) j ≠ aux (x := x) α := by
  intro h
  have := congrArg Fin.val h
  simp [core, aux] at this
  omega

lemma lowCol_inj {x d : ℕ} : Function.Injective (lowCol (x := x) (d := d)) := by
  intro a b h; exact Fin.ext (by simpa [lowCol] using congrArg Fin.val h)

lemma highCol_inj {x d : ℕ} : Function.Injective (highCol (x := x) (d := d)) := by
  intro a b h
  have := congrArg Fin.val h
  simp [highCol] at this
  exact Fin.ext this

lemma lowCol_ne_highCol {x d : ℕ} (r : Fin d) (c : Fin (x + 1)) :
    lowCol (x := x) r ≠ highCol (d := d) c := by
  intro h
  have := congrArg Fin.val h
  simp [lowCol, highCol] at this
  omega

lemma lowList_length (x d : ℕ) : (lowList x d).length = d := by
  simp [lowList]

lemma finRange_eq_low_append_high (x d : ℕ) :
    List.finRange (x + d + 1) = lowList x d ++ (List.finRange (x + 1)).map (highCol (x := x) (d := d)) := by
  apply List.ext_getElem
  · simp [lowList]; omega
  · intro i hi1 hi2
    simp only [List.getElem_finRange, List.getElem_append, lowList, List.length_map, List.length_finRange]
    split_ifs with h
    · simp [lowCol]
    · simp only [List.getElem_map, List.getElem_finRange, highCol]
      apply Fin.ext; simp; omega

lemma exists_third_core {x : ℕ} (hx : 2 ≤ x) (a b : Fin (x + 1)) :
    ∃ w : Fin (x + 1), w ≠ a ∧ w ≠ b := by
  have hcard : 1 ≤ ((Finset.univ.erase a).erase b).card := by
    have h1 : (Finset.univ.erase a : Finset (Fin (x + 1))).card = x := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    have h2 : ((Finset.univ.erase a).erase b).card ≥ x - 1 := by
      have := Finset.pred_card_le_card_erase (s := Finset.univ.erase a) (a := b)
      omega
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase a).erase b).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  exact ⟨w, hw.2.1, hw.1⟩

lemma exists_other_core {x : ℕ} (hx : 1 ≤ x) (a : Fin (x + 1)) :
    ∃ w : Fin (x + 1), w ≠ a := by
  have hcard : 0 < (Finset.univ.erase a : Finset (Fin (x + 1))).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  exact ⟨w, (Finset.mem_erase.mp hw).1⟩

def coreBot (x d : ℕ) (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (j : Fin (x + 1)) : List (Fin (x + d + 1)) :=
  if swapped j then List.replicate d (highCol (σ j)) else lowList x d

lemma coreBot_length (x d : ℕ) (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (j : Fin (x + 1)) : (coreBot x d σ swapped j).length = d := by
  unfold coreBot
  split_ifs <;> simp [lowList_length]

def virtWithMid {x d : ℕ} (depth : ℕ) (mid : Option (List (Fin (x + d + 1))))
    (l : List (Fin (x + 1))) : List (Fin (x + d + 1)) :=
  match mid with
  | none => l.map (highCol (x := x) (d := d))
  | some M =>
      (l.map (highCol (x := x) (d := d))).take (x + 1 - depth - d) ++ M ++
      (l.map (highCol (x := x) (d := d))).drop (x + 1 - depth)

lemma virtWithMid_length {x d : ℕ} (depth : ℕ) (mid : Option (List (Fin (x + d + 1))))
    (l : List (Fin (x + 1)))
    (h : ∀ M, mid = some M → M.length = d ∧ depth + d ≤ x + 1 ∧ x + 1 - depth ≤ l.length) :
    (virtWithMid (x := x) (d := d) depth mid l).length = l.length := by
  cases mid with
  | none => simp [virtWithMid]
  | some M =>
    obtain ⟨hM, hd, hl⟩ := h M rfl
    simp only [virtWithMid, List.length_append, List.length_take, List.length_drop, List.length_map, hM]
    omega

lemma virtWithMid_append_singleton {x d : ℕ} (depth : ℕ) (mid : Option (List (Fin (x + d + 1))))
    (L : List (Fin (x + 1))) (c : Fin (x + 1))
    (h : ∀ M, mid = some M → depth + d ≤ x + 1 ∧ x + 1 - depth ≤ L.length) :
    virtWithMid (x := x) (d := d) depth mid (L ++ [c]) =
      virtWithMid (x := x) (d := d) depth mid L ++ [highCol (x := x) (d := d) c] := by
  cases mid with
  | none => simp [virtWithMid]
  | some M =>
    obtain ⟨hd, hL⟩ := h M rfl
    simp only [virtWithMid, List.map_append, List.map_singleton, List.append_assoc]
    have ht : (L.map (highCol (x := x) (d := d)) ++ [highCol c]).take (x + 1 - depth - d) =
        (L.map (highCol (x := x) (d := d))).take (x + 1 - depth - d) :=
      List.take_append_of_le_length (by simp; omega)
    have hdrop : (L.map (highCol (x := x) (d := d)) ++ [highCol c]).drop (x + 1 - depth) =
        (L.map (highCol (x := x) (d := d))).drop (x + 1 - depth) ++ [highCol c] :=
      List.drop_append_of_le_length (by simp; omega)
    rw [ht, hdrop]

lemma path_take_const {x L : ℕ} {P : ℕ → Config x}
    (hp : IsPath x L P) (t1 t2 : ℕ) (ht : t1 ≤ t2) (htL : t2 ≤ L)
    (j : Fin (x + 1)) (k : ℕ)
    (hge : ∀ t, t1 ≤ t → t ≤ t2 → k ≤ (P t j).length) :
    (P t2 j).take k = (P t1 j).take k := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction len with
  | zero => simp
  | succ len ih =>
    have hprev := ih (by omega) (fun t h1 h2 => hge t h1 (by omega))
    rw [← hprev]
    obtain ⟨a, b, hab, ha_ne, _, hupd⟩ := hp (t1 + len) (by omega)
    have hcur : k ≤ (P (t1 + len) j).length := hge (t1 + len) (by omega) (by omega)
    have hnxt : k ≤ (P (t1 + len + 1) j).length := hge (t1 + len + 1) (by omega) (by omega)
    rw [show t1 + (len + 1) = t1 + len + 1 by omega]
    rw [hupd] at hnxt ⊢
    by_cases hjb : j = b
    · subst hjb; simp only [Function.update_self, List.take_append_of_le_length hcur]
    · by_cases hja : j = a
      · subst hja
        simp only [Function.update_of_ne hab, Function.update_self] at hnxt ⊢
        have hne : P (t1 + len) j ≠ [] := ha_ne
        have hdl_len : k ≤ (P (t1 + len) j).dropLast.length := by
          simpa using hnxt
        conv_rhs => rw [← List.dropLast_append_getLast hne]
        rw [List.take_append_of_le_length hdl_len]
      · simp [hjb, hja]

lemma sim_stashed_aux {x d L : ℕ} {P : ℕ → Config x}
    (_hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (depth : Fin (x + 1) → ℕ) (mid : Fin (x + 1) → Option (List (Fin (x + d + 1))))
    (t1 : ℕ) :
    ∀ (len : ℕ) (s : Config (x + d)),
      t1 + len ≤ L →
      (∀ j M, mid j = some M →
        M.length = d ∧ depth j + d ≤ x + 1 ∧ ∀ t, t1 ≤ t → t ≤ t1 + len → x + 1 - depth j ≤ (P t j).length) →
      (∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (P t1 j)) →
      ∃ s' : Config (x + d),
        ReachLe (x + d) len s s' ∧
        (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (P (t1 + len) j)) ∧
        (∀ α : Fin d, s' (aux α) = s (aux α)) := by
  intro len
  induction len with
  | zero =>
    intro s _ _ hs
    exact ⟨s, reachLe_refl s, by simpa using hs, fun _ => rfl⟩
  | succ len ih =>
    intro s ht2L hmid_ok hs
    obtain ⟨s1, hr1, hs1_core, hs1_aux⟩ :=
      ih s (by omega) (fun j M hM => by
        obtain ⟨a, b, c⟩ := hmid_ok j M hM
        exact ⟨a, b, fun t h1 h2 => c t h1 (by omega)⟩) hs
    obtain ⟨a, b, hab, ha_ne, hb_lt, hupd⟩ := hPpath (t1 + len) (by omega)
    set La := (P (t1 + len) a).dropLast
    set ca := (P (t1 + len) a).getLast ha_ne
    have hPa : P (t1 + len) a = La ++ [ca] := (List.dropLast_append_getLast ha_ne).symm
    have hLa_len : ∀ M, mid a = some M → depth a + d ≤ x + 1 ∧ x + 1 - depth a ≤ La.length := by
      intro M hM
      obtain ⟨_, hd, hge⟩ := hmid_ok a M hM
      have hnxt := hge (t1 + len + 1) (by omega) (by omega)
      rw [hupd, Function.update_of_ne hab, Function.update_self] at hnxt
      exact ⟨hd, hnxt⟩
    have hLb_len : ∀ M, mid b = some M → depth b + d ≤ x + 1 ∧ x + 1 - depth b ≤ (P (t1 + len) b).length := by
      intro M hM
      obtain ⟨_, hd, hge⟩ := hmid_ok b M hM
      exact ⟨hd, hge (t1 + len) (by omega) (by omega)⟩
    have hsa : s1 (core a) = (coreBot x d σ swapped a ++ virtWithMid (depth a) (mid a) La) ++ [highCol ca] := by
      rw [hs1_core a, hPa, virtWithMid_append_singleton (depth a) (mid a) La ca hLa_len, List.append_assoc]
    have hsb_lt : (s1 (core b)).length < x + d + 1 := by
      rw [hs1_core b, List.length_append, coreBot_length,
          virtWithMid_length (depth b) (mid b) (P (t1 + len) b) (fun M hM => by
            obtain ⟨h1, h2, h3⟩ := hmid_ok b M hM
            exact ⟨h1, h2, h3 (t1 + len) (by omega) (by omega)⟩)]
      omega
    have hm := move_of_append (core_inj.ne hab) hsa hsb_lt
    set s2 := Function.update (Function.update s1 (core a)
      (coreBot x d σ swapped a ++ virtWithMid (depth a) (mid a) La))
      (core b) (s1 (core b) ++ [highCol ca])
    refine ⟨s2, reachLe_trans hr1 (reachLe_single hm), ?_, ?_⟩
    · intro j
      rw [show t1 + (len + 1) = t1 + len + 1 by omega, hupd]
      by_cases hjb : j = b
      · subst hjb
        simp only [s2, Function.update_self, hs1_core j]
        have hgl : (P (t1 + len) a).getLast! = ca := by
          rw [hPa]
          clear * -
          induction La with
          | nil => rfl
          | cons y ys ihy =>
            cases ys with
            | nil => rfl
            | cons z zs => simp [List.getLast!]
        rw [hgl, virtWithMid_append_singleton (depth j) (mid j) (P (t1 + len) j) ca hLb_len,
            List.append_assoc]
      · by_cases hja : j = a
        · subst hja
          simp only [s2, Function.update_of_ne (core_inj.ne hab), Function.update_of_ne hab,
                     Function.update_self, La]
        · simp only [s2, Function.update_of_ne (core_inj.ne hjb), Function.update_of_ne (core_inj.ne hja),
                     Function.update_of_ne hjb, Function.update_of_ne hja, hs1_core j]
    · intro α
      simp only [s2, Function.update_of_ne (core_ne_aux b α).symm,
                 Function.update_of_ne (core_ne_aux a α).symm, hs1_aux α]

lemma sim_stashed {x d L : ℕ} {P : ℕ → Config x}
    (hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (depth : Fin (x + 1) → ℕ) (mid : Fin (x + 1) → Option (List (Fin (x + d + 1))))
    (t1 t2 : ℕ) (ht12 : t1 ≤ t2) (ht2L : t2 ≤ L)
    (hmid_ok : ∀ j M, mid j = some M →
      M.length = d ∧ depth j + d ≤ x + 1 ∧ ∀ t, t1 ≤ t → t ≤ t2 → x + 1 - depth j ≤ (P t j).length)
    (s : Config (x + d))
    (hs : ∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (P t1 j)) :
    ∃ s' : Config (x + d),
      ReachLe (x + d) (t2 - t1) s s' ∧
      (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (P t2 j)) ∧
      (∀ α : Fin d, s' (aux α) = s (aux α)) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le ht12
  rw [Nat.add_sub_cancel_left]
  exact sim_stashed_aux hP0 hPpath σ swapped depth mid t1 len s ht2L hmid_ok hs

-- Helper: reverse of flatMap of reverses
lemma reverse_flatMap_reverse {α β : Type*} (f : α → List β) :
    ∀ l : List α, (l.flatMap (fun p => (f p).reverse)).reverse = l.reverse.flatMap f := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.reverse_append, List.flatMap_append, ih]

-- Open loop: opens a list of (event, stash_stack) pairs off top of aux α into core stacks
lemma open_loop {x d : ℕ} (hx : 2 ≤ x)
    (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (depth : Fin (x + 1) → ℕ)
    (cfg : Config x) (i0 : Fin (x + 1)) (α : Fin d)
    (hfull : ∀ j : Fin (x + 1), j ≠ i0 → (cfg j).length = x + 1) :
    ∀ (pairs : List (Fin (x + 1) × Fin (x + 1)))
      (s : Config (x + d)) (S Qbase : List (Fin (x + d + 1)))
      (mid : Fin (x + 1) → Option (List (Fin (x + d + 1)))),
      (pairs.map Prod.snd).Nodup →
      i0 ∉ pairs.map Prod.snd →
      (∀ p ∈ pairs, depth p.2 + d ≤ x + 1) →
      (∀ p ∈ pairs, mid p.2 = none) →
      (∀ j M, mid j = some M → M.length = d ∧ depth j + d ≤ x + 1) →
      s (core i0) = S →
      s (aux α) = Qbase ++ pairs.reverse.flatMap (fun p => List.replicate d (highCol (σ p.1))) →
      (∀ j : Fin (x + 1), j ≠ i0 →
        s (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (cfg j)) →
      Qbase.length + pairs.length * d ≤ x + d + 1 →
      (∀ p ∈ pairs, S.length + pairs.length * d + depth p.2 + d ≤ x + d + 1) →
      ∃ (s' : Config (x + d)) (mid' : Fin (x + 1) → Option (List (Fin (x + d + 1)))),
        ReachLe (x + d) ((pairs.map (fun p => 2 * depth p.2 + 8 * d)).sum) s s' ∧
        s' (core i0) = S ++ pairs.flatMap (fun p =>
          (((cfg p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d).reverse) ∧
        s' (aux α) = Qbase ∧
        (∀ β : Fin d, β ≠ α → s' (aux β) = s (aux β)) ∧
        (∀ j : Fin (x + 1), j ≠ i0 →
          s' (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid' j) (cfg j)) ∧
        (∀ p ∈ pairs, mid' p.2 = some (List.replicate d (highCol (σ p.1)))) ∧
        (∀ j, j ∉ pairs.map Prod.snd → mid' j = mid j) := by
  intro pairs
  induction pairs with
  | nil =>
    intro s S Qbase mid _ _ _ _ _ hi0 hα hcores _ _
    exact ⟨s, mid, reachLe_refl s, by simpa using hi0, by simpa using hα,
      fun _ _ => rfl, hcores, by simp, fun _ _ => rfl⟩
  | cons p rest ih =>
    intro s S Qbase mid hnd hi0_not hdep hmid_none hmid_ok hi0 hα hcores hcapQ hcapS
    rcases p with ⟨ek, uk⟩
    have huk_ne : uk ≠ i0 := fun h => hi0_not (by simp [h])
    have huk_not_rest : uk ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hdep_k : depth uk + d ≤ x + 1 := hdep (ek, uk) List.mem_cons_self
    have hmid_k : mid uk = none := hmid_none (ek, uk) List.mem_cons_self
    obtain ⟨w, hwi0, hwuk⟩ := exists_third_core hx i0 uk
    have hcfg_uk : (cfg uk).length = x + 1 := hfull uk huk_ne
    have hcfg_w : (cfg w).length = x + 1 := hfull w hwi0
    set full_uk := (cfg uk).map (highCol (x := x) (d := d))
    set U_k := coreBot x d σ swapped uk ++ full_uk.take (x + 1 - depth uk - d)
    set X_k := (full_uk.drop (x + 1 - depth uk - d)).take d
    set T_k := full_uk.drop (x + 1 - depth uk)
    have hfull_len : full_uk.length = x + 1 := by simp [full_uk, hcfg_uk]
    have hX_len : X_k.length = d := by simp [X_k, hfull_len]; omega
    have hT_len : T_k.length = depth uk := by simp [T_k, hfull_len]; omega
    have hU_len : U_k.length = d + (x + 1 - depth uk - d) := by
      simp [U_k, coreBot_length, hfull_len]; omega
    have huk_split : s (core uk) = U_k ++ X_k ++ T_k := by
      rw [hcores uk huk_ne, hmid_k]
      simp only [virtWithMid, U_k, X_k, T_k, List.append_assoc]
      congr 1
      change full_uk = _
      have h1 : full_uk = full_uk.take (x + 1 - depth uk - d) ++ full_uk.drop (x + 1 - depth uk - d) :=
        (List.take_append_drop _ _).symm
      have h2 : full_uk.drop (x + 1 - depth uk - d) =
          (full_uk.drop (x + 1 - depth uk - d)).take d ++ (full_uk.drop (x + 1 - depth uk - d)).drop d :=
        (List.take_append_drop d _).symm
      have h3 : (full_uk.drop (x + 1 - depth uk - d)).drop d = full_uk.drop (x + 1 - depth uk) := by
        rw [List.drop_drop, show x + 1 - depth uk - d + d = x + 1 - depth uk by omega]
      conv_lhs => rw [h1, h2, h3]
    have hsw_len : (s (core w)).length = x + d + 1 := by
      rw [hcores w hwi0, List.length_append, coreBot_length,
          virtWithMid_length (depth w) (mid w) (cfg w) (fun M hM => by
            obtain ⟨h1, h2⟩ := hmid_ok w M hM; exact ⟨h1, h2, by omega⟩), hcfg_w]
      omega
    set W_k := (s (core w)).take (x + 1)
    set Y_k := (s (core w)).drop (x + 1)
    have hw_split : s (core w) = W_k ++ Y_k := (List.take_append_drop (x + 1) _).symm
    have hW_len : W_k.length = x + 1 := by simp [W_k, hsw_len]
    have hY_len : Y_k.length = d := by simp [Y_k, hsw_len]
    set Q_rest := Qbase ++ rest.reverse.flatMap (fun q => List.replicate d (highCol (σ q.1)))
    set C_k := List.replicate d (highCol (σ ek))
    have hα_split : s (aux α) = Q_rest ++ C_k := by
      rw [hα]
      simp [Q_rest, C_k, List.reverse_cons, List.flatMap_append, List.append_assoc]
    have hQrest_len : Q_rest.length + d ≤ x + d + 1 := by
      have hflat : (rest.reverse.flatMap (fun q => List.replicate d (highCol (x := x) (d := d) (σ q.1)))).length =
          rest.length * d := by
        have : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
            (l.flatMap (fun q => List.replicate d (highCol (x := x) (d := d) (σ q.1)))).length = l.length * d := by
          intro l; induction l with
          | nil => simp
          | cons a as iha => simp [List.flatMap_cons, iha]; ring
        rw [this rest.reverse, List.length_reverse]
      simp only [Q_rest, List.length_append, hflat]
      simp only [List.length_cons] at hcapQ
      have : (rest.length + 1) * d = rest.length * d + d := by ring
      omega
    have hcapI : S.length + T_k.length + d ≤ x + d + 1 := by
      have h1 : S.length + ((ek, uk) :: rest).length * d + depth uk + d ≤ x + d + 1 :=
        hcapS (ek, uk) (List.mem_cons.mpr (Or.inl rfl))
      rw [hT_len]; omega
    have hm1 := gadget_open_one (core_ne_aux i0 α) (core_inj.ne huk_ne.symm)
      (core_inj.ne hwi0.symm) (core_ne_aux uk α).symm (core_ne_aux w α).symm
      (core_inj.ne hwuk.symm) S Q_rest C_k U_k X_k T_k W_k Y_k
      (by simp [C_k]) hX_len hY_len hi0 hα_split huk_split hw_split
      hcapI hQrest_len (by omega) (by omega)
    set s1 := Function.update (Function.update (Function.update s (core i0) (S ++ X_k.reverse))
      (aux α) Q_rest) (core uk) (U_k ++ C_k.reverse ++ T_k)
    set mid1 := Function.update mid uk (some C_k)
    have hC_rev : C_k.reverse = C_k := List.reverse_replicate
    have hs1_i0 : s1 (core i0) = S ++ X_k.reverse := by
      simp [s1, core_inj.ne huk_ne.symm, core_ne_aux i0 α]
    have hs1_α : s1 (aux α) = Q_rest := by
      simp [s1, (core_ne_aux uk α).symm]
    have hs1_cores : ∀ j : Fin (x + 1), j ≠ i0 →
        s1 (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid1 j) (cfg j) := by
      intro j hji0
      by_cases hjuk : j = uk
      · subst hjuk
        simp only [s1, mid1, Function.update_self, hC_rev, virtWithMid, U_k, T_k, full_uk, List.append_assoc]
      · simp only [s1, mid1, Function.update_of_ne (core_inj.ne hjuk),
                   Function.update_of_ne (core_ne_aux j α),
                   Function.update_of_ne (core_inj.ne hji0),
                   Function.update_of_ne hjuk, hcores j hji0]
    have hcapS_rest : ∀ q ∈ rest, (S ++ X_k.reverse).length + rest.length * d + depth q.2 + d ≤ x + d + 1 := by
      intro q hq
      have := hcapS q (List.mem_cons_of_mem _ hq)
      simp only [List.length_append, List.length_reverse, hX_len]
      simp only [List.length_cons] at this
      have : (rest.length + 1) * d = rest.length * d + d := by ring
      omega
    obtain ⟨s2, mid2, hr2, hs2_i0, hs2_α, hs2_aux, hs2_cores, hmid2_in, hmid2_out⟩ :=
      ih s1 (S ++ X_k.reverse) Qbase mid1 (List.nodup_cons.mp hnd).2
        (fun h => hi0_not (List.mem_cons_of_mem _ h))
        (fun q hq => hdep q (List.mem_cons_of_mem _ hq))
        (fun q hq => by
          have hqne : q.2 ≠ uk := fun h => huk_not_rest (h ▸ List.mem_map_of_mem hq)
          simp [mid1, hqne, hmid_none q (List.mem_cons_of_mem _ hq)])
        (fun j M hM => by
          by_cases hjuk : j = uk
          · subst hjuk; simp [mid1] at hM; subst hM; exact ⟨by simp [C_k], hdep_k⟩
          · simp [mid1, hjuk] at hM; exact hmid_ok j M hM)
        hs1_i0 hs1_α hs1_cores
        (by simp only [List.length_cons] at hcapQ; have h1 : (rest.length + 1) * d = rest.length * d + d := (by ring); omega)
        hcapS_rest
    refine ⟨s2, mid2, ?_, ?_, hs2_α, ?_, hs2_cores, ?_, ?_⟩
    · have htot := reachLe_trans hm1 hr2
      rw [hT_len] at htot
      simpa [List.map_cons, List.sum_cons] using htot
    · simpa [List.flatMap_cons, X_k, full_uk, List.append_assoc] using hs2_i0
    · intro β hβα
      rw [hs2_aux β hβα]
      simp [s1, (core_ne_aux uk β).symm, (core_ne_aux i0 β).symm, aux_inj.ne hβα]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hmid2_out uk huk_not_rest]; simp [mid1, C_k]
      · exact hmid2_in q hq'
    · intro j hj
      have hjuk : j ≠ uk := fun h => hj (by simp [h])
      have hjrest : j ∉ rest.map Prod.snd := fun h => hj (List.mem_cons_of_mem _ h)
      rw [hmid2_out j hjrest]; simp [mid1, hjuk]

-- Close loop: pops borrowed X_k off top of aux α, restores core u_k, collects lowList.reverse on core i_last
lemma close_loop {x d : ℕ} (hx : 2 ≤ x)
    (σ : Equiv.Perm (Fin (x + 1))) (swapped : Fin (x + 1) → Bool)
    (depth : Fin (x + 1) → ℕ)
    (cfg : Config x) (iL : Fin (x + 1)) (α : Fin d)
    (hfull : ∀ j : Fin (x + 1), j ≠ iL → (cfg j).length = x + 1) :
    ∀ (pairs : List (Fin (x + 1) × Fin (x + 1)))
      (s : Config (x + d)) (S Qbase : List (Fin (x + d + 1)))
      (mid : Fin (x + 1) → Option (List (Fin (x + d + 1)))),
      (pairs.map Prod.snd).Nodup →
      iL ∉ pairs.map Prod.snd →
      (∀ p ∈ pairs, depth p.2 + d ≤ x + 1) →
      (∀ p ∈ pairs, mid p.2 = some (lowList x d).reverse) →
      (∀ j M, mid j = some M → M.length = d ∧ depth j + d ≤ x + 1) →
      s (core iL) = S →
      s (aux α) = Qbase ++ pairs.reverse.flatMap (fun p =>
        ((cfg p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d) →
      (∀ j : Fin (x + 1), j ≠ iL →
        s (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (cfg j)) →
      Qbase.length + pairs.length * d ≤ x + d + 1 →
      (∀ p ∈ pairs, S.length + pairs.length * d + depth p.2 + d ≤ x + d + 1) →
      ∃ (s' : Config (x + d)) (mid' : Fin (x + 1) → Option (List (Fin (x + d + 1)))),
        ReachLe (x + d) ((pairs.map (fun p => 2 * depth p.2 + 6 * d)).sum) s s' ∧
        s' (core iL) = S ++ (List.replicate pairs.length (lowList x d).reverse).flatten ∧
        s' (aux α) = Qbase ∧
        (∀ β : Fin d, β ≠ α → s' (aux β) = s (aux β)) ∧
        (∀ j : Fin (x + 1), j ≠ iL →
          s' (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid' j) (cfg j)) ∧
        (∀ p ∈ pairs, mid' p.2 = none) ∧
        (∀ j, j ∉ pairs.map Prod.snd → mid' j = mid j) := by
  intro pairs
  induction pairs with
  | nil =>
    intro s S Qbase mid _ _ _ _ _ hiL hα hcores _ _
    exact ⟨s, mid, reachLe_refl s, by simpa using hiL, by simpa using hα,
      fun _ _ => rfl, hcores, by simp, fun _ _ => rfl⟩
  | cons p rest ih =>
    intro s S Qbase mid hnd hiL_not hdep hmid_low hmid_ok hiL hα hcores hcapQ hcapS
    rcases p with ⟨ek, uk⟩
    have huk_ne : uk ≠ iL := fun h => hiL_not (by simp [h])
    have huk_not_rest : uk ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hdep_k : depth uk + d ≤ x + 1 := hdep (ek, uk) List.mem_cons_self
    have hmid_k : mid uk = some (lowList x d).reverse := hmid_low (ek, uk) List.mem_cons_self
    obtain ⟨w, hwiL, hwuk⟩ := exists_third_core hx iL uk
    have hcfg_uk : (cfg uk).length = x + 1 := hfull uk huk_ne
    have hcfg_w : (cfg w).length = x + 1 := hfull w hwiL
    set full_uk := (cfg uk).map (highCol (x := x) (d := d))
    set U_k := coreBot x d σ swapped uk ++ full_uk.take (x + 1 - depth uk - d)
    set X_k := (full_uk.drop (x + 1 - depth uk - d)).take d
    set T_k := full_uk.drop (x + 1 - depth uk)
    set L_k := (lowList x d).reverse
    have hfull_len : full_uk.length = x + 1 := by simp [full_uk, hcfg_uk]
    have hX_len : X_k.length = d := by simp [X_k, hfull_len]; omega
    have hL_len : L_k.length = d := by simp [L_k, lowList_length]
    have hT_len : T_k.length = depth uk := by simp [T_k, hfull_len]; omega
    have hU_len : U_k.length = d + (x + 1 - depth uk - d) := by
      simp [U_k, coreBot_length, hfull_len]; omega
    have huk_split : s (core uk) = U_k ++ L_k ++ T_k := by
      rw [hcores uk huk_ne, hmid_k]
      simp only [virtWithMid, U_k, L_k, T_k, full_uk, List.append_assoc]
    have hsw_len : (s (core w)).length = x + d + 1 := by
      rw [hcores w hwiL, List.length_append, coreBot_length,
          virtWithMid_length (depth w) (mid w) (cfg w) (fun M hM => by
            obtain ⟨h1, h2⟩ := hmid_ok w M hM; exact ⟨h1, h2, by omega⟩), hcfg_w]
      omega
    set W_k := (s (core w)).take (x + 1)
    set Y_k := (s (core w)).drop (x + 1)
    have hw_split : s (core w) = W_k ++ Y_k := (List.take_append_drop (x + 1) _).symm
    have hW_len : W_k.length = x + 1 := by simp [W_k, hsw_len]
    have hY_len : Y_k.length = d := by simp [Y_k, hsw_len]
    set Q_rest := Qbase ++ rest.reverse.flatMap (fun q =>
      ((cfg q.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth q.2 - d) |>.take d)
    have hα_split : s (aux α) = Q_rest ++ X_k := by
      rw [hα]
      simp [Q_rest, X_k, full_uk, List.reverse_cons, List.flatMap_append, List.append_assoc]
    have hQrest_len : Q_rest.length + d ≤ x + d + 1 := by
      have hflat : (rest.reverse.flatMap (fun q =>
          ((cfg q.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth q.2 - d) |>.take d)).length =
          rest.length * d := by
        have hlen_each : ∀ q ∈ rest.reverse,
            (((cfg q.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth q.2 - d) |>.take d).length = d := by
          intro q hq
          rw [List.mem_reverse] at hq
          have hqne : q.2 ≠ iL := fun h => hiL_not (List.mem_cons_of_mem _ (h ▸ List.mem_map_of_mem hq))
          have hqd := hdep q (List.mem_cons_of_mem _ hq)
          simp [hfull q.2 hqne]; omega
        have : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
            (∀ q ∈ l, (((cfg q.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth q.2 - d) |>.take d).length = d) →
            (l.flatMap (fun q => ((cfg q.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth q.2 - d) |>.take d)).length = l.length * d := by
          intro l hl; induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
                       hl a List.mem_cons_self, iha (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
            ring
        rw [this rest.reverse hlen_each, List.length_reverse]
      simp only [Q_rest, List.length_append, hflat]
      simp only [List.length_cons] at hcapQ
      have : (rest.length + 1) * d = rest.length * d + d := by ring
      omega
    have hcapI : S.length + T_k.length + d ≤ x + d + 1 := by
      have h1 : S.length + ((ek, uk) :: rest).length * d + depth uk + d ≤ x + d + 1 :=
        hcapS (ek, uk) (List.mem_cons.mpr (Or.inl rfl))
      rw [hT_len]; omega
    have hm1 := gadget_close_one (core_ne_aux iL α) (core_inj.ne huk_ne.symm)
      (core_inj.ne hwiL.symm) (core_ne_aux uk α).symm (core_ne_aux w α).symm
      (core_inj.ne hwuk.symm) S Q_rest X_k U_k L_k T_k W_k Y_k
      hX_len hL_len hY_len hiL hα_split huk_split hw_split
      hcapI hQrest_len (by omega) (by omega)
    set s1 := Function.update (Function.update (Function.update s (core iL) (S ++ L_k))
      (aux α) Q_rest) (core uk) (U_k ++ X_k ++ T_k)
    set mid1 := Function.update mid uk none
    have huk_restored : U_k ++ X_k ++ T_k = coreBot x d σ swapped uk ++ full_uk := by
      simp only [U_k, X_k, T_k, List.append_assoc]
      congr 1
      have h1 : full_uk = full_uk.take (x + 1 - depth uk - d) ++ full_uk.drop (x + 1 - depth uk - d) :=
        (List.take_append_drop _ _).symm
      have h2 : full_uk.drop (x + 1 - depth uk - d) =
          (full_uk.drop (x + 1 - depth uk - d)).take d ++ (full_uk.drop (x + 1 - depth uk - d)).drop d :=
        (List.take_append_drop d _).symm
      have h3 : (full_uk.drop (x + 1 - depth uk - d)).drop d = full_uk.drop (x + 1 - depth uk) := by
        rw [List.drop_drop, show x + 1 - depth uk - d + d = x + 1 - depth uk by omega]
      conv_rhs => rw [h1, h2, h3]
    have hs1_iL : s1 (core iL) = S ++ L_k := by
      simp [s1, core_inj.ne huk_ne.symm, core_ne_aux iL α]
    have hs1_α : s1 (aux α) = Q_rest := by
      simp [s1, (core_ne_aux uk α).symm]
    have hs1_cores : ∀ j : Fin (x + 1), j ≠ iL →
        s1 (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid1 j) (cfg j) := by
      intro j hjiL
      by_cases hjuk : j = uk
      · subst hjuk
        simp only [s1, mid1, Function.update_self, virtWithMid, huk_restored, full_uk]
      · simp only [s1, mid1, Function.update_of_ne (core_inj.ne hjuk),
                   Function.update_of_ne (core_ne_aux j α),
                   Function.update_of_ne (core_inj.ne hjiL),
                   Function.update_of_ne hjuk, hcores j hjiL]
    have hcapS_rest : ∀ q ∈ rest, (S ++ L_k).length + rest.length * d + depth q.2 + d ≤ x + d + 1 := by
      intro q hq
      have := hcapS q (List.mem_cons_of_mem _ hq)
      simp only [List.length_append, hL_len]
      simp only [List.length_cons] at this
      have : (rest.length + 1) * d = rest.length * d + d := by ring
      omega
    obtain ⟨s2, mid2, hr2, hs2_iL, hs2_α, hs2_aux, hs2_cores, hmid2_in, hmid2_out⟩ :=
      ih s1 (S ++ L_k) Qbase mid1 (List.nodup_cons.mp hnd).2
        (fun h => hiL_not (List.mem_cons_of_mem _ h))
        (fun q hq => hdep q (List.mem_cons_of_mem _ hq))
        (fun q hq => by
          have hqne : q.2 ≠ uk := fun h => huk_not_rest (h ▸ List.mem_map_of_mem hq)
          simp [mid1, hqne, hmid_low q (List.mem_cons_of_mem _ hq)])
        (fun j M hM => by
          by_cases hjuk : j = uk
          · subst hjuk; simp [mid1] at hM
          · simp [mid1, hjuk] at hM; exact hmid_ok j M hM)
        hs1_iL hs1_α hs1_cores
        (by simp only [List.length_cons] at hcapQ; have h1 : (rest.length + 1) * d = rest.length * d + d := (by ring); omega)
        hcapS_rest
    refine ⟨s2, mid2, ?_, ?_, hs2_α, ?_, hs2_cores, ?_, ?_⟩
    · have htot := reachLe_trans hm1 hr2
      rw [hT_len] at htot
      simpa [List.map_cons, List.sum_cons] using htot
    · simpa [List.replicate_succ, List.flatten_cons, L_k, List.append_assoc] using hs2_iL
    · intro β hβα
      rw [hs2_aux β hβα]
      simp [s1, (core_ne_aux uk β).symm, (core_ne_aux iL β).symm, aux_inj.ne hβα]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hmid2_out uk huk_not_rest]; simp [mid1]
      · exact hmid2_in q hq'
    · intro j hj
      have hjuk : j ≠ uk := fun h => hj (by simp [h])
      have hjrest : j ∉ rest.map Prod.snd := fun h => hj (List.mem_cons_of_mem _ h)
      rw [hmid2_out j hjrest]; simp [mid1, hjuk]

-- Events loop inside a subgroup J
lemma events_loop {x d L : ℕ} (hx : 2 ≤ x) (hd : 1 ≤ d)
    {P : ℕ → Config x} (hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (τ : Fin (x + 1) → ℕ)
    (hτ_le : ∀ i, τ i ≤ L) (hτ_emp : ∀ i, P (τ i) i = [])
    (depth : Fin (x + 1) → ℕ) (t_start t_end : ℕ) (ht_end : t_end ≤ L) :
    ∀ (pairs : List (Fin (x + 1) × Fin (x + 1)))
      (t_cur : ℕ) (s : Config (x + d))
      (swapped : Fin (x + 1) → Bool)
      (mid : Fin (x + 1) → Option (List (Fin (x + d + 1)))),
      t_start ≤ t_cur →
      t_cur ≤ t_end →
      (pairs.map (fun p => τ p.1)).Pairwise (· < ·) →
      (∀ p ∈ pairs, t_cur ≤ τ p.1 ∧ τ p.1 ≤ t_end) →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2) →
      (∀ p ∈ pairs, swapped p.1 = false) →
      (∀ p ∈ pairs, mid p.2 = some (List.replicate d (highCol (σ p.1)))) →
      (∀ j M, mid j = some M →
        M.length = d ∧ depth j + d ≤ x + 1 ∧
        (∀ t, t_start ≤ t → t ≤ t_end → x + 1 - depth j ≤ (P t j).length) ∧
        (∀ p ∈ pairs, j ≠ p.1)) →
      (s (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 →
      (∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid j) (P t_cur j)) →
      ∃ (s' : Config (x + d)) (swapped' : Fin (x + 1) → Bool) (mid' : Fin (x + 1) → Option (List (Fin (x + d + 1)))) (t_last : ℕ),
        (∀ hne : pairs ≠ [], t_last = τ (pairs.getLast hne).1) ∧
        (pairs = [] → t_last = t_cur) ∧
        t_cur ≤ t_last ∧ t_last ≤ t_end ∧
        ReachLe (x + d) ((t_last - t_cur) + (pairs.map (fun p => 2 * depth p.2 + 7 * d)).sum) s s' ∧
        (∀ α : Fin d, s' (aux α) = s (aux α)) ∧
        (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped' j ++ virtWithMid (depth j) (mid' j) (P t_last j)) ∧
        (∀ p ∈ pairs, swapped' p.1 = true ∧ mid' p.2 = some (lowList x d).reverse) ∧
        (∀ j, j ∉ pairs.map Prod.fst → swapped' j = swapped j) ∧
        (∀ j, j ∉ pairs.map Prod.snd → mid' j = mid j) := by
  intro pairs
  induction pairs with
  | nil =>
    intro t_cur s swapped mid _ hle _ _ _ _ _ _ _ _ hs
    exact ⟨s, swapped, mid, t_cur, fun h => absurd rfl h, fun _ => rfl, le_rfl, hle,
      by simpa using reachLe_refl s, fun _ => rfl, hs, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
    intro t_cur s swapped mid hts hte hpw hbounds hnd hdisj hsw hmid_in hmid_ok ha0 hs
    rcases p with ⟨ek, uk⟩
    have htek : t_cur ≤ τ ek ∧ τ ek ≤ t_end := hbounds (ek, uk) List.mem_cons_self
    obtain ⟨s1, hr1, hs1_core, hs1_aux⟩ :=
      sim_stashed hP0 hPpath σ swapped depth mid t_cur (τ ek) htek.1 (by omega)
        (fun j M hM => by
          obtain ⟨a, b, c, _⟩ := hmid_ok j M hM
          exact ⟨a, b, fun t h1 h2 => c t (by omega) (by omega)⟩) s hs
    have hek_uk : ek ≠ uk := hdisj (ek, uk) List.mem_cons_self (ek, uk) List.mem_cons_self
    obtain ⟨w, hwek, hwuk⟩ := exists_third_core hx ek uk
    obtain ⟨hinv_len, hinv_sum⟩ := path_invariants hP0 hPpath (τ ek) (hτ_le ek)
    have hfull_ek : ∀ j : Fin (x + 1), j ≠ ek → (P (τ ek) j).length = x + 1 :=
      empty_implies_others_full hinv_len hinv_sum (hτ_emp ek)
    have hmid_ek : mid ek = none := by
      cases hm : mid ek with
      | none => rfl
      | some M => exact absurd rfl ((hmid_ok ek M hm).2.2.2 (ek, uk) List.mem_cons_self)
    have hs1_ek : s1 (core ek) = lowList x d := by
      rw [hs1_core ek, hmid_ek, hτ_emp ek]
      simp [coreBot, hsw (ek, uk) List.mem_cons_self, virtWithMid]
    have hmid_uk : mid uk = some (List.replicate d (highCol (σ ek))) :=
      hmid_in (ek, uk) List.mem_cons_self
    have hdep_uk : depth uk + d ≤ x + 1 := (hmid_ok uk _ hmid_uk).2.1
    set full_uk := (P (τ ek) uk).map (highCol (x := x) (d := d))
    set U_k := coreBot x d σ swapped uk ++ full_uk.take (x + 1 - depth uk - d)
    set C_k := List.replicate d (highCol (σ ek))
    set T_k := full_uk.drop (x + 1 - depth uk)
    have hfull_uk : full_uk.length = x + 1 := by simp [full_uk, hfull_ek uk hek_uk.symm]
    have hU_len : U_k.length = d + (x + 1 - depth uk - d) := by
      simp [U_k, coreBot_length, hfull_uk]; omega
    have hT_len : T_k.length = depth uk := by simp [T_k, hfull_uk]; omega
    have hs1_uk : s1 (core uk) = U_k ++ C_k ++ T_k := by
      rw [hs1_core uk, hmid_uk]
      simp only [virtWithMid, U_k, C_k, T_k, full_uk, List.append_assoc]
    have hsw_len : (s1 (core w)).length = x + d + 1 := by
      rw [hs1_core w, List.length_append, coreBot_length,
          virtWithMid_length (depth w) (mid w) (P (τ ek) w) (fun M hM => by
            obtain ⟨a, b, c, _⟩ := hmid_ok w M hM
            exact ⟨a, b, c (τ ek) (by omega) htek.2⟩), hfull_ek w hwek]
      omega
    set W_k := (s1 (core w)).take (x + 1)
    set Y_k := (s1 (core w)).drop (x + 1)
    have hw_split : s1 (core w) = W_k ++ Y_k := (List.take_append_drop (x + 1) _).symm
    have hW_len : W_k.length = x + 1 := by simp [W_k, hsw_len]
    have hY_len : Y_k.length = d := by simp [Y_k, hsw_len]
    have ha0_len : (s1 (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 := by
      rw [hs1_aux ⟨0, hd⟩]; exact ha0
    have hswap := gadget_event_swap (core_ne_aux ek ⟨0, hd⟩) (core_inj.ne hek_uk)
      (core_inj.ne hwek.symm) (core_ne_aux uk ⟨0, hd⟩).symm (core_ne_aux w ⟨0, hd⟩).symm
      (core_inj.ne hwuk.symm) (lowList x d) (s1 (aux ⟨0, hd⟩)) U_k C_k T_k W_k Y_k
      (lowList_length x d) (by simp [C_k]) hY_len hs1_ek rfl hs1_uk hw_split
      ha0_len (by omega) (by omega) (by omega)
    set s2 := Function.update (Function.update s1 (core ek) C_k) (core uk) (U_k ++ (lowList x d).reverse ++ T_k)
    set swapped1 := Function.update swapped ek true
    set mid1 := Function.update mid uk (some (lowList x d).reverse)
    have hs2_cores : ∀ j : Fin (x + 1),
        s2 (core j) = coreBot x d σ swapped1 j ++ virtWithMid (depth j) (mid1 j) (P (τ ek) j) := by
      intro j
      by_cases hjuk : j = uk
      · subst hjuk
        simp only [s2, coreBot, swapped1, mid1, Function.update_self, Function.update_of_ne hek_uk.symm,
                   virtWithMid, U_k, T_k, full_uk, List.append_assoc]
      · by_cases hjek : j = ek
        · subst hjek
          simp only [s2, swapped1, mid1, Function.update_of_ne (core_inj.ne hek_uk),
                     Function.update_self, Function.update_of_ne hek_uk, hmid_ek, hτ_emp j]
          simp [coreBot, virtWithMid, C_k]
        · simp only [s2, coreBot, swapped1, mid1, Function.update_of_ne (core_inj.ne hjuk),
                     Function.update_of_ne (core_inj.ne hjek), Function.update_of_ne hjuk,
                     Function.update_of_ne hjek, hs1_core j]
    have hs2_aux : ∀ α : Fin d, s2 (aux α) = s (aux α) := by
      intro α
      simp only [s2, Function.update_of_ne (core_ne_aux uk α).symm,
                 Function.update_of_ne (core_ne_aux ek α).symm, hs1_aux α]
    have hek_not_rest : ∀ q ∈ rest, ek ≠ q.1 := by
      intro q hq heq
      have hlt := (List.pairwise_cons.mp (by simpa [List.map_cons] using hpw)).1 (τ q.1)
        (List.mem_map_of_mem (f := fun p : Fin (x + 1) × Fin (x + 1) => τ p.1) hq)
      rw [heq] at hlt; omega
    have huk_not_rest : uk ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd).1
    obtain ⟨s3, swapped2, mid2, t_last, hlast_ne, hlast_nil, hle_last, hlast_end, hr3,
            hs3_aux, hs3_cores, hin3, hout_sw, hout_mid⟩ :=
      ih (τ ek) s2 swapped1 mid1 (by omega) htek.2
        (List.pairwise_cons.mp (by simpa [List.map_cons] using hpw)).2
        (fun q hq => by
          have hlt := (List.pairwise_cons.mp (by simpa [List.map_cons] using hpw)).1 (τ q.1)
            (List.mem_map_of_mem (f := fun p : Fin (x + 1) × Fin (x + 1) => τ p.1) hq)
          exact ⟨by omega, (hbounds q (List.mem_cons_of_mem _ hq)).2⟩)
        (List.nodup_cons.mp hnd).2
        (fun q1 hq1 q2 hq2 => hdisj q1 (List.mem_cons_of_mem _ hq1) q2 (List.mem_cons_of_mem _ hq2))
        (fun q hq => by
          simp [swapped1, (hek_not_rest q hq).symm, hsw q (List.mem_cons_of_mem _ hq)])
        (fun q hq => by
          have hqne : q.2 ≠ uk := fun h => huk_not_rest (h ▸ List.mem_map_of_mem hq)
          simp [mid1, hqne, hmid_in q (List.mem_cons_of_mem _ hq)])
        (fun j M hM => by
          by_cases hjuk : j = uk
          · subst hjuk
            simp [mid1] at hM; subst hM
            obtain ⟨_, b, c, _⟩ := hmid_ok j _ hmid_uk
            exact ⟨by simp [lowList_length], b, c, fun q hq =>
              (hdisj q (List.mem_cons_of_mem _ hq) (ek, j) List.mem_cons_self).symm⟩
          · simp [mid1, hjuk] at hM
            obtain ⟨a, b, c, hneq⟩ := hmid_ok j M hM
            exact ⟨a, b, c, fun q hq => hneq q (List.mem_cons_of_mem _ hq)⟩)
        (by rw [hs2_aux ⟨0, hd⟩]; exact ha0)
        hs2_cores
    refine ⟨s3, swapped2, mid2, t_last, ?_, fun h => absurd h (List.cons_ne_nil _ _),
            by omega, hlast_end, ?_, ?_, hs3_cores, ?_, ?_, ?_⟩
    · intro _
      cases rest with
      | nil => exact hlast_nil rfl
      | cons r rs => simpa [List.getLast_cons (List.cons_ne_nil r rs)] using hlast_ne (List.cons_ne_nil r rs)
    · have htot := reachLe_trans (reachLe_trans hr1 hswap) hr3
      refine reachLe_mono ?_ htot
      rw [hT_len]
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro α; rw [hs3_aux α, hs2_aux α]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · constructor
        · have hek_nf : ek ∉ rest.map Prod.fst := fun h => by
            rw [List.mem_map] at h
            obtain ⟨r, hr, hr1⟩ := h
            exact hek_not_rest r hr hr1.symm
          rw [hout_sw ek hek_nf]; simp [swapped1]
        · rw [hout_mid uk huk_not_rest]; simp [mid1]
      · exact hin3 q hq'
    · intro j hj
      have hjek : j ≠ ek := fun h => hj (by simp [h])
      have hjr : j ∉ rest.map Prod.fst := fun h => hj (List.mem_cons_of_mem _ h)
      rw [hout_sw j hjr]; simp [swapped1, hjek]
    · intro j hj
      have hjuk : j ≠ uk := fun h => hj (by simp [h])
      have hjr : j ∉ rest.map Prod.snd := fun h => hj (List.mem_cons_of_mem _ h)
      rw [hout_mid j hjr]; simp [mid1, hjuk]

-- Processing ONE subgroup J on aux α
lemma process_subgroup {x d L : ℕ} (hx : 2 ≤ x) (hd : 1 ≤ d)
    {P : ℕ → Config x} (hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (τ : Fin (x + 1) → ℕ)
    (hτ_le : ∀ i, τ i ≤ L) (hτ_emp : ∀ i, P (τ i) i = [])
    (α : Fin d) (J : List (Fin (x + 1))) (hJne : J ≠ [])
    (hJpw : (J.map τ).Pairwise (· < ·))
    (t_prev : ℕ) (ht_prev : t_prev ≤ τ (J.head hJne))
    (s : Config (x + d)) (swapped : Fin (x + 1) → Bool)
    (Bot Rem : List (Fin (x + d + 1)))
    (hsw_J : ∀ e ∈ J, swapped e = false)
    (hs_cores : ∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ (P t_prev j).map highCol)
    (hs_α : s (aux α) = Bot ++ Rem ++ J.reverse.flatMap (fun e => List.replicate d (highCol (σ e))))
    (hA0_free : (s (aux ⟨0, hd⟩)).length + d ≤ x + d + 1)
    (hAα_cap : (s (aux α)).length + (if α.val = 0 then d else 0) ≤ x + d + 1)
    (hJ_small : 2 * J.length ≤ x + 1)
    (hspan_fit : let span := τ (J.getLast hJne) - τ (J.head hJne)
      (2 + 2 * span / (x + 1)) + d + J.length * d + 2 * d ≤ x + 1) :
    let span := τ (J.getLast hJne) - τ (J.head hJne)
    ∃ (s' : Config (x + d)) (swapped' : Fin (x + 1) → Bool) (Low : List (Fin (x + d + 1))),
      Low.length = J.length * d ∧
      Multiset.ofList Low = J.length • Multiset.ofList (lowList x d) ∧
      ReachLe (x + d)
        ((τ (J.getLast hJne) - t_prev) +
         2 * (x + d + 1) + 2 * d +
         J.length * (6 * (2 + 2 * span / (x + 1)) + 27 * d)) s s' ∧
      s' (aux α) = Bot ++ Low ++ Rem ∧
      (∀ β : Fin d, β ≠ α → s' (aux β) = s (aux β)) ∧
      (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped' j ++ (P (τ (J.getLast hJne)) j).map highCol) ∧
      (∀ e ∈ J, swapped' e = true) ∧
      (∀ j, j ∉ J → swapped' j = swapped j) := by
  intro span
  set t_start := τ (J.head hJne)
  set t_end := τ (J.getLast hJne)
  have ht_le : t_start ≤ t_end := by
    cases hJ : J with
    | nil => exact absurd hJ hJne
    | cons e0 es =>
      cases es with
      | nil => simp [t_start, t_end, hJ]
      | cons e1 es' =>
        have hmem : (e0 :: e1 :: es').getLast (List.cons_ne_nil _ _) ∈ e1 :: es' := by
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact List.getLast_mem (List.cons_ne_nil _ _)
        have hpw' := hJ ▸ hJpw
        have hlt := (List.pairwise_cons.mp (by simpa [List.map_cons] using hpw')).1
          (τ ((e0 :: e1 :: es').getLast (List.cons_ne_nil _ _))) (List.mem_map_of_mem hmem)
        simp only [t_start, t_end, hJ, List.head_cons]
        omega
  have hts_end : t_start + span = t_end := by omega
  have ht_end_L : t_end ≤ L := hτ_le _
  obtain ⟨s0, hr0, hs0_cores, hs0_aux⟩ :=
    sim_stashed hP0 hPpath σ swapped (fun _ => 0) (fun _ => none) t_prev t_start ht_prev (by omega)
      (fun _ _ h => absurd h (by simp)) s
      (fun j => by simpa [virtWithMid] using hs_cores j)
  obtain ⟨U, hU_len, hU_nd, hU_dep⟩ :=
    select_stash_stacks hP0 hPpath t_start span J.length (by omega) hJ_small
  set depth : Fin (x + 1) → ℕ := fun j => (x + 1) - minLen P t_start span j
  set B := 2 + 2 * span / (x + 1)
  have hB_fit : B + d + J.length * d + 2 * d ≤ x + 1 := hspan_fit
  have hJ_bounds : ∀ e ∈ J, t_start ≤ τ e ∧ τ e ≤ t_end := by
    intro e he
    have h1 : t_start ≤ τ e := by
      cases hJ : J with
      | nil => exact absurd hJ hJne
      | cons e0 es =>
        rw [hJ] at he hJpw
        rcases List.mem_cons.mp he with rfl | hes
        · simp [t_start, hJ]
        · have hlt := (List.pairwise_cons.mp (by simpa [List.map_cons] using hJpw)).1 (τ e)
            (List.mem_map_of_mem hes)
          simp only [t_start, hJ, List.head_cons]; omega
    have h2 : τ e ≤ t_end := by
      have hsplit : ∃ pref, J = pref ++ [J.getLast hJne] :=
        ⟨J.dropLast, (List.dropLast_append_getLast hJne).symm⟩
      obtain ⟨pref, hpref⟩ := hsplit
      rw [hpref] at he hJpw
      rcases List.mem_append.mp he with hpe | hlast
      · rw [List.map_append, List.pairwise_append] at hJpw
        have hlt := hJpw.2.2 (τ e) (List.mem_map_of_mem hpe) (τ (J.getLast hJne)) (by simp)
        omega
      · simp at hlast; subst hlast; exact le_rfl
    exact ⟨h1, h2⟩
  have hU_disj_J : ∀ e ∈ J, ∀ u ∈ U, e ≠ u := by
    intro e he u hu heq
    subst heq
    have hbd := hJ_bounds e he
    have hml : minLen P t_start span e ≤ 0 := by
      have := minLen_le P t_start span e (τ e) hbd.1 (by omega)
      rw [hτ_emp e] at this
      simpa using this
    have hdep_e : depth e = x + 1 := by simp [depth]; omega
    have hdep_u := hU_dep e hu
    change depth e ≤ B at hdep_u
    omega
  set pairs := J.zip U
  have hp_len : pairs.length = J.length := by simp [pairs, hU_len]
  have hp_fst : pairs.map Prod.fst = J := List.map_fst_zip (by omega)
  have hp_snd : pairs.map Prod.snd = U := List.map_snd_zip (by omega)
  have hi0_mem : J.head hJne ∈ J := List.head_mem hJne
  have hiL_mem : J.getLast hJne ∈ J := List.getLast_mem hJne
  have hinv0 := path_invariants hP0 hPpath t_start (by omega)
  have hfull0 : ∀ j : Fin (x + 1), j ≠ J.head hJne → (P t_start j).length = x + 1 :=
    empty_implies_others_full hinv0.1 hinv0.2 (hτ_emp (J.head hJne))
  have hs0_i0 : s0 (core (J.head hJne)) = lowList x d := by
    rw [hs0_cores (J.head hJne), hτ_emp (J.head hJne)]
    simp [coreBot, hsw_J _ hi0_mem, virtWithMid]
  have hs0_α : s0 (aux α) = Bot ++ Rem ++ pairs.reverse.flatMap (fun p => List.replicate d (highCol (σ p.1))) := by
    rw [hs0_aux α, hs_α]
    congr 1
    have h1 : pairs.reverse.flatMap (fun p => List.replicate d (highCol (x := x) (d := d) (σ p.1))) =
        (pairs.map Prod.fst).reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e))) := by
      rw [← List.map_reverse, List.flatMap_map]
    rw [h1, hp_fst]
  have hflatJ_len : (J.reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = J.length * d := by
    have : ∀ l : List (Fin (x + 1)), (l.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = l.length * d := by
      intro l; induction l with
      | nil => simp
      | cons a as iha => simp [List.flatMap_cons, iha]; ring
    rw [this J.reverse, List.length_reverse]
  have hBotRem : Bot.length + Rem.length + J.length * d + (if α.val = 0 then d else 0) ≤ x + d + 1 := by
    rw [hs_α, List.length_append, List.length_append, hflatJ_len] at hAα_cap
    exact hAα_cap
  have hpair_dep : ∀ p ∈ pairs, depth p.2 ≤ B := fun p hp =>
    hU_dep p.2 (hp_snd ▸ List.mem_map_of_mem hp)
  -- Step 1: open_loop + bulk_move back to aux α
  obtain ⟨s1, mid1, hr1, hs1_i0, hs1_α, hs1_aux_ne, hs1_cores_ne, hmid1_in, hmid1_out⟩ :=
    open_loop hx σ swapped depth (P t_start) (J.head hJne) α hfull0
      pairs s0 (lowList x d) (Bot ++ Rem) (fun _ => none)
      (hp_snd ▸ hU_nd) (fun h => hU_disj_J _ hi0_mem _ (hp_snd ▸ h) rfl)
      (fun p hp => by have := hpair_dep p hp; omega)
      (fun _ _ => rfl) (fun _ _ h => absurd h (by simp))
      hs0_i0 hs0_α
      (fun j _ => by simpa [virtWithMid] using hs0_cores j)
      (by simp only [List.length_append, hp_len]; omega)
      (fun p hp => by have := hpair_dep p hp; rw [lowList_length, hp_len]; omega)
  set X_flat := pairs.flatMap (fun p =>
    (((P t_start p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d).reverse)
  have hX_flat_len : X_flat.length = J.length * d := by
    have h1 : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
        (∀ p ∈ l, p.2 ≠ J.head hJne ∧ depth p.2 + d ≤ x + 1) →
        (l.flatMap (fun p => (((P t_start p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d).reverse)).length =
          l.length * d := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        obtain ⟨hne, hdp⟩ := hl a List.mem_cons_self
        have hlen_a : ((((P t_start a.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth a.2 - d) |>.take d).reverse).length = d := by
          simp [hfull0 a.2 hne]; omega
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hlen_a,
                   iha (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
        ring
    rw [← hp_len]
    exact h1 pairs (fun p hp => ⟨(hU_disj_J _ hi0_mem _ (hp_snd ▸ List.mem_map_of_mem hp)).symm,
      by have := hpair_dep p hp; omega⟩)
  have hbm1 := bulk_move (s := s1) (core_ne_aux (J.head hJne) α) (lowList x d) X_flat hs1_i0
    (by rw [hs1_α, List.length_append, hX_flat_len]; omega)
  set s2 := Function.update (Function.update s1 (core (J.head hJne)) (lowList x d))
    (aux α) (s1 (aux α) ++ X_flat.reverse)
  have hs2_cores : ∀ j : Fin (x + 1),
      s2 (core j) = coreBot x d σ swapped j ++ virtWithMid (depth j) (mid1 j) (P t_start j) := by
    intro j
    by_cases hj : j = J.head hJne
    · subst hj
      have hmid_i0 : mid1 (J.head hJne) = none :=
        hmid1_out (J.head hJne) (fun h => hU_disj_J _ hi0_mem _ (hp_snd ▸ h) rfl)
      simp only [s2, Function.update_of_ne (core_ne_aux _ α), Function.update_self,
                 hmid_i0, t_start, hτ_emp (J.head hJne), coreBot, hsw_J _ hi0_mem, virtWithMid]
      simp
    · simp only [s2, Function.update_of_ne (core_ne_aux j α),
                 Function.update_of_ne (core_inj.ne hj), hs1_cores_ne j hj]
  have hs2_α : s2 (aux α) = Bot ++ Rem ++ pairs.reverse.flatMap (fun p =>
      ((P t_start p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d) := by
    simp only [s2, Function.update_self, hs1_α, X_flat, reverse_flatMap_reverse]
  have hs2_aux_ne : ∀ β : Fin d, β ≠ α → s2 (aux β) = s (aux β) := by
    intro β hβα
    simp only [s2, Function.update_of_ne (aux_inj.ne hβα),
               Function.update_of_ne (core_ne_aux _ β).symm, hs1_aux_ne β hβα, hs0_aux β]
  have hs2_a0 : (s2 (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 := by
    by_cases h0 : (⟨0, hd⟩ : Fin d) = α
    · subst h0
      simp only [s2, Function.update_self, hs1_α, List.length_append, List.length_reverse, hX_flat_len]
      simp only [↓reduceIte] at hBotRem
      omega
    · rw [hs2_aux_ne ⟨0, hd⟩ h0]; exact hA0_free
  -- Step 2: events_loop through J
  have hmid1_ok : ∀ j M, mid1 j = some M →
      M.length = d ∧ depth j + d ≤ x + 1 ∧
      (∀ t, t_start ≤ t → t ≤ t_end → x + 1 - depth j ≤ (P t j).length) ∧
      (∀ p ∈ pairs, j ≠ p.1) := by
    intro j M hM
    by_cases hjU : j ∈ U
    · have hj_mem : j ∈ pairs.map Prod.snd := hp_snd.symm ▸ hjU
      rw [List.mem_map] at hj_mem
      obtain ⟨p, hp, rfl⟩ := hj_mem
      have heq := hmid1_in p hp
      rw [hM] at heq
      have hM_eq := Option.some.inj heq.symm
      subst hM_eq
      refine ⟨by simp, by have := hpair_dep p hp; omega, ?_, ?_⟩
      · intro t ht1 ht2
        have h1 := minLen_le P t_start span p.2 t ht1 (by omega)
        have h2 : minLen P t_start span p.2 ≤ x + 1 := by
          have := minLen_le P t_start span p.2 t_start le_rfl (by omega)
          have := hinv0.1 p.2; omega
        simp only [depth]; omega
      · intro q hq
        exact (hU_disj_J q.1 (hp_fst ▸ List.mem_map_of_mem hq) p.2 hjU).symm
    · rw [hmid1_out j (hp_snd.symm ▸ hjU)] at hM
      simp at hM
  obtain ⟨s3, swapped1, mid2, t_last, hlast_ne, _, _, _, hr3, hs3_aux, hs3_cores, hin3, hout_sw, hout_mid⟩ :=
    events_loop hx hd hP0 hPpath σ τ hτ_le hτ_emp depth t_start t_end ht_end_L
      pairs t_start s2 swapped mid1 le_rfl ht_le
      (by
        have hmap : pairs.map (fun p => τ p.1) = J.map τ := by
          rw [← hp_fst, List.map_map]; rfl
        rw [hmap]; exact hJpw)
      (fun p hp => hJ_bounds p.1 (hp_fst ▸ List.mem_map_of_mem hp))
      (hp_snd ▸ hU_nd)
      (fun p hp q hq => hU_disj_J p.1 (hp_fst ▸ List.mem_map_of_mem hp) q.2 (hp_snd ▸ List.mem_map_of_mem hq))
      (fun p hp => hsw_J p.1 (hp_fst ▸ List.mem_map_of_mem hp))
      hmid1_in hmid1_ok hs2_a0 hs2_cores
  have hpairs_ne : pairs ≠ [] := by
    intro h; have := congrArg List.length h; simp [hp_len] at this; exact hJne this
  have ht_last_eq : t_last = t_end := by
    rw [hlast_ne hpairs_ne]
    have : (pairs.getLast hpairs_ne).1 = J.getLast hJne := by
      have h1 := List.getLast_map (f := Prod.fst) (l := pairs) (by rw [hp_fst]; exact hJne)
      simp only [hp_fst] at h1
      exact h1.symm
    rw [this]
  subst ht_last_eq
  -- Step 3: close_loop + rotate_under (with optional park on aux 0 if α ≠ 0)
  have hinv_end := path_invariants hP0 hPpath t_end ht_end_L
  have hfull_end : ∀ j : Fin (x + 1), j ≠ J.getLast hJne → (P t_end j).length = x + 1 :=
    empty_implies_others_full hinv_end.1 hinv_end.2 (hτ_emp (J.getLast hJne))
  have hborrowed_eq : ∀ p ∈ pairs,
      (((P t_start p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d)).take d =
      (((P t_end p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d)).take d := by
    intro p hp
    have hge : ∀ t, t_start ≤ t → t ≤ t_end → x + 1 - depth p.2 ≤ (P t p.2).length := by
      intro t ht1 ht2
      have h1 := minLen_le P t_start span p.2 t ht1 (by omega)
      have h2 : minLen P t_start span p.2 ≤ x + 1 := by
        have := minLen_le P t_start span p.2 t_start le_rfl (by omega)
        have := hinv0.1 p.2; omega
      simp only [depth]; omega
    have htk := path_take_const hPpath t_start t_end ht_le ht_end_L p.2 (x + 1 - depth p.2) hge
    have hdp := hpair_dep p hp
    have hsub : ∀ l : List (Fin (x + 1)), x + 1 - depth p.2 ≤ l.length →
        ((l.map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d)).take d =
        (((l.take (x + 1 - depth p.2)).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d)).take d := by
      intro l hl
      rw [List.map_take, List.drop_take, List.take_take, min_eq_left (by omega)]
    rw [hsub (P t_start p.2) (hge t_start le_rfl ht_le),
        hsub (P t_end p.2) (hge t_end ht_le le_rfl), htk]
  have hs3_α : s3 (aux α) = Bot ++ Rem ++ pairs.reverse.flatMap (fun p =>
      ((P t_end p.2).map (highCol (x := x) (d := d))).drop (x + 1 - depth p.2 - d) |>.take d) := by
    rw [hs3_aux α, hs2_α]
    congr 1
    refine List.flatMap_congr fun p hp => hborrowed_eq p (List.mem_reverse.mp hp)
  have hsw1_J : ∀ e ∈ J, swapped1 e = true := fun e he => by
    have : e ∈ pairs.map Prod.fst := hp_fst.symm ▸ he
    rw [List.mem_map] at this
    obtain ⟨p, hp, rfl⟩ := this
    exact (hin3 p hp).1
  have hsw1_out : ∀ j, j ∉ J → swapped1 j = swapped j := fun j hj =>
    hout_sw j (hp_fst.symm ▸ hj)
  have hmid2_ok : ∀ j M, mid2 j = some M → M.length = d ∧ depth j + d ≤ x + 1 := by
    intro j M hM
    by_cases hjU : j ∈ U
    · have : j ∈ pairs.map Prod.snd := hp_snd.symm ▸ hjU
      rw [List.mem_map] at this
      obtain ⟨p, hp, rfl⟩ := this
      have heq := (hin3 p hp).2
      rw [hM] at heq
      have hM_eq := Option.some.inj heq.symm
      subst hM_eq
      exact ⟨by simp [lowList_length], by have := hpair_dep p hp; omega⟩
    · rw [hout_mid j (hp_snd.symm ▸ hjU)] at hM
      obtain ⟨a, b, _, _⟩ := hmid1_ok j M hM
      exact ⟨a, b⟩
  have hmid2_iL : mid2 (J.getLast hJne) = none := by
    rw [hout_mid (J.getLast hJne) (fun h => hU_disj_J _ hiL_mem _ (hp_snd ▸ h) rfl)]
    exact hmid1_out (J.getLast hJne) (fun h => hU_disj_J _ hiL_mem _ (hp_snd ▸ h) rfl)
  set BiL := List.replicate d (highCol (x := x) (d := d) (σ (J.getLast hJne)))
  have hs3_iL : s3 (core (J.getLast hJne)) = BiL := by
    rw [hs3_cores (J.getLast hJne), hmid2_iL, hτ_emp (J.getLast hJne)]
    simp [coreBot, hsw1_J _ hiL_mem, virtWithMid, BiL]
  -- Helper for close + rotate given base S_base on core iL and aux α
  have hclose_and_rot : ∀ (s_in : Config (x + d)) (S_base : List (Fin (x + d + 1))),
      S_base.length + J.length * d + Rem.length ≤ x + d + 1 →
      S_base.length ≤ d →
      s_in (core (J.getLast hJne)) = S_base →
      s_in (aux α) = s3 (aux α) →
      (∀ j : Fin (x + 1), j ≠ J.getLast hJne →
        s_in (core j) = coreBot x d σ swapped1 j ++ virtWithMid (depth j) (mid2 j) (P t_end j)) →
      ∃ (s_out : Config (x + d)) (Low : List (Fin (x + d + 1))),
        Low.length = J.length * d ∧
        Multiset.ofList Low = J.length • Multiset.ofList (lowList x d) ∧
        ReachLe (x + d) ((pairs.map (fun p => 2 * depth p.2 + 6 * d)).sum +
          (2 * Rem.length + 5 * (J.length * d))) s_in s_out ∧
        s_out (core (J.getLast hJne)) = S_base ∧
        s_out (aux α) = Bot ++ Low ++ Rem ∧
        (∀ β : Fin d, β ≠ α → s_out (aux β) = s_in (aux β)) ∧
        (∀ j : Fin (x + 1), j ≠ J.getLast hJne →
          s_out (core j) = coreBot x d σ swapped1 j ++ (P t_end j).map highCol) := by
    intro s_in S_base hcap_rot hSb_le hsin_iL hsin_α hsin_cores
    obtain ⟨s4, mid3, hr4, hs4_iL, hs4_α, hs4_aux_ne, hs4_cores_ne, hmid3_in, hmid3_out⟩ :=
      close_loop hx σ swapped1 depth (P t_end) (J.getLast hJne) α hfull_end
        pairs s_in S_base (Bot ++ Rem) mid2
        (hp_snd ▸ hU_nd) (fun h => hU_disj_J _ hiL_mem _ (hp_snd ▸ h) rfl)
        (fun p hp => by have := hpair_dep p hp; omega)
        (fun p hp => (hin3 p hp).2) hmid2_ok
        hsin_iL (by rw [hsin_α, hs3_α]) hsin_cores
        (by simp only [List.length_append, hp_len]; omega)
        (fun p hp => by have := hpair_dep p hp; rw [hp_len]; omega)
    have hmid3_none : ∀ j : Fin (x + 1), mid3 j = none := by
      intro j
      by_cases hjU : j ∈ U
      · have : j ∈ pairs.map Prod.snd := hp_snd.symm ▸ hjU
        rw [List.mem_map] at this
        obtain ⟨p, hp, rfl⟩ := this
        exact hmid3_in p hp
      · rw [hmid3_out j (hp_snd.symm ▸ hjU), hout_mid j (hp_snd.symm ▸ hjU),
            hmid1_out j (hp_snd.symm ▸ hjU)]
    set Low_raw := (List.replicate pairs.length (lowList x d).reverse).flatten
    have hLow_raw_len : Low_raw.length = J.length * d := by
      simp [Low_raw, hp_len, lowList_length]
    obtain ⟨w1, hw1_ne⟩ := exists_other_core (by omega : 1 ≤ x) (J.getLast hJne)
    have hw1_len : (s4 (core w1)).length = x + d + 1 := by
      rw [hs4_cores_ne w1 hw1_ne, hmid3_none w1, List.length_append, coreBot_length]
      simp [virtWithMid, hfull_end w1 hw1_ne]; omega
    set W1 := (s4 (core w1)).take (x + d + 1 - Low_raw.length)
    set Y1 := (s4 (core w1)).drop (x + d + 1 - Low_raw.length)
    have hw1_split : s4 (core w1) = W1 ++ Y1 := (List.take_append_drop _ _).symm
    have hW1_len : W1.length = x + d + 1 - Low_raw.length := by simp [W1, hw1_len]
    have hY1_len : Y1.length = Low_raw.length := by simp [Y1, hw1_len]; omega
    have hrot := gadget_rotate_under (s := s4) (core_ne_aux (J.getLast hJne) α)
      (core_inj.ne hw1_ne.symm) (core_ne_aux w1 α).symm
      S_base Low_raw Bot Rem W1 Y1 hY1_len hs4_iL hs4_α hw1_split
      (by omega) (by omega) (by omega)
    set s5 := Function.update (Function.update s4 (core (J.getLast hJne)) S_base)
      (aux α) (Bot ++ Low_raw.reverse ++ Rem)
    have hLow_ms : Multiset.ofList Low_raw.reverse = J.length • Multiset.ofList (lowList x d) := by
      rw [Multiset.coe_reverse]
      have h1 : ∀ k : ℕ, Multiset.ofList (List.replicate k (lowList x d).reverse).flatten =
          k • Multiset.ofList (lowList x d) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          simp only [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, ihk,
                     Multiset.coe_reverse, succ_nsmul, add_comm]
      simpa [Low_raw, hp_len] using h1 pairs.length
    refine ⟨s5, Low_raw.reverse, by simp [hLow_raw_len], hLow_ms, ?_, ?_, ?_, ?_, ?_⟩
    · have htot := reachLe_trans hr4 hrot
      rwa [hLow_raw_len] at htot
    · simp [s5, core_ne_aux (J.getLast hJne) α]
    · simp [s5]
    · intro β hβα
      simp only [s5, Function.update_of_ne (aux_inj.ne hβα),
                 Function.update_of_ne (core_ne_aux _ β).symm, hs4_aux_ne β hβα]
    · intro j hj
      simp only [s5, Function.update_of_ne (core_ne_aux j α),
                 Function.update_of_ne (core_inj.ne hj), hs4_cores_ne j hj, hmid3_none j, virtWithMid]
  -- Helper to bound sum of pair costs
  have hsum_open : (pairs.map (fun p => 2 * depth p.2 + 8 * d)).sum ≤ J.length * (2 * B + 8 * d) := by
    have : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
        (∀ p ∈ l, depth p.2 ≤ B) → (l.map (fun p => 2 * depth p.2 + 8 * d)).sum ≤ l.length * (2 * B + 8 * d) := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have h1 := hl a List.mem_cons_self
        have h2 := iha (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul as.length, add_comm (as.length * _)]
        exact Nat.add_le_add (by omega) h2
    rw [← hp_len]; exact this pairs hpair_dep
  have hsum_ev : (pairs.map (fun p => 2 * depth p.2 + 7 * d)).sum ≤ J.length * (2 * B + 7 * d) := by
    have : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
        (∀ p ∈ l, depth p.2 ≤ B) → (l.map (fun p => 2 * depth p.2 + 7 * d)).sum ≤ l.length * (2 * B + 7 * d) := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have h1 := hl a List.mem_cons_self
        have h2 := iha (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul as.length, add_comm (as.length * _)]
        exact Nat.add_le_add (by omega) h2
    rw [← hp_len]; exact this pairs hpair_dep
  have hsum_close : (pairs.map (fun p => 2 * depth p.2 + 6 * d)).sum ≤ J.length * (2 * B + 6 * d) := by
    have : ∀ l : List (Fin (x + 1) × Fin (x + 1)),
        (∀ p ∈ l, depth p.2 ≤ B) → (l.map (fun p => 2 * depth p.2 + 6 * d)).sum ≤ l.length * (2 * B + 6 * d) := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have h1 := hl a List.mem_cons_self
        have h2 := iha (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul as.length, add_comm (as.length * _)]
        exact Nat.add_le_add (by omega) h2
    rw [← hp_len]; exact this pairs hpair_dep
  by_cases hα0 : α.val = 0
  · -- Case α = 0: no parking needed!
    simp only [hα0, ↓reduceIte] at hBotRem
    obtain ⟨s_out, Low, hLow_len, hLow_ms, hr_cr, hsout_iL, hsout_α, hsout_aux_ne, hsout_cores_ne⟩ :=
      hclose_and_rot s3 BiL (by simp [BiL]; omega) (by simp [BiL]) hs3_iL rfl
        (fun j _ => hs3_cores j)
    refine ⟨s_out, swapped1, Low, hLow_len, hLow_ms, ?_, hsout_α, ?_, ?_, hsw1_J, hsw1_out⟩
    · have htot := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans hr0 hr1) hbm1) hr3) hr_cr
      refine reachLe_mono ?_ htot
      rw [hX_flat_len]
      have hrem_le : Rem.length ≤ x + d + 1 := by omega
      have hmul : J.length * (2 * B + 8 * d) + J.length * d + J.length * (2 * B + 7 * d) +
          J.length * (2 * B + 6 * d) + 5 * (J.length * d) = J.length * (6 * B + 27 * d) := by ring
      omega
    · intro β hβα
      rw [hsout_aux_ne β hβα, hs3_aux β, hs2_aux_ne β hβα]
    · intro j
      by_cases hj : j = J.getLast hJne
      · subst hj; rw [hsout_iL, hτ_emp (J.getLast hJne)]; simp [coreBot, hsw1_J _ hiL_mem, BiL]
      · exact hsout_cores_ne j hj
  · -- Case α ≠ 0: park BiL on aux 0 before close_loop, unpark after rotate_under
    have hα_ne0 : (⟨0, hd⟩ : Fin d) ≠ α := fun h => hα0 (by simpa using congrArg Fin.val h.symm)
    have hpark := bulk_move (s := s3) (core_ne_aux (J.getLast hJne) ⟨0, hd⟩) [] BiL
      (by simpa using hs3_iL) (by rw [hs3_aux ⟨0, hd⟩]; simp [BiL]; omega)
    set s3p := Function.update (Function.update s3 (core (J.getLast hJne)) [])
      (aux ⟨0, hd⟩) (s3 (aux ⟨0, hd⟩) ++ BiL.reverse)
    have hs3p_iL : s3p (core (J.getLast hJne)) = [] := by
      simp [s3p, core_ne_aux (J.getLast hJne) ⟨0, hd⟩]
    have hs3p_α : s3p (aux α) = s3 (aux α) := by
      simp [s3p, (core_ne_aux (J.getLast hJne) α).symm, aux_inj.ne hα_ne0.symm]
    have hs3p_cores : ∀ j : Fin (x + 1), j ≠ J.getLast hJne →
        s3p (core j) = coreBot x d σ swapped1 j ++ virtWithMid (depth j) (mid2 j) (P t_end j) := by
      intro j hj
      simp [s3p, core_ne_aux j ⟨0, hd⟩, core_inj.ne hj, hs3_cores j]
    simp only [hα0, ↓reduceIte, add_zero] at hBotRem
    obtain ⟨s4p, Low, hLow_len, hLow_ms, hr_cr, hs4p_iL, hs4p_α, hs4p_aux_ne, hs4p_cores_ne⟩ :=
      hclose_and_rot s3p [] (by simp; omega) (by simp) hs3p_iL hs3p_α hs3p_cores
    have hs4p_a0 : s4p (aux ⟨0, hd⟩) = s3 (aux ⟨0, hd⟩) ++ BiL.reverse := by
      rw [hs4p_aux_ne ⟨0, hd⟩ hα_ne0]; simp [s3p]
    have hunpark := bulk_move (s := s4p) (core_ne_aux (J.getLast hJne) ⟨0, hd⟩).symm
      (s3 (aux ⟨0, hd⟩)) BiL.reverse hs4p_a0 (by rw [hs4p_iL]; simp [BiL]; omega)
    set s_out := Function.update (Function.update s4p (aux ⟨0, hd⟩) (s3 (aux ⟨0, hd⟩)))
      (core (J.getLast hJne)) (s4p (core (J.getLast hJne)) ++ BiL.reverse.reverse)
    refine ⟨s_out, swapped1, Low, hLow_len, hLow_ms, ?_, ?_, ?_, ?_, hsw1_J, hsw1_out⟩
    · have htot := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans
        (reachLe_trans (reachLe_trans hr0 hr1) hbm1) hr3) hpark) hr_cr) hunpark
      refine reachLe_mono ?_ htot
      rw [hX_flat_len]
      have hBiL_len : BiL.length = d := by simp [BiL]
      have hrem_le : Rem.length ≤ x + d + 1 := by omega
      have hmul : J.length * (2 * B + 8 * d) + J.length * d + J.length * (2 * B + 7 * d) +
          J.length * (2 * B + 6 * d) + 5 * (J.length * d) = J.length * (6 * B + 27 * d) := by ring
      simp only [List.length_reverse, hBiL_len] at *
      omega
    · simp only [s_out, Function.update_of_ne (core_ne_aux _ α).symm,
                 Function.update_of_ne (aux_inj.ne hα_ne0.symm), hs4p_α]
    · intro β hβα
      by_cases hβ0 : β = ⟨0, hd⟩
      · subst hβ0
        simp only [s_out, Function.update_of_ne (core_ne_aux _ ⟨0, hd⟩).symm, Function.update_self,
                   hs3_aux ⟨0, hd⟩, hs2_aux_ne ⟨0, hd⟩ hα_ne0]
      · simp only [s_out, hs4p_aux_ne β hβα, s3p,
                   Function.update_of_ne (aux_inj.ne hβ0),
                   Function.update_of_ne (core_ne_aux _ β).symm, hs3_aux β, hs2_aux_ne β hβα]
    · intro j
      by_cases hj : j = J.getLast hJne
      · subst hj
        have hsout_iL : s_out (core (J.getLast hJne)) = BiL := by
          simp [s_out, hs4p_iL]
        rw [hsout_iL, hτ_emp (J.getLast hJne)]
        simp [coreBot, hsw1_J _ hiL_mem, BiL]
      · simp only [s_out, Function.update_of_ne (core_inj.ne hj),
                   Function.update_of_ne (core_ne_aux j ⟨0, hd⟩), hs4p_cores_ne j hj]

-- Superadditivity of floor division in ℕ
lemma nat_div_add_div_le (a b q : ℕ) : a / q + b / q ≤ (a + b) / q := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq)]
    have h1 := Nat.div_mul_le_self a q
    have h2 := Nat.div_mul_le_self b q
    rw [Nat.add_mul]
    omega

-- Small helper lemmas for pairwise strictly increasing lists
lemma pairwise_head_le_getLast {α : Type*} {f : α → ℕ} :
    ∀ (l : List α) (hne : l ≠ []), (l.map f).Pairwise (· < ·) → f (l.head hne) ≤ f (l.getLast hne) := by
  intro l
  cases l with
  | nil => intro h; exact absurd rfl h
  | cons a rest =>
    cases rest with
    | nil => intro _ _; simp
    | cons b bs =>
      intro _ hpw
      have hmem : (a :: b :: bs).getLast (List.cons_ne_nil _ _) ∈ b :: bs := by
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        exact List.getLast_mem (List.cons_ne_nil _ _)
      have hlt := (List.pairwise_cons.mp (by simpa [List.map_cons] using hpw)).1
        (f ((a :: b :: bs).getLast (List.cons_ne_nil _ _))) (List.mem_map_of_mem hmem)
      simp only [List.head_cons]
      omega

lemma pairwise_mem_le_getLast {α : Type*} {f : α → ℕ} (l : List α) (hne : l ≠ [])
    (hpw : (l.map f).Pairwise (· < ·)) (x : α) (hx : x ∈ l) :
    f x ≤ f (l.getLast hne) := by
  have hsplit : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hsplit] at hx hpw
  rcases List.mem_append.mp hx with hpref | hlast
  · rw [List.map_append, List.pairwise_append] at hpw
    have hlt := hpw.2.2 (f x) (List.mem_map_of_mem hpref) (f (l.getLast hne)) (by simp)
    omega
  · simp at hlast; subst hlast; exact le_rfl

-- Process all subgroups of ONE chunk on aux α
lemma process_groups {x d L b S_max : ℕ} (hx : 2 ≤ x) (hd : 1 ≤ d)
    {P : ℕ → Config x} (hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (τ : Fin (x + 1) → ℕ)
    (hτ_le : ∀ i, τ i ≤ L) (hτ_emp : ∀ i, P (τ i) i = [])
    (α : Fin d)
    (hb_small : 2 * b ≤ x + 1)
    (hfit : (2 + 2 * S_max / (x + 1)) + d + b * d + 2 * d ≤ x + 1) :
    ∀ (gs : List (List (Fin (x + 1)))) (t_prev : ℕ)
      (s : Config (x + d)) (swapped : Fin (x + 1) → Bool)
      (Bot : List (Fin (x + d + 1))),
      t_prev ≤ L →
      (∀ g ∈ gs, g ≠ [] ∧ g.length ≤ b ∧ ∀ (hne : g ≠ []) (e : Fin (x + 1)), e ∈ g → τ e - τ (g.head hne) ≤ S_max) →
      (gs.flatten.map τ).Pairwise (· < ·) →
      (∀ e ∈ gs.flatten, t_prev ≤ τ e) →
      (∀ e ∈ gs.flatten, swapped e = false) →
      (∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ (P t_prev j).map highCol) →
      s (aux α) = Bot ++ gs.flatten.reverse.flatMap (fun e => List.replicate d (highCol (σ e))) →
      (s (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 →
      (s (aux α)).length + (if α.val = 0 then d else 0) ≤ x + d + 1 →
      ∃ (s' : Config (x + d)) (swapped' : Fin (x + 1) → Bool) (Low : List (Fin (x + d + 1))) (t_out : ℕ),
        t_prev ≤ t_out ∧ t_out ≤ L ∧
        (gs.flatten = [] → t_out = t_prev) ∧
        (∀ hne : gs.flatten ≠ [], t_out = τ (gs.flatten.getLast hne)) ∧
        Low.length = gs.flatten.length * d ∧
        Multiset.ofList Low = gs.flatten.length • Multiset.ofList (lowList x d) ∧
        ReachLe (x + d)
          ((t_out - t_prev) +
           gs.length * (2 * (x + d + 1) + 2 * d) +
           gs.flatten.length * (12 + 27 * d) +
           6 * b * (2 * (t_out - t_prev) / (x + 1))) s s' ∧
        s' (aux α) = Bot ++ Low ∧
        (∀ β : Fin d, β ≠ α → s' (aux β) = s (aux β)) ∧
        (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped' j ++ (P t_out j).map highCol) ∧
        (∀ e ∈ gs.flatten, swapped' e = true) ∧
        (∀ j, j ∉ gs.flatten → swapped' j = swapped j) := by
  intro gs
  induction gs with
  | nil =>
    intro t_prev s swapped Bot htL _ _ _ _ hs_cores hs_α _ _
    exact ⟨s, swapped, [], t_prev, le_rfl, htL, fun _ => rfl, fun h => absurd rfl h,
      by simp, by simp, by simpa using reachLe_refl s, by simpa using hs_α,
      fun _ _ => rfl, hs_cores, by simp, fun _ _ => rfl⟩
  | cons J rest ih =>
    intro t_prev s swapped Bot htL hgs hpw hge hsw hs_cores hs_α hA0 hAα
    obtain ⟨hJne, hJlen, hJspan⟩ := hgs J List.mem_cons_self
    have hpw_split : ((J ++ rest.flatten).map τ).Pairwise (· < ·) := by simpa [List.flatten_cons] using hpw
    rw [List.map_append, List.pairwise_append] at hpw_split
    have hJpw : (J.map τ).Pairwise (· < ·) := hpw_split.1
    have hrest_pw : (rest.flatten.map τ).Pairwise (· < ·) := hpw_split.2.1
    set Rem := rest.flatten.reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))
    have hs_α' : s (aux α) = Bot ++ Rem ++ J.reverse.flatMap (fun e => List.replicate d (highCol (σ e))) := by
      rw [hs_α]
      simp [Rem, List.flatten_cons, List.reverse_append, List.flatMap_append, List.append_assoc]
    have hspan_le : τ (J.getLast hJne) - τ (J.head hJne) ≤ S_max :=
      hJspan hJne (J.getLast hJne) (List.getLast_mem hJne)
    have hspan_fit : (2 + 2 * (τ (J.getLast hJne) - τ (J.head hJne)) / (x + 1)) + d + J.length * d + 2 * d ≤ x + 1 := by
      have h1 : 2 * (τ (J.getLast hJne) - τ (J.head hJne)) / (x + 1) ≤ 2 * S_max / (x + 1) :=
        Nat.div_le_div_right (by omega)
      have h2 : J.length * d ≤ b * d := Nat.mul_le_mul_right d hJlen
      omega
    have ht_prev_hd : t_prev ≤ τ (J.head hJne) :=
      hge (J.head hJne) (by simp [List.flatten_cons, List.head_mem hJne])
    obtain ⟨s1, swapped1, Low1, hLow1_len, hLow1_ms, hr1, hs1_α, hs1_aux_ne, hs1_cores, hsw1_J, hsw1_out⟩ :=
      process_subgroup hx hd hP0 hPpath σ τ hτ_le hτ_emp α J hJne hJpw t_prev ht_prev_hd
        s swapped Bot Rem
        (fun e he => hsw e (by simp [List.flatten_cons, he]))
        hs_cores hs_α' hA0 hAα (by omega) hspan_fit
    set t1 := τ (J.getLast hJne)
    have hJ_disj_rest : ∀ e ∈ rest.flatten, e ∉ J := by
      intro e he hmem
      have hlt := hpw_split.2.2 (τ e) (List.mem_map_of_mem hmem) (τ e) (List.mem_map_of_mem he)
      omega
    have ht1_le_rest : ∀ e ∈ rest.flatten, t1 ≤ τ e := by
      intro e he
      have hlt := hpw_split.2.2 t1 (List.mem_map_of_mem (List.getLast_mem hJne)) (τ e) (List.mem_map_of_mem he)
      omega
    have hflatJ_len : (J.reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = J.length * d := by
      have : ∀ l : List (Fin (x + 1)), (l.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = l.length * d := by
        intro l; induction l with
        | nil => simp
        | cons a as iha => simp [List.flatMap_cons, iha]; ring
      rw [this J.reverse, List.length_reverse]
    have hs1_α_len : (s1 (aux α)).length = (s (aux α)).length := by
      rw [hs1_α, hs_α']
      simp only [List.length_append, hLow1_len, hflatJ_len]
      omega
    have hs1_A0 : (s1 (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 := by
      by_cases h0 : (⟨0, hd⟩ : Fin d) = α
      · subst h0; rw [hs1_α_len]; exact hA0
      · rw [hs1_aux_ne ⟨0, hd⟩ h0]; exact hA0
    have hs1_Aα : (s1 (aux α)).length + (if α.val = 0 then d else 0) ≤ x + d + 1 := by
      rw [hs1_α_len]; exact hAα
    obtain ⟨s2, swapped2, Low2, t_out, ht1_out, ht_out_L, hrest_nil, hrest_ne, hLow2_len, hLow2_ms, hr2,
            hs2_α, hs2_aux_ne, hs2_cores, hsw2_rest, hsw2_out⟩ :=
      ih t1 s1 swapped1 (Bot ++ Low1) (hτ_le _)
        (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
        hrest_pw ht1_le_rest
        (fun e he => by rw [hsw1_out e (hJ_disj_rest e he)]; exact hsw e (by simp [List.flatten_cons, he]))
        hs1_cores (by simpa [Rem, List.append_assoc] using hs1_α) hs1_A0 hs1_Aα
    have ht_prev_t1 : t_prev ≤ t1 := by
      have := pairwise_head_le_getLast J hJne hJpw
      omega
    refine ⟨s2, swapped2, Low1 ++ Low2, t_out, by omega, ht_out_L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs2_cores, ?_, ?_⟩
    · intro hnil
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
      exact absurd hnil.1 hJne
    · intro hne
      by_cases hrnil : rest.flatten = []
      · rw [hrest_nil hrnil]
        simp only [List.flatten_cons, hrnil, List.append_nil, t1]
      · rw [hrest_ne hrnil]
        simp only [List.flatten_cons, List.getLast_append_of_ne_nil _ hrnil]
    · simp only [List.length_append, List.flatten_cons, hLow1_len, hLow2_len]
      ring
    · simp only [← Multiset.coe_add, hLow1_ms, hLow2_ms, List.flatten_cons, List.length_append, add_nsmul]
    · have htot := reachLe_trans hr1 hr2
      refine reachLe_mono ?_ htot
      set spanJ := t1 - τ (J.head hJne)
      have hspanJ_le : spanJ ≤ t1 - t_prev := by omega
      have hdiv_add : 2 * spanJ / (x + 1) + 2 * (t_out - t1) / (x + 1) ≤ 2 * (t_out - t_prev) / (x + 1) := by
        calc
          2 * spanJ / (x + 1) + 2 * (t_out - t1) / (x + 1)
            ≤ (2 * spanJ + 2 * (t_out - t1)) / (x + 1) := nat_div_add_div_le _ _ _
          _ ≤ 2 * (t_out - t_prev) / (x + 1) := Nat.div_le_div_right (by omega)
      have hJb : J.length * (6 * (2 * spanJ / (x + 1))) ≤ 6 * b * (2 * spanJ / (x + 1)) := by
        have h1 : J.length * (6 * (2 * spanJ / (x + 1))) = 6 * J.length * (2 * spanJ / (x + 1)) := by ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hJlen)
      have hsplit_J : J.length * (6 * (2 + 2 * spanJ / (x + 1)) + 27 * d) =
          J.length * (12 + 27 * d) + J.length * (6 * (2 * spanJ / (x + 1))) := by ring
      have hmul_b : 6 * b * (2 * spanJ / (x + 1)) + 6 * b * (2 * (t_out - t1) / (x + 1)) ≤
          6 * b * (2 * (t_out - t_prev) / (x + 1)) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ hdiv_add
      have hflat_len : (J :: rest).flatten.length = J.length + rest.flatten.length := by simp
      have hcons_len : (J :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
      rw [hsplit_J, hflat_len, hcons_len]
      have ha1 : (1 + rest.length) * (2 * (x + d + 1) + 2 * d) =
          (2 * (x + d + 1) + 2 * d) + rest.length * (2 * (x + d + 1) + 2 * d) := by ring
      have ha2 : (J.length + rest.flatten.length) * (12 + 27 * d) =
          J.length * (12 + 27 * d) + rest.flatten.length * (12 + 27 * d) := by ring
      rw [ha1, ha2]
      omega
    · simpa [List.append_assoc] using hs2_α
    · intro β hβα
      rw [hs2_aux_ne β hβα, hs1_aux_ne β hβα]
    · intro e he
      simp only [List.flatten_cons, List.mem_append] at he
      rcases he with heJ | herest
      · have he_not_rest : e ∉ rest.flatten := fun h => hJ_disj_rest e h heJ
        rw [hsw2_out e he_not_rest, hsw1_J e heJ]
      · exact hsw2_rest e herest
    · intro j hj
      simp only [List.flatten_cons, List.mem_append, not_or] at hj
      rw [hsw2_out j hj.2, hsw1_out j hj.1]

-- Process all chunks across Fin d
lemma process_chunks {x d L b S_max : ℕ} (hx : 2 ≤ x) (hd : 1 ≤ d) (hb : 1 ≤ b)
    {P : ℕ → Config x} (hP0 : P 0 = init x) (hPpath : IsPath x L P)
    (σ : Equiv.Perm (Fin (x + 1))) (τ : Fin (x + 1) → ℕ)
    (hτ_le : ∀ i, τ i ≤ L) (hτ_emp : ∀ i, P (τ i) i = [])
    (hb_small : 2 * b ≤ x + 1)
    (hfit : (2 + 2 * S_max / (x + 1)) + d + b * d + 2 * d ≤ x + 1) :
    ∀ (chunks : List (Fin d × List (Fin (x + 1)) × List (Fin (x + d + 1))))
      (t_prev : ℕ) (s : Config (x + d)) (swapped : Fin (x + 1) → Bool),
      t_prev ≤ L →
      (chunks.map Prod.fst).Nodup →
      ((chunks.flatMap (fun c => c.2.1)).map τ).Pairwise (· < ·) →
      (∀ e ∈ chunks.flatMap (fun c => c.2.1), t_prev ≤ τ e) →
      (∀ e ∈ chunks.flatMap (fun c => c.2.1), swapped e = false) →
      (∀ j : Fin (x + 1), s (core j) = coreBot x d σ swapped j ++ (P t_prev j).map highCol) →
      (∀ c ∈ chunks, s (aux c.1) = c.2.2 ++ c.2.1.reverse.flatMap (fun e => List.replicate d (highCol (σ e)))) →
      (s (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 →
      (∀ c ∈ chunks, (s (aux c.1)).length + (if c.1.val = 0 then d else 0) ≤ x + d + 1) →
      ∃ (s' : Config (x + d)) (swapped' : Fin (x + 1) → Bool) (t_out : ℕ)
        (Lows : Fin d → List (Fin (x + d + 1))),
        t_prev ≤ t_out ∧ t_out ≤ L ∧
        ReachLe (x + d)
          ((t_out - t_prev) +
           (chunks.length * (1 + L / (S_max + 1)) + (chunks.flatMap (fun c => c.2.1)).length / b) *
             (2 * (x + d + 1) + 2 * d) +
           (chunks.flatMap (fun c => c.2.1)).length * (12 + 27 * d) +
           6 * b * (2 * (t_out - t_prev) / (x + 1))) s s' ∧
        (∀ c ∈ chunks, s' (aux c.1) = c.2.2 ++ Lows c.1 ∧
          (Lows c.1).length = c.2.1.length * d ∧
          Multiset.ofList (Lows c.1) = c.2.1.length • Multiset.ofList (lowList x d)) ∧
        (∀ β : Fin d, β ∉ chunks.map Prod.fst → s' (aux β) = s (aux β)) ∧
        (∀ j : Fin (x + 1), s' (core j) = coreBot x d σ swapped' j ++ (P t_out j).map highCol) ∧
        (∀ e ∈ chunks.flatMap (fun c => c.2.1), swapped' e = true) ∧
        (∀ j, j ∉ chunks.flatMap (fun c => c.2.1) → swapped' j = swapped j) := by
  intro chunks
  induction chunks with
  | nil =>
    intro t_prev s swapped htL _ _ _ _ hs_cores _ _ _
    exact ⟨s, swapped, t_prev, fun _ => [], le_rfl, htL, by simpa using reachLe_refl s,
      by simp, fun _ _ => rfl, hs_cores, by simp, fun _ _ => rfl⟩
  | cons ch rest ih =>
    intro t_prev s swapped htL hnd hpw hge hsw hs_cores hs_auxs hA0 hcaps
    rcases ch with ⟨α, C, Bot⟩
    have hpw_split : ((C ++ rest.flatMap (fun c => c.2.1)).map τ).Pairwise (· < ·) := by
      simpa [List.flatMap_cons] using hpw
    rw [List.map_append, List.pairwise_append] at hpw_split
    have hCpw : (C.map τ).Pairwise (· < ·) := hpw_split.1
    have hrest_pw : ((rest.flatMap (fun c => c.2.1)).map τ).Pairwise (· < ·) := hpw_split.2.1
    set gs := splitChunk b S_max τ C
    obtain ⟨hgs_flat, hgs_props⟩ := splitChunkAux_props b S_max hb τ C.length C le_rfl
    have hgs_cnt_raw := splitChunkAux_count b S_max hb τ C.length C L le_rfl
      (hCpw.imp fun h => le_of_lt h) (fun e _ => hτ_le e)
    have hgs_cnt : gs.length ≤ 1 + C.length / b + L / (S_max + 1) := by
      change (splitChunkAux b S_max τ C.length C).length ≤ _
      by_cases hCnil : C = []
      · subst hCnil; simp [splitChunkAux]
      · simp only [hCnil, ↓reduceDIte] at hgs_cnt_raw
        have hdiv : (L - τ (C.head hCnil)) / (S_max + 1) ≤ L / (S_max + 1) :=
          Nat.div_le_div_right (Nat.sub_le _ _)
        omega
    obtain ⟨s1, swapped1, Low1, t1, ht_prev1, ht1_L, hgs_nil, hgs_ne, hLow1_len, hLow1_ms, hr1,
            hs1_α, hs1_aux_ne, hs1_cores, hsw1_C, hsw1_out⟩ :=
      process_groups hx hd hP0 hPpath σ τ hτ_le hτ_emp α hb_small hfit
        gs t_prev s swapped Bot htL hgs_props (hgs_flat.symm ▸ hCpw)
        (fun e he => hge e (by simp [List.flatMap_cons, hgs_flat ▸ he]))
        (fun e he => hsw e (by simp [List.flatMap_cons, hgs_flat ▸ he]))
        hs_cores (hgs_flat.symm ▸ hs_auxs (α, C, Bot) List.mem_cons_self) hA0
        (hcaps (α, C, Bot) List.mem_cons_self)
    have hgs_flat' : gs.flatten = C := hgs_flat
    rw [hgs_flat'] at hgs_nil hgs_ne hLow1_len hLow1_ms hr1 hsw1_C hsw1_out
    have hα_not_rest : α ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hC_disj_rest : ∀ e ∈ rest.flatMap (fun c => c.2.1), e ∉ C := by
      intro e he hmem
      have hlt := hpw_split.2.2 (τ e) (List.mem_map_of_mem hmem) (τ e) (List.mem_map_of_mem he)
      omega
    have ht1_le_rest : ∀ e ∈ rest.flatMap (fun c => c.2.1), t1 ≤ τ e := by
      intro e he
      by_cases hCnil : C = []
      · rw [hgs_nil hCnil]; exact hge e (by simp [List.flatMap_cons, he])
      · rw [hgs_ne hCnil]
        have hlt := hpw_split.2.2 (τ (C.getLast hCnil)) (List.mem_map_of_mem (List.getLast_mem hCnil))
          (τ e) (List.mem_map_of_mem he)
        omega
    have hflatC_len : (C.reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = C.length * d := by
      have : ∀ l : List (Fin (x + 1)), (l.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = l.length * d := by
        intro l; induction l with
        | nil => simp
        | cons a as iha => simp [List.flatMap_cons, iha]; ring
      rw [this C.reverse, List.length_reverse]
    have hs1_α_len : (s1 (aux α)).length = (s (aux α)).length := by
      rw [hs1_α, hs_auxs (α, C, Bot) List.mem_cons_self]
      simp only [List.length_append, hLow1_len, hflatC_len]
    have hs1_A0 : (s1 (aux ⟨0, hd⟩)).length + d ≤ x + d + 1 := by
      by_cases h0 : (⟨0, hd⟩ : Fin d) = α
      · subst h0; rw [hs1_α_len]; exact hA0
      · rw [hs1_aux_ne ⟨0, hd⟩ h0]; exact hA0
    obtain ⟨s2, swapped2, t_out, Lows2, ht1_out, ht_out_L, hr2, hLows2, hs2_aux_out, hs2_cores,
            hsw2_rest, hsw2_out⟩ :=
      ih t1 s1 swapped1 ht1_L (List.nodup_cons.mp hnd).2 hrest_pw ht1_le_rest
        (fun e he => by rw [hsw1_out e (hC_disj_rest e he)]; exact hsw e (by simp [List.flatMap_cons, he]))
        hs1_cores
        (fun c hc => by
          have hcne : c.1 ≠ α := fun h => hα_not_rest (h ▸ List.mem_map_of_mem hc)
          rw [hs1_aux_ne c.1 hcne]
          exact hs_auxs c (List.mem_cons_of_mem _ hc))
        hs1_A0
        (fun c hc => by
          have hcne : c.1 ≠ α := fun h => hα_not_rest (h ▸ List.mem_map_of_mem hc)
          rw [hs1_aux_ne c.1 hcne]
          exact hcaps c (List.mem_cons_of_mem _ hc))
    set Lows := Function.update Lows2 α Low1
    refine ⟨s2, swapped2, t_out, Lows, by omega, ht_out_L, ?_, ?_, ?_, hs2_cores, ?_, ?_⟩
    · have htot := reachLe_trans hr1 hr2
      refine reachLe_mono ?_ htot
      set R := rest.flatMap (fun c => c.2.1)
      have hflat_len : (((α, C, Bot) :: rest).flatMap (fun c => c.2.1)).length = C.length + R.length := by
        simp [R, List.flatMap_cons]
      have hdiv_b : C.length / b + R.length / b ≤ (C.length + R.length) / b := nat_div_add_div_le _ _ _
      have hdiv_t : 2 * (t1 - t_prev) / (x + 1) + 2 * (t_out - t1) / (x + 1) ≤ 2 * (t_out - t_prev) / (x + 1) := by
        calc
          2 * (t1 - t_prev) / (x + 1) + 2 * (t_out - t1) / (x + 1)
            ≤ (2 * (t1 - t_prev) + 2 * (t_out - t1)) / (x + 1) := nat_div_add_div_le _ _ _
          _ ≤ 2 * (t_out - t_prev) / (x + 1) := Nat.div_le_div_right (by omega)
      have hmul_g : (gs.length + (rest.length * (1 + L / (S_max + 1)) + R.length / b)) *
            (2 * (x + d + 1) + 2 * d) ≤
          (((α, C, Bot) :: rest).length * (1 + L / (S_max + 1)) + (C.length + R.length) / b) *
            (2 * (x + d + 1) + 2 * d) := by
        apply Nat.mul_le_mul_right
        simp only [List.length_cons]
        have : (rest.length + 1) * (1 + L / (S_max + 1)) =
            rest.length * (1 + L / (S_max + 1)) + (1 + L / (S_max + 1)) := by ring
        omega
      have hmul_b : 6 * b * (2 * (t1 - t_prev) / (x + 1)) + 6 * b * (2 * (t_out - t1) / (x + 1)) ≤
          6 * b * (2 * (t_out - t_prev) / (x + 1)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hdiv_t
      rw [hflat_len]
      have ha1 : (gs.length + (rest.length * (1 + L / (S_max + 1)) + R.length / b)) * (2 * (x + d + 1) + 2 * d) =
          gs.length * (2 * (x + d + 1) + 2 * d) +
          (rest.length * (1 + L / (S_max + 1)) + R.length / b) * (2 * (x + d + 1) + 2 * d) := by ring
      have ha2 : (C.length + R.length) * (12 + 27 * d) = C.length * (12 + 27 * d) + R.length * (12 + 27 * d) := by ring
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [Lows, Function.update_self]
        refine ⟨?_, hLow1_len, hLow1_ms⟩
        rw [hs2_aux_out α hα_not_rest, hs1_α]
      · have hcne : c.1 ≠ α := fun h => hα_not_rest (h ▸ List.mem_map_of_mem hc')
        simp only [Lows, Function.update_of_ne hcne]
        exact hLows2 c hc'
    · intro β hβ
      have hβα : β ≠ α := fun h => hβ (by simp [h])
      have hβr : β ∉ rest.map Prod.fst := fun h => hβ (List.mem_cons_of_mem _ h)
      rw [hs2_aux_out β hβr, hs1_aux_ne β hβα]
    · intro e he
      simp only [List.flatMap_cons, List.mem_append] at he
      rcases he with heC | herest
      · have he_not_rest : e ∉ rest.flatMap (fun c => c.2.1) := fun h => hC_disj_rest e h heC
        rw [hsw2_out e he_not_rest, hsw1_C e heC]
      · exact hsw2_rest e herest
    · intro j hj
      simp only [List.flatMap_cons, List.mem_append, not_or] at hj
      rw [hsw2_out j hj.2, hsw1_out j hj.1]

-- ============================================================================
-- Section 6: Time-0 setup, final sorting, and proof of H1
-- ============================================================================

-- Dual of pop_all_to_zero: push one ball of color c from stack 0 onto each stack in l
lemma push_one_each {m : ℕ} :
    ∀ (l : List (Fin (m + 1))) (s : Config m) (c : Fin (m + 1)) (rem : List (Fin (m + 1))),
      l.Nodup → (0 : Fin (m + 1)) ∉ l →
      s 0 = rem ++ List.replicate l.length c →
      (∀ i ∈ l, (s i).length < m + 1) →
      ∃ s', ReachLe m l.length s s' ∧
        s' 0 = rem ∧
        (∀ i ∈ l, s' i = s i ++ [c]) ∧
        (∀ k, k ≠ 0 → k ∉ l → s' k = s k) := by
  intro l
  induction l with
  | nil =>
    intro s c rem _ _ h0 _
    exact ⟨s, reachLe_refl s, by simpa using h0, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    intro s c rem hnd h0not h0 hlt
    have ha0 : a ≠ 0 := fun h => h0not (by simp [h])
    have h0' : s 0 = (rem ++ List.replicate rest.length c) ++ [c] := by
      rw [h0, List.length_cons, List.replicate_succ', List.append_assoc]
    have hm := move_of_append ha0.symm h0' (hlt a List.mem_cons_self)
    set s1 := Function.update (Function.update s 0 (rem ++ List.replicate rest.length c)) a (s a ++ [c])
    have hanot : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hs1_rest : ∀ i ∈ rest, s1 i = s i := fun i hi => by
      have hi0 : i ≠ 0 := fun h => h0not (List.mem_cons_of_mem a (h ▸ hi))
      have hia : i ≠ a := fun h => hanot (h ▸ hi)
      simp [s1, hi0, hia]
    obtain ⟨s', hr', hs'0, hs'rest, hs'fix⟩ :=
      ih s1 c rem (List.nodup_cons.mp hnd).2 (fun h => h0not (List.mem_cons_of_mem a h))
        (by simp [s1, ha0.symm]) (fun i hi => by rw [hs1_rest i hi]; exact hlt i (List.mem_cons_of_mem a hi))
    refine ⟨s', ?_, hs'0, ?_, ?_⟩
    · have := reachLe_trans (reachLe_single hm) hr'
      rwa [show 1 + rest.length = (a :: rest).length by simp [Nat.add_comm]] at this
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [hs'fix i ha0 hanot]; simp [s1]
      · rw [hs'rest i hi', hs1_rest i hi']
    · intro k hk0 hk
      have hka : k ≠ a := fun h => hk (by simp [h])
      have hkr : k ∉ rest := fun h => hk (List.mem_cons_of_mem a h)
      rw [hs'fix k hk0 hkr]; simp [s1, hk0, hka]

lemma list_take_take_of_le {α : Type*} (L : List α) {a b : ℕ} (h : a ≤ b) :
    (L.take b).take a = L.take a := by
  rw [List.take_take, min_eq_left h]

lemma flatMap_slices' {α : Type*} (L : List α) (f : ℕ → ℕ) :
    ∀ k : ℕ, f 0 = 0 → (∀ i < k, f i ≤ f (i + 1)) →
      ((List.range k).flatMap (fun i => (L.drop (f i)).take (f (i + 1) - f i))) = L.take (f k) := by
  intro k
  induction k with
  | zero => intro h0 _; simp [h0]
  | succ k ih =>
    intro h0 hmono
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        ih h0 (fun i hi => hmono i (by omega))]
    have hfk := hmono k (Nat.lt_succ_self k)
    rw [← list_take_take_of_le L hfk, ← List.drop_take]
    exact List.take_append_drop (f k) (L.take (f (k + 1)))

lemma sum_sub_telescope (f : ℕ → ℕ) :
    ∀ k : ℕ, f 0 = 0 → (∀ i < k, f i ≤ f (i + 1)) →
      ((List.range k).map (fun i => f (i + 1) - f i)).sum = f k := by
  intro k
  induction k with
  | zero => intro h0 _; simp [h0]
  | succ k ih =>
    intro h0 hmono
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih h0 (fun i hi => hmono i (by omega))]
    have := hmono k (Nat.lt_succ_self k)
    omega

-- Core quantitative Nat bound: T (x + d) ≤ T x + 100000 * x * (Nat.sqrt x + 1) * bitLen (x + d + 1)
set_option maxHeartbeats 800000 in
lemma T_add_nat_bound {x d : ℕ} (hx : 20000 ≤ x) (hd1 : 1 ≤ d) (hd_le : d ≤ 4 * (Nat.sqrt x + 1)) :
    T (x + d) ≤ T x + 100000 * x * (Nat.sqrt x + 1) * bitLen (x + d + 1) := by
  -- 1. Basic parameter bounds
  have hsq_ge : 141 ≤ Nat.sqrt x := by
    rw [Nat.le_sqrt]; omega
  have hsq_sq : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  have hlt_sq : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  have h140_sq : 140 * Nat.sqrt x ≤ x := by
    calc 140 * Nat.sqrt x ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul_right _ (by omega)
      _ ≤ x := hsq_sq
  have hd_small : 20 * d ≤ x := by omega
  set b := Nat.sqrt x / 32
  have hb1 : 1 ≤ b := by simp only [b]; omega
  have hb4 : 4 ≤ b := by simp only [b]; omega
  have hb32 : 32 * b ≤ Nat.sqrt x := Nat.mul_div_le (Nat.sqrt x) 32
  have hlt_b : Nat.sqrt x < 32 * (b + 1) := by
    have := Nat.div_add_mod (Nat.sqrt x) 32
    have := Nat.mod_lt (Nat.sqrt x) (by decide : 0 < 32)
    simp only [b]; omega
  set S_max := x * x / 100
  have hS_pos : 1 ≤ S_max := by
    simp only [S_max]
    exact Nat.div_pos (by nlinarith) (by decide)
  have hbd_le : b * d ≤ x / 5 := by
    have h1 : 32 * (b * d) ≤ 5 * x := by
      have h2 : 32 * b ≤ Nat.sqrt x := hb32
      have h3 : 32 * (b * d) = (32 * b) * d := by ring
      rw [h3]
      calc (32 * b) * d ≤ Nat.sqrt x * (4 * (Nat.sqrt x + 1)) := Nat.mul_le_mul h2 hd_le
        _ = 4 * (Nat.sqrt x * Nat.sqrt x) + 4 * Nat.sqrt x := by ring
        _ ≤ 4 * x + 4 * Nat.sqrt x := by omega
        _ ≤ 5 * x := by omega
    omega
  have hS_div : 2 * S_max / (x + 1) ≤ x / 50 := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos x)]
    have h1 : 100 * S_max ≤ x * x := Nat.mul_div_le (x * x) 100
    have h2 : 50 * (x / 50) + 50 > x := by
      have := Nat.div_add_mod x 50
      have := Nat.mod_lt x (by decide : 0 < 50)
      omega
    have hsucc : x.succ = x + 1 := rfl
    rw [hsucc, Nat.add_sub_cancel]
    nlinarith only [h1, h2, hx]
  have hb_small : 2 * b ≤ x + 1 := by omega
  have hfit : (2 + 2 * S_max / (x + 1)) + d + b * d + 2 * d ≤ x + 1 := by omega
  -- 2. Optimal x-game solution and its upper bound
  obtain ⟨t_up, hr_up, hg_up⟩ := T_upper_bound x (by omega)
  have hT_le : T x ≤ 16 * x * (x + 1) * bitLen (x + 1) := T_le_of_reachLe hr_up hg_up
  have hne_sol : ({k | ∃ t, ReachIn x k (init x) t ∧ Goal x t}).Nonempty := by
    obtain ⟨m, _, rm⟩ := hr_up
    exact ⟨m, t_up, rm, hg_up⟩
  obtain ⟨t_opt, hr_opt, hg_opt⟩ := Nat.sInf_mem hne_sol
  obtain ⟨P0, hP0_init, hP0_end, hP0_path⟩ := reachIn_to_path hr_opt
  -- 3. Augment path so every core stack empties once
  obtain ⟨L, P, hL_le, hP_init, hP_end, hP_path, hP_emp⟩ :=
    augment_path (by omega) hP0_init (hP0_end.symm ▸ hg_opt) hP0_path
  obtain ⟨σ, hσ⟩ := (hP_end.trans hP0_end).symm ▸ hg_opt
  -- 4. First empty times τ and chronological ordering evList
  classical
  let τ : Fin (x + 1) → ℕ := fun i => Nat.find (hP_emp i)
  have hτ_le : ∀ i, τ i ≤ L := fun i => (Nat.find_spec (hP_emp i)).1
  have hτ_emp : ∀ i, P (τ i) i = [] := fun i => (Nat.find_spec (hP_emp i)).2
  have hτ_zero : τ 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' (hP_emp 0) ⟨Nat.zero_le L, by simp [hP_init, init]⟩
  have hτ_pos : ∀ i : Fin (x + 1), i ≠ 0 → 0 < τ i := by
    intro i hi
    by_contra h0
    have h0' : τ i = 0 := by omega
    have hemp := hτ_emp i
    rw [h0', hP_init] at hemp
    simp [init, hi] at hemp
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have hinv := path_invariants hP_init hP_path (τ i) (hτ_le i)
    have hfull := empty_implies_others_full hinv.1 hinv.2 (hτ_emp i) j (Ne.symm hne)
    have hemp := hτ_emp j
    rw [hij, hemp] at hfull
    simp at hfull
  set nz := (List.finRange x).map Fin.succ
  set evList := nz.mergeSort (fun i j => decide (τ i ≤ τ j))
  have hev_perm : evList.Perm nz := List.mergeSort_perm nz _
  have hev_len : evList.length = x := by rw [hev_perm.length_eq]; simp [nz]
  have hev_nd : evList.Nodup := hev_perm.nodup_iff.mpr ((List.nodup_finRange x).map (Fin.succ_injective x))
  have hev_nz : ∀ e ∈ evList, e ≠ 0 := by
    intro e he
    have hmem : e ∈ nz := hev_perm.subset he
    simp only [nz, List.mem_map] at hmem
    obtain ⟨j, _, rfl⟩ := hmem
    exact Fin.succ_ne_zero j
  have hev_pw : (evList.map τ).Pairwise (· < ·) := by
    have hle_pw : evList.Pairwise (fun i j => decide (τ i ≤ τ j) = true) :=
      List.pairwise_mergeSort (le := fun i j => decide (τ i ≤ τ j))
        (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
        (fun a b => by simp; omega) nz
    rw [List.pairwise_map]
    have hnd_pw : evList.Pairwise (· ≠ ·) := hev_nd
    exact (hle_pw.and hnd_pw).imp fun {a b} ⟨hle, hne⟩ => by
      simp only [decide_eq_true_eq] at hle
      have hneτ : τ a ≠ τ b := fun h => hne (hτ_inj h)
      omega
  -- 5. Partition evList into d chunks across Fin d
  set q := (x + 1) / d
  let cStart : ℕ → ℕ := fun α => if α = 0 then 0 else min x (q + (α - 1) * (q + 1))
  have hcStart0 : cStart 0 = 0 := rfl
  have hcStart_mono : ∀ α, cStart α ≤ cStart (α + 1) := by
    intro α
    by_cases h0 : α = 0
    · subst h0; simp [cStart]
    · simp only [cStart, h0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have : (α - 1) * (q + 1) ≤ α * (q + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hcStart_d : cStart d = x := by
    simp only [cStart, show d ≠ 0 by omega, ↓reduceIte]
    apply min_eq_left
    have hdm := Nat.div_add_mod (x + 1) d
    have hmlt := Nat.mod_lt (x + 1) (by omega : 0 < d)
    have h1 : q + (d - 1) * (q + 1) = d * q + d - 1 := by
      have h1a : 1 ≤ d := hd1
      have h1b : 1 ≤ d * q + d := by omega
      zify [h1a, h1b]; ring
    have h2 : d * q + (x + 1) % d = x + 1 := hdm
    omega
  let chunkList : Fin d → List (Fin (x + 1)) := fun α =>
    (evList.drop (cStart α.val)).take (cStart (α.val + 1) - cStart α.val)
  have hchunks_flat : (List.finRange d).flatMap chunkList = evList := by
    have h1' : (List.finRange d).flatMap chunkList =
        (List.range d).flatMap (fun α => (evList.drop (cStart α)).take (cStart (α + 1) - cStart α)) := by
      have : ∀ (k : ℕ) (hk : k ≤ d),
          ((List.finRange d).take k).flatMap chunkList =
          (List.range k).flatMap (fun α => (evList.drop (cStart α)).take (cStart (α + 1) - cStart α)) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have htk : (List.finRange d).take (k + 1) = (List.finRange d).take k ++ [⟨k, hk⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]
            simp
          rw [htk, List.flatMap_append, List.flatMap_singleton, List.range_succ,
              List.flatMap_append, List.flatMap_singleton, ihk (by omega)]
      have hd_take : (List.finRange d).take d = List.finRange d :=
        List.take_of_length_le (by simp)
      rw [← hd_take]
      exact this d le_rfl
    rw [h1', flatMap_slices' evList cStart d hcStart0 (fun i _ => hcStart_mono i), hcStart_d]
    exact List.take_of_length_le (by omega)
  have hchunk_len : ∀ α : Fin d, (chunkList α).length = cStart (α.val + 1) - cStart α.val := by
    intro α
    have hle : cStart (α.val + 1) ≤ x := by
      have h1 : ∀ k ≤ d, cStart k ≤ x := by
        intro k hk
        by_cases h0 : k = 0
        · subst h0; simp [cStart]
        · simp [cStart, h0]
      exact h1 (α.val + 1) (by omega)
    simp only [chunkList, List.length_take, List.length_drop, hev_len]
    have := hcStart_mono α.val
    omega
  have hchunk_cap : ∀ α : Fin d, (chunkList α).length * d ≤ if α.val = 0 then x + 1 else x + d + 1 := by
    intro α
    rw [hchunk_len α]
    by_cases h0 : α.val = 0
    · simp only [h0, ↓reduceIte, cStart, Nat.succ_ne_zero, Nat.sub_zero]
      calc min x (q + (1 - 1) * (q + 1)) * d ≤ q * d := Nat.mul_le_mul_right d (by simp)
        _ ≤ x + 1 := by rw [mul_comm]; exact Nat.mul_div_le (x + 1) d
    · simp only [h0, ↓reduceIte, cStart, Nat.succ_ne_zero]
      have hdiff : min x (q + (α.val + 1 - 1) * (q + 1)) - min x (q + (α.val - 1) * (q + 1)) ≤ q + 1 := by
        have hstep : (α.val + 1 - 1) * (q + 1) = (α.val - 1) * (q + 1) + (q + 1) := by
          have : 1 ≤ α.val := by omega
          rw [Nat.add_sub_cancel, ← Nat.succ_mul]
          congr 1; omega
        rw [hstep, ← add_assoc]
        have hmin_sub : ∀ a b c : ℕ, min a (b + c) - min a b ≤ c := by intros; omega
        exact hmin_sub x (q + (α.val - 1) * (q + 1)) (q + 1)
      calc (min x (q + (α.val + 1 - 1) * (q + 1)) - min x (q + (α.val - 1) * (q + 1))) * d
          ≤ (q + 1) * d := Nat.mul_le_mul_right d hdiff
        _ = d * q + d := by ring
        _ ≤ (x + 1) + d := by have : d * q ≤ x + 1 := Nat.mul_div_le (x + 1) d; omega
        _ = x + d + 1 := by omega
  -- 6. Slice lowBalls (length d * d) into lowBot α of length lowCap α
  let lowCap : Fin d → ℕ := fun α => (if α.val = 0 then x + 1 else x + d + 1) - (chunkList α).length * d
  let lowStart : ℕ → ℕ := fun k => (((List.finRange d).take k).map lowCap).sum
  have hlowStart0 : lowStart 0 = 0 := rfl
  have hlowStart_step : ∀ α : Fin d, lowStart (α.val + 1) = lowStart α.val + lowCap α := by
    intro α
    simp only [lowStart]
    rw [List.take_succ_eq_append_getElem (by simp), List.map_append, List.sum_append]
    simp
  have hlowStart_mono : ∀ i < d, lowStart i ≤ lowStart (i + 1) := by
    intro i hi
    have h := hlowStart_step ⟨i, hi⟩
    dsimp at h
    rw [h]
    exact Nat.le_add_right _ _
  have hsum_chunks : ((List.finRange d).map (fun α => (chunkList α).length)).sum = x := by
    have h1 := congrArg List.length hchunks_flat
    rw [List.length_flatMap, hev_len] at h1
    exact h1
  have hlowStart_d : lowStart d = d * d := by
    have hsum_cap : ((List.finRange d).map (fun α : Fin d => if α.val = 0 then x + 1 else x + d + 1)).sum =
        d * (x + d + 1) - d := by
      have : ∀ k ≤ d, 1 ≤ k →
          (((List.finRange d).take k).map (fun α : Fin d => if α.val = 0 then x + 1 else x + d + 1)).sum =
          (x + 1) + (k - 1) * (x + d + 1) := by
        intro k; induction k with
        | zero => intro _ h1; omega
        | succ k ihk =>
          intro hk _
          rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.sum_append]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ihk (by omega) (by omega)]
            simp only [List.getElem_finRange, Fin.val_cast, List.map_singleton, List.sum_singleton, hk0, ↓reduceIte, Nat.add_sub_cancel]
            have : 1 ≤ k := by omega
            zify [this]; ring
      have hd_eq := this d le_rfl hd1
      simp only [List.take_of_length_le (by simp : (List.finRange d).length ≤ d)] at hd_eq
      rw [hd_eq]
      have : d * (x + d + 1) = (x + d + 1) + (d - 1) * (x + d + 1) := by
        have : 1 ≤ d := hd1; zify [this]; ring
      omega
    have hsum_add : ((List.finRange d).map lowCap).sum +
        ((List.finRange d).map (fun α => (chunkList α).length * d)).sum =
        ((List.finRange d).map (fun α : Fin d => if α.val = 0 then x + 1 else x + d + 1)).sum := by
      have : ∀ l : List (Fin d),
          (l.map lowCap).sum + (l.map (fun α => (chunkList α).length * d)).sum =
          (l.map (fun α : Fin d => if α.val = 0 then x + 1 else x + d + 1)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons]
          have hle := hchunk_cap a
          simp only [lowCap] at *
          omega
      exact this (List.finRange d)
    have hsum_mul : ((List.finRange d).map (fun α => (chunkList α).length * d)).sum = x * d := by
      have : ∀ l : List (Fin d), (l.map (fun α => (chunkList α).length * d)).sum =
          (l.map (fun α => (chunkList α).length)).sum * d := by
        intro l; induction l with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
      rw [this, hsum_chunks]
    simp only [lowStart, List.take_of_length_le (by simp : (List.finRange d).length ≤ d)]
    have hmul : d * (x + d + 1) - d = d * d + x * d := by
      have : d * (x + d + 1) = d * d + x * d + d := by ring
      omega
    omega
  set lowBalls := (List.replicate d (lowList x d)).flatten
  have hlowBalls_len : lowBalls.length = d * d := by simp [lowBalls, lowList_length]
  let lowBot : Fin d → List (Fin (x + d + 1)) := fun α =>
    (lowBalls.drop (lowStart α.val)).take (lowCap α)
  have hlowBot_len : ∀ α : Fin d, (lowBot α).length = lowCap α := by
    intro α
    have hle : lowStart (α.val + 1) ≤ d * d := by
      rw [← hlowStart_d]
      have : ∀ k ≤ d, lowStart k ≤ lowStart d := by
        intro k hk
        have hstep : ∀ m, k + m ≤ d → lowStart k ≤ lowStart (k + m) := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            exact (ihm (by omega)).trans (hlowStart_mono (k + m) (by omega))
        simpa [Nat.add_sub_of_le hk] using hstep (d - k) (by omega)
      exact this (α.val + 1) (by omega)
    rw [hlowStart_step α] at hle
    simp only [lowBot, List.length_take, List.length_drop, hlowBalls_len]
    omega
  have hlowBot_flat : (List.finRange d).flatMap lowBot = lowBalls := by
    have h1 : (List.finRange d).flatMap lowBot =
        (List.range d).flatMap (fun i => (lowBalls.drop (lowStart i)).take (lowStart (i + 1) - lowStart i)) := by
      have : ∀ (k : ℕ) (hk : k ≤ d),
          ((List.finRange d).take k).flatMap lowBot =
          (List.range k).flatMap (fun i => (lowBalls.drop (lowStart i)).take (lowStart (i + 1) - lowStart i)) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, List.flatMap_singleton,
              List.range_succ, List.flatMap_append, List.flatMap_singleton, ihk (by omega)]
          simp only [List.getElem_finRange, Fin.cast_mk, lowBot, hlowStart_step ⟨k, hk⟩, Nat.add_sub_cancel_left]
      have hd_take : (List.finRange d).take d = List.finRange d :=
        List.take_of_length_le (by simp)
      rw [← hd_take]
      exact this d le_rfl
    rw [h1, flatMap_slices' lowBalls lowStart d hlowStart0 hlowStart_mono, hlowStart_d,
        ← hlowBalls_len, List.take_length]
  -- 7. Time-0 setup via route_idxs on aux stacks + bulk_move [σ 0]^d to core 0
  set auxIdxs : List (Fin (x + d + 1)) := (List.finRange d).map (aux (x := x) (d := d))
  have haux_len : auxIdxs.length = d := by simp [auxIdxs]
  have haux_nd : auxIdxs.Nodup := (List.nodup_finRange d).map aux_inj
  have h0_not_aux : (0 : Fin (x + d + 1)) ∉ auxIdxs := by
    intro h; simp only [auxIdxs, List.mem_map] at h
    obtain ⟨α, _, hα⟩ := h
    have := congrArg Fin.val hα; simp [aux] at this
  have hc1_not_aux : core (x := x) (d := d) ⟨1, by omega⟩ ∉ auxIdxs := by
    intro h; simp only [auxIdxs, List.mem_map] at h
    obtain ⟨α, _, hα⟩ := h
    exact core_ne_aux ⟨1, by omega⟩ α hα.symm
  have h0_ne_c1 : (0 : Fin (x + d + 1)) ≠ core (x := x) (d := d) ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp [core] at this
  let tgt0_aux : Fin d → List (Fin (x + d + 1)) := fun α =>
    lowBot α ++ (chunkList α).reverse.flatMap (fun e => List.replicate d (highCol (σ e))) ++
      if α.val = 0 then List.replicate d (highCol (σ 0)) else []
  let tgt0 : Fin (x + d + 1) → List (Fin (x + d + 1)) := fun k =>
    if h : x + 1 ≤ k.val then tgt0_aux ⟨k.val - (x + 1), by omega⟩ else []
  have htgt0_at : ∀ α : Fin d, tgt0 (aux α) = tgt0_aux α := by
    intro α
    have hge : x + 1 ≤ (aux (x := x) (d := d) α).val := by simp [aux]
    simp only [tgt0, hge, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [aux]
  have htgt0_len : ∀ α : Fin d, (tgt0_aux α).length = x + d + 1 := by
    intro α
    have hflat : ((chunkList α).reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length =
        (chunkList α).length * d := by
      have : ∀ l : List (Fin (x + 1)), (l.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))).length = l.length * d := by
        intro l; induction l with
        | nil => simp
        | cons a as iha => simp [List.flatMap_cons, iha]; ring
      rw [this (chunkList α).reverse, List.length_reverse]
    simp only [tgt0_aux, List.length_append, hlowBot_len α, hflat, lowCap]
    have hcap := hchunk_cap α
    by_cases h0 : α.val = 0 <;> simp only [h0, ↓reduceIte, List.length_replicate, List.length_nil] at hcap ⊢ <;> omega
  have hms_t0 : Multiset.ofList (auxIdxs.flatMap (init (x + d))) = Multiset.ofList (auxIdxs.flatMap tgt0) := by
    have hlhs : Multiset.ofList (auxIdxs.flatMap (init (x + d))) =
        d • Multiset.ofList (List.finRange (x + d + 1)) := by
      have h1 : auxIdxs.flatMap (init (x + d)) = (List.replicate d (List.finRange (x + d + 1))).flatten := by
        have hmap : auxIdxs.map (init (x + d)) = List.replicate d (List.finRange (x + d + 1)) := by
          apply List.ext_getElem
          · simp [auxIdxs]
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate, auxIdxs, List.getElem_finRange]
            have hne : aux (x := x) (d := d) ⟨i, by simp [auxIdxs] at hi1; omega⟩ ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp [aux] at this
            simp [init, hne]
        have hfm : ∀ (l : List (Fin (x + d + 1))) (f : Fin (x + d + 1) → List (Fin (x + d + 1))),
            l.flatMap f = (l.map f).flatten := by
          intro l f; induction l with
          | nil => rfl
          | cons a as iha => simp [iha]
        rw [hfm, hmap]
      rw [h1]
      have : ∀ k : ℕ, Multiset.ofList (List.replicate k (List.finRange (x + d + 1))).flatten =
          k • Multiset.ofList (List.finRange (x + d + 1)) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => simp [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, ihk, succ_nsmul, add_comm]
      exact this d
    have hrhs : Multiset.ofList (auxIdxs.flatMap tgt0) =
        d • Multiset.ofList (List.finRange (x + d + 1)) := by
      have h1 : auxIdxs.flatMap tgt0 = (List.finRange d).flatMap tgt0_aux := by
        rw [List.flatMap_map]
        exact List.flatMap_congr fun α _ => htgt0_at α
      rw [h1]
      have hsplit : ∀ l : List (Fin d),
          Multiset.ofList (l.flatMap tgt0_aux) =
          Multiset.ofList (l.flatMap lowBot) +
          Multiset.ofList (l.flatMap (fun α => (chunkList α).reverse.flatMap (fun e => List.replicate d (highCol (σ e))))) +
          Multiset.ofList (l.flatMap (fun α => if α.val = 0 then List.replicate d (highCol (σ 0)) else [])) := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.flatMap_cons, ← Multiset.coe_add, iha, tgt0_aux]
          ac_rfl
      rw [hsplit (List.finRange d), hlowBot_flat]
      have hlow_ms : Multiset.ofList lowBalls = d • Multiset.ofList (lowList x d) := by
        have : ∀ k : ℕ, Multiset.ofList (List.replicate k (lowList x d)).flatten =
            k • Multiset.ofList (lowList x d) := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => simp [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, ihk, succ_nsmul, add_comm]
        exact this d
      have hzero_ms : Multiset.ofList ((List.finRange d).flatMap (fun α => if α.val = 0 then List.replicate d (highCol (σ 0)) else [])) =
          d • {highCol (x := x) (d := d) (σ 0)} := by
        have hhd : List.finRange d = ⟨0, hd1⟩ :: (List.finRange (d - 1)).map (fun i => ⟨i.val + 1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            cases i with
            | zero => simp
            | succ i => simp
        rw [hhd, List.flatMap_cons]
        have hrest_nil : ((List.finRange (d - 1)).map (fun i => (⟨i.val + 1, by omega⟩ : Fin d))).flatMap
            (fun α => if α.val = 0 then List.replicate d (highCol (x := x) (d := d) (σ 0)) else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro α hα; simp only [List.mem_map] at hα
          obtain ⟨j, _, rfl⟩ := hα; simp
        rw [hrest_nil, List.append_nil]
        simp only [↓reduceIte, Multiset.coe_replicate, Multiset.nsmul_singleton]
      have hev_ms : Multiset.ofList ((List.finRange d).flatMap (fun α => (chunkList α).reverse.flatMap
            (fun e => List.replicate d (highCol (x := x) (d := d) (σ e))))) =
          d • Multiset.ofList (evList.map (fun e => highCol (x := x) (d := d) (σ e))) := by
        have hrev_ms : ∀ l : List (Fin (x + 1)),
            Multiset.ofList (l.reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))) =
            d • Multiset.ofList (l.map (fun e => highCol (x := x) (d := d) (σ e))) := by
          intro l
          have h1 : ∀ m : List (Fin (x + 1)),
              Multiset.ofList (m.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))) =
              d • Multiset.ofList (m.map (fun e => highCol (x := x) (d := d) (σ e))) := by
            intro m; induction m with
            | nil => simp
            | cons a as iha =>
              simp only [List.flatMap_cons, List.map_cons, ← Multiset.coe_add, iha,
                         Multiset.coe_replicate, Multiset.nsmul_singleton, ← Multiset.cons_coe,
                         ← Multiset.singleton_add, smul_add]
          rw [h1 l.reverse, List.map_reverse, Multiset.coe_reverse]
        have h2 : ∀ ls : List (Fin d),
            Multiset.ofList (ls.flatMap (fun α => (chunkList α).reverse.flatMap
              (fun e => List.replicate d (highCol (x := x) (d := d) (σ e))))) =
            d • Multiset.ofList ((ls.flatMap chunkList).map (fun e => highCol (x := x) (d := d) (σ e))) := by
          intro ls; induction ls with
          | nil => simp
          | cons a as iha =>
            simp only [List.flatMap_cons, List.map_append, ← Multiset.coe_add, iha, hrev_ms, smul_add]
        rw [h2 (List.finRange d), hchunks_flat]
      have h0ev_perm : (0 :: evList).Perm (List.finRange (x + 1)) := by
        rw [List.finRange_succ]
        exact List.Perm.cons 0 hev_perm
      have hσ_perm : ((0 :: evList).map σ).Perm (List.finRange (x + 1)) := by
        refine (h0ev_perm.map σ).trans ?_
        rw [← Multiset.coe_eq_coe]
        apply Multiset.ext.mpr
        intro c
        simp only [Multiset.coe_count]
        rw [((List.nodup_finRange (x + 1)).map σ.injective).count,
            if_pos (List.mem_map.mpr ⟨σ.symm c, List.mem_finRange _, σ.apply_symm_apply c⟩),
            (List.nodup_finRange (x + 1)).count, if_pos (List.mem_finRange c)]
      have hhigh_ms : Multiset.ofList (evList.map (fun e => highCol (x := x) (d := d) (σ e))) +
          {highCol (x := x) (d := d) (σ 0)} =
          Multiset.ofList ((List.finRange (x + 1)).map (highCol (x := x) (d := d))) := by
        have hp : ((0 :: evList).map (fun e => highCol (x := x) (d := d) (σ e))).Perm
            ((List.finRange (x + 1)).map (highCol (x := x) (d := d))) := by
          have : (0 :: evList).map (fun e => highCol (x := x) (d := d) (σ e)) =
              ((0 :: evList).map σ).map (highCol (x := x) (d := d)) := by rw [List.map_map]; rfl
          rw [this]
          exact hσ_perm.map _
        have h1 : Multiset.ofList (evList.map (fun e => highCol (x := x) (d := d) (σ e))) +
            {highCol (x := x) (d := d) (σ 0)} =
            Multiset.ofList ((0 :: evList).map (fun e => highCol (x := x) (d := d) (σ e))) := by
          simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]
        exact h1.trans (Multiset.coe_eq_coe.mpr hp)
      rw [hlow_ms, hev_ms, hzero_ms]
      have hfin : Multiset.ofList (List.finRange (x + d + 1)) =
          Multiset.ofList (lowList x d) +
          Multiset.ofList ((List.finRange (x + 1)).map (highCol (x := x) (d := d))) := by
        rw [finRange_eq_low_append_high x d, ← Multiset.coe_add]
      rw [hfin, smul_add, ← hhigh_ms, smul_add]
      exact add_assoc (d • Multiset.ofList (lowList x d)) _ _
    rw [hlhs, hrhs]
  obtain ⟨s_t0a, hr_t0a, hs_t0a_aux, hs_t0a_fix⟩ :=
    route_idxs (e := 0) (bitLen d) (core ⟨1, by omega⟩) h0_ne_c1 auxIdxs (init (x + d)) tgt0
      (by rw [haux_len]; exact le_of_lt (lt_two_pow_bitLen d))
      haux_nd h0_not_aux (fun _ => hc1_not_aux)
      (by simp [init])
      (by simp [init, h0_ne_c1.symm])
      (fun k hk => by
        simp only [auxIdxs, List.mem_map] at hk
        obtain ⟨α, _, rfl⟩ := hk
        have hne : aux (x := x) (d := d) α ≠ 0 := fun h => h0_not_aux (h ▸ List.mem_map_of_mem (List.mem_finRange α))
        exact ⟨by simp [init, hne], by rw [htgt0_at α]; exact htgt0_len α⟩)
      hms_t0
  -- Pop [σ 0]^d from aux 0 to core 0
  set Q0_base := lowBot ⟨0, hd1⟩ ++
    (chunkList ⟨0, hd1⟩).reverse.flatMap (fun e => List.replicate d (highCol (x := x) (d := d) (σ e)))
  have hs_t0a_a0 : s_t0a (aux ⟨0, hd1⟩) = Q0_base ++ List.replicate d (highCol (σ 0)) := by
    rw [hs_t0a_aux (aux ⟨0, hd1⟩) (List.mem_map_of_mem (List.mem_finRange _)), htgt0_at ⟨0, hd1⟩]
    simp [tgt0_aux, Q0_base]
  have hs_t0a_c0 : s_t0a (core 0) = [] := by
    have hc0 : core (x := x) (d := d) 0 = 0 := Fin.ext rfl
    rw [hc0, hs_t0a_fix 0 h0_not_aux]; simp [init]
  have hr_t0b := bulk_move (s := s_t0a) (core_ne_aux 0 ⟨0, hd1⟩).symm Q0_base
    (List.replicate d (highCol (σ 0))) hs_t0a_a0 (by rw [hs_t0a_c0]; simp; omega)
  set s_t0 := Function.update (Function.update s_t0a (aux ⟨0, hd1⟩) Q0_base)
    (core 0) (s_t0a (core 0) ++ (List.replicate d (highCol (σ 0))).reverse)
  -- 8. Run process_chunks across all d chunks
  let sw0 : Fin (x + 1) → Bool := fun j => decide (j = 0)
  have hs_t0_cores : ∀ j : Fin (x + 1), s_t0 (core j) = coreBot x d σ sw0 j ++ (P 0 j).map highCol := by
    intro j
    rw [hP_init]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [s_t0, Function.update_self, hs_t0a_c0, List.nil_append, List.reverse_replicate,
                 coreBot, sw0, ↓reduceIte, init, List.map_nil, List.append_nil]
      simp
    · have hc_not : core (x := x) (d := d) j ∉ auxIdxs := by
        intro h; simp only [auxIdxs, List.mem_map] at h
        obtain ⟨α, _, hα⟩ := h; exact core_ne_aux j α hα.symm
      have hc_ne0 : core (x := x) (d := d) j ≠ 0 := by
        intro h; apply hj0; exact Fin.ext (by simpa [core] using congrArg Fin.val h)
      simp only [s_t0, Function.update_of_ne (core_inj.ne hj0),
                 Function.update_of_ne (core_ne_aux j ⟨0, hd1⟩),
                 hs_t0a_fix (core j) hc_not, init, hc_ne0, hj0, ↓reduceIte, coreBot, sw0,
                 finRange_eq_low_append_high x d]
      simp
  set chunkTriples : List (Fin d × List (Fin (x + 1)) × List (Fin (x + d + 1))) :=
    (List.finRange d).map (fun α => (α, chunkList α, lowBot α))
  have hct_fst : chunkTriples.map Prod.fst = List.finRange d := by
    simp [chunkTriples, Function.comp_def]
  have hct_flat : chunkTriples.flatMap (fun c => c.2.1) = evList := by
    simp only [chunkTriples, List.flatMap_map, hchunks_flat]
  have hQ0_len : Q0_base.length = x + 1 := by
    have h1 := htgt0_len ⟨0, hd1⟩
    simp only [tgt0_aux, ↓reduceIte, List.length_append, List.length_replicate] at h1
    simp only [Q0_base, List.length_append]
    omega
  obtain ⟨s_mid, sw_mid, t_mid, Lows, _, ht_mid_L, hr_chunks, hLows_ok, _, hs_mid_cores, hsw_ev, hsw_out⟩ :=
    process_chunks (b := b) (S_max := S_max) (by omega) hd1 hb1 hP_init hP_path σ τ hτ_le hτ_emp
      hb_small hfit chunkTriples 0 s_t0 sw0 (Nat.zero_le L)
      (by rw [hct_fst]; exact List.nodup_finRange d)
      (by rw [hct_flat]; exact hev_pw)
      (fun _ _ => Nat.zero_le _)
      (fun e he => by rw [hct_flat] at he; simp [sw0, hev_nz e he])
      hs_t0_cores
      (fun c hc => by
        simp only [chunkTriples, List.mem_map] at hc
        obtain ⟨α, _, rfl⟩ := hc
        by_cases h0 : α = ⟨0, hd1⟩
        · subst h0; simp [s_t0, (core_ne_aux 0 ⟨0, hd1⟩).symm, Q0_base]
        · have hαv : α.val ≠ 0 := fun h => h0 (Fin.ext h)
          simp only [s_t0, Function.update_of_ne (core_ne_aux 0 α).symm,
                     Function.update_of_ne (aux_inj.ne h0),
                     hs_t0a_aux (aux α) (List.mem_map_of_mem (List.mem_finRange α)),
                     htgt0_at α, tgt0_aux, hαv, ↓reduceIte, List.append_nil])
      (by simp [s_t0, (core_ne_aux 0 ⟨0, hd1⟩).symm, hQ0_len]; omega)
      (fun c hc => by
        simp only [chunkTriples, List.mem_map] at hc
        obtain ⟨α, _, rfl⟩ := hc
        by_cases h0 : α = ⟨0, hd1⟩
        · subst h0; simp [s_t0, (core_ne_aux 0 ⟨0, hd1⟩).symm, hQ0_len]; omega
        · have hαv : α.val ≠ 0 := fun h => h0 (Fin.ext h)
          simp only [s_t0, Function.update_of_ne (core_ne_aux 0 α).symm,
                     Function.update_of_ne (aux_inj.ne h0),
                     hs_t0a_aux (aux α) (List.mem_map_of_mem (List.mem_finRange α)),
                     htgt0_at α, htgt0_len α, hαv, ↓reduceIte, add_zero, le_rfl])
  -- 9. Final gap simulation from t_mid to L
  obtain ⟨s_end, hr_end, hs_end_cores, hs_end_aux⟩ :=
    sim_stashed hP_init hP_path σ sw_mid (fun _ => 0) (fun _ => none) t_mid L ht_mid_L le_rfl
      (fun _ _ h => absurd h (by simp)) s_mid
      (fun j => by simpa [virtWithMid] using hs_mid_cores j)
  have hsw_all : ∀ j : Fin (x + 1), sw_mid j = true := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      have h0_not : (0 : Fin (x + 1)) ∉ chunkTriples.flatMap (fun c => c.2.1) := by
        rw [hct_flat]; intro h; exact hev_nz 0 h rfl
      rw [hsw_out 0 h0_not]; simp [sw0]
    · apply hsw_ev j
      rw [hct_flat]
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      exact hev_perm.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange j'))
  have hs_end_goal : ∀ j : Fin (x + 1), s_end (core j) = List.replicate (x + d) (highCol (σ j)) := by
    intro j
    rw [hs_end_cores j, hσ j]
    simp only [coreBot, hsw_all j, ↓reduceIte, virtWithMid, List.map_replicate, ← List.replicate_add]
    congr 1; omega
  -- 10. Final sorting of aux stacks
  -- 10a. Move d balls of highCol (σ 0) from core 0 to aux 0
  have hs_end_c0 : s_end (core 0) = List.replicate x (highCol (σ 0)) ++ List.replicate d (highCol (σ 0)) := by
    rw [hs_end_goal 0, ← List.replicate_add]
  have hs_end_aux_eq : ∀ α : Fin d,
      s_end (aux α) = lowBot α ++ Lows α ∧
      (Lows α).length = (chunkList α).length * d ∧
      Multiset.ofList (Lows α) = (chunkList α).length • Multiset.ofList (lowList x d) := by
    intro α
    rw [hs_end_aux α]
    exact hLows_ok (α, chunkList α, lowBot α) (List.mem_map_of_mem (List.mem_finRange α))
  have hs_end_aux_len : ∀ α : Fin d,
      (s_end (aux α)).length = if α.val = 0 then x + 1 else x + d + 1 := by
    intro α
    obtain ⟨heq, hlen, _⟩ := hs_end_aux_eq α
    rw [heq, List.length_append, hlowBot_len α, hlen]
    simp only [lowCap]
    have hcap := hchunk_cap α
    omega
  have hr_f1 := bulk_move (s := s_end) (core_ne_aux 0 ⟨0, hd1⟩)
    (List.replicate x (highCol (σ 0))) (List.replicate d (highCol (σ 0)))
    hs_end_c0 (by rw [hs_end_aux_len ⟨0, hd1⟩]; simp; omega)
  set s_f1 := Function.update (Function.update s_end (core 0) (List.replicate x (highCol (σ 0))))
    (aux ⟨0, hd1⟩) (s_end (aux ⟨0, hd1⟩) ++ (List.replicate d (highCol (σ 0))).reverse)
  -- 10b. Push 1 ball of highCol (σ 0) from core 0 onto each core 1..x
  set coreNz : List (Fin (x + d + 1)) := nz.map (core (x := x) (d := d))
  have hcoreNz_len : coreNz.length = x := by simp [coreNz, nz]
  have hcoreNz_nd : coreNz.Nodup := ((List.nodup_finRange x).map (Fin.succ_injective x)).map core_inj
  have h0_not_coreNz : (0 : Fin (x + d + 1)) ∉ coreNz := by
    intro h; simp only [coreNz, nz, List.mem_map] at h
    obtain ⟨_, ⟨j, _, rfl⟩, hj⟩ := h
    have := congrArg Fin.val hj; simp [core] at this
  have hcoreNz_ne_aux : ∀ k ∈ coreNz, ∀ α : Fin d, k ≠ aux α := by
    intro k hk α
    simp only [coreNz, List.mem_map] at hk
    obtain ⟨j, _, rfl⟩ := hk
    exact core_ne_aux j α
  obtain ⟨s_f2, hr_f2, hs_f2_0, hs_f2_cnz, hs_f2_fix⟩ :=
    push_one_each coreNz s_f1 (highCol (σ 0)) [] hcoreNz_nd h0_not_coreNz
      (by
        have hc0 : (0 : Fin (x + d + 1)) = core 0 := Fin.ext rfl
        rw [hc0, hcoreNz_len]
        simp [s_f1, core_ne_aux 0 ⟨0, hd1⟩])
      (fun k hk => by
        simp only [coreNz, nz, List.mem_map] at hk
        obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := hk
        simp only [s_f1, Function.update_of_ne (core_ne_aux j.succ ⟨0, hd1⟩),
                   Function.update_of_ne (core_inj.ne (Fin.succ_ne_zero j)),
                   hs_end_goal j.succ, List.length_replicate]
        omega)
  -- 10c. Sort auxIdxs into [lowCol α]^(x+d) ++ [highCol (σ 0)] via route_idxs
  let tgtF_aux : Fin d → List (Fin (x + d + 1)) := fun α =>
    List.replicate (x + d) (lowCol (x := x) (d := d) α) ++ [highCol (σ 0)]
  let tgtF : Fin (x + d + 1) → List (Fin (x + d + 1)) := fun k =>
    if h : x + 1 ≤ k.val then tgtF_aux ⟨k.val - (x + 1), by omega⟩ else []
  have htgtF_at : ∀ α : Fin d, tgtF (aux α) = tgtF_aux α := by
    intro α
    have hge : x + 1 ≤ (aux (x := x) (d := d) α).val := by simp [aux]
    simp only [tgtF, hge, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [aux]
  have hs_f2_aux : ∀ α : Fin d, s_f2 (aux α) = s_f1 (aux α) := fun α => by
    apply hs_f2_fix (aux α)
    · exact fun h => h0_not_aux (h ▸ List.mem_map_of_mem (List.mem_finRange α))
    · exact fun h => hcoreNz_ne_aux (aux α) h α rfl
  have hms_final : Multiset.ofList (auxIdxs.flatMap s_f2) = Multiset.ofList (auxIdxs.flatMap tgtF) := by
    have hlhs : Multiset.ofList (auxIdxs.flatMap s_f2) =
        (x + d) • Multiset.ofList (lowList x d) + d • {highCol (x := x) (d := d) (σ 0)} := by
      have h1 : auxIdxs.flatMap s_f2 = (List.finRange d).flatMap (fun α => s_f1 (aux α)) := by
        rw [List.flatMap_map]; exact List.flatMap_congr fun α _ => hs_f2_aux α
      rw [h1]
      have h2 : ∀ l : List (Fin d),
          Multiset.ofList (l.flatMap (fun α => s_f1 (aux α))) =
          Multiset.ofList (l.flatMap lowBot) +
          Multiset.ofList (l.flatMap Lows) +
          Multiset.ofList (l.flatMap (fun α => if α = ⟨0, hd1⟩ then List.replicate d (highCol (σ 0)) else [])) := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
          have hsf1 : s_f1 (aux a) = lowBot a ++ Lows a ++
              if a = ⟨0, hd1⟩ then List.replicate d (highCol (x := x) (d := d) (σ 0)) else [] := by
            by_cases ha0 : a = ⟨0, hd1⟩
            · subst ha0
              simp only [s_f1, Function.update_self, (hs_end_aux_eq ⟨0, hd1⟩).1,
                         List.reverse_replicate, ↓reduceIte]
            · simp only [s_f1, Function.update_of_ne (aux_inj.ne ha0),
                         Function.update_of_ne (core_ne_aux 0 a).symm,
                         (hs_end_aux_eq a).1, ha0, ↓reduceIte, List.append_nil]
          simp only [List.flatMap_cons, hsf1, ← Multiset.coe_add, iha]
          ac_rfl
      rw [h2 (List.finRange d), hlowBot_flat]
      have hlow_ms : Multiset.ofList lowBalls = d • Multiset.ofList (lowList x d) := by
        have : ∀ k : ℕ, Multiset.ofList (List.replicate k (lowList x d)).flatten =
            k • Multiset.ofList (lowList x d) := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => simp [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, ihk, succ_nsmul, add_comm]
        exact this d
      have hLows_ms : Multiset.ofList ((List.finRange d).flatMap Lows) = x • Multiset.ofList (lowList x d) := by
        have : ∀ l : List (Fin d),
            Multiset.ofList (l.flatMap Lows) =
            (l.map (fun α => (chunkList α).length)).sum • Multiset.ofList (lowList x d) := by
          intro l; induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← Multiset.coe_add,
                       (hs_end_aux_eq a).2.2, iha, add_nsmul]
        rw [this (List.finRange d), hsum_chunks]
      have hzero_ms : Multiset.ofList ((List.finRange d).flatMap
            (fun α => if α = ⟨0, hd1⟩ then List.replicate d (highCol (x := x) (d := d) (σ 0)) else [])) =
          d • {highCol (x := x) (d := d) (σ 0)} := by
        have hhd : List.finRange d = ⟨0, hd1⟩ :: (List.finRange (d - 1)).map (fun i => ⟨i.val + 1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            cases i with
            | zero => simp
            | succ i => simp
        rw [hhd, List.flatMap_cons]
        have hrest_nil : ((List.finRange (d - 1)).map (fun i => (⟨i.val + 1, by omega⟩ : Fin d))).flatMap
            (fun α => if α = ⟨0, hd1⟩ then List.replicate d (highCol (x := x) (d := d) (σ 0)) else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro α hα; simp only [List.mem_map] at hα
          obtain ⟨j, _, rfl⟩ := hα
          have hne : (⟨j.val + 1, by omega⟩ : Fin d) ≠ ⟨0, hd1⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [hne]
        rw [hrest_nil, List.append_nil]
        simp only [↓reduceIte, Multiset.coe_replicate, Multiset.nsmul_singleton]
      rw [hlow_ms, hLows_ms, hzero_ms, ← add_nsmul, Nat.add_comm d x]
    have hrhs : Multiset.ofList (auxIdxs.flatMap tgtF) =
        (x + d) • Multiset.ofList (lowList x d) + d • {highCol (x := x) (d := d) (σ 0)} := by
      have h1 : auxIdxs.flatMap tgtF = (List.finRange d).flatMap tgtF_aux := by
        rw [List.flatMap_map]; exact List.flatMap_congr fun α _ => htgtF_at α
      rw [h1]
      have h2 : ∀ l : List (Fin d),
          Multiset.ofList (l.flatMap tgtF_aux) =
          (x + d) • Multiset.ofList (l.map (lowCol (x := x) (d := d))) +
          l.length • {highCol (x := x) (d := d) (σ 0)} := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.flatMap_cons, List.map_cons, List.length_cons, tgtF_aux, ← Multiset.coe_add,
                     iha, Multiset.coe_replicate, Multiset.nsmul_singleton, ← Multiset.cons_coe,
                     ← Multiset.singleton_add, smul_add, succ_nsmul]
          ac_rfl
      rw [h2 (List.finRange d)]
      simp [lowList]
    rw [hlhs, hrhs]
  have hs_f2_c1_len : (s_f2 (core ⟨1, by omega⟩)).length = x + d + 1 := by
    have hc1_mem : core (x := x) (d := d) ⟨1, by omega⟩ ∈ coreNz := by
      simp only [coreNz, nz, List.mem_map]
      exact ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩, rfl⟩
    rw [hs_f2_cnz _ hc1_mem]
    have hne : (⟨1, by omega⟩ : Fin (x + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simp [s_f1, core_ne_aux _ ⟨0, hd1⟩, core_inj.ne hne, hs_end_goal]
  obtain ⟨s_f3, hr_f3, hs_f3_aux, hs_f3_fix⟩ :=
    route_idxs (e := 0) (bitLen d) (core ⟨1, by omega⟩) h0_ne_c1 auxIdxs s_f2 tgtF
      (by rw [haux_len]; exact le_of_lt (lt_two_pow_bitLen d))
      haux_nd h0_not_aux (fun _ => hc1_not_aux) hs_f2_0 hs_f2_c1_len
      (fun k hk => by
        simp only [auxIdxs, List.mem_map] at hk
        obtain ⟨α, _, rfl⟩ := hk
        rw [hs_f2_aux α, htgtF_at α]
        constructor
        · by_cases hα0 : α = ⟨0, hd1⟩
          · subst hα0; simp [s_f1, hs_end_aux_len ⟨0, hd1⟩]; omega
          · have hαv : α.val ≠ 0 := fun h => hα0 (Fin.ext h)
            simp [s_f1, aux_inj.ne hα0, (core_ne_aux 0 α).symm, hs_end_aux_len α, hαv]
        · simp [tgtF_aux])
      hms_final
  -- 10d. Pop highCol (σ 0) from every nonzero stack back to stack 0
  set allNz : List (Fin (x + d + 1)) := (List.finRange (x + d)).map Fin.succ
  have hallNz_len : allNz.length = x + d := by simp [allNz]
  have hallNz_nd : allNz.Nodup := (List.nodup_finRange (x + d)).map (Fin.succ_injective (x + d))
  have h0_not_allNz : (0 : Fin (x + d + 1)) ∉ allNz := by simp [allNz]
  have hs_f3_top : ∀ k ∈ allNz, ∃ L', s_f3 k = L' ++ [highCol (σ 0)] := by
    intro k hk
    by_cases hlt : k.val < x + 1
    · set j : Fin (x + 1) := ⟨k.val, hlt⟩
      have hkj : k = core j := Fin.ext rfl
      have hj0 : j ≠ 0 := by
        intro h; apply h0_not_allNz
        have : k = 0 := by rw [hkj, h]; exact Fin.ext rfl
        rwa [← this]
      have hknot : k ∉ auxIdxs := by
        rw [hkj]; intro h; simp only [auxIdxs, List.mem_map] at h
        obtain ⟨α, _, hα⟩ := h; exact core_ne_aux j α hα.symm
      have hkmem : k ∈ coreNz := by
        obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hj0
        rw [hkj, ← hj']; simp only [coreNz, nz, List.mem_map]
        exact ⟨j'.succ, ⟨j', List.mem_finRange j', rfl⟩, rfl⟩
      rw [hs_f3_fix k hknot, hs_f2_cnz k hkmem, hkj]
      simp only [s_f1, Function.update_of_ne (core_ne_aux j ⟨0, hd1⟩),
                 Function.update_of_ne (core_inj.ne hj0), hs_end_goal j]
      exact ⟨List.replicate (x + d) (highCol (σ j)), rfl⟩
    · set α : Fin d := ⟨k.val - (x + 1), by omega⟩
      have hkα : k = aux α := Fin.ext (by simp only [aux, α]; omega)
      rw [hkα, hs_f3_aux (aux α) (List.mem_map_of_mem (List.mem_finRange α)), htgtF_at α]
      exact ⟨List.replicate (x + d) (lowCol α), rfl⟩
  have hs_f3_0 : s_f3 0 = [] := by rw [hs_f3_fix 0 h0_not_aux, hs_f2_0]
  obtain ⟨s_done, hr_f4, hs_done_0, hs_done_nz, _⟩ :=
    pop_all_to_zero allNz s_f3 (highCol (σ 0)) hallNz_nd h0_not_allNz hs_f3_top
      (by rw [hs_f3_0, hallNz_len]; simp)
  -- 11. Verify Goal (x + d) s_done
  have hgoal_done : Goal (x + d) s_done := by
    let f : Fin (x + d + 1) → Fin (x + d + 1) := fun k =>
      if h : k.val < x + 1 then highCol (σ ⟨k.val, h⟩) else lowCol ⟨k.val - (x + 1), by omega⟩
    let g : Fin (x + d + 1) → Fin (x + d + 1) := fun c =>
      if h : c.val < d then aux ⟨c.val, h⟩ else core (σ.symm ⟨c.val - d, by omega⟩)
    have hfg : Function.LeftInverse g f := by
      intro k
      by_cases h : k.val < x + 1
      · simp only [f, h, ↓reduceDIte, g, highCol]
        have hnot : ¬ (d + (σ ⟨k.val, h⟩).val < d) := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨d + (σ ⟨k.val, h⟩).val - d, by omega⟩ : Fin (x + 1)) = σ ⟨k.val, h⟩ :=
          Fin.ext (by simp)
        rw [heq, σ.symm_apply_apply]
        exact Fin.ext rfl
      · simp only [f, h, ↓reduceDIte, g, lowCol]
        have hlt : k.val - (x + 1) < d := by omega
        simp only [hlt, ↓reduceDIte, aux]
        exact Fin.ext (by simp; omega)
    have hgf : Function.RightInverse g f := by
      intro c
      by_cases h : c.val < d
      · simp only [g, h, ↓reduceDIte, f, aux]
        have hnot : ¬ (x + 1 + c.val < x + 1) := by omega
        simp only [hnot, ↓reduceDIte, lowCol]
        exact Fin.ext (by simp)
      · simp only [g, h, ↓reduceDIte, f, core]
        have hlt : (σ.symm ⟨c.val - d, by omega⟩).val < x + 1 := (σ.symm _).isLt
        simp only [hlt, ↓reduceDIte, Fin.eta, σ.apply_symm_apply, highCol]
        exact Fin.ext (by simp; omega)
    refine ⟨⟨f, g, hfg, hgf⟩, fun k => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [hs_done_0, hs_f3_0, hallNz_len]
      simp [f]
    · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have hkmem : k'.succ ∈ allNz := List.mem_map_of_mem (List.mem_finRange k')
      rw [hs_done_nz k'.succ hkmem]
      by_cases hlt : k'.succ.val < x + 1
      · set j : Fin (x + 1) := ⟨k'.succ.val, hlt⟩
        have hkj : k'.succ = core j := Fin.ext rfl
        have hj0 : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
        have hknot : k'.succ ∉ auxIdxs := by
          rw [hkj]; intro h; simp only [auxIdxs, List.mem_map] at h
          obtain ⟨α, _, hα⟩ := h; exact core_ne_aux j α hα.symm
        have hkcmem : k'.succ ∈ coreNz := by
          obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hj0
          rw [hkj, ← hj']; simp only [coreNz, nz, List.mem_map]
          exact ⟨j'.succ, ⟨j', List.mem_finRange j', rfl⟩, rfl⟩
        rw [hs_f3_fix k'.succ hknot, hs_f2_cnz k'.succ hkcmem, hkj]
        have hjlt : (core (x := x) (d := d) j).val < x + 1 := j.isLt
        simp only [s_f1, Function.update_of_ne (core_ne_aux j ⟨0, hd1⟩),
                   Function.update_of_ne (core_inj.ne hj0), hs_end_goal j, List.dropLast_concat,
                   Equiv.coe_fn_mk, f, hjlt, ↓reduceDIte]
        rfl
      · set α : Fin d := ⟨k'.succ.val - (x + 1), by omega⟩
        have hkα : k'.succ = aux α := Fin.ext (by simp only [aux, α]; omega)
        rw [hkα, hs_f3_aux (aux α) (List.mem_map_of_mem (List.mem_finRange α)), htgtF_at α]
        have hαnot : ¬ (aux (x := x) (d := d) α).val < x + 1 := by simp [aux]; omega
        simp only [tgtF_aux, List.dropLast_concat, Equiv.coe_fn_mk, f, hαnot, ↓reduceDIte]
        congr 2
        exact Fin.ext (by simp [aux])
  -- 12. Sum all move bounds!
  have hreach_all := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans
    (reachLe_trans (reachLe_trans (reachLe_trans hr_t0a hr_t0b) hr_chunks) hr_end) hr_f1) hr_f2) hr_f3) hr_f4
  have hT_bound := T_le_of_reachLe hreach_all hgoal_done
  -- Simplify and bound every term by 100000 * x * (Nat.sqrt x + 1) * bitLen (x + d + 1)
  have hbl_mono : bitLen (x + 1) ≤ bitLen (x + d + 1) := by
    unfold bitLen; exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hbl_d : bitLen d ≤ bitLen (x + d + 1) := by
    unfold bitLen; exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hbl_pos : 1 ≤ bitLen (x + d + 1) := by unfold bitLen; omega
  have hL_le' : L ≤ T x + 2 * (x + 1) := hL_le
  have hL_ub : L ≤ 18 * x * (x + 1) * bitLen (x + d + 1) := by
    have h1 : 2 * (x + 1) ≤ 2 * x * (x + 1) * bitLen (x + d + 1) := by
      have hpos : 1 ≤ x * bitLen (x + d + 1) := Nat.mul_pos (by omega) hbl_pos
      calc 2 * (x + 1) = (2 * (x + 1)) * 1 := (mul_one _).symm
        _ ≤ (2 * (x + 1)) * (x * bitLen (x + d + 1)) := Nat.mul_le_mul_left _ hpos
        _ = 2 * x * (x + 1) * bitLen (x + d + 1) := by ring
    have h2 : 16 * x * (x + 1) * bitLen (x + 1) ≤ 16 * x * (x + 1) * bitLen (x + d + 1) :=
      Nat.mul_le_mul_left _ hbl_mono
    have h3 : 18 * x * (x + 1) * bitLen (x + d + 1) =
        16 * x * (x + 1) * bitLen (x + d + 1) + 2 * x * (x + 1) * bitLen (x + d + 1) := by ring
    omega
  have hL_div_S : L / (S_max + 1) ≤ 2000 * bitLen (x + d + 1) := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos S_max)]
    have hS1 : x * x ≤ 100 * (S_max + 1) := by
      have hdm := Nat.div_add_mod (x * x) 100
      have hml := Nat.mod_lt (x * x) (by decide : 0 < 100)
      simp only [S_max]; omega
    have h1 : 18 * x * (x + 1) ≤ 20 * (x * x) := by nlinarith only [hx]
    calc L ≤ 18 * x * (x + 1) * bitLen (x + d + 1) := hL_ub
      _ ≤ 20 * (x * x) * bitLen (x + d + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ 20 * (100 * (S_max + 1)) * bitLen (x + d + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 hS1)
      _ = (S_max + 1) * (2000 * bitLen (x + d + 1)) := by ring
      _ ≤ (S_max + 1) * (2000 * bitLen (x + d + 1)) + (S_max + 1 - 1) := Nat.le_add_right _ _
  have hL_div_x : 2 * t_mid / (x + 1) ≤ 36 * x * bitLen (x + d + 1) := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos x)]
    calc 2 * t_mid ≤ 2 * L := by omega
      _ ≤ 2 * (18 * x * (x + 1) * bitLen (x + d + 1)) := Nat.mul_le_mul_left 2 hL_ub
      _ = (x + 1) * (36 * x * bitLen (x + d + 1)) := by ring
      _ ≤ (x + 1) * (36 * x * bitLen (x + d + 1)) + (x + 1 - 1) := Nat.le_add_right _ _
  have hx_div_b : x / b ≤ 80 * (Nat.sqrt x + 1) := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    have hsq_b : Nat.sqrt x + 1 ≤ 40 * b := by omega
    calc x ≤ (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := le_of_lt hlt_sq
      _ ≤ (Nat.sqrt x + 1) * (40 * b) := Nat.mul_le_mul_left _ hsq_b
      _ = 40 * (Nat.sqrt x + 1) * b := by ring
      _ ≤ 80 * (Nat.sqrt x + 1) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right _ (by decide))
      _ = b * (80 * (Nat.sqrt x + 1)) := by ring
      _ ≤ b * (80 * (Nat.sqrt x + 1)) + (b - 1) := Nat.le_add_right _ _
  -- Simplify each piece in hT_bound
  set M := x * (Nat.sqrt x + 1) * bitLen (x + d + 1)
  have hM_pos : x ≤ M := by
    have hpos : 1 ≤ (Nat.sqrt x + 1) * bitLen (x + d + 1) := Nat.mul_pos (by omega) hbl_pos
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * ((Nat.sqrt x + 1) * bitLen (x + d + 1)) := Nat.mul_le_mul_left x hpos
      _ = M := by simp only [M]; ring
  have hxd_le : x + d + 1 ≤ 2 * x := by omega
  have hroute_bd : (11 * bitLen d + 4 * bitLen (x + d + 1)) * auxIdxs.length * (x + d + 1) ≤ 120 * M := by
    rw [haux_len]
    have h1 : 11 * bitLen d + 4 * bitLen (x + d + 1) ≤ 15 * bitLen (x + d + 1) := by omega
    calc (11 * bitLen d + 4 * bitLen (x + d + 1)) * d * (x + d + 1)
        ≤ (15 * bitLen (x + d + 1)) * (4 * (Nat.sqrt x + 1)) * (2 * x) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 hd_le) hxd_le
      _ = 120 * M := by simp only [M]; ring
  have hchunk_len_eq : chunkTriples.length = d := by simp [chunkTriples]
  have hchunk_flat_len : (chunkTriples.flatMap (fun c => c.2.1)).length = x := by rw [hct_flat, hev_len]
  have hgrp_bd : (chunkTriples.length * (1 + L / (S_max + 1)) +
      (chunkTriples.flatMap (fun c => c.2.1)).length / b) * (2 * (x + d + 1) + 2 * d) ≤ 50000 * M := by
    rw [hchunk_len_eq, hchunk_flat_len]
    have h1 : d * (1 + L / (S_max + 1)) + x / b ≤ 8100 * (Nat.sqrt x + 1) * bitLen (x + d + 1) := by
      have h1a : 1 + L / (S_max + 1) ≤ 2001 * bitLen (x + d + 1) := by omega
      have h1b : d * (1 + L / (S_max + 1)) ≤ (4 * (Nat.sqrt x + 1)) * (2001 * bitLen (x + d + 1)) :=
        Nat.mul_le_mul hd_le h1a
      have h1c : 80 * (Nat.sqrt x + 1) ≤ 80 * (Nat.sqrt x + 1) * bitLen (x + d + 1) :=
        Nat.le_mul_of_pos_right _ hbl_pos
      have h1d : (4 * (Nat.sqrt x + 1)) * (2001 * bitLen (x + d + 1)) =
          8004 * ((Nat.sqrt x + 1) * bitLen (x + d + 1)) := by ring
      have h1e : 80 * (Nat.sqrt x + 1) * bitLen (x + d + 1) =
          80 * ((Nat.sqrt x + 1) * bitLen (x + d + 1)) := by ring
      have h1f : 8100 * (Nat.sqrt x + 1) * bitLen (x + d + 1) =
          8100 * ((Nat.sqrt x + 1) * bitLen (x + d + 1)) := by ring
      omega
    have h2 : 2 * (x + d + 1) + 2 * d ≤ 5 * x := by omega
    calc (d * (1 + L / (S_max + 1)) + x / b) * (2 * (x + d + 1) + 2 * d)
        ≤ (8100 * (Nat.sqrt x + 1) * bitLen (x + d + 1)) * (5 * x) := Nat.mul_le_mul h1 h2
      _ = 40500 * M := by simp only [M]; ring
      _ ≤ 50000 * M := by omega
  have hev_bd : (chunkTriples.flatMap (fun c => c.2.1)).length * (12 + 27 * d) ≤ 200 * M := by
    rw [hchunk_flat_len]
    have h1 : 12 + 27 * d ≤ 200 * (Nat.sqrt x + 1) := by omega
    calc x * (12 + 27 * d) ≤ x * (200 * (Nat.sqrt x + 1)) := Nat.mul_le_mul_left x h1
      _ ≤ x * (200 * (Nat.sqrt x + 1)) * bitLen (x + d + 1) := Nat.le_mul_of_pos_right _ hbl_pos
      _ = 200 * M := by simp only [M]; ring
  have hdep_bd : 6 * b * (2 * (t_mid - 0) / (x + 1)) ≤ 300 * M := by
    simp only [Nat.sub_zero]
    have hb_le : b ≤ Nat.sqrt x + 1 := by omega
    calc 6 * b * (2 * t_mid / (x + 1))
        ≤ (6 * (Nat.sqrt x + 1)) * (36 * x * bitLen (x + d + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hb_le) hL_div_x
      _ = 216 * M := by simp only [M]; ring
      _ ≤ 300 * M := by omega
  have hmisc_bd : (List.replicate d (highCol (x := x) (d := d) (σ 0))).length +
      (List.replicate d (highCol (x := x) (d := d) (σ 0))).length +
      coreNz.length + allNz.length + 2 * (x + 1) ≤ 10 * M := by
    rw [List.length_replicate, hcoreNz_len, hallNz_len]
    omega
  have htime : (t_mid - 0) + (L - t_mid) = L := by omega
  have htot_eq : T (x + d) ≤ T x + 100000 * M := by
    omega
  simpa [M, mul_assoc] using htot_eq

-- Real asymptotic helpers
lemma nat_sqrt_le_rpow_half (x : ℕ) : (Nat.sqrt x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have h : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  have hR : ((Nat.sqrt x * Nat.sqrt x : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
  push_cast at hR
  nlinarith

lemma bitLen_le_rpow_eighth {m x : ℕ} (hx : 1 ≤ x) (hm : m ≤ 2 * x) :
    (bitLen m : ℝ) ≤ 40 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hpow1 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
  by_cases hm0 : m = 0
  · subst hm0; unfold bitLen; norm_num; linarith
  · set k := Nat.log 2 m
    have h2k : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm0
    have h2kR : (2 : ℝ) ^ k ≤ 2 * (x : ℝ) := by
      have : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast (h2k.trans hm)
      push_cast at this; exact this
    have hlog2k : (k : ℝ) * Real.log 2 ≤ Real.log (2 * (x : ℝ)) := by
      have := Real.log_le_log (by positivity) h2kR
      simpa [Real.log_pow] using this
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hk_le : (k : ℝ) ≤ 2 * Real.log (2 * (x : ℝ)) := by
      nlinarith
    have hypos : (0 : ℝ) < (2 * (x : ℝ)) ^ ((1 : ℝ) / 8) := by positivity
    have hlogy := Real.log_le_sub_one_of_pos hypos
    rw [Real.log_rpow (by positivity)] at hlogy
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hrpow_mul : (2 * (x : ℝ)) ^ ((1 : ℝ) / 8) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      exact mul_le_mul_of_nonneg_right h2pow (by positivity)
    have hlog_bd : Real.log (2 * (x : ℝ)) ≤ 16 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
      linarith
    have hbl : (bitLen m : ℝ) = (k : ℝ) + 1 := by
      unfold bitLen; push_cast; rfl
    linarith

end OMA.P0026H1

theorem OMA.solution : OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1.H1 := by
  refine ⟨(10 : ℝ) ^ 7, by positivity, 20000, ?_⟩
  intro x k hx hk
  have hd1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hnat := OMA.P0026H1.T_add_nat_bound hx hd1 hk
  have hR : ((OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T (x + 2 ^ k) : ℕ) : ℝ) ≤
      (OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T x : ℝ) +
      100000 * (x : ℝ) * ((Nat.sqrt x : ℝ) + 1) * (OMA.P0026H1.bitLen (x + 2 ^ k + 1) : ℝ) := by
    have hcast : ((OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T (x + 2 ^ k) : ℕ) : ℝ) ≤
        ((OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T x +
          100000 * x * (Nat.sqrt x + 1) * OMA.P0026H1.bitLen (x + 2 ^ k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hsq_bd : (Nat.sqrt x : ℝ) + 1 ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := OMA.P0026H1.nat_sqrt_le_rpow_half x
    have h2 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hxd_le : x + 2 ^ k + 1 ≤ 2 * x := by
    have hsq_ge : 141 ≤ Nat.sqrt x := by rw [Nat.le_sqrt]; omega
    have hsq_sq : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
    have h140 : 140 * Nat.sqrt x ≤ x := by
      calc 140 * Nat.sqrt x ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul_right _ (by omega)
        _ ≤ x := hsq_sq
    omega
  have hbl_bd : (OMA.P0026H1.bitLen (x + 2 ^ k + 1) : ℝ) ≤ 40 * (x : ℝ) ^ ((1 : ℝ) / 8) :=
    OMA.P0026H1.bitLen_le_rpow_eighth (by omega) hxd_le
  have hexp : (x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8) = (x : ℝ) ^ ((13 : ℝ) / 8) := by
    calc (x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8)
        = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
      _ = (x : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]
      _ = (x : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2 + (1 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]
      _ = (x : ℝ) ^ ((13 : ℝ) / 8) := by norm_num
  have hprod : 100000 * (x : ℝ) * ((Nat.sqrt x : ℝ) + 1) * (OMA.P0026H1.bitLen (x + 2 ^ k + 1) : ℝ) ≤
      (10 : ℝ) ^ 7 * (x : ℝ) ^ ((13 : ℝ) / 8) := by
    calc 100000 * (x : ℝ) * ((Nat.sqrt x : ℝ) + 1) * (OMA.P0026H1.bitLen (x + 2 ^ k + 1) : ℝ)
        ≤ 100000 * (x : ℝ) * (2 * (x : ℝ) ^ ((1 : ℝ) / 2)) * (40 * (x : ℝ) ^ ((1 : ℝ) / 8)) := by
          gcongr
      _ = 8000000 * ((x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ = 8000000 * (x : ℝ) ^ ((13 : ℝ) / 8) := by rw [hexp]
      _ ≤ (10 : ℝ) ^ 7 * (x : ℝ) ^ ((13 : ℝ) / 8) := by
          have : (0 : ℝ) ≤ (x : ℝ) ^ ((13 : ℝ) / 8) := by positivity
          nlinarith
  linarith
