import OMAReductions.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1

-- Step one-empty-stack-ball-sorting-does-the-normalised-saving-conv-p-0026.R1.H3.R1.H2: hypothesis H2 of reduction one-empty-stack-ball-sorting-does-the-normalised-saving-conv-p-0026.R1.H3.R1
-- Source: proofs/one-empty-stack-ball-sorting-does-the-normalised-saving-conv-p-0026.R1.H3.R1.H1.lean (@CainMinami)

namespace OMA.P0026H2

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

lemma list_flatMap_eq_flatten_map {α β : Type*} (L : List α) (f : α → List β) :
    L.flatMap f = (L.map f).flatten := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp [ih]

-- ============================================================================
-- Section 4: Slice moves, interleaved pops, and top-slice permutation lemma
-- ============================================================================

lemma pop_slices_to_one {n : ℕ} {dst : Fin (n + 1)} :
    ∀ (srcs : List (Fin (n + 1) × List (Fin (n + 1)))) (s : Config n),
      (srcs.map Prod.fst).Nodup →
      dst ∉ srcs.map Prod.fst →
      (∀ p ∈ srcs, ∃ B, s p.1 = B ++ p.2) →
      (s dst).length + (srcs.map (fun p => p.2.length)).sum ≤ n + 1 →
      ∃ s',
        ReachLe n (srcs.map (fun p => p.2.length)).sum s s' ∧
        s' dst = s dst ++ srcs.flatMap (fun p => p.2.reverse) ∧
        (∀ p ∈ srcs, s' p.1 = (s p.1).take ((s p.1).length - p.2.length)) ∧
        (∀ k, k ≠ dst → k ∉ srcs.map Prod.fst → s' k = s k) := by
  intro srcs
  induction srcs with
  | nil =>
    intro s _ _ _ _
    exact ⟨s, reachLe_refl s, by simp, by simp, fun _ _ _ => rfl⟩
  | cons p rest ih =>
    intro s hnod hdst hbot hcap
    rcases p with ⟨i, X⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnod hdst
    obtain ⟨hi_not, hnod_rest⟩ := hnod
    obtain ⟨hdst_ne_i, hdst_rest⟩ := hdst
    obtain ⟨B, hsi⟩ := hbot (i, X) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hcap
    have hcap1 : (s dst).length + X.length ≤ n + 1 := by omega
    have hm1 := bulk_move (Ne.symm hdst_ne_i) B X hsi hcap1
    set s1 := Function.update (Function.update s i B) dst (s dst ++ X.reverse)
    have hs1_dst : s1 dst = s dst ++ X.reverse := by simp [s1]
    have hs1_i : s1 i = B := by simp [s1, (Ne.symm hdst_ne_i)]
    have hs1_other : ∀ k, k ≠ dst → k ≠ i → s1 k = s k := by
      intro k hk1 hk2; simp [s1, hk1, hk2]
    have hbot_rest : ∀ q ∈ rest, ∃ Bq, s1 q.1 = Bq ++ q.2 := by
      intro q hq
      have hq_ne_i : q.1 ≠ i := fun h => hi_not (h ▸ List.mem_map_of_mem hq)
      have hq_ne_dst : q.1 ≠ dst := fun h => hdst_rest (h ▸ List.mem_map_of_mem hq)
      rw [hs1_other q.1 hq_ne_dst hq_ne_i]
      exact hbot q (List.mem_cons_of_mem _ hq)
    have hcap_rest : (s1 dst).length + (rest.map (fun q => q.2.length)).sum ≤ n + 1 := by
      rw [hs1_dst, List.length_append, List.length_reverse]; omega
    obtain ⟨s2, hr2, hs2_dst, hs2_rest, hs2_other⟩ := ih s1 hnod_rest hdst_rest hbot_rest hcap_rest
    refine ⟨s2, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact reachLe_trans hm1 hr2
    · rw [hs2_dst, hs1_dst, List.flatMap_cons, List.append_assoc]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · rw [hs2_other i (Ne.symm hdst_ne_i) hi_not, hs1_i, hsi]
        simp [List.take_left']
      · have hq_ne_i : q.1 ≠ i := fun h => hi_not (h ▸ List.mem_map_of_mem hq_rest)
        have hq_ne_dst : q.1 ≠ dst := fun h => hdst_rest (h ▸ List.mem_map_of_mem hq_rest)
        rw [hs2_rest q hq_rest, hs1_other q.1 hq_ne_dst hq_ne_i]
    · intro k hk_dst hk_not
      simp only [List.map_cons, List.mem_cons, not_or] at hk_not
      rw [hs2_other k hk_dst hk_not.2, hs1_other k hk_dst hk_not.1]

lemma push_slices_from_one {n : ℕ} {src : Fin (n + 1)} :
    ∀ (dsts : List (Fin (n + 1) × List (Fin (n + 1)))) (s : Config n) (rem : List (Fin (n + 1))),
      (dsts.map Prod.fst).Nodup →
      src ∉ dsts.map Prod.fst →
      s src = rem ++ dsts.reverse.flatMap (fun p => p.2.reverse) →
      (∀ p ∈ dsts, (s p.1).length + p.2.length ≤ n + 1) →
      ∃ s',
        ReachLe n (dsts.map (fun p => p.2.length)).sum s s' ∧
        s' src = rem ∧
        (∀ p ∈ dsts, s' p.1 = s p.1 ++ p.2) ∧
        (∀ k, k ≠ src → k ∉ dsts.map Prod.fst → s' k = s k) := by
  intro dsts
  induction dsts with
  | nil =>
    intro s rem _ _ hsrc _
    simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at hsrc
    exact ⟨s, reachLe_refl s, hsrc, by simp, fun _ _ _ => rfl⟩
  | cons p rest ih =>
    intro s rem hnod hsrc_not hsrc hcap
    rcases p with ⟨j, X⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnod hsrc_not
    obtain ⟨hj_not, hnod_rest⟩ := hnod
    obtain ⟨hsrc_ne_j, hsrc_rest⟩ := hsrc_not
    have hsrc' : s src = (rem ++ rest.reverse.flatMap (fun q => q.2.reverse)) ++ X.reverse := by
      simpa [List.reverse_cons, List.flatMap_append, List.append_assoc] using hsrc
    have hcap1 : (s j).length + X.reverse.length ≤ n + 1 := by
      simpa [List.length_reverse] using hcap (j, X) List.mem_cons_self
    have hm1 := bulk_move hsrc_ne_j (rem ++ rest.reverse.flatMap (fun q => q.2.reverse)) X.reverse hsrc' hcap1
    set s1 := Function.update (Function.update s src (rem ++ rest.reverse.flatMap (fun q => q.2.reverse))) j (s j ++ X.reverse.reverse)
    have hs1_src : s1 src = rem ++ rest.reverse.flatMap (fun q => q.2.reverse) := by simp [s1, hsrc_ne_j]
    have hs1_j : s1 j = s j ++ X := by simp [s1]
    have hs1_other : ∀ k, k ≠ src → k ≠ j → s1 k = s k := by
      intro k hk1 hk2; simp [s1, hk1, hk2]
    have hcap_rest : ∀ q ∈ rest, (s1 q.1).length + q.2.length ≤ n + 1 := by
      intro q hq
      have hq_ne_j : q.1 ≠ j := fun h => hj_not (h ▸ List.mem_map_of_mem hq)
      have hq_ne_src : q.1 ≠ src := fun h => hsrc_rest (h ▸ List.mem_map_of_mem hq)
      rw [hs1_other q.1 hq_ne_src hq_ne_j]
      exact hcap q (List.mem_cons_of_mem _ hq)
    obtain ⟨s2, hr2, hs2_src, hs2_rest, hs2_other⟩ := ih s1 rem hnod_rest hsrc_rest hs1_src hcap_rest
    refine ⟨s2, ?_, hs2_src, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      have hm1' : ReachLe n X.length s s1 := by simpa [List.length_reverse] using hm1
      exact reachLe_trans hm1' hr2
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · rw [hs2_other j (Ne.symm hsrc_ne_j) hj_not, hs1_j]
      · have hq_ne_j : q.1 ≠ j := fun h => hj_not (h ▸ List.mem_map_of_mem hq_rest)
        have hq_ne_src : q.1 ≠ src := fun h => hsrc_rest (h ▸ List.mem_map_of_mem hq_rest)
        rw [hs2_rest q hq_rest, hs1_other q.1 hq_ne_src hq_ne_j]
    · intro k hk_src hk_not
      simp only [List.map_cons, List.mem_cons, not_or] at hk_not
      rw [hs2_other k hk_src hk_not.2, hs1_other k hk_src hk_not.1]

lemma interleave_pop {n : ℕ} {dst : Fin (n + 1)} {srcs : List (Fin (n + 1))}
    (hnod : srcs.Nodup) (hdst : dst ∉ srcs) :
    ∀ (L : List (Fin (n + 1))) (s : Config n),
      (∀ i ∈ srcs, ∃ B, s i = B ++ L.reverse) →
      (s dst).length + srcs.length * L.length ≤ n + 1 →
      ∃ s',
        ReachLe n (srcs.length * L.length) s s' ∧
        s' dst = s dst ++ L.flatMap (fun c => List.replicate srcs.length c) ∧
        (∀ i ∈ srcs, s' i = (s i).take ((s i).length - L.length)) ∧
        (∀ k, k ≠ dst → k ∉ srcs → s' k = s k) := by
  intro L
  induction L with
  | nil =>
    intro s _ _
    exact ⟨s, reachLe_refl s, by simp, fun i _ => by simp, fun _ _ _ => rfl⟩
  | cons c rest ih =>
    intro s hbot hcap
    let stepSrcs : List (Fin (n + 1) × List (Fin (n + 1))) := srcs.map (fun i => (i, [c]))
    have hmap_fst : stepSrcs.map Prod.fst = srcs := by simp [stepSrcs, Function.comp_def]
    have hsum_step : (stepSrcs.map (fun p => p.2.length)).sum = srcs.length := by
      simp [stepSrcs, Function.comp_def]
    have hbot1 : ∀ p ∈ stepSrcs, ∃ B, s p.1 = B ++ p.2 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      obtain ⟨B, hBi⟩ := hbot i hi
      refine ⟨B ++ rest.reverse, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hBi
    have hcap1 : (s dst).length + (stepSrcs.map (fun p => p.2.length)).sum ≤ n + 1 := by
      rw [hsum_step]
      simp only [List.length_cons] at hcap
      have : srcs.length * (rest.length + 1) = srcs.length * rest.length + srcs.length := by ring
      omega
    obtain ⟨s1, hr1, hs1_dst, hs1_srcs, hs1_other⟩ :=
      pop_slices_to_one stepSrcs s (hmap_fst.symm ▸ hnod) (hmap_fst.symm ▸ hdst) hbot1 hcap1
    have hs1_dst' : s1 dst = s dst ++ List.replicate srcs.length c := by
      rw [hs1_dst]
      congr 1
      have hfm : stepSrcs.flatMap (fun p => p.2.reverse) = srcs.flatMap (fun _ => [c]) := by
        simp [stepSrcs, List.flatMap_map]
      rw [hfm]
      have hrep : ∀ L : List (Fin (n + 1)), L.flatMap (fun _ => [c]) = List.replicate L.length c := by
        intro L; induction L with
        | nil => simp
        | cons _ tl ihtl => simp [List.replicate_succ, ihtl]
      exact hrep srcs
    have hs1_i : ∀ i ∈ srcs, s1 i = (s i).take ((s i).length - 1) := by
      intro i hi
      exact hs1_srcs (i, [c]) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hbot2 : ∀ i ∈ srcs, ∃ B, s1 i = B ++ rest.reverse := by
      intro i hi
      obtain ⟨B, hBi⟩ := hbot i hi
      refine ⟨B, ?_⟩
      rw [hs1_i i hi, hBi]
      have hBi' : B ++ (c :: rest).reverse = (B ++ rest.reverse) ++ [c] := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hBi']
      have hlen : ((B ++ rest.reverse) ++ [c]).length - 1 = (B ++ rest.reverse).length := by simp
      rw [hlen, List.take_left]
    have hcap2 : (s1 dst).length + srcs.length * rest.length ≤ n + 1 := by
      rw [hs1_dst', List.length_append, List.length_replicate]
      simp only [List.length_cons] at hcap
      have : srcs.length * (rest.length + 1) = srcs.length * rest.length + srcs.length := by ring
      omega
    obtain ⟨s2, hr2, hs2_dst, hs2_srcs, hs2_other⟩ := ih s1 hbot2 hcap2
    refine ⟨s2, ?_, ?_, ?_, ?_⟩
    · rw [hsum_step] at hr1
      have htot := reachLe_trans hr1 hr2
      refine reachLe_mono ?_ htot
      simp only [List.length_cons]
      have : srcs.length * (rest.length + 1) = srcs.length + srcs.length * rest.length := by ring
      omega
    · rw [hs2_dst, hs1_dst', List.flatMap_cons, List.append_assoc]
    · intro i hi
      rw [hs2_srcs i hi, hs1_i i hi]
      obtain ⟨B, hBi⟩ := hbot i hi
      have hBi' : s i = (B ++ rest.reverse) ++ [c] := by
        simpa [List.reverse_cons, List.append_assoc] using hBi
      rw [hBi']
      have hlen1 : ((B ++ rest.reverse) ++ [c]).length = B.length + rest.length + 1 := by simp; omega
      rw [hlen1]
      have htake1 : ((B ++ rest.reverse) ++ [c]).take (B.length + rest.length + 1 - 1) = B ++ rest.reverse := by
        have h1 : B.length + rest.length + 1 - 1 = (B ++ rest.reverse).length := by simp
        rw [h1]
        exact List.take_left
      rw [htake1]
      have hlen2 : (B ++ rest.reverse).length = B.length + rest.length := by simp
      rw [hlen2]
      have htake2 : (B ++ rest.reverse).take (B.length + rest.length - rest.length) = B := by
        have h2 : B.length + rest.length - rest.length = B.length := by omega
        rw [h2]
        exact List.take_left
      rw [htake2]
      have htake3 : ((B ++ rest.reverse) ++ [c]).take (B.length + rest.length + 1 - (c :: rest).length) = B := by
        simp only [List.length_cons]
        have : B.length + rest.length + 1 - (rest.length + 1) = B.length := by omega
        rw [this, List.append_assoc]
        exact List.take_left
      exact htake3.symm
    · intro k hk_dst hk_not
      rw [hs2_other k hk_dst hk_not, hs1_other k hk_dst (hmap_fst.symm ▸ hk_not)]

-- Pop a list of balls from src one by one into designated destination stacks
lemma pop_to_targets {n : ℕ} {src : Fin (n + 1)} :
    ∀ (items : List (Fin (n + 1) × Fin (n + 1))) (s : Config n) (B : List (Fin (n + 1))),
      (∀ p ∈ items, p.2 ≠ src) →
      s src = B ++ (items.map Prod.fst).reverse →
      (∀ j, (s j).length + (items.filter (fun p => p.2 == j)).length ≤ n + 1) →
      ∃ s',
        ReachLe n items.length s s' ∧
        s' src = B ∧
        (∀ j, j ≠ src → s' j = s j ++ (items.filter (fun p => p.2 == j)).map Prod.fst) := by
  intro items
  induction items with
  | nil =>
    intro s B _ hsrc _
    simp only [List.map_nil, List.reverse_nil, List.append_nil] at hsrc
    exact ⟨s, reachLe_refl s, hsrc, fun j _ => by simp⟩
  | cons p rest ih =>
    intro s B hne hsrc hcap
    rcases p with ⟨c, j0⟩
    have hj0_ne : j0 ≠ src := hne (c, j0) List.mem_cons_self
    have hsrc' : s src = (B ++ (rest.map Prod.fst).reverse) ++ [c] := by
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hsrc
    have hcap_j0 : (s j0).length < n + 1 := by
      have := hcap j0
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at this
      omega
    have hm := move_of_append hj0_ne.symm hsrc' hcap_j0
    set s1 := Function.update (Function.update s src (B ++ (rest.map Prod.fst).reverse)) j0 (s j0 ++ [c])
    have hs1_src : s1 src = B ++ (rest.map Prod.fst).reverse := by simp [s1, hj0_ne.symm]
    have hcap1 : ∀ j, (s1 j).length + (rest.filter (fun q => q.2 == j)).length ≤ n + 1 := by
      intro j
      by_cases hjj0 : j = j0
      · subst hjj0
        have := hcap j
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at this
        simp only [s1, Function.update_self, List.length_append, List.length_singleton]
        omega
      · by_cases hjsrc : j = src
        · rw [hjsrc]
          have hzero : (rest.filter (fun q => q.2 == src)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq
            simp [hne q (List.mem_cons_of_mem _ hq)]
          rw [hzero, add_zero, hs1_src]
          have hlen_s : (s src).length ≤ n + 1 := by
            have := hcap src; omega
          rw [hsrc'] at hlen_s
          simp only [List.length_append, List.length_singleton] at hlen_s ⊢
          omega
        · have hs1j : s1 j = s j := by simp [s1, hjj0, hjsrc]
          rw [hs1j]
          have := hcap j
          simp only [List.filter_cons, beq_iff_eq, show ¬(j0 = j) from fun h => hjj0 h.symm, ↓reduceIte] at this
          exact this
    obtain ⟨s2, hr2, hs2_src, hs2_j⟩ :=
      ih s1 B (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hs1_src hcap1
    refine ⟨s2, ?_, hs2_src, ?_⟩
    · have htot := reachLe_trans (reachLe_single hm) hr2
      simpa [Nat.add_comm] using htot
    · intro j hj_ne
      rw [hs2_j j hj_ne]
      by_cases hjj0 : j = j0
      · subst hjj0
        simp [s1, List.filter_cons, List.append_assoc]
      · have hs1j : s1 j = s j := by simp [s1, hjj0, hj_ne]
        rw [hs1j]
        simp [List.filter_cons, show ¬(j0 = j) from fun h => hjj0 h.symm]

-- ============================================================================
-- Greedy chunking for top_slice_perm
-- ============================================================================

def chunkVol {α β : Type*} (ch : List (α × List β)) : ℕ :=
  (ch.map (fun p => p.2.length)).sum

def chunkSlicesAux {α β : Type*} (D : ℕ) :
    List (α × List β) → List (α × List β) → List (List (α × List β))
  | cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | cur, p :: rest =>
    if chunkVol cur + p.2.length ≤ D then
      chunkSlicesAux D (p :: cur) rest
    else
      if cur.isEmpty then
        [p] :: chunkSlicesAux D [] rest
      else
        cur.reverse :: chunkSlicesAux D [p] rest

def chunkSlices {α β : Type*} (D : ℕ) (Q : List (α × List β)) : List (List (α × List β)) :=
  chunkSlicesAux D [] Q

lemma chunkVol_reverse {α β : Type*} (l : List (α × List β)) :
    chunkVol l.reverse = chunkVol l := by
  unfold chunkVol
  rw [List.map_reverse, List.sum_reverse]

lemma chunkVol_append {α β : Type*} (l1 l2 : List (α × List β)) :
    chunkVol (l1 ++ l2) = chunkVol l1 + chunkVol l2 := by
  unfold chunkVol
  rw [List.map_append, List.sum_append]

lemma chunkSlicesAux_flatten {α β : Type*} (D : ℕ) :
    ∀ (rest cur : List (α × List β)),
      (chunkSlicesAux D cur rest).flatten = cur.reverse ++ rest := by
  intro rest
  induction rest with
  | nil =>
    intro cur
    cases cur with
    | nil => simp [chunkSlicesAux]
    | cons a l => simp [chunkSlicesAux]
  | cons p tl ih =>
    intro cur
    unfold chunkSlicesAux
    split_ifs with h1 h2
    · rw [ih (p :: cur)]
      simp [List.reverse_cons, List.append_assoc]
    · have hcur : cur = [] := List.isEmpty_iff.mp h2
      subst hcur
      rw [List.flatten_cons, ih []]
      simp
    · rw [List.flatten_cons, ih [p]]
      simp [List.append_assoc]

lemma chunkSlices_flatten {α β : Type*} (D : ℕ) (Q : List (α × List β)) :
    (chunkSlices D Q).flatten = Q := by
  simpa [chunkSlices] using chunkSlicesAux_flatten D Q []

lemma chunkSlicesAux_props {α β : Type*} (D : ℕ) :
    ∀ (rest cur : List (α × List β)),
      chunkVol cur ≤ D →
      (∀ p ∈ rest, p.2.length ≤ D) →
      (∀ ch ∈ chunkSlicesAux D cur rest, ch ≠ [] ∧ chunkVol ch ≤ D) ∧
      (∀ i (hi : i + 1 < (chunkSlicesAux D cur rest).length),
        D < chunkVol ((chunkSlicesAux D cur rest)[i]'(by omega)) +
            chunkVol ((chunkSlicesAux D cur rest)[i + 1]'hi)) := by
  intro rest
  induction rest with
  | nil =>
    intro cur hcur _
    cases cur with
    | nil => simp [chunkSlicesAux]
    | cons a l =>
      refine ⟨?_, ?_⟩
      · intro ch hch
        simp only [chunkSlicesAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hch
        subst hch
        exact ⟨by simp, by rw [chunkVol_reverse]; exact hcur⟩
      · intro i hi
        simp [chunkSlicesAux] at hi
  | cons p tl ih =>
    intro cur hcur hrest
    have hp : p.2.length ≤ D := hrest p List.mem_cons_self
    have htl : ∀ q ∈ tl, q.2.length ≤ D := fun q hq => hrest q (List.mem_cons_of_mem _ hq)
    unfold chunkSlicesAux
    split_ifs with h1 h2
    · exact ih (p :: cur) (by simp [chunkVol] at h1 ⊢; omega) htl
    · have hcur0 : cur = [] := List.isEmpty_iff.mp h2
      subst hcur0
      simp [chunkVol] at h1
      omega
    · have hcur_ne : cur ≠ [] := fun h => h2 (by simp [h])
      have hih := ih [p] (by simp [chunkVol]; exact hp) htl
      refine ⟨?_, ?_⟩
      · intro ch hch
        rcases List.mem_cons.mp hch with rfl | hch'
        · exact ⟨by simpa, by rw [chunkVol_reverse]; exact hcur⟩
        · exact hih.1 ch hch'
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [chunkVol_reverse]
          have hhead : ∃ ch0 rest', chunkSlicesAux D [p] tl = ch0 :: rest' ∧ p ∈ ch0 := by
            have hfl := chunkSlicesAux_flatten D tl [p]
            cases hcs : chunkSlicesAux D [p] tl with
            | nil => simp [hcs] at hfl
            | cons ch0 rest' =>
              refine ⟨ch0, rest', rfl, ?_⟩
              have hne0 := (hih.1 ch0 (by rw [hcs]; exact List.mem_cons_self)).1
              rw [hcs, List.flatten_cons] at hfl
              cases ch0 with
              | nil => exact absurd rfl hne0
              | cons x xs =>
                simp only [List.reverse_singleton, List.singleton_append, List.cons_append,
                  List.cons.injEq] at hfl
                rw [hfl.1]
                exact List.mem_cons_self
          obtain ⟨ch0, rest', hcs, hp_in⟩ := hhead
          have hple : p.2.length ≤ chunkVol ch0 := by
            unfold chunkVol
            exact List.single_le_sum (fun x _ => Nat.zero_le x) p.2.length (List.mem_map_of_mem hp_in)
          simp only [hcs, List.getElem_cons_zero]
          omega
        | succ i' =>
          simp only [List.length_cons] at hi
          simp only [List.getElem_cons_succ]
          exact hih.2 i' (by omega)

lemma chunkSlices_length_le {α β : Type*} (D : ℕ) (hD : 1 ≤ D)
    (Q : List (α × List β)) (hle : ∀ p ∈ Q, p.2.length ≤ D) :
    (chunkSlices D Q).length ≤ 2 * (chunkVol Q / D) + 1 := by
  set cs := chunkSlices D Q
  have hprops := chunkSlicesAux_props D Q [] (by simp [chunkVol]) hle
  have hsum_eq : (cs.map chunkVol).sum = chunkVol Q := by
    have hfl := chunkSlices_flatten D Q
    have haux : ∀ L : List (List (α × List β)), (L.map chunkVol).sum = chunkVol L.flatten := by
      intro L
      induction L with
      | nil => simp [chunkVol]
      | cons a l ihl => simp [chunkVol_append, ihl]
    rw [haux cs, hfl]
  -- Pair consecutive elements: for t = cs.length, (t / 2) pairs each sum > D, so (t / 2) * D < sum
  have hpair : ∀ (L : List (List (α × List β))),
      (∀ i (hi : i + 1 < L.length), D < chunkVol (L[i]'(by omega)) + chunkVol (L[i + 1]'hi)) →
      (L.length / 2) * D ≤ (L.map chunkVol).sum := by
    intro L
    induction L using List.twoStepInduction with
    | nil => intro _; simp
    | singleton a => intro _; simp
    | cons_cons a b tl ih =>
      intro hadj
      have h0 : D < chunkVol a + chunkVol b := by
        simpa using hadj 0 (by simp)
      have htl : ∀ i (hi : i + 1 < tl.length), D < chunkVol (tl[i]'(by omega)) + chunkVol (tl[i + 1]'hi) := by
        intro i hi
        have h2 := hadj (i + 2) (by simp; omega)
        simpa [Nat.add_assoc] using h2
      have hrec := ih htl
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hdiv : (tl.length + 1 + 1) / 2 = tl.length / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, one_mul]
      omega
  have hp := hpair cs hprops.2
  rw [hsum_eq] at hp
  have hdiv_le : cs.length / 2 ≤ chunkVol Q / D := (Nat.le_div_iff_mul_le hD).mpr hp
  omega

-- ============================================================================
-- Pack and unpack chunks for pack_and_route_disjoint
-- ============================================================================

lemma pack_chunks {n : ℕ} :
    ∀ (chunks : List (List (Fin (n + 1) × List (Fin (n + 1)))))
      (carriers : List (Fin (n + 1))) (cur_e : Fin (n + 1)) (s : Config n),
      ∀ (hlen : carriers.length = chunks.length),
      carriers.Nodup →
      cur_e ∉ carriers →
      (chunks.flatten.map Prod.fst).Nodup →
      cur_e ∉ chunks.flatten.map Prod.fst →
      (∀ c ∈ carriers, c ∉ chunks.flatten.map Prod.fst) →
      (∀ ch ∈ chunks, chunkVol ch ≤ n + 1) →
      s cur_e = [] →
      (∀ i, i ≠ cur_e → (s i).length = n + 1) →
      ∃ (s' : Config n),
        let last_e := (cur_e :: carriers).getLast (List.cons_ne_nil _ _)
        ReachLe n (2 * chunks.length * (n + 1)) s s' ∧
        s' last_e = [] ∧
        (∀ i, i ≠ last_e → (s' i).length = n + 1) ∧
        (∀ u (hu : u < chunks.length),
          let ch := chunks[u]'hu
          let c := carriers[u]'(by omega)
          let box := ((cur_e :: carriers).dropLast)[u]'(by simp [List.length_dropLast]; omega)
          s' box = ch.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) ++ ((s c).drop (chunkVol ch)).reverse ∧
          (∀ p ∈ ch, (s' p.1).take (n + 1 - p.2.length) = (s p.1).take (n + 1 - p.2.length)) ∧
          (ch.reverse.flatMap (fun p => ((s' p.1).drop (n + 1 - p.2.length)).reverse) = (s c).take (chunkVol ch))) ∧
        (∀ k, k ≠ cur_e → k ∉ carriers → k ∉ chunks.flatten.map Prod.fst → s' k = s k) := by
  intro chunks
  induction chunks with
  | nil =>
    intro carriers cur_e s hlen _ _ _ _ _ _ he hfull
    cases carriers with
    | nil =>
      refine ⟨s, by simpa using reachLe_refl s, he, hfull, fun u hu => by simp at hu, fun _ _ _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons ch rest ih =>
    intro carriers cur_e s hlen hcnod hce hqnod hqe hcq hvol he hfull
    cases carriers with
    | nil => simp at hlen
    | cons c cre =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.nodup_cons, List.mem_cons, not_or] at hcnod hce
      obtain ⟨hc_not_cre, hcre_nod⟩ := hcnod
      obtain ⟨hcur_ne_c, hcur_not_cre⟩ := hce
      simp only [List.flatten_cons, List.map_append, List.nodup_append, List.mem_append, not_or] at hqnod hqe
      obtain ⟨hch_nod, hrest_nod, hch_disj_rest⟩ := hqnod
      obtain ⟨hcur_not_ch, hcur_not_rest⟩ := hqe
      have hc_not_ch : c ∉ ch.map Prod.fst := fun h => hcq c List.mem_cons_self (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ h)
      have hc_not_rest : c ∉ rest.flatten.map Prod.fst := fun h => hcq c List.mem_cons_self (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ h)
      have hcre_not_ch : ∀ c' ∈ cre, c' ∉ ch.map Prod.fst :=
        fun c' hc' h => hcq c' (List.mem_cons_of_mem _ hc') (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ h)
      have hcre_not_rest : ∀ c' ∈ cre, c' ∉ rest.flatten.map Prod.fst :=
        fun c' hc' h => hcq c' (List.mem_cons_of_mem _ hc') (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ h)
      have hvol_ch : chunkVol ch ≤ n + 1 := hvol ch List.mem_cons_self
      have hvol_rest : ∀ ch' ∈ rest, chunkVol ch' ≤ n + 1 := fun ch' h => hvol ch' (List.mem_cons_of_mem _ h)
      -- Step 1: pop ch's top slices into cur_e
      let chSrcs : List (Fin (n + 1) × List (Fin (n + 1))) :=
        ch.map (fun p => (p.1, (s p.1).drop (n + 1 - p.2.length)))
      have hchSrcs_fst : chSrcs.map Prod.fst = ch.map Prod.fst := by
        simp [chSrcs, List.map_map]
      have hch_len_le : ∀ p ∈ ch, p.2.length ≤ n + 1 := by
        intro p hp
        have : p.2.length ≤ chunkVol ch :=
          List.single_le_sum (fun x _ => Nat.zero_le x) p.2.length (List.mem_map_of_mem hp)
        omega
      have hchSrcs_sum : (chSrcs.map (fun p => p.2.length)).sum = chunkVol ch := by
        unfold chunkVol chSrcs
        simp only [List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left ?_
        intro p hp
        have hpi_ne : p.1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp)
        have hlen_p : (s p.1).length = n + 1 := hfull p.1 hpi_ne
        have hple := hch_len_le p hp
        simp [hlen_p]; omega
      have hbot1 : ∀ q ∈ chSrcs, ∃ B, s q.1 = B ++ q.2 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact ⟨(s p.1).take (n + 1 - p.2.length), (List.take_append_drop _ _).symm⟩
      have hcap1 : (s cur_e).length + (chSrcs.map (fun q => q.2.length)).sum ≤ n + 1 := by
        rw [he, List.length_nil, zero_add, hchSrcs_sum]; exact hvol_ch
      obtain ⟨s1, hr1, hs1_e, hs1_ch, hs1_other⟩ :=
        pop_slices_to_one chSrcs s (hchSrcs_fst.symm ▸ hch_nod) (hchSrcs_fst.symm ▸ hcur_not_ch) hbot1 hcap1
      -- Step 2: move top (n+1 - chunkVol ch) of c into cur_e
      set v := chunkVol ch
      set pad := n + 1 - v
      have hs1_c : s1 c = s c := hs1_other c (Ne.symm hcur_ne_c) (hchSrcs_fst.symm ▸ hc_not_ch)
      have hsc_len : (s c).length = n + 1 := hfull c (Ne.symm hcur_ne_c)
      have hs1_c_split : s1 c = (s c).take v ++ (s c).drop v := by rw [hs1_c, List.take_append_drop]
      have hs1_e_len : (s1 cur_e).length = v := by
        rw [hs1_e, he, List.nil_append, List.length_flatMap]
        have : (chSrcs.map (fun q => q.2.reverse.length)).sum = (chSrcs.map (fun q => q.2.length)).sum := by
          congr 1; apply List.map_congr_left; intro q _; simp
        rw [this, hchSrcs_sum]
      have hpad_len : ((s c).drop v).length = pad := by simp [hsc_len, pad]
      have hcap2 : (s1 cur_e).length + ((s c).drop v).length ≤ n + 1 := by
        rw [hs1_e_len, hpad_len]; omega
      have hr2 := bulk_move (Ne.symm hcur_ne_c) ((s c).take v) ((s c).drop v) hs1_c_split hcap2
      set s2 := Function.update (Function.update s1 c ((s c).take v)) cur_e (s1 cur_e ++ ((s c).drop v).reverse)
      -- Step 3: push (s c).take v from c into ch's emptied top slots!
      -- Slice (s c).take v according to ch's lengths (in reverse order of ch so push_slices_from_one matches!)
      have hslice_exists : ∀ (L : List (Fin (n + 1))) (l : List (Fin (n + 1) × List (Fin (n + 1)))),
          L.length = chunkVol l →
          ∃ (dsts : List (Fin (n + 1) × List (Fin (n + 1)))) (hdlen : dsts.length = l.length),
            dsts.map Prod.fst = l.map Prod.fst ∧
            (∀ (k : ℕ) (hk : k < l.length), (dsts[k]'(by omega)).2.length = (l[k]'hk).2.length) ∧
            L = dsts.reverse.flatMap (fun p => p.2.reverse) := by
        intro L l
        induction l generalizing L with
        | nil =>
          intro hL
          simp only [chunkVol, List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hL
          subst hL
          exact ⟨[], rfl, rfl, fun k hk => by simp at hk, rfl⟩
        | cons p tl ihtl =>
          intro hL
          simp only [chunkVol, List.map_cons, List.sum_cons] at hL
          let L1 := L.take (chunkVol tl)
          let L2 := L.drop (chunkVol tl)
          have hL1_len : L1.length = chunkVol tl := by simp [L1, hL, chunkVol]
          have hL2_len : L2.length = p.2.length := by simp [L2, hL, chunkVol]
          obtain ⟨dtl, hdtl_len, hfst_tl, hlen_tl, hL1_eq⟩ := ihtl L1 hL1_len
          refine ⟨(p.1, L2.reverse) :: dtl, by simp [hdtl_len], by simp [hfst_tl], ?_, ?_⟩
          · intro k hk
            cases k with
            | zero => simp [hL2_len]
            | succ k' =>
              simp only [List.getElem_cons_succ]
              exact hlen_tl k' (by simp at hk; omega)
          · simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.reverse_reverse]
            rw [← hL1_eq]
            exact (List.take_append_drop (chunkVol tl) L).symm
      have htake_len : ((s c).take v).length = chunkVol ch := by simp [hsc_len, v]; omega
      obtain ⟨chDsts, hchDsts_len_eq, hchDsts_fst, hchDsts_lens, hsc_take_eq⟩ := hslice_exists ((s c).take v) ch htake_len
      have hchDsts_sum : (chDsts.map (fun q => q.2.length)).sum = v := by
        have h1 : chDsts.map (fun q => q.2.length) = ch.map (fun p => p.2.length) := by
          apply List.ext_getElem (by simp [hchDsts_len_eq])
          intro k hk1 hk2
          simp only [List.getElem_map]
          exact hchDsts_lens k (by simpa using hk2)
        rw [h1]; rfl
      have hs2_c : s2 c = [] ++ chDsts.reverse.flatMap (fun p => p.2.reverse) := by
        simp [s2, (Ne.symm hcur_ne_c), hsc_take_eq]
      have hcap3 : ∀ q ∈ chDsts, (s2 q.1).length + q.2.length ≤ n + 1 := by
        intro q hq
        obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
        have hk' : k < ch.length := by omega
        have hq1_eq : q.1 = (ch[k]'hk').1 := by
          have := congrArg (fun l => l[k]?) hchDsts_fst
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
            Option.map_some, Option.some.injEq, hqk] at this
          exact this
        have hq2_len : q.2.length = (ch[k]'hk').2.length := by
          rw [← hqk]; exact hchDsts_lens k hk'
        have hp_mem : ch[k]'hk' ∈ ch := List.getElem_mem hk'
        have hpi_ne_e : (ch[k]'hk').1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp_mem)
        have hpi_ne_c : (ch[k]'hk').1 ≠ c := fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp_mem)
        have hs2_q1 : s2 q.1 = s1 (ch[k]'hk').1 := by rw [hq1_eq]; simp [s2, hpi_ne_e, hpi_ne_c]
        rw [hs2_q1]
        have hs1_q1 := hs1_ch ((ch[k]'hk').1, (s (ch[k]'hk').1).drop (n + 1 - (ch[k]'hk').2.length))
          (List.mem_map_of_mem hp_mem)
        rw [hs1_q1]
        have hlen_orig := hfull (ch[k]'hk').1 hpi_ne_e
        have hple := hch_len_le (ch[k]'hk') hp_mem
        simp [hlen_orig, hq2_len]; omega
      obtain ⟨s3, hr3, hs3_c, hs3_ch, hs3_other⟩ :=
        push_slices_from_one chDsts s2 [] (hchDsts_fst.symm ▸ hch_nod) (hchDsts_fst.symm ▸ hc_not_ch) hs2_c hcap3
      -- Check s3 lengths: s3 c = [], all other stacks have length n + 1!
      have hs3_e : s3 cur_e = ch.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) ++ ((s c).drop v).reverse := by
        rw [hs3_other cur_e hcur_ne_c (hchDsts_fst.symm ▸ hcur_not_ch)]
        simp only [s2, Function.update_self, hs1_e, he, List.nil_append, chSrcs, List.flatMap_map, Function.comp_def]
      have hs3_unchanged : ∀ k, k ≠ cur_e → k ≠ c → k ∉ ch.map Prod.fst → s3 k = s k := by
        intro k hk1 hk2 hk3
        rw [hs3_other k hk2 (hchDsts_fst.symm ▸ hk3)]
        simp only [s2, Function.update_of_ne hk1, Function.update_of_ne hk2]
        exact hs1_other k hk1 (hchSrcs_fst.symm ▸ hk3)
      have hs3_full : ∀ i, i ≠ c → (s3 i).length = n + 1 := by
        intro i hi
        by_cases hie : i = cur_e
        · subst hie
          rw [hs3_e, List.length_append, List.length_reverse, hpad_len]
          have hfm_len : (ch.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse)).length = v := by
            have : ch.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) =
                   chSrcs.flatMap (fun q => q.2.reverse) := by simp [chSrcs, List.flatMap_map]
            rw [this, List.length_flatMap]
            have : (chSrcs.map (fun q => q.2.reverse.length)).sum = (chSrcs.map (fun q => q.2.length)).sum := by
              congr 1; apply List.map_congr_left; intro q _; simp
            rw [this, hchSrcs_sum]
          rw [hfm_len]; omega
        · by_cases hich : i ∈ ch.map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hich
            obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
            have hk_d : k < chDsts.length := by omega
            have hq_mem : chDsts[k]'hk_d ∈ chDsts := List.getElem_mem hk_d
            have hq1 : (chDsts[k]'hk_d).1 = p.1 := by
              have := congrArg (fun l => l[k]?) hchDsts_fst
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_d,
                Option.map_some, Option.some.injEq, hpk] at this
              exact this
            have hq2_len : (chDsts[k]'hk_d).2.length = p.2.length := by
              rw [hchDsts_lens k hk, hpk]
            have hs3_p := hs3_ch (chDsts[k]'hk_d) hq_mem
            rw [hq1] at hs3_p
            rw [hs3_p, List.length_append, hq2_len]
            have hs2_p : s2 p.1 = s1 p.1 := by simp [s2, hie, hi]
            rw [hs2_p, hs1_ch (p.1, (s p.1).drop (n + 1 - p.2.length)) (List.mem_map_of_mem hp)]
            have hlen_orig := hfull p.1 hie
            have hple := hch_len_le p hp
            simp [hlen_orig]; omega
          · rw [hs3_unchanged i hie hi hich]
            exact hfull i hie
      -- Combine Steps 1-3: cost <= v + pad + v <= 2 * (n + 1)
      have hr_step : ReachLe n (2 * (n + 1)) s s3 := by
        have h12 := reachLe_trans hr1 hr2
        have h123 := reachLe_trans h12 hr3
        refine reachLe_mono ?_ h123
        rw [hchSrcs_sum, hpad_len, hchDsts_sum]
        omega
      -- Recurse on rest with carriers = cre, cur_e = c!
      obtain ⟨s', hr_rest, hs'_last, hs'_full, hbprops, hs'_other⟩ :=
        ih cre c s3 hlen hcre_nod hc_not_cre hrest_nod hc_not_rest hcre_not_rest hvol_rest hs3_c hs3_full
      refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
      · have htot := reachLe_trans hr_step hr_rest
        refine reachLe_mono ?_ htot
        simp only [List.length_cons]
        ring_nf; omega
      · simpa [List.getLast_cons (List.cons_ne_nil c cre)] using hs'_last
      · intro i hi
        exact hs'_full i (by simpa [List.getLast_cons (List.cons_ne_nil c cre)] using hi)
      · intro u hu
        cases u with
        | zero =>
          simp only [List.getElem_cons_zero, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cre)]
          have hs'_e : s' cur_e = s3 cur_e :=
            hs'_other cur_e hcur_ne_c hcur_not_cre hcur_not_rest
          refine ⟨hs'_e.trans hs3_e, ?_, ?_⟩
          · intro p hp
            have hp_ne_c : p.1 ≠ c := fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp)
            have hp_not_cre : p.1 ∉ cre := fun h => hcre_not_ch p.1 h (List.mem_map_of_mem hp)
            have hp_not_rest : p.1 ∉ rest.flatten.map Prod.fst :=
              fun h => hch_disj_rest p.1 (List.mem_map_of_mem hp) p.1 h rfl
            rw [hs'_other p.1 hp_ne_c hp_not_cre hp_not_rest]
            obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
            have hk_d : k < chDsts.length := by omega
            have hq_mem : chDsts[k]'hk_d ∈ chDsts := List.getElem_mem hk_d
            have hq1 : (chDsts[k]'hk_d).1 = p.1 := by
              have := congrArg (fun l => l[k]?) hchDsts_fst
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_d,
                Option.map_some, Option.some.injEq, hpk] at this; exact this
            have hs3_p := hs3_ch (chDsts[k]'hk_d) hq_mem
            rw [hq1] at hs3_p
            rw [hs3_p]
            have hp_ne_e : p.1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp)
            have hs2_p : s2 p.1 = s1 p.1 := by simp [s2, hp_ne_e, hp_ne_c]
            rw [hs2_p, hs1_ch (p.1, (s p.1).drop (n + 1 - p.2.length)) (List.mem_map_of_mem hp)]
            have hlen_orig := hfull p.1 hp_ne_e
            have hple := hch_len_le p hp
            have hlen_take : ((s p.1).take (n + 1 - p.2.length)).length = n + 1 - p.2.length := by
              simp [hlen_orig]
            have hlen_drop : ((s p.1).drop (n + 1 - p.2.length)).length = p.2.length := by
              simp [hlen_orig]; omega
            rw [hlen_orig, hlen_drop, List.take_append_of_le_length (le_of_eq hlen_take.symm)]
            simp [hlen_take]
          · rw [hsc_take_eq]
            have hmap_eq : ch.reverse.map (fun p => ((s' p.1).drop (n + 1 - p.2.length)).reverse) =
                           chDsts.reverse.map (fun p => p.2.reverse) := by
              apply List.ext_getElem (by simp [hchDsts_len_eq])
              intro idx hidx1 hidx2
              simp only [List.getElem_map, List.getElem_reverse]
              set k := ch.length - 1 - idx
              have hk : k < ch.length := by simp at hidx1; omega
              have hk_d : k < chDsts.length := by omega
              have hk_eq : chDsts.length - 1 - idx = k := by omega
              simp only [hk_eq]
              have hp_mem : ch[k]'hk ∈ ch := List.getElem_mem hk
              have hp_ne_c : (ch[k]'hk).1 ≠ c := fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp_mem)
              have hp_not_cre : (ch[k]'hk).1 ∉ cre := fun h => hcre_not_ch _ h (List.mem_map_of_mem hp_mem)
              have hp_not_rest : (ch[k]'hk).1 ∉ rest.flatten.map Prod.fst :=
                fun h => hch_disj_rest _ (List.mem_map_of_mem hp_mem) _ h rfl
              rw [hs'_other _ hp_ne_c hp_not_cre hp_not_rest]
              have hq1 : (chDsts[k]'hk_d).1 = (ch[k]'hk).1 := by
                have := congrArg (fun l => l[k]?) hchDsts_fst
                simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_d,
                  Option.map_some, Option.some.injEq] at this; exact this
              have hs3_p := hs3_ch (chDsts[k]'hk_d) (List.getElem_mem hk_d)
              rw [hq1] at hs3_p
              rw [hs3_p]
              have hp_ne_e : (ch[k]'hk).1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp_mem)
              have hs2_p : s2 (ch[k]'hk).1 = s1 (ch[k]'hk).1 := by simp [s2, hp_ne_e, hp_ne_c]
              rw [hs2_p, hs1_ch ((ch[k]'hk).1, (s (ch[k]'hk).1).drop (n + 1 - (ch[k]'hk).2.length))
                (List.mem_map_of_mem hp_mem)]
              have hlen_orig := hfull (ch[k]'hk).1 hp_ne_e
              have hple := hch_len_le (ch[k]'hk) hp_mem
              have hlen_drop : ((s (ch[k]'hk).1).drop (n + 1 - (ch[k]'hk).2.length)).length = (ch[k]'hk).2.length := by
                simp [hlen_orig]; omega
              have hlen_take : ((s (ch[k]'hk).1).take (n + 1 - (ch[k]'hk).2.length)).length =
                  n + 1 - (ch[k]'hk).2.length := by simp [hlen_orig, hple]
              rw [hlen_orig, hlen_drop, List.drop_append_of_le_length (le_of_eq hlen_take.symm)]
              simp [hlen_take]
            rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map, hmap_eq]
        | succ u' =>
          simp only [List.getElem_cons_succ, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cre)]
          have hu' : u' < rest.length := by simp at hu; omega
          have hrec := hbprops u' hu'
          have hc'_eq : s3 (cre[u']'(by omega)) = s (cre[u']'(by omega)) := by
            have hc'_mem : cre[u']'(by omega) ∈ cre := List.getElem_mem _
            exact hs3_unchanged _ (fun h => hcur_not_cre (h ▸ hc'_mem))
              (fun h => hc_not_cre (h ▸ hc'_mem)) (hcre_not_ch _ hc'_mem)
          have hp_eq : ∀ p ∈ rest[u']'hu', s3 p.1 = s p.1 := by
            intro p hp
            have hp_fl : p.1 ∈ rest.flatten.map Prod.fst :=
              List.mem_map_of_mem (List.mem_flatten.mpr ⟨rest[u']'hu', List.getElem_mem hu', hp⟩)
            exact hs3_unchanged p.1 (fun h => hcur_not_rest (h ▸ hp_fl))
              (fun h => hc_not_rest (h ▸ hp_fl)) (fun h => hch_disj_rest p.1 h p.1 hp_fl rfl)
          refine ⟨?_, ?_, ?_⟩
          · rw [hrec.1, hc'_eq]
            congr 1
            apply List.flatMap_congr
            intro p hp; rw [hp_eq p hp]
          · intro p hp
            rw [hrec.2.1 p hp, hp_eq p hp]
          · rw [hrec.2.2, hc'_eq]
      · intro k hk_e hk_c hk_q
        simp only [List.mem_cons, not_or] at hk_c
        simp only [List.flatten_cons, List.map_append, List.mem_append, not_or] at hk_q
        rw [hs'_other k hk_c.1 hk_c.2 hk_q.2]
        exact hs3_unchanged k hk_e hk_c.1 hk_q.1

lemma unpack_chunks {n : ℕ} :
    ∀ (chunks : List (List (Fin (n + 1) × List (Fin (n + 1)))))
      (carriers : List (Fin (n + 1))) (cur_e : Fin (n + 1)) (s orig : Config n),
      ∀ (hlen : carriers.length = chunks.length),
      carriers.Nodup →
      cur_e ∉ carriers →
      (chunks.flatten.map Prod.fst).Nodup →
      cur_e ∉ chunks.flatten.map Prod.fst →
      (∀ c ∈ carriers, c ∉ chunks.flatten.map Prod.fst) →
      (∀ ch ∈ chunks, chunkVol ch ≤ n + 1) →
      (∀ i, i ≠ cur_e → (orig i).length = n + 1) →
      s ((cur_e :: carriers).getLast (List.cons_ne_nil _ _)) = [] →
      (∀ i, i ≠ (cur_e :: carriers).getLast (List.cons_ne_nil _ _) → (s i).length = n + 1) →
      (∀ u (hu : u < chunks.length),
        let ch := chunks[u]'hu
        let c := carriers[u]'(by omega)
        let box := ((cur_e :: carriers).dropLast)[u]'(by simp [List.length_dropLast]; omega)
        s box = ch.reverse.flatMap (fun p => p.2.reverse) ++ ((orig c).drop (chunkVol ch)).reverse ∧
        (∀ p ∈ ch, (s p.1).take (n + 1 - p.2.length) = (orig p.1).take (n + 1 - p.2.length)) ∧
        ch.reverse.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) = (orig c).take (chunkVol ch)) →
      ∃ s',
        ReachLe n (2 * chunks.length * (n + 1)) s s' ∧
        s' cur_e = [] ∧
        (∀ c ∈ carriers, s' c = orig c) ∧
        (∀ p ∈ chunks.flatten, s' p.1 = (orig p.1).take (n + 1 - p.2.length) ++ p.2) ∧
        (∀ k, k ≠ cur_e → k ∉ carriers → k ∉ chunks.flatten.map Prod.fst → s' k = s k) := by
  intro chunks
  induction chunks with
  | nil =>
    intro carriers cur_e s orig hlen _ _ _ _ _ _ _ hlast _ _
    cases carriers with
    | nil =>
      exact ⟨s, by simpa using reachLe_refl s, hlast, by simp, by simp, fun _ _ _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons ch rest ih =>
    intro carriers cur_e s orig hlen hcnod hce hqnod hqe hcq hvol horig hlast hfull hboxes
    cases carriers with
    | nil => simp at hlen
    | cons c cre =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.nodup_cons, List.mem_cons, not_or] at hcnod hce
      obtain ⟨hc_not_cre, hcre_nod⟩ := hcnod
      obtain ⟨hcur_ne_c, hcur_not_cre⟩ := hce
      simp only [List.flatten_cons, List.map_append, List.nodup_append, List.mem_append, not_or] at hqnod hqe
      obtain ⟨hch_nod, hrest_nod, hch_disj_rest⟩ := hqnod
      obtain ⟨hcur_not_ch, hcur_not_rest⟩ := hqe
      have hc_not_ch : c ∉ ch.map Prod.fst := fun h => hcq c List.mem_cons_self (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ h)
      have hc_not_rest : c ∉ rest.flatten.map Prod.fst := fun h => hcq c List.mem_cons_self (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ h)
      have hcre_not_ch : ∀ c' ∈ cre, c' ∉ ch.map Prod.fst :=
        fun c' hc' h => hcq c' (List.mem_cons_of_mem _ hc') (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_left _ h)
      have hcre_not_rest : ∀ c' ∈ cre, c' ∉ rest.flatten.map Prod.fst :=
        fun c' hc' h => hcq c' (List.mem_cons_of_mem _ hc') (by rw [List.flatten_cons, List.map_append]; exact List.mem_append_right _ h)
      have hvol_ch : chunkVol ch ≤ n + 1 := hvol ch List.mem_cons_self
      have hvol_rest : ∀ ch' ∈ rest, chunkVol ch' ≤ n + 1 := fun ch' h => hvol ch' (List.mem_cons_of_mem _ h)
      -- First unpack rest (in reverse, ending with c empty)!
      have hlast' : s ((c :: cre).getLast (List.cons_ne_nil _ _)) = [] := by
        simpa [List.getLast_cons (List.cons_ne_nil c cre)] using hlast
      have hfull' : ∀ i, i ≠ (c :: cre).getLast (List.cons_ne_nil _ _) → (s i).length = n + 1 := by
        intro i hi
        exact hfull i (by simpa [List.getLast_cons (List.cons_ne_nil c cre)] using hi)
      -- Pass orig' := Function.update orig cur_e (orig c) so horig'_full holds for ALL i != c!
      set orig' := Function.update orig cur_e (orig c)
      have horig'_full : ∀ i, i ≠ c → (orig' i).length = n + 1 := by
        intro i hi
        by_cases hie : i = cur_e
        · subst hie; simp [orig', horig c (Ne.symm hcur_ne_c)]
        · simp [orig', hie, horig i hie]
      have hboxes_rest : ∀ u (hu : u < rest.length),
          let ch' := rest[u]'hu
          let c' := cre[u]'(by omega)
          let box' := ((c :: cre).dropLast)[u]'(by simp [List.length_dropLast]; omega)
          s box' = ch'.reverse.flatMap (fun p => p.2.reverse) ++ ((orig' c').drop (chunkVol ch')).reverse ∧
          (∀ p ∈ ch', (s p.1).take (n + 1 - p.2.length) = (orig' p.1).take (n + 1 - p.2.length)) ∧
          ch'.reverse.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) = (orig' c').take (chunkVol ch') := by
        intro u hu
        have hrec := hboxes (u + 1) (by simp; omega)
        have hc'_ne_e : cre[u]'(by omega) ≠ cur_e :=
          fun h => hcur_not_cre (h ▸ List.getElem_mem _)
        have hbox_eq : ((cur_e :: c :: cre).dropLast)[u + 1]'(by simp [List.length_dropLast]; omega) =
            ((c :: cre).dropLast)[u]'(by simp [List.length_dropLast]; omega) := by
          simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cre)]
        simp only [List.getElem_cons_succ, hbox_eq] at hrec
        refine ⟨by simpa [orig', hc'_ne_e] using hrec.1, ?_, by simpa [orig', hc'_ne_e] using hrec.2.2⟩
        intro p hp
        have hp_ne_e : p.1 ≠ cur_e := fun h => hcur_not_rest
          (h ▸ List.mem_map_of_mem (List.mem_flatten.mpr ⟨rest[u]'hu, List.getElem_mem hu, hp⟩))
        simpa [orig', hp_ne_e] using hrec.2.1 p hp
      obtain ⟨s1, hr1, hs1_c, hs1_cre, hs1_rest, hs1_other⟩ :=
        ih cre c s orig' hlen hcre_nod hc_not_cre hrest_nod hc_not_rest hcre_not_rest hvol_rest
          horig'_full hlast' hfull' hboxes_rest
      -- Now s1 c = [], and cur_e and ch are untouched by hr1!
      have hbox0 := hboxes 0 (by simp)
      simp only [List.getElem_cons_zero, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cre)] at hbox0
      have hs1_e : s1 cur_e = ch.reverse.flatMap (fun p => p.2.reverse) ++ ((orig c).drop (chunkVol ch)).reverse := by
        rw [hs1_other cur_e hcur_ne_c hcur_not_cre hcur_not_rest]
        exact hbox0.1
      have hs1_ch_eq : ∀ p ∈ ch, s1 p.1 = s p.1 := by
        intro p hp
        exact hs1_other p.1 (fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp))
          (fun h => hcre_not_ch p.1 h (List.mem_map_of_mem hp))
          (fun h => hch_disj_rest p.1 (List.mem_map_of_mem hp) p.1 h rfl)
      have hch_len_le : ∀ p ∈ ch, p.2.length ≤ n + 1 := by
        intro p hp
        have : p.2.length ≤ chunkVol ch :=
          List.single_le_sum (fun x _ => Nat.zero_le x) p.2.length (List.mem_map_of_mem hp)
        omega
      have hs_ch_full : ∀ p ∈ ch, (s p.1).length = n + 1 := by
        intro p hp
        apply hfull p.1
        intro heq
        -- last_e is in c :: cre, disjoint from ch!
        have hmem : (cur_e :: c :: cre).getLast (List.cons_ne_nil _ _) ∈ c :: cre := by
          rw [List.getLast_cons (List.cons_ne_nil c cre)]
          exact List.getLast_mem (List.cons_ne_nil c cre)
        rw [← heq] at hmem
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact hc_not_ch (h1 ▸ List.mem_map_of_mem hp)
        · exact hcre_not_ch p.1 h2 (List.mem_map_of_mem hp)
      -- Unpack Step 1: pop ch.reverse top slices into c -> restores (orig c).take (chunkVol ch)!
      set v := chunkVol ch
      let revSrcs : List (Fin (n + 1) × List (Fin (n + 1))) :=
        ch.reverse.map (fun p => (p.1, (s1 p.1).drop (n + 1 - p.2.length)))
      have hrev_fst : revSrcs.map Prod.fst = (ch.map Prod.fst).reverse := by
        simp [revSrcs, List.map_map, List.map_reverse]
      have hrev_nod : (revSrcs.map Prod.fst).Nodup := by
        rw [hrev_fst]; exact List.nodup_reverse.mpr hch_nod
      have hrev_c : c ∉ revSrcs.map Prod.fst := by
        rw [hrev_fst, List.mem_reverse]; exact hc_not_ch
      have hrev_sum : (revSrcs.map (fun q => q.2.length)).sum = v := by
        unfold revSrcs
        simp only [List.map_map, Function.comp_def]
        have h1 : (ch.reverse.map (fun p => ((s1 p.1).drop (n + 1 - p.2.length)).length)).sum =
            (ch.reverse.map (fun p => p.2.length)).sum := by
          congr 1; apply List.map_congr_left
          intro p hp
          have hp' : p ∈ ch := List.mem_reverse.mp hp
          rw [hs1_ch_eq p hp', List.length_drop, hs_ch_full p hp']
          have := hch_len_le p hp'; omega
        rw [h1]
        exact chunkVol_reverse ch
      have hbot_u1 : ∀ q ∈ revSrcs, ∃ B, s1 q.1 = B ++ q.2 := by
        intro q hq
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨(s1 p.1).take (n + 1 - p.2.length), (List.take_append_drop _ _).symm⟩
      have hcap_u1 : (s1 c).length + (revSrcs.map (fun q => q.2.length)).sum ≤ n + 1 := by
        rw [hs1_c, List.length_nil, zero_add, hrev_sum]; exact hvol_ch
      obtain ⟨s2, hr2, hs2_c, hs2_ch, hs2_other⟩ :=
        pop_slices_to_one revSrcs s1 hrev_nod hrev_c hbot_u1 hcap_u1
      have hs2_c_eq : s2 c = (orig c).take v := by
        rw [hs2_c, hs1_c, List.nil_append]
        have hfm : revSrcs.flatMap (fun q => q.2.reverse) =
            ch.reverse.flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) := by
          unfold revSrcs
          rw [List.flatMap_map]
          apply List.flatMap_congr
          intro p hp
          rw [hs1_ch_eq p (List.mem_reverse.mp hp)]
        rw [hfm]
        exact hbox0.2.2
      -- Unpack Step 2: move top pad = n+1 - v balls from cur_e to c -> restores orig c!
      have hs2_e : s2 cur_e = ch.reverse.flatMap (fun p => p.2.reverse) ++ ((orig c).drop v).reverse := by
        rw [hs2_other cur_e hcur_ne_c (by rw [hrev_fst, List.mem_reverse]; exact hcur_not_ch)]
        exact hs1_e
      have horig_c_len : (orig c).length = n + 1 := horig c (Ne.symm hcur_ne_c)
      have hcap_u2 : (s2 c).length + (((orig c).drop v).reverse).length ≤ n + 1 := by
        rw [hs2_c_eq, List.length_reverse, List.length_take, List.length_drop, horig_c_len]; omega
      have hr3 := bulk_move hcur_ne_c (ch.reverse.flatMap (fun p => p.2.reverse))
        (((orig c).drop v).reverse) hs2_e hcap_u2
      set s3 := Function.update (Function.update s2 cur_e (ch.reverse.flatMap (fun p => p.2.reverse)))
        c (s2 c ++ ((orig c).drop v).reverse.reverse)
      have hs3_c : s3 c = orig c := by
        simp only [s3, Function.update_self, hs2_c_eq, List.reverse_reverse, List.take_append_drop]
      have hs3_e : s3 cur_e = [] ++ ch.reverse.flatMap (fun p => p.2.reverse) := by
        simp [s3, hcur_ne_c]
      -- Unpack Step 3: push target slices ch from cur_e into ch's stacks!
      have hcap_u3 : ∀ p ∈ ch, (s3 p.1).length + p.2.length ≤ n + 1 := by
        intro p hp
        have hp_ne_c : p.1 ≠ c := fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp)
        have hp_ne_e : p.1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp)
        have hs3_p : s3 p.1 = s2 p.1 := by simp [s3, hp_ne_c, hp_ne_e]
        rw [hs3_p]
        have hs2_p := hs2_ch (p.1, (s1 p.1).drop (n + 1 - p.2.length))
          (List.mem_map_of_mem (List.mem_reverse.mpr hp))
        rw [hs2_p, hs1_ch_eq p hp, List.length_take, List.length_drop, hs_ch_full p hp]
        have := hch_len_le p hp; omega
      obtain ⟨s4, hr4, hs4_e, hs4_ch, hs4_other⟩ :=
        push_slices_from_one ch s3 [] hch_nod hcur_not_ch hs3_e hcap_u3
      -- Combine all moves!
      refine ⟨s4, ?_, hs4_e, ?_, ?_, ?_⟩
      · have hr234 := reachLe_trans (reachLe_trans hr2 hr3) hr4
        have hr_all := reachLe_trans hr1 hr234
        refine reachLe_mono ?_ hr_all
        rw [hrev_sum, List.length_reverse, List.length_drop, horig_c_len]
        change 2 * rest.length * (n + 1) + (v + (n + 1 - v) + chunkVol ch) ≤ 2 * (rest.length + 1) * (n + 1)
        have : chunkVol ch = v := rfl
        rw [this]; ring_nf; omega
      · intro c' hc'
        rcases List.mem_cons.mp hc' with hcc' | hc'_cre
        · rw [hcc', hs4_other c (Ne.symm hcur_ne_c) hc_not_ch, hs3_c]
        · have hc'_ne_e : c' ≠ cur_e := fun h => hcur_not_cre (h ▸ hc'_cre)
          have hc'_ne_c : c' ≠ c := fun h => hc_not_cre (h ▸ hc'_cre)
          have hc'_not_ch : c' ∉ ch.map Prod.fst := hcre_not_ch c' hc'_cre
          rw [hs4_other c' hc'_ne_e hc'_not_ch]
          simp only [s3, Function.update_of_ne hc'_ne_c, Function.update_of_ne hc'_ne_e]
          rw [hs2_other c' hc'_ne_c (by rw [hrev_fst, List.mem_reverse]; exact hc'_not_ch)]
          simpa [orig', hc'_ne_e] using hs1_cre c' hc'_cre
      · intro p hp
        simp only [List.flatten_cons, List.mem_append] at hp
        rcases hp with hp_ch | hp_rest
        · rw [hs4_ch p hp_ch]
          have hp_ne_c : p.1 ≠ c := fun h => hc_not_ch (h ▸ List.mem_map_of_mem hp_ch)
          have hp_ne_e : p.1 ≠ cur_e := fun h => hcur_not_ch (h ▸ List.mem_map_of_mem hp_ch)
          have hs3_p : s3 p.1 = s2 p.1 := by simp [s3, hp_ne_c, hp_ne_e]
          rw [hs3_p, hs2_ch (p.1, (s1 p.1).drop (n + 1 - p.2.length))
            (List.mem_map_of_mem (List.mem_reverse.mpr hp_ch))]
          rw [hs1_ch_eq p hp_ch, List.length_drop, hs_ch_full p hp_ch]
          have hple := hch_len_le p hp_ch
          have hsub : n + 1 - (n + 1 - (n + 1 - p.2.length)) = n + 1 - p.2.length := by omega
          rw [hsub, hbox0.2.1 p hp_ch]
        · have hp_fl : p.1 ∈ rest.flatten.map Prod.fst := List.mem_map_of_mem hp_rest
          have hp_ne_e : p.1 ≠ cur_e := fun h => hcur_not_rest (h ▸ hp_fl)
          have hp_ne_c : p.1 ≠ c := fun h => hc_not_rest (h ▸ hp_fl)
          have hp_not_ch : p.1 ∉ ch.map Prod.fst := fun h => hch_disj_rest p.1 h p.1 hp_fl rfl
          rw [hs4_other p.1 hp_ne_e hp_not_ch]
          simp only [s3, Function.update_of_ne hp_ne_c, Function.update_of_ne hp_ne_e]
          rw [hs2_other p.1 hp_ne_c (by rw [hrev_fst, List.mem_reverse]; exact hp_not_ch)]
          simpa [orig', hp_ne_e] using hs1_rest p hp_rest
      · intro k hk_e hk_c hk_q
        simp only [List.mem_cons, not_or] at hk_c
        simp only [List.flatten_cons, List.map_append, List.mem_append, not_or] at hk_q
        rw [hs4_other k hk_e hk_q.1]
        simp only [s3, Function.update_of_ne hk_c.1, Function.update_of_ne hk_e]
        rw [hs2_other k hk_c.1 (by rw [hrev_fst, List.mem_reverse]; exact hk_q.1)]
        exact hs1_other k hk_c.1 hk_c.2 hk_q.2

lemma pack_and_route_disjoint {n : ℕ} {e w : Fin (n + 1)} {s : Config n}
    (Q : List (Fin (n + 1) × List (Fin (n + 1))))
    (carriers : List (Fin (n + 1)))
    (he : s e = [])
    (hfull : ∀ i, i ≠ e → (s i).length = n + 1)
    (hqnod : (Q.map Prod.fst).Nodup)
    (hqe : e ∉ Q.map Prod.fst)
    (hqle : ∀ p ∈ Q, p.2.length ≤ n + 1)
    (hcnod : carriers.Nodup)
    (hce : e ∉ carriers)
    (hcq : ∀ c ∈ carriers, c ∉ Q.map Prod.fst)
    (hwe : w ≠ e)
    (hwc : w ∉ carriers)
    (hwq : w ∉ Q.map Prod.fst)
    (hclen : 2 * (chunkVol Q / (n + 1)) + 1 ≤ carriers.length)
    (hms : Multiset.ofList (Q.flatMap (fun p => (s p.1).drop (n + 1 - p.2.length))) =
           Multiset.ofList (Q.flatMap Prod.snd)) :
    ∃ s',
      ReachLe n (19 * (2 * (chunkVol Q / (n + 1)) + 1) * (n + 1) * bitLen (n + 1)) s s' ∧
      s' e = [] ∧
      (∀ p ∈ Q, s' p.1 = (s p.1).take (n + 1 - p.2.length) ++ p.2) ∧
      (∀ k, k ≠ e → k ∉ Q.map Prod.fst → s' k = s k) := by
  set cs := chunkSlices (n + 1) Q
  have hfl : cs.flatten = Q := chunkSlices_flatten (n + 1) Q
  have hprops := chunkSlicesAux_props (n + 1) Q [] (by simp [chunkVol]) hqle
  have ht_le : cs.length ≤ 2 * (chunkVol Q / (n + 1)) + 1 :=
    chunkSlices_length_le (n + 1) (by omega) Q hqle
  by_cases hcs0 : cs = []
  · have hQ0 : Q = [] := by rw [← hfl, hcs0]; rfl
    subst hQ0
    exact ⟨s, reachLe_mono (Nat.zero_le _) (reachLe_refl s), he, by simp, fun _ _ _ => rfl⟩
  · set t := cs.length
    have ht_pos : 1 ≤ t := List.length_pos_of_ne_nil hcs0
    set usedC := carriers.take t
    have huc_len : usedC.length = t := by simp [usedC]; omega
    have huc_sub : ∀ c ∈ usedC, c ∈ carriers := fun c hc => List.mem_of_mem_take hc
    have huc_nod : usedC.Nodup := hcnod.take
    have huc_e : e ∉ usedC := fun h => hce (huc_sub e h)
    have huc_q : ∀ c ∈ usedC, c ∉ cs.flatten.map Prod.fst := fun c hc => hfl.symm ▸ hcq c (huc_sub c hc)
    -- Step 1: Pack chunks!
    obtain ⟨s1, hr1, hs1_last, hs1_full, hbprops, hs1_other⟩ :=
      pack_chunks cs usedC e s huc_len huc_nod huc_e (hfl.symm ▸ hqnod) (hfl.symm ▸ hqe) huc_q
        (fun ch hch => (hprops.1 ch hch).2) he hfull
    -- Step 2: Route the t box stacks using empty last_e and work stack w!
    set last_e := (e :: usedC).getLast (List.cons_ne_nil _ _)
    set boxIdxs := (e :: usedC).dropLast
    have hboxIdxs_len : boxIdxs.length = t := by
      simp [boxIdxs, List.length_dropLast, huc_len]
    have hbox_nod : boxIdxs.Nodup := by
      have hfull_nod : (e :: usedC).Nodup := List.nodup_cons.mpr ⟨huc_e, huc_nod⟩
      have hsub := List.dropLast_append_getLast (List.cons_ne_nil e usedC)
      rw [← hsub, List.nodup_append] at hfull_nod
      exact hfull_nod.1
    have hlast_not_box : last_e ∉ boxIdxs := by
      have hfull_nod : (e :: usedC).Nodup := List.nodup_cons.mpr ⟨huc_e, huc_nod⟩
      have hsub := List.dropLast_append_getLast (List.cons_ne_nil e usedC)
      rw [← hsub, List.nodup_append] at hfull_nod
      intro hmem
      exact hfull_nod.2.2 last_e hmem last_e (by simp [last_e]) rfl
    have hw_ne_last : last_e ≠ w := by
      intro h
      have hmem : last_e ∈ e :: usedC := List.getLast_mem _
      rw [h] at hmem
      rcases List.mem_cons.mp hmem with h1 | h2
      · exact hwe h1
      · exact hwc (huc_sub w h2)
    have hw_not_box : w ∉ boxIdxs := by
      intro hmem
      have hmem' : w ∈ e :: usedC := List.mem_of_mem_dropLast hmem
      rcases List.mem_cons.mp hmem' with h1 | h2
      · exact hwe h1
      · exact hwc (huc_sub w h2)
    -- Define target for each boxIdx!
    let boxTgt : Fin (n + 1) → List (Fin (n + 1)) := fun idx =>
      if h : idx ∈ boxIdxs then
        let u := boxIdxs.idxOf idx
        have hu : u < cs.length := by
          have := List.idxOf_lt_length_of_mem h
          omega
        (cs[u]'hu).reverse.flatMap (fun p => p.2.reverse) ++
          ((s (usedC[u]'(by omega))).drop (chunkVol (cs[u]'hu))).reverse
      else s1 idx
    have hboxTgt_get : ∀ u (hu : u < t),
        boxTgt (boxIdxs[u]'(by omega)) =
          (cs[u]'hu).reverse.flatMap (fun p => p.2.reverse) ++
            ((s (usedC[u]'(by omega))).drop (chunkVol (cs[u]'hu))).reverse := by
      intro u hu
      have hmem : boxIdxs[u]'(by omega) ∈ boxIdxs := List.getElem_mem _
      simp only [boxTgt, hmem, ↓reduceDIte]
      have hidx : boxIdxs.idxOf (boxIdxs[u]'(by omega)) = u :=
        List.Nodup.idxOf_getElem hbox_nod u (by omega)
      simp only [hidx]
    -- Verify lengths and multiset conservation on boxIdxs!
    have hbox_lens : ∀ i ∈ boxIdxs, (s1 i).length = n + 1 ∧ (boxTgt i).length = n + 1 := by
      intro i hi
      refine ⟨hs1_full i (fun h => hlast_not_box (h ▸ hi)), ?_⟩
      obtain ⟨u, hu_b, rfl⟩ := List.getElem_of_mem hi
      have hu : u < t := by omega
      rw [hboxTgt_get u hu, List.length_append, List.length_reverse, List.length_drop]
      have hsc_len : (s (usedC[u]'(by omega))).length = n + 1 :=
        hfull _ (fun h => huc_e (h ▸ List.getElem_mem _))
      have hfm_len : ((cs[u]'hu).reverse.flatMap (fun p => p.2.reverse)).length = chunkVol (cs[u]'hu) := by
        rw [List.length_flatMap]
        have : ((cs[u]'hu).reverse.map (fun p => p.2.reverse.length)).sum =
            ((cs[u]'hu).reverse.map (fun p => p.2.length)).sum := by
          congr 1; apply List.map_congr_left; intro p _; simp
        rw [this]
        exact chunkVol_reverse (cs[u]'hu)
      have hvol_u := (hprops.1 (cs[u]'hu) (List.getElem_mem hu)).2
      rw [hfm_len, hsc_len]; omega
    -- Multiset conservation on boxIdxs:
    have hbox_ms : Multiset.ofList (boxIdxs.flatMap s1) = Multiset.ofList (boxIdxs.flatMap boxTgt) := by
      -- Express both sides as (Q slices) + (all padRev_u)
      have hms_fin : ∀ (f1 f2 : ℕ → List (Fin (n + 1))),
          ∀ (m : ℕ),
          Multiset.ofList ((List.range m).flatMap (fun u => f1 u ++ f2 u)) =
            Multiset.ofList ((List.range m).flatMap f1) + Multiset.ofList ((List.range m).flatMap f2) := by
        intro f1 f2 m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append]
          simp only [List.flatMap_singleton, ← Multiset.coe_add]
          rw [ihm]; abel
      have hlhs : boxIdxs.flatMap s1 = (List.range t).flatMap (fun u =>
          if hu : u < t then
            (cs[u]'hu).flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) ++
              ((s (usedC[u]'(by omega))).drop (chunkVol (cs[u]'hu))).reverse
          else []) := by
        have hbox_eq : boxIdxs = (List.range t).map (fun u => if hu : u < t then boxIdxs[u]'(by omega) else e) := by
          apply List.ext_getElem (by simp [hboxIdxs_len])
          intro u hu1 hu2
          simp only [List.getElem_map, List.getElem_range]
          have hu : u < t := by omega
          simp [hu]
        conv_lhs => rw [hbox_eq, List.flatMap_map]
        apply List.flatMap_congr
        intro u hu_mem
        have hu : u < t := List.mem_range.mp hu_mem
        simp only [hu, ↓reduceDIte]
        have hbp := hbprops u hu
        exact hbp.1
      have hrhs : boxIdxs.flatMap boxTgt = (List.range t).flatMap (fun u =>
          if hu : u < t then
            (cs[u]'hu).reverse.flatMap (fun p => p.2.reverse) ++
              ((s (usedC[u]'(by omega))).drop (chunkVol (cs[u]'hu))).reverse
          else []) := by
        have hbox_eq : boxIdxs = (List.range t).map (fun u => if hu : u < t then boxIdxs[u]'(by omega) else e) := by
          apply List.ext_getElem (by simp [hboxIdxs_len])
          intro u hu1 hu2
          simp only [List.getElem_map, List.getElem_range]
          have hu : u < t := by omega
          simp [hu]
        conv_lhs => rw [hbox_eq, List.flatMap_map]
        apply List.flatMap_congr
        intro u hu_mem
        have hu : u < t := List.mem_range.mp hu_mem
        simp only [hu, ↓reduceDIte]
        exact hboxTgt_get u hu
      -- Split both via hms_fin
      let f1 := fun u => if hu : u < t then (cs[u]'hu).flatMap (fun p => ((s p.1).drop (n + 1 - p.2.length)).reverse) else []
      let f1' := fun u => if hu : u < t then (cs[u]'hu).reverse.flatMap (fun p => p.2.reverse) else []
      let f2 := fun u => if hu : u < t then ((s (usedC[u]'(by omega))).drop (chunkVol (cs[u]'hu))).reverse else []
      have hlhs' : boxIdxs.flatMap s1 = (List.range t).flatMap (fun u => f1 u ++ f2 u) := by
        rw [hlhs]; apply List.flatMap_congr; intro u hu; have h := List.mem_range.mp hu; simp [f1, f2, h]
      have hrhs' : boxIdxs.flatMap boxTgt = (List.range t).flatMap (fun u => f1' u ++ f2 u) := by
        rw [hrhs]; apply List.flatMap_congr; intro u hu; have h := List.mem_range.mp hu; simp [f1', f2, h]
      rw [hlhs', hrhs', hms_fin f1 f2 t, hms_fin f1' f2 t]
      congr 1
      -- Show Multiset.ofList ((range t).flatMap f1) = Multiset.ofList (Q.flatMap drop)
      have hms_rev_fm : ∀ (L : List (Fin (n + 1) × List (Fin (n + 1)))) (g : Fin (n + 1) × List (Fin (n + 1)) → List (Fin (n + 1))),
          Multiset.ofList (L.flatMap (fun a => (g a).reverse)) = Multiset.ofList (L.flatMap g) := by
        intro L g
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons, ← Multiset.coe_add, Multiset.coe_reverse, ihtl]
      have hms_rev_list : ∀ (L : List (Fin (n + 1) × List (Fin (n + 1)))) (g : Fin (n + 1) × List (Fin (n + 1)) → List (Fin (n + 1))),
          Multiset.ofList (L.reverse.flatMap g) = Multiset.ofList (L.flatMap g) := by
        intro L g
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.flatMap_cons,
            ← Multiset.coe_add, ihtl]
          abel
      have hf1_eq : Multiset.ofList ((List.range t).flatMap f1) =
          Multiset.ofList (cs.flatMap (fun ch => ch.flatMap (fun p => (s p.1).drop (n + 1 - p.2.length)))) := by
        have hcs_range : cs = (List.range t).map (fun u => if hu : u < t then cs[u]'hu else []) := by
          apply List.ext_getElem (by simp [t])
          intro u hu1 hu2
          simp only [List.getElem_map, List.getElem_range]
          have hu : u < t := hu1
          simp [hu]
        conv_rhs => rw [hcs_range, List.flatMap_map]
        have haux : ∀ (L : List ℕ) (g1 g2 : ℕ → List (Fin (n + 1))),
            (∀ u ∈ L, Multiset.ofList (g1 u) = Multiset.ofList (g2 u)) →
            Multiset.ofList (L.flatMap g1) = Multiset.ofList (L.flatMap g2) := by
          intro L g1 g2 h
          induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons, ← Multiset.coe_add]
            rw [h a List.mem_cons_self, ihtl (fun u hu => h u (List.mem_cons_of_mem _ hu))]
        apply haux
        intro u hu_mem
        have hu : u < t := List.mem_range.mp hu_mem
        simp only [f1, hu, ↓reduceDIte]
        exact hms_rev_fm (cs[u]'hu) (fun p : Fin (n + 1) × List (Fin (n + 1)) => (s p.1).drop (n + 1 - p.2.length))
      have hf1'_eq : Multiset.ofList ((List.range t).flatMap f1') =
          Multiset.ofList (cs.flatMap (fun ch => ch.flatMap Prod.snd)) := by
        have hcs_range : cs = (List.range t).map (fun u => if hu : u < t then cs[u]'hu else []) := by
          apply List.ext_getElem (by simp [t])
          intro u hu1 hu2
          simp only [List.getElem_map, List.getElem_range]
          have hu : u < t := hu1
          simp [hu]
        conv_rhs => rw [hcs_range, List.flatMap_map]
        have haux : ∀ (L : List ℕ) (g1 g2 : ℕ → List (Fin (n + 1))),
            (∀ u ∈ L, Multiset.ofList (g1 u) = Multiset.ofList (g2 u)) →
            Multiset.ofList (L.flatMap g1) = Multiset.ofList (L.flatMap g2) := by
          intro L g1 g2 h
          induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons, ← Multiset.coe_add]
            rw [h a List.mem_cons_self, ihtl (fun u hu => h u (List.mem_cons_of_mem _ hu))]
        apply haux
        intro u hu_mem
        have hu : u < t := List.mem_range.mp hu_mem
        simp only [f1', hu, ↓reduceDIte]
        exact (hms_rev_list (cs[u]'hu) (fun p : Fin (n + 1) × List (Fin (n + 1)) => p.2.reverse)).trans
          (hms_rev_fm (cs[u]'hu) Prod.snd)
      rw [hf1_eq, hf1'_eq]
      have hfm_fl : ∀ (L : List (List (Fin (n + 1) × List (Fin (n + 1)))))
          (g : Fin (n + 1) × List (Fin (n + 1)) → List (Fin (n + 1))),
          L.flatMap (fun ch => ch.flatMap g) = L.flatten.flatMap g := by
        intro L g
        induction L with
        | nil => simp
        | cons a tl ihtl => simp [List.flatMap_append, ihtl]
      rw [hfm_fl cs (fun p : Fin (n + 1) × List (Fin (n + 1)) => (s p.1).drop (n + 1 - p.2.length)),
        hfm_fl cs Prod.snd, hfl]
      exact hms
    have hbit_le : t ≤ 2 ^ bitLen t := (lt_two_pow_bitLen t).le
    have hw_len1 : (s1 w).length = n + 1 := hs1_full w hw_ne_last.symm
    obtain ⟨s2, hr2, hs2_box, hs2_other⟩ :=
      route_idxs (bitLen t) w hw_ne_last boxIdxs s1 boxTgt
        (hboxIdxs_len.symm ▸ hbit_le) hbox_nod hlast_not_box (fun _ => hw_not_box)
        hs1_last hw_len1 hbox_lens hbox_ms
    -- Step 3: Unpack chunks!
    have hs2_last : s2 last_e = [] := by
      rw [hs2_other last_e hlast_not_box]; exact hs1_last
    have hs2_full : ∀ i, i ≠ last_e → (s2 i).length = n + 1 := by
      intro i hi
      by_cases hib : i ∈ boxIdxs
      · rw [hs2_box i hib]; exact (hbox_lens i hib).2
      · rw [hs2_other i hib]; exact hs1_full i hi
    have hq_not_box : ∀ p ∈ Q, p.1 ∉ boxIdxs := by
      intro p hp hmem
      have hmem' : p.1 ∈ e :: usedC := List.mem_of_mem_dropLast hmem
      rcases List.mem_cons.mp hmem' with h1 | h2
      · exact hqe (h1 ▸ List.mem_map_of_mem hp)
      · exact hcq p.1 (huc_sub p.1 h2) (List.mem_map_of_mem hp)
    have hunpack_cond : ∀ u (hu : u < cs.length),
        let ch := cs[u]'hu
        let c := usedC[u]'(by omega)
        let box := ((e :: usedC).dropLast)[u]'(by simp [List.length_dropLast]; omega)
        s2 box = ch.reverse.flatMap (fun p => p.2.reverse) ++ ((s c).drop (chunkVol ch)).reverse ∧
        (∀ p ∈ ch, (s2 p.1).take (n + 1 - p.2.length) = (s p.1).take (n + 1 - p.2.length)) ∧
        ch.reverse.flatMap (fun p => ((s2 p.1).drop (n + 1 - p.2.length)).reverse) = (s c).take (chunkVol ch) := by
      intro u hu
      have hbp := hbprops u hu
      have hmem_box : boxIdxs[u]'(by omega) ∈ boxIdxs := List.getElem_mem _
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2_box _ hmem_box]
        exact hboxTgt_get u hu
      · intro p hp
        have hpQ : p ∈ Q := hfl ▸ List.mem_flatten.mpr ⟨cs[u]'hu, List.getElem_mem hu, hp⟩
        rw [hs2_other p.1 (hq_not_box p hpQ)]
        exact hbp.2.1 p hp
      · have hcongr : (cs[u]'hu).reverse.flatMap (fun p => ((s2 p.1).drop (n + 1 - p.2.length)).reverse) =
            (cs[u]'hu).reverse.flatMap (fun p => ((s1 p.1).drop (n + 1 - p.2.length)).reverse) := by
          apply List.flatMap_congr
          intro p hp
          have hp' : p ∈ cs[u]'hu := List.mem_reverse.mp hp
          have hpQ : p ∈ Q := hfl ▸ List.mem_flatten.mpr ⟨cs[u]'hu, List.getElem_mem hu, hp'⟩
          rw [hs2_other p.1 (hq_not_box p hpQ)]
        rw [hcongr]
        exact hbp.2.2
    obtain ⟨s3, hr3, hs3_e, hs3_uc, hs3_q, hs3_other⟩ :=
      unpack_chunks cs usedC e s2 s huc_len huc_nod huc_e (hfl.symm ▸ hqnod) (hfl.symm ▸ hqe) huc_q
        (fun ch hch => (hprops.1 ch hch).2) hfull hs2_last hs2_full hunpack_cond
    -- Final assembly and move count!
    refine ⟨s3, ?_, hs3_e, fun p hp => hs3_q p (hfl.symm ▸ hp), ?_⟩
    · have htot := reachLe_trans (reachLe_trans hr1 hr2) hr3
      refine reachLe_mono ?_ htot
      rw [hboxIdxs_len]
      have ht_le_n : t ≤ n + 1 := by
        have huc_nod_card : usedC.length ≤ n + 1 := by
          have := List.Nodup.length_le_card huc_nod
          simpa using this
        omega
      have hbl_t : bitLen t ≤ bitLen (n + 1) := by
        unfold bitLen
        exact Nat.add_le_add_right (Nat.log_mono_right ht_le_n) 1
      have hbl_pos : 1 ≤ bitLen (n + 1) := by unfold bitLen; omega
      have h1 : 2 * t * (n + 1) + (11 * bitLen t + 4 * bitLen (n + 1)) * t * (n + 1) + 2 * t * (n + 1)
          = (4 + 11 * bitLen t + 4 * bitLen (n + 1)) * t * (n + 1) := by ring
      rw [h1]
      have h2 : 4 + 11 * bitLen t + 4 * bitLen (n + 1) ≤ 19 * bitLen (n + 1) := by omega
      calc (4 + 11 * bitLen t + 4 * bitLen (n + 1)) * t * (n + 1)
          ≤ (19 * bitLen (n + 1)) * (2 * (chunkVol Q / (n + 1)) + 1) * (n + 1) := by
            gcongr
        _ = 19 * (2 * (chunkVol Q / (n + 1)) + 1) * (n + 1) * bitLen (n + 1) := by ring
    · intro k hk_e hk_q
      by_cases hk_uc : k ∈ usedC
      · exact hs3_uc k hk_uc
      · rw [hs3_other k hk_e hk_uc (hfl.symm ▸ hk_q)]
        have hk_not_box : k ∉ boxIdxs := by
          intro hm
          have hm' := List.mem_of_mem_dropLast hm
          rcases List.mem_cons.mp hm' with rfl | h2
          · exact hk_e rfl
          · exact hk_uc h2
        rw [hs2_other k hk_not_box]
        exact hs1_other k hk_e hk_uc (hfl.symm ▸ hk_q)

-- Helper: fill a list of stacks with target lengths from a flat list of balls
def sliceList {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | len :: rest, xs => xs.take len :: sliceList rest (xs.drop len)

lemma sliceList_length {α : Type*} :
    ∀ (lens : List ℕ) (xs : List α), (sliceList lens xs).length = lens.length
  | [], _ => rfl
  | _ :: rest, xs => by simp [sliceList, sliceList_length rest]

lemma sliceList_flatten {α : Type*} :
    ∀ (lens : List ℕ) (xs : List α),
      lens.sum = xs.length → (sliceList lens xs).flatten = xs
  | [], xs, h => by simp at h; exact (List.length_eq_zero_iff.mp h.symm).symm
  | len :: rest, xs, h => by
    simp only [sliceList, List.flatten_cons]
    have hrest : rest.sum = (xs.drop len).length := by
      simp only [List.sum_cons] at h
      simp [List.length_drop]; omega
    rw [sliceList_flatten rest (xs.drop len) hrest, List.take_append_drop]

lemma sliceList_getElem_length {α : Type*} :
    ∀ (lens : List ℕ) (xs : List α),
      lens.sum = xs.length →
      ∀ (i : ℕ) (hi : i < lens.length),
        ((sliceList lens xs)[i]'(by rw [sliceList_length]; exact hi)).length = lens[i]'hi
  | [], _, _, i, hi => by simp at hi
  | len :: rest, xs, h, 0, _ => by
    simp only [sliceList, List.getElem_cons_zero, List.length_take]
    simp only [List.sum_cons] at h; omega
  | len :: rest, xs, h, i + 1, hi => by
    simp only [sliceList, List.getElem_cons_succ]
    have hrest : rest.sum = (xs.drop len).length := by
      simp only [List.sum_cons] at h; simp [List.length_drop]; omega
    exact sliceList_getElem_length rest (xs.drop len) hrest i (by simp at hi; omega)

-- General 3-call top_slice_perm working on ANY subset of stacks (even all n stacks!)
lemma top_slice_perm {n : ℕ} {s : Config n} {e : Fin (n + 1)}
    (he : s e = [])
    (hfull : ∀ i, i ≠ e → (s i).length = n + 1)
    (tgt : Fin (n + 1) → List (Fin (n + 1)))
    (htgt_e : tgt e = [])
    (htgt_le : ∀ i, (tgt i).length ≤ n + 1)
    (hperm : (Finset.univ.erase e).sum (fun i =>
        Multiset.ofList ((s i).drop (n + 1 - (tgt i).length))) =
      (Finset.univ.erase e).sum (fun i => Multiset.ofList (tgt i)))
    (V : ℕ) (hV : (Finset.univ.erase e).sum (fun i => (tgt i).length) ≤ V)
    (hroom : 5 * (V / (n + 1) + 1) + 3 ≤ n) :
    ReachLe n (300 * (V / (n + 1) + 1) * (n + 1) * bitLen (n + 1)) s
      (fun i => if i = e then [] else (s i).take (n + 1 - (tgt i).length) ++ tgt i) := by
  let D := n + 1
  let K := V / D + 1
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hV_le : V ≤ K * D := by
    have h1 : V < (V / D + 1) * D := by
      have := Nat.lt_div_mul_add (a := V) (show 0 < D by omega)
      have hmul : (V / D + 1) * D = V / D * D + D := by ring
      omega
    exact h1.le
  -- List all non-e stacks
  let allNonE : List (Fin (n + 1)) := (Finset.univ.erase e).toList
  have hall_nod : allNonE.Nodup := Finset.nodup_toList _
  have hall_len : allNonE.length = n := by
    simp [allNonE, Finset.length_toList, Finset.card_erase_of_mem]
  have hall_mem : ∀ i, i ∈ allNonE ↔ i ≠ e := by
    intro i; simp [allNonE]
  -- Partition allNonE into W1 (4K+2), W2 (K), w2 (1), and R (the rest)!
  let W1 := allNonE.take (4 * K + 2)
  let rest1 := allNonE.drop (4 * K + 2)
  let W2 := rest1.take K
  let rest2 := rest1.drop K
  have hroom' : 5 * K + 3 ≤ n := hroom
  have hrest2_pos : 0 < rest2.length := by
    simp [rest2, rest1, hall_len]; omega
  let w2 := rest2[0]'hrest2_pos
  let R := rest2.drop 1
  -- Disjointness and lengths
  have hall_eq : allNonE = W1 ++ W2 ++ [w2] ++ R := by
    have h1 : allNonE = W1 ++ rest1 := (List.take_append_drop _ _).symm
    have h2 : rest1 = W2 ++ rest2 := (List.take_append_drop _ _).symm
    have h3 : rest2 = [w2] ++ R := by
      cases hr : rest2 with
      | nil => simp [hr] at hrest2_pos
      | cons a l =>
        have hw2_eq : w2 = a := by simp [w2, hr]
        simp [R, hr, hw2_eq]
    rw [h1, h2, h3]; simp [List.append_assoc]
  have hW1_len : W1.length = 4 * K + 2 := by simp [W1, hall_len]; omega
  have hW2_len : W2.length = K := by simp [W2, rest1, hall_len]; omega
  have hW1_nod : W1.Nodup := hall_nod.take
  have hW2_nod : W2.Nodup := ((List.Pairwise.drop hall_nod : rest1.Nodup)).take
  have hQ1_nod : (W2 ++ [w2] ++ R).Nodup := by
    rw [hall_eq, List.append_assoc, List.append_assoc, List.nodup_append] at hall_nod
    simpa [List.append_assoc] using hall_nod.2.1
  have hW1_disj_Q1 : ∀ x ∈ W1, x ∉ W2 ++ [w2] ++ R := by
    rw [hall_eq, List.append_assoc, List.append_assoc, List.nodup_append] at hall_nod
    intro x hx hm
    exact hall_nod.2.2 x hx x (by simpa [List.append_assoc] using hm) rfl
  have hW2_disj_w2R : ∀ x ∈ W2, x ∉ [w2] ++ R := by
    rw [List.append_assoc, List.nodup_append] at hQ1_nod
    intro x hx hm
    exact hQ1_nod.2.2 x hx x hm rfl
  have hw2_not_R : w2 ∉ R := by
    rw [List.append_assoc, List.nodup_append] at hQ1_nod
    have hnr : (w2 :: R).Nodup := by simpa using hQ1_nod.2.1
    exact (List.nodup_cons.mp hnr).1
  -- Split W1 into carriers1 (4K+1) and w1 (1)!
  let carriers1 := W1.take (4 * K + 1)
  have hW1_pos : 4 * K + 1 < W1.length := by omega
  let w1 := W1[4 * K + 1]'hW1_pos
  have hc1_len : carriers1.length = 4 * K + 1 := by simp [carriers1, hW1_len]
  have hc1_nod : carriers1.Nodup := hW1_nod.take
  have hw1_not_c1 : w1 ∉ carriers1 := by
    have hW1_split : W1 = carriers1 ++ [w1] := by
      apply List.ext_getElem (by simp [hc1_len, hW1_len])
      intro i hi1 hi2
      by_cases hi : i < 4 * K + 1
      · simp [carriers1, hi, List.getElem_append_left, hc1_len]
      · have hieq : i = 4 * K + 1 := by omega
        subst hieq
        simp [List.getElem_append_right, hc1_len, w1]
    rw [hW1_split, List.nodup_append] at hW1_nod
    intro hm
    exact hW1_nod.2.2 w1 hm w1 List.mem_cons_self rfl
  -- Multiset decomposition between W1 and Q1 = W2 ++ [w2] ++ R
  let Q1 := W2 ++ [w2] ++ R
  have hall_eq' : allNonE = W1 ++ Q1 := by rw [hall_eq]; simp [Q1, List.append_assoc]
  have hfin_sum_ms : ∀ (f : Fin (n + 1) → Multiset (Fin (n + 1))),
      (Finset.univ.erase e).sum f = (allNonE.map f).sum := fun f =>
    (Finset.sum_map_toList (Finset.univ.erase e) f).symm
  have hfin_sum_nat : ∀ (f : Fin (n + 1) → ℕ),
      (Finset.univ.erase e).sum f = (allNonE.map f).sum := fun f =>
    (Finset.sum_map_toList (Finset.univ.erase e) f).symm
  have hms_list : ∀ (L : List (Fin (n + 1))) (g : Fin (n + 1) → List (Fin (n + 1))),
      (L.map (fun i => Multiset.ofList (g i))).sum = Multiset.ofList (L.flatMap g) := by
    intro L g
    induction L with
    | nil => simp
    | cons a tl ihtl => simp [List.flatMap_cons, ← Multiset.coe_add, ihtl]
  set S_W := Multiset.ofList (W1.flatMap (fun i => (s i).drop (D - (tgt i).length)))
  set T_W := Multiset.ofList (W1.flatMap tgt)
  set S_Q := Multiset.ofList (Q1.flatMap (fun i => (s i).drop (D - (tgt i).length)))
  set T_Q := Multiset.ofList (Q1.flatMap tgt)
  have hms_tot : S_W + S_Q = T_W + T_Q := by
    have h1 : (Finset.univ.erase e).sum (fun i => Multiset.ofList ((s i).drop (D - (tgt i).length))) = S_W + S_Q := by
      rw [hfin_sum_ms, hall_eq', List.map_append, List.sum_append, hms_list, hms_list]
    have h2 : (Finset.univ.erase e).sum (fun i => Multiset.ofList (tgt i)) = T_W + T_Q := by
      rw [hfin_sum_ms, hall_eq', List.map_append, List.sum_append, hms_list, hms_list]
    rw [← h1, ← h2]
    exact hperm
  -- Exchange multisets X = T_W - S_W (moving from Q1 to W1), Y = S_W - T_W (moving from W1 to Q1)
  set X := T_W - S_W
  set Y := S_W - T_W
  have hX_le_SQ : X ≤ S_Q := by
    rw [Multiset.le_iff_exists_add]
    -- T_W - S_W <= S_Q follows from T_W <= S_W + S_Q
    have hTW_le : T_W ≤ S_W + S_Q := by rw [hms_tot]; exact Multiset.le_add_right T_W T_Q
    have hsub : T_W - S_W ≤ S_Q := Multiset.sub_le_iff_le_add'.mpr hTW_le
    exact Multiset.le_iff_exists_add.mp hsub
  have hY_le_SW : Y ≤ S_W := Multiset.sub_le_self _ _
  have hcard_SW : S_W.card = (W1.map (fun i => (tgt i).length)).sum := by
    simp only [S_W, Multiset.coe_card, List.length_flatMap]
    congr 1; apply List.map_congr_left
    intro i hi
    have hi_ne : i ≠ e := (hall_mem i).mp (List.mem_of_mem_take hi)
    rw [List.length_drop, hfull i hi_ne]
    have := htgt_le i; omega
  have hcard_TW : T_W.card = (W1.map (fun i => (tgt i).length)).sum := by
    simp [T_W, List.length_flatMap]
  have hcard_eq : S_W.card = T_W.card := hcard_SW.trans hcard_TW.symm
  have hXY_eq : S_W + X = T_W + Y := by
    -- In Multiset: a + (b - a) = a ∪ b = b + (a - b)
    have h1 : S_W + (T_W - S_W) = S_W ∪ T_W := by
      ext c; simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_union]; omega
    have h2 : T_W + (S_W - T_W) = S_W ∪ T_W := by
      ext c; simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_union]; omega
    exact h1.trans h2.symm
  have hcard_XY : X.card = Y.card := by
    have := congrArg Multiset.card hXY_eq
    simp only [Multiset.card_add] at this
    omega
  have hTW_le_V : T_W.card ≤ V := by
    rw [hcard_TW]
    have htot_V : (allNonE.map (fun i => (tgt i).length)).sum ≤ V := by
      rw [← hfin_sum_nat]; exact hV
    rw [hall_eq', List.map_append, List.sum_append] at htot_V
    omega
  have hX_card_le : X.card ≤ K * D := by
    have : X.card ≤ T_W.card := Multiset.card_le_card (Multiset.sub_le_self _ _)
    omega
  -- Upgraded Q1 pool: full W2 + top slices of ([w2] ++ R)
  let Q1_rem := [w2] ++ R
  let botW2 := Multiset.ofList (W2.flatMap (fun i => (s i).take (D - (tgt i).length)))
  have hSQ_eq : Multiset.ofList (W2.flatMap s) + Multiset.ofList (Q1_rem.flatMap (fun i => (s i).drop (D - (tgt i).length)))
      = botW2 + S_Q := by
    have hW2_split : Multiset.ofList (W2.flatMap s) =
        botW2 + Multiset.ofList (W2.flatMap (fun i => (s i).drop (D - (tgt i).length))) := by
      have haux : ∀ L : List (Fin (n + 1)),
          Multiset.ofList (L.flatMap s) =
            Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length))) +
            Multiset.ofList (L.flatMap (fun i => (s i).drop (D - (tgt i).length))) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons]
          have ha : s a = (s a).take (D - (tgt a).length) ++ (s a).drop (D - (tgt a).length) :=
            (List.take_append_drop _ _).symm
          conv_lhs => rw [ha]
          rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ihtl]
          abel
      exact haux W2
    have hSQ_split : S_Q = Multiset.ofList (W2.flatMap (fun i => (s i).drop (D - (tgt i).length))) +
        Multiset.ofList (Q1_rem.flatMap (fun i => (s i).drop (D - (tgt i).length))) := by
      simp [S_Q, Q1, Q1_rem, List.flatMap_append, ← Multiset.coe_add]
    rw [hW2_split, hSQ_split]; abel
  -- Decompose (botW2 + S_Q) = X + remQ1, and pack X into the first X.card slots of W2!
  set remQ1 := (botW2 + S_Q) - X
  have hX_le_pool : X ≤ botW2 + S_Q := hX_le_SQ.trans (Multiset.le_add_left S_Q botW2)
  have hpool_eq : X + remQ1 = botW2 + S_Q := add_comm remQ1 X ▸ Multiset.sub_add_cancel hX_le_pool
  -- Build Call 1 targets for Q1_pairs = (W2 with full D) ++ (Q1_rem with (tgt i).length)
  let bigList1 := X.toList ++ remQ1.toList
  let lensQ1 := W2.map (fun _ => D) ++ Q1_rem.map (fun i => (tgt i).length)
  have hlen_big1 : lensQ1.sum = bigList1.length := by
    have h1 : bigList1.length = (botW2 + S_Q).card := by
      simp only [bigList1, List.length_append, Multiset.length_toList]
      have := congrArg Multiset.card hpool_eq
      simpa [Multiset.card_add] using this
    rw [h1, ← hSQ_eq, Multiset.card_add, Multiset.coe_card, Multiset.coe_card,
      List.length_flatMap, List.length_flatMap]
    simp only [lensQ1, List.sum_append]
    congr 1
    · congr 1; apply List.map_congr_left
      intro i hi
      exact (hfull i ((hall_mem i).mp (by rw [hall_eq]; simp [hi]))).symm
    · congr 1; apply List.map_congr_left
      intro i hi
      have hi_ne : i ≠ e := (hall_mem i).mp (by rw [hall_eq]; simp only [Q1_rem, List.mem_append, List.mem_singleton] at hi ⊢; tauto)
      rw [List.length_drop, hfull i hi_ne]; have := htgt_le i; omega
  let slices1 := sliceList lensQ1 bigList1
  let Q1_list := W2 ++ Q1_rem
  have hQ1_list_eq : Q1_list = Q1 := by simp [Q1_list, Q1, Q1_rem, List.append_assoc]
  have hsl1_len : slices1.length = Q1_list.length := by
    rw [sliceList_length]; simp [lensQ1, Q1_list]
  let call1Q := Q1_list.zip slices1
  have hcall1Q_fst : call1Q.map Prod.fst = Q1_list :=
    List.map_fst_zip (by omega)
  have hcall1Q_snd : call1Q.map Prod.snd = slices1 :=
    List.map_snd_zip (by omega)
  have hD_pos : 0 < D := Nat.succ_pos n
  have hlensQ1_len : lensQ1.length = W2.length + Q1_rem.length := by simp [lensQ1]
  have hQ1_list_len : Q1_list.length = W2.length + Q1_rem.length := by simp [Q1_list]
  have hcall1Q_vol : chunkVol call1Q ≤ 2 * K * D := by
    unfold chunkVol
    have h1 : call1Q.map (fun p => p.2.length) = lensQ1 := by
      apply List.ext_getElem (by simp [call1Q, hsl1_len, lensQ1, Q1_list])
      intro i hi1 hi2
      simp only [List.getElem_map, call1Q, List.getElem_zip]
      exact sliceList_getElem_length lensQ1 bigList1 hlen_big1 i hi2
    rw [h1]
    simp only [lensQ1, List.sum_append, List.map_const', List.sum_replicate, smul_eq_mul, hW2_len]
    have hrem_le : (Q1_rem.map (fun i => (tgt i).length)).sum ≤ V := by
      have htot_V : (allNonE.map (fun i => (tgt i).length)).sum ≤ V := by
        rw [← hfin_sum_nat]; exact hV
      rw [hall_eq, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append] at htot_V
      simp only [Q1_rem, List.map_append, List.sum_append]
      omega
    have : 2 * K * D = K * D + K * D := by ring
    omega
  have hcall1Q_le : ∀ p ∈ call1Q, p.2.length ≤ D := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi1 : i < lensQ1.length := by simp [call1Q, hsl1_len, hlensQ1_len, hQ1_list_len] at hi ⊢; exact hi
    have hlen_i : (call1Q[i]'hi).2.length = lensQ1[i]'hi1 := by
      simp only [call1Q, List.getElem_zip]
      exact sliceList_getElem_length lensQ1 bigList1 hlen_big1 i hi1
    rw [hlen_i]
    have hmem_l : lensQ1[i]'hi1 ∈ lensQ1 := List.getElem_mem hi1
    simp only [lensQ1, List.mem_append, List.mem_map] at hmem_l
    rcases hmem_l with ⟨_, _, hD_eq⟩ | ⟨j, _, hj_eq⟩
    · rw [← hD_eq]
    · rw [← hj_eq]; exact htgt_le j
  have hcall1Q_ms : Multiset.ofList (call1Q.flatMap (fun p => (s p.1).drop (D - p.2.length))) =
      Multiset.ofList (call1Q.flatMap Prod.snd) := by
    have hrhs : call1Q.flatMap Prod.snd = bigList1 := by
      have hfm : call1Q.flatMap Prod.snd = (call1Q.map Prod.snd).flatten := list_flatMap_eq_flatten_map call1Q Prod.snd
      rw [hfm, hcall1Q_snd]
      exact sliceList_flatten lensQ1 bigList1 hlen_big1
    have hlhs : call1Q.flatMap (fun p => (s p.1).drop (D - p.2.length)) =
        W2.flatMap s ++ Q1_rem.flatMap (fun i => (s i).drop (D - (tgt i).length)) := by
      have hzip_split : call1Q =
          W2.zip (slices1.take W2.length) ++ Q1_rem.zip (slices1.drop W2.length) := by
        have hsp : slices1 = slices1.take W2.length ++ slices1.drop W2.length := (List.take_append_drop _ _).symm
        unfold call1Q Q1_list
        conv_lhs => rw [hsp]
        exact List.zip_append (by simp [hsl1_len, Q1_list])
      rw [hzip_split, List.flatMap_append]
      congr 1
      · have h1 : (W2.zip (slices1.take W2.length)).map (fun p => (s p.1).drop (D - p.2.length)) = W2.map s := by
          apply List.ext_getElem (by simp [hsl1_len, Q1_list])
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_zip, List.getElem_take]
          have hi_W2 : i < W2.length := by simpa using hi2
          have hi_l : i < lensQ1.length := by rw [hlensQ1_len]; omega
          have hlen_i := sliceList_getElem_length lensQ1 bigList1 hlen_big1 i hi_l
          have hli : lensQ1[i]'hi_l = D := by
            dsimp [lensQ1]
            rw [List.getElem_append_left (by simp; exact hi_W2)]
            simp
          rw [hlen_i, hli, Nat.sub_self, List.drop_zero]
        rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map, h1]
      · have h2 : (Q1_rem.zip (slices1.drop W2.length)).map (fun p => (s p.1).drop (D - p.2.length)) =
            Q1_rem.map (fun i => (s i).drop (D - (tgt i).length)) := by
          apply List.ext_getElem (by simp [hsl1_len, Q1_list])
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_zip, List.getElem_drop]
          have hi_rem : i < Q1_rem.length := by simpa using hi2
          have hi_l : W2.length + i < lensQ1.length := by rw [hlensQ1_len]; omega
          have hlen_i := sliceList_getElem_length lensQ1 bigList1 hlen_big1 (W2.length + i) hi_l
          have hli : lensQ1[W2.length + i]'hi_l = (tgt (Q1_rem[i]'hi_rem)).length := by
            simp only [lensQ1]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hlen_i, hli]
        rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map, h2]
    rw [hlhs, hrhs]
    simp only [bigList1, ← Multiset.coe_add, Multiset.coe_toList]
    rw [hSQ_eq, hpool_eq]
  -- Call 1: pack_and_route_disjoint on call1Q with carriers1 and work w1!
  have hc1_cap : 2 * (chunkVol call1Q / D) + 1 ≤ carriers1.length := by
    rw [hc1_len]
    have hdiv : chunkVol call1Q / D ≤ 2 * K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hcall1Q_vol)
    omega
  have hw1_mem : w1 ∈ W1 := List.getElem_mem hW1_pos
  obtain ⟨s1, hr1, hs1_e, hs1_q1, hs1_other⟩ :=
    pack_and_route_disjoint (e := e) (w := w1) call1Q carriers1 he hfull
      (by rw [hcall1Q_fst, hQ1_list_eq]; exact hQ1_nod)
      (by rw [hcall1Q_fst, hQ1_list_eq]; intro hm; exact (hall_mem e).mp (by rw [hall_eq']; exact List.mem_append_right _ hm) rfl)
      hcall1Q_le hc1_nod
      (fun hm => (hall_mem e).mp (List.mem_of_mem_take (List.mem_of_mem_take hm)) rfl)
      (fun c hc hm => hW1_disj_Q1 c (List.mem_of_mem_take hc) (by change _ ∈ Q1; rw [← hQ1_list_eq]; rw [hcall1Q_fst] at hm; exact hm))
      ((hall_mem w1).mp (List.mem_of_mem_take hw1_mem))
      hw1_not_c1
      (fun hm => hW1_disj_Q1 w1 hw1_mem (by change _ ∈ Q1; rw [← hQ1_list_eq]; rw [hcall1Q_fst] at hm; exact hm))
      hc1_cap hcall1Q_ms
  -- Note what s1 looks like!
  -- On W1: untouched (s1 i = s i)!
  -- On W2: W2.flatMap s1 = bigList1.take (K * D) = X.toList ++ (remQ1.toList.take (K*D - X.card))!
  have hs1_W1 : ∀ i ∈ W1, s1 i = s i := by
    intro i hi
    exact hs1_other i ((hall_mem i).mp (List.mem_of_mem_take hi))
      (fun hm => hW1_disj_Q1 i hi (by change _ ∈ Q1; rw [← hQ1_list_eq]; rw [hcall1Q_fst] at hm; exact hm))
  have hs1_W2_flat : W2.flatMap s1 = bigList1.take (K * D) := by
    have hzip_W2 : ∀ (k : ℕ) (hk : k < W2.length), s1 (W2[k]'hk) = slices1[k]'(by omega) := by
      intro k hk
      have hk_q : k < call1Q.length := by simp [call1Q, hsl1_len, hQ1_list_len]; omega
      have hp_mem : call1Q[k]'hk_q ∈ call1Q := List.getElem_mem hk_q
      have hres := hs1_q1 (call1Q[k]'hk_q) hp_mem
      have hfst_k : (call1Q[k]'hk_q).1 = W2[k]'hk := by
        simp [call1Q, Q1_list, List.getElem_append_left hk]
      have hsnd_k : (call1Q[k]'hk_q).2 = slices1[k]'(by omega) := by simp [call1Q]
      have hlen_k : (slices1[k]'(by omega)).length = D := by
        have hi_l : k < lensQ1.length := by rw [hlensQ1_len]; omega
        rw [sliceList_getElem_length lensQ1 bigList1 hlen_big1 k hi_l]
        dsimp [lensQ1]; rw [List.getElem_append_left (by simp; exact hk)]; simp
      rw [hfst_k, hsnd_k, hlen_k, Nat.sub_self, List.take_zero, List.nil_append] at hres
      exact hres
    have hmap_W2 : W2.map s1 = slices1.take W2.length := by
      apply List.ext_getElem (by simp [hsl1_len, Q1_list])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take]
      exact hzip_W2 k (by simpa using hk1)
    rw [list_flatMap_eq_flatten_map, hmap_W2]
    have hsl_take : slices1.take W2.length = sliceList (W2.map (fun _ => D)) (bigList1.take (K * D)) := by
      -- Since lensQ1 = W2.map (fun _ => D) ++ ..., taking W2.length slices of bigList1 equals slicing bigList1.take (K*D)!
      have haux : ∀ (l1 l2 : List ℕ) (xs : List (Fin (n + 1))),
          (sliceList (l1 ++ l2) xs).take l1.length = sliceList l1 (xs.take l1.sum) := by
        intro l1
        induction l1 with
        | nil => intro l2 xs; simp [sliceList]
        | cons a tl ihtl =>
          intro l2 xs
          simp only [List.cons_append, sliceList, List.length_cons, List.take_succ_cons, List.sum_cons]
          congr 1
          · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right a tl.sum)]
          · rw [ihtl l2 (xs.drop a), List.drop_take, Nat.add_sub_cancel_left]
      have hsum_W2 : (W2.map (fun _ => D)).sum = K * D := by simp [hW2_len]
      have hlen_W2_map : (W2.map (fun _ => D)).length = W2.length := by simp
      rw [← hlen_W2_map, ← hsum_W2]
      exact haux (W2.map (fun _ => D)) (Q1_rem.map (fun i => (tgt i).length)) bigList1
    rw [hsl_take]
    apply sliceList_flatten
    have hbig_ge : K * D ≤ bigList1.length := by
      rw [← hlen_big1]; simp [lensQ1, hW2_len]
    simp [hW2_len, hbig_ge]
  have hs1_full : ∀ i, i ≠ e → (s1 i).length = D := by
    intro i hi
    by_cases hq : i ∈ call1Q.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rw [hs1_q1 p hp, List.length_append, List.length_take, hfull p.1 hi]
      have := hcall1Q_le p hp; omega
    · rw [hs1_other i hi hq]; exact hfull i hi
  -- Call 2: route_idxs on W1 ++ W2 (length 5K + 2) using empty e and work stack w2!
  -- Swap X (in prefix of W2.flatMap s1) with Y (in top slices of W1), and put tgt i on top of every i in W1!
  let W12 := W1 ++ W2
  have hW12_nod : W12.Nodup := by
    rw [List.nodup_append]
    exact ⟨hW1_nod, hW2_nod, fun x hx1 y hy2 hxy => hW1_disj_Q1 x hx1 (by subst hxy; simp [hy2])⟩
  have he_not_W12 : e ∉ W12 := by
    intro hm
    have hm' : e ∈ allNonE := by
      rw [hall_eq]
      rcases List.mem_append.mp hm with hm1 | hm2
      · simp [hm1]
      · simp [hm2]
    exact (hall_mem e).mp hm' rfl
  have hw2_ne_e : e ≠ w2 := ((hall_mem w2).mp (by rw [hall_eq]; simp)).symm
  have hw2_not_W12 : w2 ∉ W12 := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hW1_disj_Q1 w2 h1 (by simp)
    · exact hW2_disj_w2R w2 h2 (by simp)
  -- Build Call 2 target:
  -- For i ∈ W1: (s i).take (D - (tgt i).length) ++ tgt i
  -- For i ∈ W2: slices of (Y.toList ++ (remQ1.toList.take (K*D - X.card)))!
  let W2_new_flat := Y.toList ++ (remQ1.toList.take (K * D - X.card))
  have hW2_new_len : (W2.map (fun _ => D)).sum = W2_new_flat.length := by
    have hrem_ge : K * D - X.card ≤ remQ1.toList.length := by
      have hbig_ge : K * D ≤ bigList1.length := by
        rw [← hlen_big1]; simp [lensQ1, hW2_len]
      simp only [bigList1, List.length_append, Multiset.length_toList] at hbig_ge
      simp only [Multiset.length_toList]; omega
    have hrem_ge' : K * D - X.card ≤ remQ1.card := by simpa using hrem_ge
    simp only [W2_new_flat, List.length_append, List.length_take, Multiset.length_toList,
      Nat.min_eq_left hrem_ge', List.map_const', List.sum_replicate, smul_eq_mul, hW2_len]
    have hX1 : X.card ≤ K * D := hX_card_le
    have hY1 : X.card = Y.card := hcard_XY
    omega
  let W2_new_slices := sliceList (W2.map (fun _ => D)) W2_new_flat
  have hW2_ns_len : W2_new_slices.length = W2.length := by simp [W2_new_slices, sliceList_length]
  let tgt2 : Fin (n + 1) → List (Fin (n + 1)) := fun i =>
    if i ∈ W1 then (s i).take (D - (tgt i).length) ++ tgt i
    else if h : i ∈ W2 then W2_new_slices[W2.idxOf i]'(by rw [hW2_ns_len]; exact List.idxOf_lt_length_of_mem h)
    else s1 i
  have htgt2_lens : ∀ i ∈ W12, (s1 i).length = D ∧ (tgt2 i).length = D := by
    intro i hi
    refine ⟨hs1_full i (fun h => he_not_W12 (h ▸ hi)), ?_⟩
    rcases List.mem_append.mp hi with hi1 | hi2
    · simp only [tgt2, hi1, ↓reduceIte, List.length_append, List.length_take]
      rw [hfull i ((hall_mem i).mp (List.mem_of_mem_take hi1))]
      have := htgt_le i; omega
    · have hi1 : i ∉ W1 := fun h => hW1_disj_Q1 i h (by simp [hi2])
      simp only [tgt2, hi1, ↓reduceIte, hi2, ↓reduceDIte]
      have hidx : W2.idxOf i < (W2.map (fun _ => D)).length := by
        simp; exact List.idxOf_lt_length_of_mem hi2
      have hlen_i := sliceList_getElem_length (W2.map (fun _ => D)) W2_new_flat hW2_new_len (W2.idxOf i) hidx
      simpa [W2_new_slices] using hlen_i
  have htgt2_ms : Multiset.ofList (W12.flatMap s1) = Multiset.ofList (W12.flatMap tgt2) := by
    simp only [W12, List.flatMap_append, ← Multiset.coe_add]
    have hW1_lhs : Multiset.ofList (W1.flatMap s1) =
        Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + S_W := by
      have hcongr : W1.flatMap s1 = W1.flatMap s := List.flatMap_congr hs1_W1
      rw [hcongr]
      have haux : ∀ L : List (Fin (n + 1)),
          Multiset.ofList (L.flatMap s) =
            Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length))) +
            Multiset.ofList (L.flatMap (fun i => (s i).drop (D - (tgt i).length))) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons]
          conv_lhs => rw [(List.take_append_drop (D - (tgt a).length) (s a)).symm]
          rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ihtl]
          abel
      exact haux W1
    have hW1_rhs : Multiset.ofList (W1.flatMap tgt2) =
        Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + T_W := by
      have hcongr : W1.flatMap tgt2 = W1.flatMap (fun i => (s i).take (D - (tgt i).length) ++ tgt i) :=
        List.flatMap_congr (fun i hi => by simp [tgt2, hi])
      rw [hcongr]
      have haux : ∀ L : List (Fin (n + 1)),
          Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length) ++ tgt i)) =
            Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length))) +
            Multiset.ofList (L.flatMap tgt) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons]
          rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ihtl]
          abel
      exact haux W1
    have hW2_lhs : Multiset.ofList (W2.flatMap s1) =
        X + Multiset.ofList (remQ1.toList.take (K * D - X.card)) := by
      rw [hs1_W2_flat]
      have htk : bigList1.take (K * D) = X.toList ++ remQ1.toList.take (K * D - X.card) := by
        simp only [bigList1, List.take_append, Multiset.length_toList]
        rw [List.take_of_length_le (by simp [hX_card_le])]
      rw [htk, ← Multiset.coe_add, Multiset.coe_toList]
    have hW2_rhs : Multiset.ofList (W2.flatMap tgt2) =
        Y + Multiset.ofList (remQ1.toList.take (K * D - X.card)) := by
      have hmap : W2.map tgt2 = W2_new_slices := by
        apply List.ext_getElem (by simp [hW2_ns_len])
        intro k hk1 hk2
        have hk : k < W2.length := by simpa using hk1
        have hmem : W2[k]'hk ∈ W2 := List.getElem_mem hk
        have hnot1 : W2[k]'hk ∉ W1 := fun h => hW1_disj_Q1 _ h (by simp [hmem])
        simp only [List.getElem_map, tgt2, hnot1, ↓reduceIte, hmem, ↓reduceDIte,
          List.Nodup.idxOf_getElem hW2_nod k hk]
      rw [list_flatMap_eq_flatten_map, hmap, sliceList_flatten _ _ hW2_new_len]
      simp [W2_new_flat, ← Multiset.coe_add]
    rw [hW1_lhs, hW1_rhs, hW2_lhs, hW2_rhs]
    calc Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + S_W +
          (X + Multiset.ofList (remQ1.toList.take (K * D - X.card)))
        = Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + (S_W + X) +
          Multiset.ofList (remQ1.toList.take (K * D - X.card)) := by abel
      _ = Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + (T_W + Y) +
          Multiset.ofList (remQ1.toList.take (K * D - X.card)) := by rw [hXY_eq]
      _ = Multiset.ofList (W1.flatMap (fun i => (s i).take (D - (tgt i).length))) + T_W +
          (Y + Multiset.ofList (remQ1.toList.take (K * D - X.card))) := by abel
  have hW12_len : W12.length = 5 * K + 2 := by simp [W12, hW1_len, hW2_len]; omega
  obtain ⟨s2, hr2, hs2_W12, hs2_other⟩ :=
    route_idxs (bitLen W12.length) w2 hw2_ne_e W12 s1 tgt2
      (lt_two_pow_bitLen W12.length).le hW12_nod he_not_W12 (fun _ => hw2_not_W12)
      hs1_e (hs1_full w2 hw2_ne_e.symm) htgt2_lens htgt2_ms
  -- Call 3: pack_and_route_disjoint on Q1 with final targets!
  -- Every i in W1 ALREADY has its final target in s2!
  -- On Q1 = W2 ++ Q1_rem: W2 gets (s i).take (D - (tgt i).length) ++ tgt i (full D!),
  -- Q1_rem gets tgt i (top (tgt i).length)!
  let call3Q : List (Fin (n + 1) × List (Fin (n + 1))) :=
    W2.map (fun i => (i, (s i).take (D - (tgt i).length) ++ tgt i)) ++
    Q1_rem.map (fun i => (i, tgt i))
  have hcall3Q_fst : call3Q.map Prod.fst = Q1_list := by
    simp [call3Q, Q1_list, List.map_append, List.map_map, Function.comp_def]
  have hcall3Q_le : ∀ p ∈ call3Q, p.2.length ≤ D := by
    intro p hp
    simp only [call3Q, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
    · simp only [List.length_append, List.length_take]
      rw [hfull i ((hall_mem i).mp (by rw [hall_eq]; simp [hi]))]
      have := htgt_le i; omega
    · exact htgt_le i
  have hcall3Q_vol : chunkVol call3Q ≤ 2 * K * D := by
    unfold chunkVol call3Q
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have h1 : (W2.map (fun i => ((s i).take (D - (tgt i).length) ++ tgt i).length)).sum = K * D := by
      have : W2.map (fun i => ((s i).take (D - (tgt i).length) ++ tgt i).length) = W2.map (fun _ => D) := by
        apply List.map_congr_left
        intro i hi
        simp only [List.length_append, List.length_take]
        rw [hfull i ((hall_mem i).mp (by rw [hall_eq]; simp [hi]))]
        have := htgt_le i; omega
      rw [this]; simp [hW2_len]
    have h2 : (Q1_rem.map (fun i => (tgt i).length)).sum ≤ V := by
      have htot_V : (allNonE.map (fun i => (tgt i).length)).sum ≤ V := by
        rw [← hfin_sum_nat]; exact hV
      rw [hall_eq, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append] at htot_V
      simp only [Q1_rem, List.map_append, List.sum_append]; omega
    rw [h1]
    have h2K : 2 * K * D = K * D + K * D := by ring
    omega
  have hs2_e : s2 e = [] := by rw [hs2_other e he_not_W12]; exact hs1_e
  have hs2_full : ∀ i, i ≠ e → (s2 i).length = D := by
    intro i hi
    by_cases hw : i ∈ W12
    · rw [hs2_W12 i hw]; exact (htgt2_lens i hw).2
    · rw [hs2_other i hw]; exact hs1_full i hi
  -- Verify multiset conservation for Call 3!
  have hcall3Q_ms : Multiset.ofList (call3Q.flatMap (fun p => (s2 p.1).drop (D - p.2.length))) =
      Multiset.ofList (call3Q.flatMap Prod.snd) := by
    -- LHS = Multiset(W2.flatMap s2) + Multiset(Q1_rem.flatMap (fun i => (s2 i).drop (D - (tgt i).length)))
    -- Note on Q1_rem: s2 = s1 (since Q1_rem disjoint from W12!), and in s1, Q1_rem holds slices1.drop W2.length = remQ1.toList.drop (K*D - X.card)!
    -- On W2: s2 holds W2_new_flat = Y + remQ1.toList.take (K*D - X.card)!
    -- Sum = Y + remQ1 = (botW2 + S_Q) - X + Y = botW2 + T_Q = RHS!
    have hlhs_W2 : (W2.map (fun i => (i, (s i).take (D - (tgt i).length) ++ tgt i))).flatMap
        (fun p => (s2 p.1).drop (D - p.2.length)) = W2.flatMap s2 := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro i hi
      have hlen_i : ((s i).take (D - (tgt i).length) ++ tgt i).length = D := by
        simp only [List.length_append, List.length_take]
        rw [hfull i ((hall_mem i).mp (by rw [hall_eq]; simp [hi]))]
        have := htgt_le i; omega
      rw [hlen_i, Nat.sub_self, List.drop_zero]
    have hlhs_rem : (Q1_rem.map (fun i => (i, tgt i))).flatMap
        (fun p => (s2 p.1).drop (D - p.2.length)) = remQ1.toList.drop (K * D - X.card) := by
      rw [List.flatMap_map]
      have hmap : Q1_rem.map (fun i => (s2 i).drop (D - (tgt i).length)) = slices1.drop W2.length := by
        apply List.ext_getElem (by simp [hsl1_len, Q1_list])
        intro k hk1 hk2
        have hk : k < Q1_rem.length := by simpa using hk1
        have hmem_r : Q1_rem[k]'hk ∈ Q1_rem := List.getElem_mem hk
        have hnot_W12 : Q1_rem[k]'hk ∉ W12 := by
          intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hW1_disj_Q1 _ h1 (by simp only [Q1_rem, List.mem_append, List.mem_singleton] at hmem_r ⊢; tauto)
          · exact hW2_disj_w2R _ h2 hmem_r
        simp only [List.getElem_map, List.getElem_drop]
        rw [hs2_other _ hnot_W12]
        have hk_q : W2.length + k < call1Q.length := by simp [call1Q, hsl1_len, hQ1_list_len]; omega
        have hp_mem : call1Q[W2.length + k]'hk_q ∈ call1Q := List.getElem_mem hk_q
        have hres := hs1_q1 (call1Q[W2.length + k]'hk_q) hp_mem
        have hfst_k : (call1Q[W2.length + k]'hk_q).1 = Q1_rem[k]'hk := by
          simp [call1Q, Q1_list, List.getElem_append_right (Nat.le_add_right _ _)]
        have hsnd_k : (call1Q[W2.length + k]'hk_q).2 = slices1[W2.length + k]'(by omega) := by simp [call1Q]
        have hlen_k : (slices1[W2.length + k]'(by omega)).length = (tgt (Q1_rem[k]'hk)).length := by
          have hi_l : W2.length + k < lensQ1.length := by rw [hlensQ1_len]; omega
          rw [sliceList_getElem_length lensQ1 bigList1 hlen_big1 (W2.length + k) hi_l]
          simp [lensQ1, List.getElem_append_right (show (W2.map (fun _ => D)).length ≤ W2.length + k by simp)]
        rw [hfst_k, hsnd_k] at hres
        rw [hres]
        have hne_e : Q1_rem[k]'hk ≠ e :=
          (hall_mem _).mp (by rw [hall_eq]; simp only [Q1_rem, List.mem_append, List.mem_singleton] at hmem_r ⊢; tauto)
        have htake_len : ((s (Q1_rem[k]'hk)).take (D - (slices1[W2.length + k]'(by omega)).length)).length =
            D - (tgt (Q1_rem[k]'hk)).length := by
          rw [hlen_k, List.length_take, hfull _ hne_e]; have := htgt_le (Q1_rem[k]'hk); omega
        rw [List.drop_append_of_le_length (le_of_eq htake_len.symm)]
        simp [htake_len]
      rw [list_flatMap_eq_flatten_map, hmap]
      have hfl_sl : (slices1.take W2.length).flatten ++ (slices1.drop W2.length).flatten = bigList1 := by
        rw [← List.flatten_append, List.take_append_drop]
        exact sliceList_flatten lensQ1 bigList1 hlen_big1
      have htk_fl : (slices1.take W2.length).flatten = bigList1.take (K * D) := by
        have hmap_W2 : W2.map s1 = slices1.take W2.length := by
          apply List.ext_getElem (by simp [hsl1_len, Q1_list])
          intro k hk1 hk2
          have hk : k < W2.length := by simpa using hk1
          have hk_q : k < call1Q.length := by simp [call1Q, hsl1_len, hQ1_list_len]; omega
          have hres := hs1_q1 (call1Q[k]'hk_q) (List.getElem_mem hk_q)
          have hfst_k : (call1Q[k]'hk_q).1 = W2[k]'hk := by
            simp [call1Q, Q1_list, List.getElem_append_left hk]
          have hsnd_k : (call1Q[k]'hk_q).2 = slices1[k]'(by omega) := by simp [call1Q]
          have hlen_k : (slices1[k]'(by omega)).length = D := by
            have hi_l : k < lensQ1.length := by rw [hlensQ1_len]; omega
            rw [sliceList_getElem_length lensQ1 bigList1 hlen_big1 k hi_l]
            dsimp [lensQ1]; rw [List.getElem_append_left (by simp; exact hk)]; simp
          simp only [List.getElem_map, List.getElem_take]
          rw [hfst_k, hsnd_k, hlen_k, Nat.sub_self, List.take_zero, List.nil_append] at hres
          exact hres
        rw [← hmap_W2, ← list_flatMap_eq_flatten_map, hs1_W2_flat]
      have hdrop_eq : (slices1.drop W2.length).flatten = bigList1.drop (K * D) := by
        have h1 : bigList1.take (K * D) ++ (slices1.drop W2.length).flatten =
            bigList1.take (K * D) ++ bigList1.drop (K * D) := by
          rw [List.take_append_drop, ← htk_fl, hfl_sl]
        exact List.append_cancel_left h1
      rw [hdrop_eq]
      simp only [bigList1, List.drop_append, Multiset.length_toList]
      rw [List.drop_of_length_le (by simp [hX_card_le])]
      simp
    have hW2_s2 : Multiset.ofList (W2.flatMap s2) = Y + Multiset.ofList (remQ1.toList.take (K * D - X.card)) := by
      have hcongr : W2.flatMap s2 = W2.flatMap tgt2 :=
        List.flatMap_congr (fun i hi => hs2_W12 i (List.mem_append_right _ hi))
      rw [hcongr]
      have hmap : W2.map tgt2 = W2_new_slices := by
        apply List.ext_getElem (by simp [hW2_ns_len])
        intro k hk1 hk2
        have hk : k < W2.length := by simpa using hk1
        have hmem : W2[k]'hk ∈ W2 := List.getElem_mem hk
        have hnot1 : W2[k]'hk ∉ W1 := fun h => hW1_disj_Q1 _ h (by simp [hmem])
        simp only [List.getElem_map, tgt2, hnot1, ↓reduceIte, hmem, ↓reduceDIte,
          List.Nodup.idxOf_getElem hW2_nod k hk]
      rw [list_flatMap_eq_flatten_map, hmap, sliceList_flatten _ _ hW2_new_len]
      simp [W2_new_flat, ← Multiset.coe_add]
    have hrhs_eq : Multiset.ofList (call3Q.flatMap Prod.snd) = botW2 + T_Q := by
      simp only [call3Q, List.flatMap_append, List.flatMap_map, Function.comp_def, ← Multiset.coe_add]
      have hW2_rhs : Multiset.ofList (W2.flatMap (fun i => (s i).take (D - (tgt i).length) ++ tgt i)) =
          botW2 + Multiset.ofList (W2.flatMap tgt) := by
        have haux : ∀ L : List (Fin (n + 1)),
            Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length) ++ tgt i)) =
              Multiset.ofList (L.flatMap (fun i => (s i).take (D - (tgt i).length))) +
              Multiset.ofList (L.flatMap tgt) := by
          intro L
          induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons]
            rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ihtl]
            abel
        exact haux W2
      have hTQ_split : T_Q = Multiset.ofList (W2.flatMap tgt) + Multiset.ofList (Q1_rem.flatMap tgt) := by
        simp [T_Q, Q1, Q1_rem, List.flatMap_append, ← Multiset.coe_add]
      rw [hW2_rhs, hTQ_split]; abel
    rw [hrhs_eq]
    simp only [call3Q, List.flatMap_append, ← Multiset.coe_add]
    rw [hlhs_W2, hlhs_rem, hW2_s2]
    have hrem_combine : Multiset.ofList (remQ1.toList.take (K * D - X.card)) +
        Multiset.ofList (remQ1.toList.drop (K * D - X.card)) = remQ1 := by
      show (remQ1.toList.take (K * D - X.card) : Multiset _) + (remQ1.toList.drop (K * D - X.card) : Multiset _) = remQ1
      rw [Multiset.coe_add, List.take_append_drop, Multiset.coe_toList]
    -- Show Y + remQ1 = botW2 + T_Q
    have hfinal_ms : Y + remQ1 = botW2 + T_Q := by
      apply add_right_cancel (b := X)
      calc Y + remQ1 + X = Y + (X + remQ1) := by abel
        _ = Y + (botW2 + S_Q) := by rw [hpool_eq]
        _ = botW2 + (Y + S_Q) := by abel
        _ = botW2 + (T_Q + X) := by
          congr 1
          apply add_left_cancel (a := T_W)
          calc T_W + (Y + S_Q) = (T_W + Y) + S_Q := by abel
            _ = (S_W + X) + S_Q := by rw [hXY_eq]
            _ = (S_W + S_Q) + X := by abel
            _ = (T_W + T_Q) + X := by rw [hms_tot]
            _ = T_W + (T_Q + X) := by abel
        _ = botW2 + T_Q + X := by abel
    calc Y + Multiset.ofList (remQ1.toList.take (K * D - X.card)) +
          Multiset.ofList (remQ1.toList.drop (K * D - X.card))
        = Y + (Multiset.ofList (remQ1.toList.take (K * D - X.card)) +
            Multiset.ofList (remQ1.toList.drop (K * D - X.card))) := by abel
      _ = Y + remQ1 := by rw [hrem_combine]
      _ = botW2 + T_Q := hfinal_ms
  have hc3_cap : 2 * (chunkVol call3Q / D) + 1 ≤ carriers1.length := by
    rw [hc1_len]
    have : chunkVol call3Q / D ≤ 2 * K := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hcall3Q_vol)
    omega
  obtain ⟨s3, hr3, hs3_e, hs3_q3, hs3_other⟩ :=
    pack_and_route_disjoint (e := e) (w := w1) call3Q carriers1 hs2_e hs2_full
      (by rw [hcall3Q_fst, hQ1_list_eq]; exact hQ1_nod)
      (by rw [hcall3Q_fst, hQ1_list_eq]; intro hm; exact (hall_mem e).mp (by rw [hall_eq']; exact List.mem_append_right _ hm) rfl)
      hcall3Q_le hc1_nod
      (fun hm => (hall_mem e).mp (List.mem_of_mem_take (List.mem_of_mem_take hm)) rfl)
      (fun c hc hm => hW1_disj_Q1 c (List.mem_of_mem_take hc) (by change _ ∈ Q1; rw [← hQ1_list_eq]; rw [hcall3Q_fst] at hm; exact hm))
      ((hall_mem w1).mp (List.mem_of_mem_take hw1_mem))
      hw1_not_c1
      (fun hm => hW1_disj_Q1 w1 hw1_mem (by change _ ∈ Q1; rw [← hQ1_list_eq]; rw [hcall3Q_fst] at hm; exact hm))
      hc3_cap hcall3Q_ms
  -- Show s3 equals the exact target configuration!
  have hs3_eq : s3 = fun i => if i = e then [] else (s i).take (D - (tgt i).length) ++ tgt i := by
    funext i
    by_cases hie : i = e
    · subst hie; simp [hs3_e]
    · simp only [hie, ↓reduceIte]
      have hi_all : i ∈ allNonE := (hall_mem i).mpr hie
      rw [hall_eq'] at hi_all
      rcases List.mem_append.mp hi_all with hiW1 | hiQ1
      · have hi_not_c3 : i ∉ call3Q.map Prod.fst := by
          rw [hcall3Q_fst, hQ1_list_eq]; exact hW1_disj_Q1 i hiW1
        rw [hs3_other i hie hi_not_c3, hs2_W12 i (List.mem_append_left _ hiW1)]
        simp [tgt2, hiW1]
      · rw [← hQ1_list_eq] at hiQ1
        rcases List.mem_append.mp hiQ1 with hiW2 | hiRem
        · have hp := hs3_q3 (i, (s i).take (D - (tgt i).length) ++ tgt i)
            (List.mem_append_left _ (List.mem_map.mpr ⟨i, hiW2, rfl⟩))
          have hlen_i : ((s i).take (D - (tgt i).length) ++ tgt i).length = D := by
            simp only [List.length_append, List.length_take, hfull i hie]
            have := htgt_le i; omega
          dsimp [D] at hp hlen_i; simpa [hlen_i] using hp
        · have hp := hs3_q3 (i, tgt i) (List.mem_append_right _ (List.mem_map.mpr ⟨i, hiRem, rfl⟩))
          -- Need (s2 i).take (D - (tgt i).length) = (s i).take (D - (tgt i).length)
          have hnot_W12 : i ∉ W12 := by
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hW1_disj_Q1 i h1 (by change i ∈ Q1; rw [← hQ1_list_eq]; exact List.mem_append_right _ hiRem)
            · exact hW2_disj_w2R i h2 hiRem
          rw [hs2_other i hnot_W12] at hp
          -- In s1, i is in Q1_rem, so its bottom (D - (tgt i).length) was preserved from s!
          obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hiRem
          have hk_q : W2.length + k < call1Q.length := by simp [call1Q, hsl1_len, hQ1_list_len]; omega
          have h1res := hs1_q1 (call1Q[W2.length + k]'hk_q) (List.getElem_mem hk_q)
          have hfst_k : (call1Q[W2.length + k]'hk_q).1 = i := by
            simp [call1Q, Q1_list, List.getElem_append_right (Nat.le_add_right _ _), hik]
          have hlen_k : (call1Q[W2.length + k]'hk_q).2.length = (tgt i).length := by
            have hi_l : W2.length + k < lensQ1.length := by rw [hlensQ1_len]; omega
            simp only [call1Q, List.getElem_zip]
            rw [sliceList_getElem_length lensQ1 bigList1 hlen_big1 (W2.length + k) hi_l]
            dsimp [lensQ1]; rw [List.getElem_append_right (by simp)]; simp [hik]
          rw [hfst_k] at h1res
          rw [h1res, hlen_k] at hp
          have htk_len : ((s i).take (D - (tgt i).length)).length = D - (tgt i).length := by
            rw [List.length_take, hfull i hie]; have := htgt_le i; omega
          rw [List.take_append_of_le_length (le_of_eq htk_len.symm)] at hp
          simpa [htk_len, List.take_take] using hp
  rw [← hs3_eq]
  have htot := reachLe_trans (reachLe_trans hr1 hr2) hr3
  refine reachLe_mono ?_ htot
  have hc1_div : chunkVol call1Q / D ≤ 2 * K :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact hcall1Q_vol)
  have hc3_div : chunkVol call3Q / D ≤ 2 * K :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact hcall3Q_vol)
  have hW12_le_D : W12.length ≤ D := by omega
  have hbl_W12 : bitLen W12.length ≤ bitLen D := by
    unfold bitLen; exact Nat.add_le_add_right (Nat.log_mono_right hW12_le_D) 1
  have hb1 : 19 * (2 * (chunkVol call1Q / D) + 1) * D * bitLen D ≤ 19 * (4 * K + 1) * D * bitLen D := by
    have h1 : 2 * (chunkVol call1Q / D) + 1 ≤ 4 * K + 1 := by omega
    gcongr
  have hb3 : 19 * (2 * (chunkVol call3Q / D) + 1) * D * bitLen D ≤ 19 * (4 * K + 1) * D * bitLen D := by
    have h3 : 2 * (chunkVol call3Q / D) + 1 ≤ 4 * K + 1 := by omega
    gcongr
  have hb2 : (11 * bitLen W12.length + 4 * bitLen D) * W12.length * D ≤ 15 * (5 * K + 2) * D * bitLen D := by
    rw [hW12_len]
    have hcoef : 11 * bitLen (5 * K + 2) + 4 * bitLen D ≤ 15 * bitLen D := by
      have : bitLen (5 * K + 2) ≤ bitLen D := by rw [← hW12_len]; exact hbl_W12
      omega
    calc (11 * bitLen (5 * K + 2) + 4 * bitLen D) * (5 * K + 2) * D
        ≤ (15 * bitLen D) * (5 * K + 2) * D := by gcongr
      _ = 15 * (5 * K + 2) * D * bitLen D := by ring
  have hcomb : 19 * (4 * K + 1) * D * bitLen D + 15 * (5 * K + 2) * D * bitLen D +
      19 * (4 * K + 1) * D * bitLen D = (227 * K + 68) * D * bitLen D := by ring
  have h300 : 227 * K + 68 ≤ 300 * K := by omega
  calc 19 * (2 * (chunkVol call1Q / D) + 1) * D * bitLen D +
        (11 * bitLen W12.length + 4 * bitLen D) * W12.length * D +
        19 * (2 * (chunkVol call3Q / D) + 1) * D * bitLen D
      ≤ 19 * (4 * K + 1) * D * bitLen D + 15 * (5 * K + 2) * D * bitLen D +
        19 * (4 * K + 1) * D * bitLen D := by omega
    _ = (227 * K + 68) * D * bitLen D := hcomb
    _ ≤ (300 * K) * D * bitLen D := by gcongr

-- Convenience corollary: global multiset conservation implies top-slice multiset conservation!
lemma move_preserves_multiset {n : ℕ} {s t : Config n} (h : Move n s t) :
    Finset.univ.sum (fun i => Multiset.ofList (t i)) =
    Finset.univ.sum (fun i => Multiset.ofList (s i)) := by
  obtain ⟨i, j, hij, hne, _, rfl⟩ := h
  have hsi : s i = (s i).dropLast ++ [(s i).getLast!] := by
    have hgl : ∀ L : List (Fin (n + 1)), L ≠ [] → L = L.dropLast ++ [L.getLast!] := by
      intro L hL
      induction L with
      | nil => exact absurd rfl hL
      | cons a tl ihtl =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hne' : b :: tl' ≠ [] := List.cons_ne_nil _ _
          have hrec := ihtl hne'
          simp only [List.dropLast_cons_of_ne_nil hne', List.cons_append]
          have hgl_cons : (a :: b :: tl').getLast! = (b :: tl').getLast! := by
            simp [List.getLast!]
          rw [hgl_cons, ← hrec]
    exact hgl (s i) hne
  have hsum_upd : ∀ (f : Fin (n + 1) → Multiset (Fin (n + 1))) (a : Fin (n + 1)) (v : Multiset (Fin (n + 1))),
      Finset.univ.sum (Function.update f a v) + f a = Finset.univ.sum f + v := by
    intro f a v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ f (Finset.mem_univ a)]
    simp only [Function.update_self]
    have hcongr : (Finset.univ.erase a).sum (Function.update f a v) = (Finset.univ.erase a).sum f :=
      Finset.sum_congr rfl (fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
    rw [hcongr]; abel
  set s1 := Function.update s i (s i).dropLast
  have h1 : Finset.univ.sum (fun k => Multiset.ofList (Function.update s1 j (s1 j ++ [(s i).getLast!]) k)) +
      Multiset.ofList (s1 j) =
      Finset.univ.sum (fun k => Multiset.ofList (s1 k)) + Multiset.ofList (s1 j ++ [(s i).getLast!]) := by
    have := hsum_upd (fun k => Multiset.ofList (s1 k)) j (Multiset.ofList (s1 j ++ [(s i).getLast!]))
    convert this using 2
    · apply Finset.sum_congr rfl; intro k _; by_cases hkj : k = j <;> simp [hkj]
  have h2 : Finset.univ.sum (fun k => Multiset.ofList (s1 k)) + Multiset.ofList (s i) =
      Finset.univ.sum (fun k => Multiset.ofList (s k)) + Multiset.ofList (s i).dropLast := by
    have := hsum_upd (fun k => Multiset.ofList (s k)) i (Multiset.ofList (s i).dropLast)
    convert this using 2
    · apply Finset.sum_congr rfl; intro k _; by_cases hki : k = i <;> simp [s1, hki]
  have hs1j : s1 j = s j := by simp [s1, hij.symm]
  have hsplit : Multiset.ofList (s i) = Multiset.ofList (s i).dropLast + Multiset.ofList [(s i).getLast!] := by
    conv_lhs => rw [hsi]
    simp [← Multiset.coe_add]
  have hsplit2 : Multiset.ofList (s1 j ++ [(s i).getLast!]) =
      Multiset.ofList (s1 j) + Multiset.ofList [(s i).getLast!] := by simp [← Multiset.coe_add]
  have hfunc : (fun k => Multiset.ofList (Function.update (Function.update s i (s i).dropLast) j (s j ++ [(s i).getLast!]) k)) =
      (fun k => Multiset.ofList (Function.update s1 j (s1 j ++ [(s i).getLast!]) k)) := by
    funext k; simp [s1, hs1j]
  rw [hfunc]
  apply add_right_cancel (b := Multiset.ofList (s1 j) + Multiset.ofList (s i))
  calc Finset.univ.sum (fun k => Multiset.ofList (Function.update s1 j (s1 j ++ [(s i).getLast!]) k)) +
        (Multiset.ofList (s1 j) + Multiset.ofList (s i))
      = (Finset.univ.sum (fun k => Multiset.ofList (Function.update s1 j (s1 j ++ [(s i).getLast!]) k)) +
          Multiset.ofList (s1 j)) + Multiset.ofList (s i) := by abel
    _ = (Finset.univ.sum (fun k => Multiset.ofList (s1 k)) + Multiset.ofList (s1 j ++ [(s i).getLast!])) +
          Multiset.ofList (s i) := by rw [h1]
    _ = (Finset.univ.sum (fun k => Multiset.ofList (s1 k)) + Multiset.ofList (s i)) +
          Multiset.ofList (s1 j) + Multiset.ofList [(s i).getLast!] := by rw [hsplit2]; abel
    _ = (Finset.univ.sum (fun k => Multiset.ofList (s k)) + Multiset.ofList (s i).dropLast) +
          Multiset.ofList (s1 j) + Multiset.ofList [(s i).getLast!] := by rw [h2]
    _ = Finset.univ.sum (fun k => Multiset.ofList (s k)) +
          (Multiset.ofList (s1 j) + (Multiset.ofList (s i).dropLast + Multiset.ofList [(s i).getLast!])) := by abel
    _ = Finset.univ.sum (fun k => Multiset.ofList (s k)) +
          (Multiset.ofList (s1 j) + Multiset.ofList (s i)) := by rw [← hsplit]

lemma reachLe_preserves_multiset {n k : ℕ} {s t : Config n} (h : ReachLe n k s t) :
    Finset.univ.sum (fun i => Multiset.ofList (t i)) =
    Finset.univ.sum (fun i => Multiset.ofList (s i)) := by
  obtain ⟨m, hm, hr⟩ := h
  clear hm
  induction m generalizing s with
  | zero => change s = t at hr; subst hr; rfl
  | succ m' ih =>
    obtain ⟨u, hmv, hrest⟩ := hr
    rw [ih hrest, move_preserves_multiset hmv]

lemma top_slice_perm_of_global {n : ℕ} {s t : Config n} {e : Fin (n + 1)}
    (he_s : s e = []) (he_t : t e = [])
    (hfull_s : ∀ i, i ≠ e → (s i).length = n + 1)
    (hfull_t : ∀ i, i ≠ e → (t i).length = n + 1)
    (hglob : Finset.univ.sum (fun i => Multiset.ofList (s i)) =
             Finset.univ.sum (fun i => Multiset.ofList (t i)))
    (len : Fin (n + 1) → ℕ) (hlen_le : ∀ i, len i ≤ n + 1)
    (hbot : ∀ i, i ≠ e → (s i).take (n + 1 - len i) = (t i).take (n + 1 - len i))
    (V : ℕ) (hV : (Finset.univ.erase e).sum len ≤ V)
    (hroom : 5 * (V / (n + 1) + 1) + 3 ≤ n) :
    ReachLe n (300 * (V / (n + 1) + 1) * (n + 1) * bitLen (n + 1)) s t := by
  let tgt : Fin (n + 1) → List (Fin (n + 1)) := fun i =>
    if i = e then [] else (t i).drop (n + 1 - len i)
  have htgt_len : ∀ i, i ≠ e → (tgt i).length = len i := by
    intro i hi
    simp only [tgt, hi, ↓reduceIte, List.length_drop, hfull_t i hi]
    have := hlen_le i; omega
  have htgt_le : ∀ i, (tgt i).length ≤ n + 1 := by
    intro i
    by_cases hi : i = e
    · subst hi; simp [tgt]
    · rw [htgt_len i hi]; exact hlen_le i
  have hperm : (Finset.univ.erase e).sum (fun i =>
      Multiset.ofList ((s i).drop (n + 1 - (tgt i).length))) =
    (Finset.univ.erase e).sum (fun i => Multiset.ofList (tgt i)) := by
    have hsplit : ∀ (cfg : Config n), cfg e = [] →
        Finset.univ.sum (fun i => Multiset.ofList (cfg i)) =
          (Finset.univ.erase e).sum (fun i => Multiset.ofList ((cfg i).take (n + 1 - len i))) +
          (Finset.univ.erase e).sum (fun i => Multiset.ofList ((cfg i).drop (n + 1 - len i))) := by
      intro cfg hce
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), hce]
      simp only [Multiset.coe_nil, zero_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Multiset.coe_add, List.take_append_drop]
    have hs_sp := hsplit s he_s
    have ht_sp := hsplit t he_t
    rw [hs_sp, ht_sp] at hglob
    have hbot_sum : (Finset.univ.erase e).sum (fun i => Multiset.ofList ((s i).take (n + 1 - len i))) =
        (Finset.univ.erase e).sum (fun i => Multiset.ofList ((t i).take (n + 1 - len i))) :=
      Finset.sum_congr rfl (fun i hi => by rw [hbot i (Finset.ne_of_mem_erase hi)])
    rw [hbot_sum] at hglob
    have hdrop_eq := add_left_cancel hglob
    refine Eq.trans ?_ (hdrop_eq.trans ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [htgt_len i (Finset.ne_of_mem_erase hi)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [tgt, Finset.ne_of_mem_erase hi]
  have hV' : (Finset.univ.erase e).sum (fun i => (tgt i).length) ≤ V := by
    refine le_trans ?_ hV
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    exact htgt_len i (Finset.ne_of_mem_erase hi)
  have hres := top_slice_perm he_s hfull_s tgt (by simp [tgt]) htgt_le hperm V hV' hroom
  convert hres using 1
  funext i
  by_cases hi : i = e
  · subst hi; simp [he_t]
  · simp only [hi, ↓reduceIte]
    rw [htgt_len i hi, hbot i hi]
    simp [tgt, hi, List.take_append_drop]

-- ============================================================================
-- Section 5: Index embeddings, (p_i, r_i) bijection, and Section III preparation
-- ============================================================================

def h2Core {b h : ℕ} (hb : 1 ≤ b) (j : Fin (b * b)) : Fin (b * b - 1 + h * b + 1) :=
  ⟨j.val, by have : 1 ≤ b * b := Nat.mul_pos hb hb; omega⟩

def h2Aux {b h : ℕ} (hb : 1 ≤ b) (i : Fin (h * b)) : Fin (b * b - 1 + h * b + 1) :=
  ⟨b * b + i.val, by have : 1 ≤ b * b := Nat.mul_pos hb hb; omega⟩

def h2LowCol {b h : ℕ} (hb : 1 ≤ b) (c : Fin (h * b)) : Fin (b * b - 1 + h * b + 1) :=
  ⟨c.val, by have : 1 ≤ b * b := Nat.mul_pos hb hb; omega⟩

def h2HighCol {b h : ℕ} (hb : 1 ≤ b) (c : Fin (b * b)) : Fin (b * b - 1 + h * b + 1) :=
  ⟨h * b + c.val, by have : 1 ≤ b * b := Nat.mul_pos hb hb; omega⟩

lemma h2Core_inj {b h : ℕ} (hb : 1 ≤ b) : Function.Injective (h2Core (h := h) hb) := by
  intro i j hij; ext; have := congrArg Fin.val hij; exact this

lemma h2Aux_inj {b h : ℕ} (hb : 1 ≤ b) : Function.Injective (h2Aux (h := h) hb) := by
  intro i j hij; ext; have := congrArg Fin.val hij; dsimp [h2Aux] at this; omega

lemma h2Core_ne_aux {b h : ℕ} (hb : 1 ≤ b) (j : Fin (b * b)) (i : Fin (h * b)) :
    h2Core hb j ≠ h2Aux hb i := by
  intro hij; have := congrArg Fin.val hij; dsimp [h2Core, h2Aux] at this; omega

lemma h2LowCol_inj {b h : ℕ} (hb : 1 ≤ b) : Function.Injective (h2LowCol (h := h) hb) := by
  intro i j hij; ext; have := congrArg Fin.val hij; exact this

lemma h2HighCol_inj {b h : ℕ} (hb : 1 ≤ b) : Function.Injective (h2HighCol (h := h) hb) := by
  intro i j hij; ext; have := congrArg Fin.val hij; dsimp [h2HighCol] at this; omega

lemma h2LowCol_ne_highCol {b h : ℕ} (hb : 1 ≤ b) (c : Fin (h * b)) (d : Fin (b * b)) :
    h2LowCol hb c ≠ h2HighCol hb d := by
  intro hcd; have := congrArg Fin.val hcd; dsimp [h2LowCol, h2HighCol] at this; omega

def lowGroup {b h : ℕ} (hb : 1 ≤ b) (r : Fin h) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange b).map (fun t =>
    h2LowCol hb ⟨r.val * b + t.val, by
      have hr : r.val + 1 ≤ h := r.isLt
      have hmul : (r.val + 1) * b ≤ h * b := Nat.mul_le_mul_right b hr
      have : (r.val + 1) * b = r.val * b + b := by ring
      omega⟩)

lemma lowGroup_length {b h : ℕ} (hb : 1 ≤ b) (r : Fin h) :
    (lowGroup hb r).length = b := by
  simp [lowGroup]

def lowListH2 {b h : ℕ} (hb : 1 ≤ b) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (h * b)).map (h2LowCol hb)

lemma lowListH2_length {b h : ℕ} (hb : 1 ≤ b) :
    (lowListH2 (h := h) hb).length = h * b := by
  simp [lowListH2]

lemma lowListH2_eq_flatMap {b h : ℕ} (hb : 1 ≤ b) :
    lowListH2 (h := h) hb = (List.finRange h).flatMap (lowGroup hb) := by
  have hlen : ((List.finRange h).flatMap (lowGroup hb)).length = h * b := by
    rw [List.length_flatMap]
    have : (List.finRange h).map (fun r => (lowGroup hb r).length) = (List.finRange h).map (fun _ => b) :=
      List.map_congr_left (fun r _ => lowGroup_length hb r)
    rw [this]; simp
  apply List.ext_getElem (by rw [lowListH2_length, hlen])
  intro idx h1 h2
  rw [lowListH2_length] at h1
  -- Show both sides have Fin.val = idx!
  have hfl_get : ∀ (m : ℕ) (hm : m ≤ h) (k : ℕ) (hk : k < m * b),
      (((List.finRange h).take m).flatMap (lowGroup hb))[k]'(by
        rw [List.length_flatMap]
        have : ((List.finRange h).take m).map (fun r => (lowGroup hb r).length) =
            ((List.finRange h).take m).map (fun _ => b) :=
          List.map_congr_left (fun r _ => lowGroup_length hb r)
        rw [this]; simp [hm]; omega) =
      h2LowCol hb ⟨k, by have := Nat.mul_le_mul_right b hm; omega⟩ := by
    intro m
    induction m with
    | zero => intro _ k hk; simp at hk
    | succ m' ihm =>
      intro hm k hk
      have htk : (List.finRange h).take (m' + 1) = (List.finRange h).take m' ++ [⟨m', by omega⟩] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        by_cases him : i < m'
        · simp [List.getElem_append_left, him, show m' ≤ h by omega]
        · have hieq : i = m' := by simp at hi1; omega
          subst i
          simp [List.getElem_append_right, show m' ≤ h by omega]
      have hlen_prev : (((List.finRange h).take m').flatMap (lowGroup hb)).length = m' * b := by
        rw [List.length_flatMap]
        have : ((List.finRange h).take m').map (fun r => (lowGroup hb r).length) =
            ((List.finRange h).take m').map (fun _ => b) :=
          List.map_congr_left (fun r _ => lowGroup_length hb r)
        rw [this]; simp [show m' ≤ h by omega]
      have hsplit : ((List.finRange h).take (m' + 1)).flatMap (lowGroup hb) =
          ((List.finRange h).take m').flatMap (lowGroup hb) ++ lowGroup hb ⟨m', by omega⟩ := by
        rw [htk, List.flatMap_append, List.flatMap_singleton]
      by_cases hkm : k < m' * b
      · have heq := ihm (by omega) k hkm
        trans (((List.finRange h).take m').flatMap (lowGroup hb) ++ lowGroup hb ⟨m', by omega⟩)[k]'(by
          rw [List.length_append, hlen_prev]; omega)
        · congr 1
        · rw [List.getElem_append_left (by rw [hlen_prev]; exact hkm)]
          exact heq
      · trans (((List.finRange h).take m').flatMap (lowGroup hb) ++ lowGroup hb ⟨m', by omega⟩)[k]'(by
          rw [List.length_append, hlen_prev, lowGroup_length]
          have : (m' + 1) * b = m' * b + b := by ring
          omega)
        · congr 1
        · rw [List.getElem_append_right (by rw [hlen_prev]; omega)]
          simp only [hlen_prev, lowGroup, List.getElem_map, List.getElem_finRange]
          ext; dsimp [h2LowCol]; omega
  have htake_all : (List.finRange h).take h = List.finRange h := by simp
  have hres := hfl_get h le_rfl idx h1
  simp only [htake_all] at hres
  rw [hres]
  simp [lowListH2]

lemma finRange_eq_low_append_high_h2 {b h : ℕ} (hb : 1 ≤ b) :
    List.finRange (b * b - 1 + h * b + 1) =
      lowListH2 hb ++ (List.finRange (b * b)).map (h2HighCol hb) := by
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb hb
  apply List.ext_getElem (by simp [lowListH2]; omega)
  intro idx h1 h2
  by_cases hlt : idx < h * b
  · rw [List.getElem_append_left (by rw [lowListH2_length]; exact hlt)]
    simp [lowListH2, h2LowCol]
  · rw [List.getElem_append_right (by rw [lowListH2_length]; omega)]
    simp only [lowListH2_length, List.getElem_map, List.getElem_finRange]
    ext; dsimp [h2HighCol]; omega

-- ============================================================================
-- The (p_i, r_i) bijection for i < h * b
-- ============================================================================

def pOf (b h : ℕ) (i : ℕ) : ℕ :=
  let u := h - 1
  let g := Nat.gcd b u
  let lam := i / b
  let t := i % b
  if lam < u then (t + lam / (u / g)) % b else t

def rOf (b h : ℕ) (i : ℕ) : ℕ :=
  let u := h - 1
  if i < u * b then i % u else u

lemma pOf_lt {b h : ℕ} (hb : 1 ≤ b) (i : ℕ) : pOf b h i < b := by
  dsimp only [pOf]
  split_ifs <;> exact Nat.mod_lt _ hb

lemma rOf_lt {b h : ℕ} (hh : 2 ≤ h) (i : ℕ) : rOf b h i < h := by
  dsimp only [rOf]
  split_ifs
  · have : 0 < h - 1 := by omega
    have := Nat.mod_lt i this
    omega
  · omega

lemma aux_pair_inj {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) :
    Function.Injective (fun i : Fin (h * b) =>
      ((⟨pOf b h i.val, pOf_lt hb i.val⟩ : Fin b), (⟨rOf b h i.val, rOf_lt hh i.val⟩ : Fin h))) := by
  intro i1 i2 heq
  have hp : pOf b h i1.val = pOf b h i2.val := congrArg (fun x => x.1.val) heq
  have hr : rOf b h i1.val = rOf b h i2.val := congrArg (fun x => x.2.val) heq
  let u := h - 1
  have hu_pos : 0 < u := by omega
  let g := Nat.gcd b u
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hu_pos
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b u
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_right b u
  have hug_pos : 0 < u / g := Nat.div_pos (Nat.le_of_dvd hu_pos hg_dvd_u) hg_pos
  have hb_mul : g * (b / g) = b := Nat.mul_div_cancel' hg_dvd_b
  have hu_mul : g * (u / g) = u := Nat.mul_div_cancel' hg_dvd_u
  by_cases h1 : i1.val < u * b
  · by_cases h2 : i2.val < u * b
    · -- Both regular: lam1 < u and lam2 < u
      have hlam1 : i1.val / b < u := (Nat.div_lt_iff_lt_mul hb).mpr h1
      have hlam2 : i2.val / b < u := (Nat.div_lt_iff_lt_mul hb).mpr h2
      have hrmod : i1.val % u = i2.val % u := by simpa [rOf, u, h1, h2] using hr
      have hpmod : (i1.val % b + (i1.val / b) / (u / g)) % b =
                   (i2.val % b + (i2.val / b) / (u / g)) % b := by
        simpa [pOf, u, g, hlam1, hlam2] using hp
      -- Step 1: t1 ≡ t2 (mod g)
      have htg : (i1.val % b) % g = (i2.val % b) % g := by
        have h1g : (i1.val % b) % g = i1.val % g := Nat.mod_mod_of_dvd i1.val hg_dvd_b
        have h2g : (i2.val % b) % g = i2.val % g := Nat.mod_mod_of_dvd i2.val hg_dvd_b
        have h1u : (i1.val % u) % g = i1.val % g := Nat.mod_mod_of_dvd i1.val hg_dvd_u
        have h2u : (i2.val % u) % g = i2.val % g := Nat.mod_mod_of_dvd i2.val hg_dvd_u
        rw [h1g, h2g, ← h1u, ← h2u, hrmod]
      -- Step 2: q1 = q2 where q_k = (i_k / b) / (u / g) < g
      let q1 := (i1.val / b) / (u / g)
      let q2 := (i2.val / b) / (u / g)
      have hq1_lt : q1 < g := by
        apply (Nat.div_lt_iff_lt_mul hug_pos).mpr
        have : g * (u / g) = u := hu_mul
        omega
      have hq2_lt : q2 < g := by
        apply (Nat.div_lt_iff_lt_mul hug_pos).mpr
        have : g * (u / g) = u := hu_mul
        omega
      have hsumg : (i1.val % b + q1) % g = (i2.val % b + q2) % g := by
        have hm1 := Nat.mod_mod_of_dvd (i1.val % b + q1) hg_dvd_b
        have hm2 := Nat.mod_mod_of_dvd (i2.val % b + q2) hg_dvd_b
        rw [← hm1, ← hm2, hpmod]
      have hq_eq : q1 = q2 := by
        have h1' : ((i1.val % b) % g + q1) % g = ((i2.val % b) % g + q2) % g := by
          simpa [Nat.add_mod] using hsumg
        rw [htg] at h1'
        have hmod_cancel : ∀ (a1 a2 r0 m : ℕ), a1 < m → a2 < m → r0 < m → (r0 + a1) % m = (r0 + a2) % m → a1 = a2 := by
          intro a1 a2 r0 m ha1 ha2 hr0 heq
          have hm : ∀ x < m, (r0 + x) % m = if r0 + x < m then r0 + x else r0 + x - m := by
            intro x hx; split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm a1 ha1, hm a2 ha2] at heq
          split_ifs at heq <;> omega
        exact hmod_cancel q1 q2 ((i2.val % b) % g) g hq1_lt hq2_lt (Nat.mod_lt _ hg_pos) h1'
      -- Step 3: t1 = t2 (mod b) since t1, t2 < b and (t1 + q1) % b = (t2 + q1) % b
      have ht_eq : i1.val % b = i2.val % b := by
        change (i1.val % b + q1) % b = (i2.val % b + q2) % b at hpmod
        rw [hq_eq] at hpmod
        have ht1_lt : i1.val % b < b := Nat.mod_lt _ hb
        have ht2_lt : i2.val % b < b := Nat.mod_lt _ hb
        have hq2_lt_b : q2 < b := lt_of_lt_of_le hq2_lt (Nat.le_of_dvd hb hg_dvd_b)
        have hmod_cases : ∀ x < b, (x + q2) % b = if x + q2 < b then x + q2 else x + q2 - b := by
          intro x hx
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
        rw [hmod_cases (i1.val % b) ht1_lt, hmod_cases (i2.val % b) ht2_lt] at hpmod
        split_ifs at hpmod <;> omega
      -- Step 4: lam1 ≡ lam2 (mod u / g) since (lam1 * b) ≡ (lam2 * b) (mod u) and coprime (b/g) (u/g)
      have hlam_mod : (i1.val / b) % (u / g) = (i2.val / b) % (u / g) := by
        have h1_div : i1.val = (i1.val / b) * b + i1.val % b := by
          have := Nat.div_add_mod i1.val b; linarith
        have h2_div : i2.val = (i2.val / b) * b + i2.val % b := by
          have := Nat.div_add_mod i2.val b; linarith
        -- Work in ZMod or Nat: ((lam1 * b + t) % u = (lam2 * b + t) % u) => u ∣ |(lam1 - lam2) * b|
        have hdvd_diff : ∀ a1 a2 : ℕ, a1 ≤ a2 → (a1 * b + i1.val % b) % u = (a2 * b + i1.val % b) % u →
            a1 % (u / g) = a2 % (u / g) := by
          intro a1 a2 hle hmod
          have hu_dvd : u ∣ (a2 - a1) * b := by
            have hdiff : (a2 * b + i1.val % b) - (a1 * b + i1.val % b) = (a2 - a1) * b := by
              rw [Nat.sub_mul]; omega
            rw [← hdiff]
            exact (Nat.modEq_iff_dvd' (Nat.add_le_add_right (Nat.mul_le_mul_right b hle) _)).mp hmod
          have hug_dvd : u / g ∣ (a2 - a1) * (b / g) := by
            have hrew : u * 1 = g * (u / g) := by rw [mul_one, hu_mul]
            have hrew2 : (a2 - a1) * b = g * ((a2 - a1) * (b / g)) := by
              calc (a2 - a1) * b = (a2 - a1) * (g * (b / g)) := by rw [hb_mul]
                _ = g * ((a2 - a1) * (b / g)) := by ring
            rw [← hu_mul, hrew2] at hu_dvd
            exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hu_dvd
          have hcop : Nat.Coprime (u / g) (b / g) := by
            have := Nat.coprime_div_gcd_div_gcd hg_pos (m := b) (n := u)
            exact this.symm
          have hdvd_a : u / g ∣ a2 - a1 := hcop.dvd_of_dvd_mul_right hug_dvd
          exact (Nat.modEq_iff_dvd' hle).mpr hdvd_a
        rw [h1_div, h2_div, ht_eq] at hrmod
        rcases le_total (i1.val / b) (i2.val / b) with hle | hle
        · exact hdvd_diff _ _ hle (by simpa [ht_eq] using hrmod)
        · exact (hdvd_diff _ _ hle (by simpa [ht_eq] using hrmod.symm)).symm
      -- Combine q1 = q2 and s1 = s2 => lam1 = lam2 => i1 = i2!
      have hlam_eq : i1.val / b = i2.val / b := by
        have h1d := Nat.div_add_mod (i1.val / b) (u / g)
        have h2d := Nat.div_add_mod (i2.val / b) (u / g)
        change (u / g) * q1 + (i1.val / b) % (u / g) = i1.val / b at h1d
        change (u / g) * q2 + (i2.val / b) % (u / g) = i2.val / b at h2d
        rw [← h1d, ← h2d, hq_eq, hlam_mod]
      ext
      have h1d := Nat.div_add_mod i1.val b
      have h2d := Nat.div_add_mod i2.val b
      rw [← h1d, ← h2d, hlam_eq, ht_eq]
    · -- Contradiction: rOf i1 < u, rOf i2 = u
      have : rOf b h i1.val < u := by
        simp only [rOf, u, h1, ↓reduceIte]; exact Nat.mod_lt _ hu_pos
      have : rOf b h i2.val = u := by simp [rOf, u, h2]
      omega
  · by_cases h2 : i2.val < u * b
    · have : rOf b h i1.val = u := by simp [rOf, u, h1]
      have : rOf b h i2.val < u := by
        simp only [rOf, u, h2, ↓reduceIte]; exact Nat.mod_lt _ hu_pos
      omega
    · -- Both special: lam1 = u, lam2 = u, t1 = t2
      have hlam1 : i1.val / b = u := by
        have hge : u ≤ i1.val / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
        have hlt : i1.val / b < h := (Nat.div_lt_iff_lt_mul hb).mpr i1.isLt
        omega
      have hlam2 : i2.val / b = u := by
        have hge : u ≤ i2.val / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
        have hlt : i2.val / b < h := (Nat.div_lt_iff_lt_mul hb).mpr i2.isLt
        omega
      have ht_eq : i1.val % b = i2.val % b := by
        simpa [pOf, u, hlam1, hlam2] using hp
      ext
      have h1d := Nat.div_add_mod i1.val b
      have h2d := Nat.div_add_mod i2.val b
      rw [← h1d, ← h2d, hlam1, hlam2, ht_eq]

noncomputable def auxPairEquiv {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) :
    Fin (h * b) ≃ Fin b × Fin h :=
  Equiv.ofBijective
    (fun i : Fin (h * b) =>
      ((⟨pOf b h i.val, pOf_lt hb i.val⟩ : Fin b), (⟨rOf b h i.val, rOf_lt hh i.val⟩ : Fin h)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨aux_pair_inj hb hh, by simp [mul_comm]⟩)

-- Queue supply lemmas for Section III!
lemma pOf_block_bij {b h : ℕ} (hb : 1 ≤ b) (lam : ℕ) (hlam : lam < h) :
    Function.Bijective (fun t : Fin b => (⟨pOf b h (lam * b + t.val), pOf_lt hb _⟩ : Fin b)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro t1 t2 heq
  have hval := congrArg Fin.val heq
  have hdiv1 : (lam * b + t1.val) / b = lam := by
    rw [mul_comm lam b, Nat.mul_add_div hb, Nat.div_eq_of_lt t1.isLt, add_zero]
  have hdiv2 : (lam * b + t2.val) / b = lam := by
    rw [mul_comm lam b, Nat.mul_add_div hb, Nat.div_eq_of_lt t2.isLt, add_zero]
  have hmod1 : (lam * b + t1.val) % b = t1.val := by
    rw [mul_comm lam b, Nat.mul_add_mod, Nat.mod_eq_of_lt t1.isLt]
  have hmod2 : (lam * b + t2.val) % b = t2.val := by
    rw [mul_comm lam b, Nat.mul_add_mod, Nat.mod_eq_of_lt t2.isLt]
  simp only [pOf, hdiv1, hdiv2, hmod1, hmod2] at hval
  split_ifs at hval with hlt
  · set off := lam / ((h - 1) / Nat.gcd b (h - 1))
    have hoff_lt : off < b := by
      let u := h - 1
      have hu : 0 < u := by omega
      let g := Nat.gcd b u
      have hg : 0 < g := Nat.gcd_pos_of_pos_right b hu
      have hug : 0 < u / g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right b u)) hg
      have h1 : lam / (u / g) < g := by
        apply (Nat.div_lt_iff_lt_mul hug).mpr
        have hmul : g * (u / g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)
        rw [hmul]; exact hlt
      exact lt_of_lt_of_le h1 (Nat.le_of_dvd hb (Nat.gcd_dvd_left b u))
    have hmc : ∀ x < b, (x + off) % b = if x + off < b then x + off else x + off - b := by
      intro x hx
      split_ifs with hl
      · exact Nat.mod_eq_of_lt hl
      · rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmc t1.val t1.isLt, hmc t2.val t2.isLt] at hval
    ext; split_ifs at hval <;> omega
  · ext; exact hval

lemma pOf_count_full_blocks {b h : ℕ} (hb : 1 ≤ b) (p : Fin b) :
    ∀ (m : ℕ), m ≤ h →
      ((List.range (m * b)).filter (fun j => pOf b h j == p.val)).length = m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m' ih =>
    intro hm
    have hsp : (m' + 1) * b = m' * b + b := by ring
    rw [hsp, List.range_add, List.filter_append, List.length_append, ih (by omega)]
    -- Count in [m'*b .. m'*b + b - 1] is exactly 1 by pOf_block_bij!
    have hbij := pOf_block_bij (h := h) hb m' (by omega)
    obtain ⟨t0, ht0⟩ := hbij.2 p
    have huniq : ∀ t : Fin b, pOf b h (m' * b + t.val) = p.val ↔ t = t0 := by
      intro t
      constructor
      · intro h
        apply hbij.1
        rw [ht0]; ext; exact h
      · intro h; subst h; exact congrArg Fin.val ht0
    have hfilt : ((List.range b).map (m' * b + ·)).filter (fun j => pOf b h j == p.val) = [m' * b + t0.val] := by
      have h1 : (List.range b).map (m' * b + ·) = (List.finRange b).map (fun t => m' * b + t.val) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [h1, List.filter_map, Function.comp_def]
      have h2 : (List.finRange b).filter (fun t => pOf b h (m' * b + t.val) == p.val) = [t0] := by
        have hcongr : (List.finRange b).filter (fun t => pOf b h (m' * b + t.val) == p.val) =
            (List.finRange b).filter (fun t => t == t0) := by
          apply List.filter_congr
          intro t _
          simp [huniq t]
        rw [hcongr]
        have hnod : (List.finRange b).Nodup := List.nodup_finRange b
        have hmem : t0 ∈ List.finRange b := List.mem_finRange t0
        have hlen1 : ((List.finRange b).filter (fun t => t == t0)).length = 1 := by
          have hc := List.count_eq_one_of_mem hnod hmem
          rw [List.count_eq_countP, List.countP_eq_length_filter] at hc
          convert hc using 2
        cases hf : (List.finRange b).filter (fun t => t == t0) with
        | nil => simp [hf] at hlen1
        | cons x xs =>
          have hxs : xs = [] := by rw [hf] at hlen1; simpa using hlen1
          subst hxs
          have hx_mem : x ∈ (List.finRange b).filter (fun t => t == t0) := by rw [hf]; exact List.mem_cons_self
          have hxt0 : x = t0 := by simpa using (List.mem_filter.mp hx_mem).2
          subst hxt0; rfl
      rw [h2]; simp
    rw [hfilt]; simp

lemma pOf_count_at_hit {b h : ℕ} (hb : 1 ≤ b) {i : ℕ} (hi : i < h * b) :
    ((List.range i).filter (fun j => pOf b h j == pOf b h i)).length = i / b := by
  let lam := i / b
  let t := i % b
  have hlam : lam < h := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have ht : t < b := Nat.mod_lt i hb
  have hi_eq : i = lam * b + t := by dsimp only [lam, t]; have := Nat.div_add_mod i b; rw [mul_comm] at this; exact this.symm
  have hfull := pOf_count_full_blocks (h := h) hb ⟨pOf b h i, pOf_lt hb i⟩ lam (by omega)
  have hsplit : List.range i = List.range (lam * b) ++ (List.range t).map (lam * b + ·) := by
    rw [hi_eq, List.range_add]
  rw [hsplit, List.filter_append, List.length_append, hfull]
  -- None of lam*b + s (s < t) has the same pOf as lam*b + t, by injectivity of pOf_block_bij!
  have hzero : (((List.range t).map (lam * b + ·)).filter (fun j => pOf b h j == pOf b h i)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
    have hs_lt : s < t := List.mem_range.mp hs
    simp only [beq_iff_eq]
    intro hpeq
    have hbij := pOf_block_bij (h := h) hb lam hlam
    have hs_eq : (⟨s, by omega⟩ : Fin b) = ⟨t, ht⟩ := by
      apply hbij.1
      ext; dsimp
      rw [← hi_eq]; exact hpeq
    have := congrArg Fin.val hs_eq; dsimp at this; omega
  rw [hzero, add_zero]

lemma high_queue_supply_ok {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) {i : ℕ} (hi : i < h * b) :
    let u := h - 1
    let g := Nat.gcd b u
    let p := pOf b h i
    let zp := b - 1 - p + (g - 1)
    (i / b + 1) * b ≤ min (h * b) (zp + i + 1) := by
  intro u g p zp
  have hu : 0 < u := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right b hu
  have hlam : i / b < h := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have ht : i % b < b := Nat.mod_lt i hb
  have hi_eq : i = (i / b) * b + i % b := by have := Nat.div_add_mod i b; rw [mul_comm] at this; linarith
  apply le_min
  · exact Nat.mul_le_mul_right b hlam
  · -- Need (lam + 1) * b <= (b - 1 - p) + (g - 1) + lam * b + t + 1
    -- i.e. p <= t + g - 1
    have hp_lt : p < b := pOf_lt hb i
    have hle : p ≤ i % b + (g - 1) := by
      by_cases hlt : i / b < u
      · have hug : 0 < u / g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right b u)) hg
        let q := (i / b) / (u / g)
        have hq_lt : q < g := by
          apply (Nat.div_lt_iff_lt_mul hug).mpr
          have hmul : g * (u / g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)
          rw [hmul]; exact hlt
        have hp_eq : p = (i % b + q) % b := by simp [p, pOf, u, g, hlt, q]
        have hmod_le : (i % b + q) % b ≤ i % b + q := Nat.mod_le _ _
        omega
      · have hp_eq : p = i % b := by simp [p, pOf, u, hlt]
        omega
    have hmul : (i / b + 1) * b = (i / b) * b + b := by ring
    omega

lemma low_queue_count_at_hit {u : ℕ} (hu : 1 ≤ u) (i : ℕ) :
    ((List.range i).filter (fun j => j % u == i % u)).length = i / u := by
  have hfull : ∀ m : ℕ, ((List.range (m * u)).filter (fun j => j % u == i % u)).length = m := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      have hsp : (m' + 1) * u = m' * u + u := by ring
      rw [hsp, List.range_add, List.filter_append, List.length_append, ih]
      have hr : i % u < u := Nat.mod_lt i hu
      have hfilt : ((List.range u).map (m' * u + ·)).filter (fun j => j % u == i % u) = [m' * u + i % u] := by
        have h1 : (List.range u).map (m' * u + ·) = (List.finRange u).map (fun s => m' * u + s.val) := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2; simp
        rw [h1, List.filter_map, Function.comp_def]
        have hcongr : (List.finRange u).filter (fun s => (m' * u + s.val) % u == i % u) =
            (List.finRange u).filter (fun s => s == ⟨i % u, hr⟩) := by
          apply List.filter_congr
          intro s _
          rw [mul_comm m' u, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
          simp [Fin.ext_iff]
        rw [hcongr]
        have hlen1 : ((List.finRange u).filter (fun s => s == ⟨i % u, hr⟩)).length = 1 := by
          have hc := List.count_eq_one_of_mem (List.nodup_finRange u) (List.mem_finRange ⟨i % u, hr⟩)
          rw [List.count_eq_countP, List.countP_eq_length_filter] at hc
          convert hc using 2
        cases hf : (List.finRange u).filter (fun s => s == ⟨i % u, hr⟩) with
        | nil => simp [hf] at hlen1
        | cons x xs =>
          have hxs : xs = [] := by rw [hf] at hlen1; simpa using hlen1
          subst hxs
          have hx_mem : x ∈ (List.finRange u).filter (fun s => s == ⟨i % u, hr⟩) := by rw [hf]; exact List.mem_cons_self
          have hxeq : x = ⟨i % u, hr⟩ := by simpa using (List.mem_filter.mp hx_mem).2
          subst hxeq; rfl
      rw [hfilt]; simp
  have hi_eq : i = (i / u) * u + i % u := by have := Nat.div_add_mod i u; rw [mul_comm] at this; exact this.symm
  have hsplit : List.range i = List.range ((i / u) * u) ++ (List.range (i % u)).map ((i / u) * u + ·) := by
    conv_lhs => rw [hi_eq, List.range_add]
  rw [hsplit, List.filter_append, List.length_append, hfull (i / u)]
  have hzero : (((List.range (i % u)).map ((i / u) * u + ·)).filter (fun j => j % u == i % u)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
    have hs_lt : s < i % u := List.mem_range.mp hs
    have hi_lt : i % u < u := Nat.mod_lt i hu
    rw [mul_comm (i / u) u, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [beq_iff_eq]; omega
  rw [hzero, add_zero]

lemma low_queue_supply_ok {b h : ℕ} (hh : 2 ≤ h) {i : ℕ} (hi : i < (h - 1) * b) :
    let u := h - 1
    let r := i % u
    let wr := u - 1 - r
    (i / u + 1) * u ≤ min (u * b) (wr + i + 1) := by
  intro u r wr
  have hu : 0 < u := by omega
  have hdiv : i / u < b := (Nat.div_lt_iff_lt_mul hu).mpr (by rw [mul_comm]; exact hi)
  have hi_eq : i = (i / u) * u + r := by dsimp only [r]; have := Nat.div_add_mod i u; rw [mul_comm] at this; exact this.symm
  have hr : r < u := Nat.mod_lt i hu
  apply le_min
  · have : (i / u + 1) * u ≤ b * u := Nat.mul_le_mul_right u hdiv
    rw [mul_comm b u] at this; exact this
  · have hmul : (i / u + 1) * u = (i / u) * u + u := by ring
    omega

-- ============================================================================
-- High-color groups & Section III target configuration
-- ============================================================================

def highGroupSeq {b h : ℕ} (hb : 1 ≤ b) (highBatch : Fin (b * b) → Fin b) (p : Fin b) :
    List (Fin (b * b - 1 + h * b + 1)) :=
  ((List.finRange (b * b)).filter (fun c => highBatch c == p)).map (h2HighCol hb)

def expBot {b h : ℕ} (hb : 1 ≤ b) (r : Fin h) : List (Fin (b * b - 1 + h * b + 1)) :=
  (lowGroup hb r).flatMap (fun c => List.replicate (h - 1) c)

def expMid {b h : ℕ} (hb : 1 ≤ b) (highBatch : Fin (b * b) → Fin b) (p : Fin b) :
    List (Fin (b * b - 1 + h * b + 1)) :=
  (highGroupSeq hb highBatch p).flatMap (fun c => List.replicate b c)

def expTop {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) : List (Fin (b * b - 1 + h * b + 1)) :=
  lowGroup hb ⟨h - 1, by omega⟩

def specBot {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (h - 1)).flatMap (fun r => lowGroup hb ⟨r.val, by omega⟩)

lemma expBot_length {b h : ℕ} (hb : 1 ≤ b) (r : Fin h) :
    (expBot hb r).length = (h - 1) * b := by
  unfold expBot
  rw [List.length_flatMap]
  have : (lowGroup hb r).map (fun c => (List.replicate (h - 1) c).length) =
      (lowGroup hb r).map (fun _ => h - 1) :=
    List.map_congr_left (fun _ _ => List.length_replicate)
  rw [this]; simp [lowGroup_length, mul_comm]

lemma expMid_length {b h : ℕ} (hb : 1 ≤ b) (highBatch : Fin (b * b) → Fin b) (p : Fin b)
    (hcard : (highGroupSeq (h := h) hb highBatch p).length = b) :
    (expMid (h := h) hb highBatch p).length = b * b := by
  unfold expMid
  rw [List.length_flatMap]
  have : (highGroupSeq (h := h) hb highBatch p).map (fun c => (List.replicate b c).length) =
      (highGroupSeq (h := h) hb highBatch p).map (fun _ => b) :=
    List.map_congr_left (fun _ _ => List.length_replicate)
  rw [this]; simp [hcard]

lemma specBot_length {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) :
    (specBot hb hh).length = (h - 1) * b := by
  unfold specBot
  rw [List.length_flatMap]
  simp only [lowGroup_length, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

lemma lowListH2_eq_specBot_append_expTop {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) :
    lowListH2 (h := h) hb = specBot hb hh ++ expTop hb hh := by
  rw [lowListH2_eq_flatMap hb]
  have hfr : List.finRange h = (List.finRange (h - 1)).map (fun r => (⟨r.val, by omega⟩ : Fin h)) ++ [⟨h - 1, by omega⟩] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hlt : i < h - 1
    · rw [List.getElem_append_left (by simp; exact hlt)]; simp
    · have hieq : i = h - 1 := by simp at hi1; omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp
  rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
  rfl

def sec3Aux {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b) (i : Fin (h * b)) :
    List (Fin (b * b - 1 + h * b + 1)) :=
  let pi : Fin b := ⟨pOf b h i.val, pOf_lt hb i.val⟩
  let ri : Fin h := ⟨rOf b h i.val, rOf_lt hh i.val⟩
  (if i.val < (h - 1) * b then expBot hb ri else specBot hb hh) ++ expMid hb highBatch pi ++ expTop hb hh

def sec3Config {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b) :
    Config (b * b - 1 + h * b) := fun idx =>
  if hlt : idx.val < b * b then
    if idx.val = 0 then [] else List.finRange (b * b - 1 + h * b + 1)
  else
    sec3Aux hb hh highBatch ⟨idx.val - b * b, by have : 1 ≤ b * b := Nat.mul_pos hb hb; omega⟩

lemma sec3Config_core0 {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b) :
    sec3Config hb hh highBatch (h2Core hb ⟨0, Nat.mul_pos hb hb⟩) = [] := by
  simp [sec3Config, h2Core, Nat.mul_pos hb hb]

lemma sec3Config_core {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b)
    (j : Fin (b * b)) (hj : j.val ≠ 0) :
    sec3Config hb hh highBatch (h2Core hb j) = List.finRange (b * b - 1 + h * b + 1) := by
  simp [sec3Config, h2Core, j.isLt, hj]

lemma sec3Config_aux {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b)
    (i : Fin (h * b)) :
    sec3Config hb hh highBatch (h2Aux hb i) = sec3Aux hb hh highBatch i := by
  simp only [sec3Config, h2Aux]
  have hnot : ¬ (b * b + i.val < b * b) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

-- Global multiset of sec3Config equals global multiset of init z!
lemma sec3Config_multiset {b h : ℕ} (hb : 1 ≤ b) (hh : 2 ≤ h) (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb highBatch p).length = b) :
    Finset.univ.sum (fun idx => Multiset.ofList (sec3Config hb hh highBatch idx)) =
    Finset.univ.sum (fun idx => Multiset.ofList (init (b * b - 1 + h * b) idx)) := by
  let z := b * b - 1 + h * b
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb hb
  -- Split univ into core (val < b*b) and aux (val >= b*b)
  have hsplit_univ : ∀ (f : Fin (z + 1) → Multiset (Fin (z + 1))),
      Finset.univ.sum f =
        Finset.univ.sum (fun j : Fin (b * b) => f (h2Core hb j)) +
        Finset.univ.sum (fun i : Fin (h * b) => f (h2Aux hb i)) := by
    intro f
    have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb)) (Finset.univ.image (h2Aux (h := h) hb)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
      exact h2Core_ne_aux hb j i hi.symm
    have hunion : Finset.univ.image (h2Core (h := h) hb) ∪ Finset.univ.image (h2Aux (h := h) hb) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases hx : x.val < b * b
      · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
      · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ c _ h => h2Core_inj hb h),
      Finset.sum_image (fun a _ c _ h => h2Aux_inj hb h)]
  rw [hsplit_univ, hsplit_univ]
  have hcore_eq : Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sec3Config hb hh highBatch (h2Core hb j))) =
      Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (init z (h2Core hb j))) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val = 0
    · have hj0 : h2Core (h := h) hb j = 0 := by ext; exact hj
      have hj0' : j = ⟨0, hb2⟩ := by ext; exact hj
      rw [hj0', sec3Config_core0, show h2Core hb ⟨0, hb2⟩ = 0 by ext; rfl]
      simp [init]
    · have hjne : h2Core (h := h) hb j ≠ 0 := by intro h0; exact hj (congrArg Fin.val h0)
      rw [sec3Config_core hb hh highBatch j hj]
      dsimp only [z]; simp [init, hjne]
  rw [hcore_eq]
  congr 1
  -- Show aux sums match!
  -- RHS: ∑_{i : Fin (h*b)} Multiset(List.finRange (z + 1)) = (h * b) • Multiset(lowListH2) + (h * b) • Multiset(highList)
  have haux_rhs : Finset.univ.sum (fun i : Fin (h * b) => Multiset.ofList (init z (h2Aux hb i))) =
      (h * b) • Multiset.ofList (lowListH2 (h := h) hb) +
      (h * b) • Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb)) := by
    have hcongr : ∀ i : Fin (h * b), init z (h2Aux hb i) = List.finRange (z + 1) := by
      intro i
      have hne : h2Aux (h := h) hb i ≠ 0 := by
        intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      simp [init, hne]
    have hcongr2 : ∀ i : Fin (h * b), Multiset.ofList (init z (h2Aux hb i)) = Multiset.ofList (lowListH2 (h := h) hb) + Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb)) := by
      intro i; rw [hcongr i, finRange_eq_low_append_high_h2 hb]; exact Multiset.coe_add _ _
    simp_rw [hcongr2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [haux_rhs]
  -- LHS: reindex via auxPairEquiv (p, r) : Fin b × Fin h!
  have haux_lhs : Finset.univ.sum (fun i : Fin (h * b) => Multiset.ofList (sec3Config hb hh highBatch (h2Aux hb i))) =
      Finset.univ.sum (fun pr : Fin b × Fin h =>
        Multiset.ofList (if pr.2.val < h - 1 then expBot hb pr.2 else specBot hb hh) +
        Multiset.ofList (expMid hb highBatch pr.1) +
        Multiset.ofList (expTop hb hh)) := by
    rw [← Equiv.sum_comp (auxPairEquiv hb hh)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sec3Config_aux]
    unfold sec3Aux auxPairEquiv
    simp only [Equiv.ofBijective_apply, ← Multiset.coe_add]
    have hiff : i.val < (h - 1) * b ↔ rOf b h i.val < h - 1 := by
      dsimp only [rOf]
      split_ifs with hlt
      · exact ⟨fun _ => Nat.mod_lt _ (by omega), fun _ => hlt⟩
      · exact ⟨fun h1 => absurd h1 hlt, fun h1 => by omega⟩
    simp [hiff]
  rw [haux_lhs, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Part 1: expMid summed over (p, r) = (h * b) • Multiset(highList)!
  have hmid_sum : Finset.univ.sum (fun pr : Fin b × Fin h => Multiset.ofList (expMid (h := h) hb highBatch pr.1)) =
      (h * b) • Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb)) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hrep_ms : ∀ (L : List (Fin (z + 1))) (m : ℕ),
        Multiset.ofList (L.flatMap (fun c => List.replicate m c)) = m • Multiset.ofList L := by
      intro L m
      induction L with
      | nil => simp
      | cons a tl ihtl =>
        rw [List.flatMap_cons]
        have h1 : Multiset.ofList (List.replicate m a ++ tl.flatMap (fun c => List.replicate m c)) =
            Multiset.ofList (List.replicate m a) + Multiset.ofList (tl.flatMap (fun c => List.replicate m c)) :=
          Multiset.coe_add _ _
        have h2 : Multiset.ofList (a :: tl) = ({a} : Multiset (Fin (z + 1))) + Multiset.ofList tl := rfl
        rw [h1, ihtl, h2, smul_add]
        congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
    have hsum_p : Finset.univ.sum (fun p : Fin b => Multiset.ofList (expMid (h := h) hb highBatch p)) =
        b • Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb)) := by
      have hexp_ms : ∀ p : Fin b, Multiset.ofList (expMid (h := h) hb highBatch p) =
          b • Multiset.ofList (highGroupSeq (h := h) hb highBatch p) := fun p => hrep_ms _ b
      simp_rw [hexp_ms, ← Finset.smul_sum]
      congr 1
      -- ∑_{p : Fin b} Multiset(highGroupSeq p) = Multiset((finRange (b*b)).map h2HighCol)
      ext c
      simp only [Multiset.count_sum', highGroupSeq, Multiset.coe_count]
      -- Count in finRange (b*b) filtered by highBatch == p summed over p
      have hcount_part : ∀ (L : List (Fin (b * b))),
          Finset.univ.sum (fun p : Fin b => (L.filter (fun x => highBatch x == p)).countP (fun x => h2HighCol hb x == c)) =
          L.countP (fun x => h2HighCol hb x == c) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.filter_cons, List.countP_cons]
          have hstep : Finset.univ.sum (fun p : Fin b =>
              (if (highBatch a == p) = true then a :: tl.filter (fun x => highBatch x == p)
               else tl.filter (fun x => highBatch x == p)).countP (fun x => h2HighCol hb x == c)) =
              (if (h2HighCol hb a == c) = true then 1 else 0) +
              Finset.univ.sum (fun p : Fin b => (tl.filter (fun x => highBatch x == p)).countP (fun x => h2HighCol hb x == c)) := by
            have h1 : ∀ p : Fin b,
                (if (highBatch a == p) = true then a :: tl.filter (fun x => highBatch x == p)
                 else tl.filter (fun x => highBatch x == p)).countP (fun x => h2HighCol hb x == c) =
                (if p = highBatch a then (if (h2HighCol hb a == c) = true then 1 else 0) else 0) +
                (tl.filter (fun x => highBatch x == p)).countP (fun x => h2HighCol hb x == c) := by
              intro p
              by_cases hp : p = highBatch a
              · subst hp; simp [List.countP_cons, Nat.add_comm]
              · have hne : (highBatch a == p) = false := by simp [Ne.symm hp]
                simp [hp, hne]
            simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hstep, ihtl]; omega
      have hcp : ∀ (L : List (Fin (b * b))),
          List.count c (L.map (h2HighCol hb)) = L.countP (fun x => h2HighCol hb x == c) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.count_cons, List.countP_cons, ihtl]
      simp_rw [hcp]
      exact hcount_part (List.finRange (b * b))
    rw [hsum_p, smul_smul]
  -- Part 2: bot + top summed over (p, r) = (h * b) • Multiset(lowListH2)!
  have hlow_sum : Finset.univ.sum (fun pr : Fin b × Fin h =>
      Multiset.ofList (if pr.2.val < h - 1 then expBot hb pr.2 else specBot hb hh)) +
      Finset.univ.sum (fun _ : Fin b × Fin h => Multiset.ofList (expTop hb hh)) =
      (h * b) • Multiset.ofList (lowListH2 (h := h) hb) := by
    have hrep_ms : ∀ (L : List (Fin (z + 1))) (m : ℕ),
        Multiset.ofList (L.flatMap (fun c => List.replicate m c)) = m • Multiset.ofList L := by
      intro L m
      induction L with
      | nil => simp
      | cons a tl ihtl =>
        rw [List.flatMap_cons]
        have h1 : Multiset.ofList (List.replicate m a ++ tl.flatMap (fun c => List.replicate m c)) =
            Multiset.ofList (List.replicate m a) + Multiset.ofList (tl.flatMap (fun c => List.replicate m c)) :=
          Multiset.coe_add _ _
        have h2 : Multiset.ofList (a :: tl) = ({a} : Multiset (Fin (z + 1))) + Multiset.ofList tl := rfl
        rw [h1, ihtl, h2, smul_add]
        congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
    have hspec_ms : Multiset.ofList (specBot hb hh) =
        Finset.univ.sum (fun r : Fin (h - 1) => Multiset.ofList (lowGroup hb ⟨r.val, by omega⟩)) := by
      unfold specBot
      have hfm : ∀ (L : List (Fin (h - 1))),
          Multiset.ofList (L.flatMap (fun r => lowGroup (h := h) hb ⟨r.val, by have := r.isLt; omega⟩)) =
          (L.map (fun r => Multiset.ofList (lowGroup (h := h) hb ⟨r.val, by have := r.isLt; omega⟩))).sum := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ihtl]
          exact Multiset.coe_add _ _
      trans ((List.finRange (h - 1)).map (fun r => Multiset.ofList (lowGroup (h := h) hb ⟨r.val, by have := r.isLt; omega⟩))).sum
      · exact hfm (List.finRange (h - 1))
      have hfin : ∀ (m : ℕ) (g : Fin m → Multiset (Fin (z + 1))),
          ((List.finRange m).map g).sum = Finset.univ.sum g := by
        intro m g
        rw [← Finset.sum_map_toList]
        have hperm : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
          apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).mpr
          intro x; simp
        exact (hperm.map g).sum_eq.symm
      exact hfin (h - 1) (fun r => Multiset.ofList (lowGroup hb ⟨r.val, by omega⟩))
    have hbot_r : Finset.univ.sum (fun r : Fin h =>
        Multiset.ofList (if r.val < h - 1 then expBot hb r else specBot hb hh)) =
        h • Multiset.ofList (specBot hb hh) := by
      -- Split r = ⟨h-1⟩ vs r < h-1!
      let rLast : Fin h := ⟨h - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)]
      have hlast_val : (if rLast.val < h - 1 then expBot hb rLast else specBot hb hh) = specBot hb hh := by
        simp [rLast]
      rw [hlast_val]
      have herase : (Finset.univ.erase rLast).sum (fun r : Fin h =>
          Multiset.ofList (if r.val < h - 1 then expBot hb r else specBot hb hh)) =
          (h - 1) • Multiset.ofList (specBot hb hh) := by
        rw [hspec_ms, Finset.smul_sum]
        refine Finset.sum_nbij' (fun r => ⟨min r.val (h - 2), by omega⟩) (fun r => ⟨r.val, by have := r.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_univ _
        · intro r _; simp [rLast, Fin.ext_iff]; omega
        · intro r hr; have hne : r.val ≠ h - 1 := fun h0 => Finset.ne_of_mem_erase hr (by ext; exact h0)
          ext; dsimp; omega
        · intro r _; ext; dsimp; have := r.isLt; omega
        · intro r hr
          have hlt : r.val < h - 1 := by
            have hne : r ≠ rLast := Finset.ne_of_mem_erase hr
            have : r.val ≠ h - 1 := fun h0 => hne (by ext; exact h0)
            omega
          rw [if_pos hlt]
          unfold expBot
          rw [hrep_ms]
          have hmin : (⟨min r.val (h - 2), by omega⟩ : Fin h) = r := by ext; dsimp; omega
          rw [hmin]
      rw [herase]
      have hsucc : 1 + (h - 1) = h := by omega
      calc Multiset.ofList (specBot hb hh) + (h - 1) • Multiset.ofList (specBot hb hh)
          = 1 • Multiset.ofList (specBot hb hh) + (h - 1) • Multiset.ofList (specBot hb hh) := by rw [one_smul]
        _ = (1 + (h - 1)) • Multiset.ofList (specBot hb hh) := (add_smul 1 (h - 1) _).symm
        _ = h • Multiset.ofList (specBot hb hh) := by rw [hsucc]
    rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hbot_p : Finset.univ.sum (fun _ : Fin b =>
        Finset.univ.sum (fun r : Fin h =>
          Multiset.ofList (if r.val < h - 1 then expBot hb r else specBot hb hh))) =
        (h * b) • Multiset.ofList (specBot hb hh) := by
      simp_rw [hbot_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul, mul_comm]
    rw [hbot_p, mul_comm b h,
      lowListH2_eq_specBot_append_expTop hb hh, ← Multiset.coe_add, smul_add]
  calc Finset.univ.sum (fun pr : Fin b × Fin h =>
        Multiset.ofList (if pr.2.val < h - 1 then expBot hb pr.2 else specBot hb hh)) +
        Finset.univ.sum (fun pr : Fin b × Fin h => Multiset.ofList (expMid hb highBatch pr.1)) +
        Finset.univ.sum (fun _ : Fin b × Fin h => Multiset.ofList (expTop hb hh))
      = (Finset.univ.sum (fun pr : Fin b × Fin h =>
          Multiset.ofList (if pr.2.val < h - 1 then expBot hb pr.2 else specBot hb hh)) +
         Finset.univ.sum (fun _ : Fin b × Fin h => Multiset.ofList (expTop hb hh))) +
        Finset.univ.sum (fun pr : Fin b × Fin h => Multiset.ofList (expMid hb highBatch pr.1)) := by abel
    _ = (h * b) • Multiset.ofList (lowListH2 hb) +
        (h * b) • Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb)) := by
      rw [hlow_sum, hmid_sum]

-- ============================================================================
-- Section 5b: Section III preparation (phase3_prepare)
-- ============================================================================

lemma highGroupSeq_length_of_bij {b h : ℕ} (hb : 1 ≤ b)
    (ev : Fin (b * b) ≃ Fin (b * b)) (σ : Equiv.Perm (Fin (b * b))) (p : Fin b) :
    (highGroupSeq (h := h) hb (fun c => ⟨(ev.symm (σ.symm c)).val / b,
      (Nat.div_lt_iff_lt_mul hb).mpr (ev.symm (σ.symm c)).isLt⟩) p).length = b := by
  unfold highGroupSeq
  rw [List.length_map]
  let f : Fin (b * b) → Fin b := fun c =>
    ⟨(ev.symm (σ.symm c)).val / b, (Nat.div_lt_iff_lt_mul hb).mpr (ev.symm (σ.symm c)).isLt⟩
  have hcard : ((List.finRange (b * b)).filter (fun c => f c == p)).length =
      (Finset.univ.filter (fun c : Fin (b * b) => f c = p)).card := by
    have hnod : ((List.finRange (b * b)).filter (fun c => f c == p)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext c; simp
  rw [hcard]
  have hbij : (Finset.univ.filter (fun c : Fin (b * b) => f c = p)).card = Fintype.card (Fin b) := by
    refine Finset.card_bij (fun c _ => (⟨(ev.symm (σ.symm c)).val % b, Nat.mod_lt _ hb⟩ : Fin b))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c1 hc1 c2 hc2 heq
      have hf1 : f c1 = p := (Finset.mem_filter.mp hc1).2
      have hf2 : f c2 = p := (Finset.mem_filter.mp hc2).2
      have hdiv1 : (ev.symm (σ.symm c1)).val / b = p.val := congrArg Fin.val hf1
      have hdiv2 : (ev.symm (σ.symm c2)).val / b = p.val := congrArg Fin.val hf2
      have hmod : (ev.symm (σ.symm c1)).val % b = (ev.symm (σ.symm c2)).val % b := congrArg Fin.val heq
      have hval : ev.symm (σ.symm c1) = ev.symm (σ.symm c2) := by
        ext
        have h1 := Nat.div_add_mod (ev.symm (σ.symm c1)).val b
        have h2 := Nat.div_add_mod (ev.symm (σ.symm c2)).val b
        rw [← h1, ← h2, hdiv1, hdiv2, hmod]
      exact σ.symm.injective (ev.symm.injective hval)
    · intro q _
      let k : Fin (b * b) := ⟨p.val * b + q.val, by
        have hp : p.val + 1 ≤ b := p.isLt
        have := Nat.mul_le_mul_right b hp
        have : (p.val + 1) * b = p.val * b + b := by ring
        omega⟩
      refine ⟨σ (ev k), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.symm_apply_apply]
        ext; dsimp [k]
        rw [mul_comm p.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt q.isLt, add_zero]
      · simp only [Equiv.symm_apply_apply]
        ext; dsimp [k]
        rw [mul_comm p.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  simpa using hbij

lemma sec3_seats_bound {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) :
    let u := h - 1
    let g := Nat.gcd b u
    let N_seats := Finset.univ.sum (fun p : Fin b => b - 1 - p.val + (g - 1)) +
      Finset.univ.sum (fun r : Fin u => u - 1 - r.val) + b + u
    N_seats ≤ b * b - 1 := by
  intro u g N_seats
  have hg_le : g ≤ u := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b u)
  have hsum_tri : ∀ m : ℕ, 2 * Finset.univ.sum (fun x : Fin m => m - 1 - x.val) = m * (m - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : Finset.univ.sum (fun x : Fin (m' + 1) => m' - x.val) =
          Finset.univ.sum (fun x : Fin (m' + 1) => x.val) := by
        refine Finset.sum_nbij' (fun x => ⟨m' - x.val, by omega⟩) (fun x => ⟨m' - x.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun x _ => by ext; dsimp; omega) (fun x _ => by ext; dsimp; omega) (fun _ _ => rfl)
      have h2 : Finset.univ.sum (fun x : Fin (m' + 1) => (m' - x.val) + x.val) =
          Finset.univ.sum (fun _ : Fin (m' + 1) => m') :=
        Finset.sum_congr rfl (fun x _ => by omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have h3 : Finset.univ.sum (fun x : Fin (m' + 1) => m' + 1 - 1 - x.val) =
          Finset.univ.sum (fun x : Fin (m' + 1) => m' - x.val) :=
        Finset.sum_congr rfl (fun x _ => by omega)
      rw [h3]; simp only [Nat.add_sub_cancel]; linarith
  have hs1 : 2 * Finset.univ.sum (fun p : Fin b => b - 1 - p.val + (g - 1)) =
      b * (b - 1) + 2 * b * (g - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_add, hsum_tri b]
    ring
  have hs2 : 2 * Finset.univ.sum (fun r : Fin u => u - 1 - r.val) = u * (u - 1) := hsum_tri u
  have h2N : 2 * N_seats = b * (b - 1) + 2 * b * (g - 1) + u * (u - 1) + 2 * b + 2 * u := by
    unfold N_seats
    linarith
  have hbg : 2 * b * (g - 1) ≤ 2 * b * u := Nat.mul_le_mul_left _ (by omega)
  have hbu : 4 * u ≤ b := by omega
  have hu2 : u * (u - 1) ≤ u * u := Nat.mul_le_mul_left u (Nat.sub_le u 1)
  have h4u2 : 16 * (u * u) ≤ b * b := by nlinarith
  have h2bu : 8 * (b * u) ≤ 2 * (b * b) := by nlinarith
  have hbb1 : b * (b - 1) + b = b * b := by
    cases b with
    | zero => omega
    | succ b' => simp [Nat.mul_succ]
  have hy2 : 2 * (b * b - 1) + 2 = 2 * (b * b) := by
    have : 1 ≤ b * b := Nat.mul_pos (by omega) (by omega); omega
  nlinarith only [h2N, hbg, hu2, h4u2, h2bu, hbb1, hb, hy2]

-- Helper: finRange sum equals Finset.univ sum
lemma list_finRange_map_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (g : Fin m → α) :
    ((List.finRange m).map g).sum = Finset.univ.sum g := by
  rw [← Finset.sum_map_toList]
  have hperm : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).mpr (fun x => by simp)
  exact (hperm.map g).sum_eq.symm

-- Helper: Multiset of flatMap equals sum of multisets
lemma multiset_flatMap_eq_sum {α β : Type*} (L : List α) (g : α → List β) :
    Multiset.ofList (L.flatMap g) = (L.map (fun a => Multiset.ofList (g a))).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]

-- Shared Section III definitions (keeping each lemma small and fast)
abbrev sec3Zp (b h : ℕ) (p : Fin b) : ℕ := b - 1 - p.val + (Nat.gcd b (h - 1) - 1)
abbrev sec3Wr (h : ℕ) (r : Fin (h - 1)) : ℕ := (h - 1) - 1 - r.val
abbrev sec3NSeats (b h : ℕ) : ℕ :=
  Finset.univ.sum (sec3Zp b h) + Finset.univ.sum (sec3Wr h) + b + (h - 1)

abbrev sec3SeatList {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) :
    List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (sec3NSeats b h)).map (fun k =>
    h2Core (by omega) ⟨k.val + 1, by
      have hN := sec3_seats_bound hb hh2 hhb
      have : sec3NSeats b h ≤ b * b - 1 := hN
      have : 1 ≤ b * b := Nat.mul_pos (by omega) (by omega)
      omega⟩)

abbrev sec3OrigTop (b h : ℕ) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (b * b - 1 + h * b + 1)).drop (b * b - 1 + h * b + 1 - b)

abbrev sec3HighRank {b : ℕ} (highBatch : Fin (b * b) → Fin b) (c : Fin (b * b)) : ℕ :=
  ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).idxOf c

abbrev sec3AuxPreBot {b h : ℕ} (hb : 1 ≤ b) (i : Fin (h * b)) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (h - 1)).flatMap (fun r =>
    if i.val < (h - 1) * b ∧ (h - 1) * b - sec3Wr h r ≤ i.val then sec3OrigTop b h
    else lowGroup hb ⟨r.val, by have := r.isLt; omega⟩)

abbrev sec3AuxPreHigh {b h : ℕ} (hb : 1 ≤ b) (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb highBatch p).length = b)
    (i : Fin (h * b)) : List (Fin (b * b - 1 + h * b + 1)) :=
  (List.finRange (b * b)).map (fun c =>
    if h * b - sec3Zp b h (highBatch c) ≤ i.val then
      (sec3OrigTop b h)[sec3HighRank highBatch c]'(by
        have hlen_top : (sec3OrigTop b h).length = b := by
          unfold sec3OrigTop; simp; have : b ≤ b * b := Nat.le_mul_of_pos_right b hb; omega
        rw [hlen_top]
        have hmem : c ∈ (List.finRange (b * b)).filter (fun x => highBatch x == highBatch c) :=
          List.mem_filter.mpr ⟨List.mem_finRange c, by simp⟩
        have hlt := List.idxOf_lt_length_of_mem hmem
        have hlen : ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).length = b := by
          have := hcard (highBatch c); unfold highGroupSeq at this; simpa using this
        dsimp only [sec3HighRank]; omega)
    else h2HighCol hb c)

abbrev sec3AuxPre {b h : ℕ} (hb : 1 ≤ b) (hh2 : 2 ≤ h) (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb highBatch p).length = b)
    (i : Fin (h * b)) : List (Fin (b * b - 1 + h * b + 1)) :=
  sec3AuxPreBot hb i ++ expTop hb hh2 ++ sec3AuxPreHigh hb highBatch hcard i


lemma sec3AuxPre_length {b h : ℕ} (hb : 1 ≤ b) (hh2 : 2 ≤ h) (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb highBatch p).length = b) (i : Fin (h * b)) :
    (sec3AuxPre hb hh2 highBatch hcard i).length = b * b - 1 + h * b + 1 := by
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb hb
  have h1 : (sec3AuxPreBot hb i).length = (h - 1) * b := by
    unfold sec3AuxPreBot; rw [List.length_flatMap]
    have hmap : (List.finRange (h - 1)).map (fun r =>
        (if i.val < (h - 1) * b ∧ (h - 1) * b - sec3Wr h r ≤ i.val then sec3OrigTop b h
         else lowGroup hb ⟨r.val, by have := r.isLt; omega⟩).length) =
        (List.finRange (h - 1)).map (fun _ => b) := by
      apply List.map_congr_left; intro r _; split_ifs
      · unfold sec3OrigTop; simp; have : b ≤ b * b := Nat.le_mul_of_pos_right b hb; omega
      · exact lowGroup_length hb _
    rw [hmap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 : (sec3AuxPreHigh hb highBatch hcard i).length = b * b := by simp [sec3AuxPreHigh]
  have hhb : (h - 1) * b + b = h * b := by
    have : h = (h - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  unfold sec3AuxPre
  simp only [List.length_append, h1, h2, expTop, lowGroup_length]
  omega

abbrev sec3PoppedH (b h step : ℕ) (p : Fin b) : ℕ :=
  ((List.range step).filter (fun j => pOf b h j == p.val)).length

abbrev sec3PoppedL (b h step : ℕ) (r : Fin (h - 1)) : ℕ :=
  ((List.range (min step ((h - 1) * b))).filter (fun j => j % (h - 1) == r.val)).length

abbrev Sec3Inv {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b)
    (step : ℕ) (s : Config (b * b - 1 + h * b))
    (HQ : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (LQ : Fin (h - 1) → List (Fin (b * b - 1 + h * b + 1)))
    (freeH : Fin b → Fin (b * b - 1 + h * b + 1))
    (freeL : Fin (h - 1) → Fin (b * b - 1 + h * b + 1)) : Prop :=
  let D := b * b - 1 + h * b + 1
  let d := h * b
  let u := h - 1
  (s 0).length = D - b ∧
  ((List.finRange b).flatMap HQ ++ (List.finRange u).flatMap LQ ++
    (List.finRange b).map freeH ++ (List.finRange u).map freeL).Perm (sec3SeatList hb hh2 hhb) ∧
  (∀ p : Fin b, s (freeH p) = (List.finRange D).take (D - b)) ∧
  (∀ r : Fin u, s (freeL r) = (List.finRange D).take (D - b)) ∧
  (∀ p : Fin b, (HQ p).length = sec3Zp b h p + step - sec3PoppedH b h step p * b) ∧
  (∀ p : Fin b, ∀ k (hk : k < (HQ p).length),
    ((s ((HQ p)[k]'hk)).length = D ∧ (s ((HQ p)[k]'hk)).take (D - b) = (List.finRange D).take (D - b)) ∧
    (k + sec3PoppedH b h step p * b < min d (sec3Zp b h p + step) →
      (s ((HQ p)[k]'hk)).drop (D - b) = (highGroupSeq (by omega) highBatch p).reverse)) ∧
  (∀ r : Fin u, (LQ r).length = sec3Wr h r + min step (u * b) - sec3PoppedL b h step r * u) ∧
  (∀ r : Fin u, ∀ k (hk : k < (LQ r).length),
    ((s ((LQ r)[k]'hk)).length = D ∧ (s ((LQ r)[k]'hk)).take (D - b) = (List.finRange D).take (D - b)) ∧
    (k + sec3PoppedL b h step r * u < min (u * b) (sec3Wr h r + min step (u * b)) →
      (s ((LQ r)[k]'hk)).drop (D - b) = (lowGroup (by omega) ⟨r.val, by have := r.isLt; omega⟩).reverse)) ∧
  (∀ j : Fin (b * b), j.val ≠ 0 → h2Core (by omega) j ∉ sec3SeatList hb hh2 hhb → s (h2Core (by omega) j) = List.finRange D) ∧
  (∀ i : Fin d, i.val < step → s (h2Aux (by omega) i) = sec3Aux (by omega) hh2 highBatch i) ∧
  (∀ i : Fin d, step ≤ i.val → s (h2Aux (by omega) i) = sec3AuxPre (by omega) hh2 highBatch hcard i)

-- Lemma 1a: Step 3.1 (prefetch init z -> sPre via top_slice_perm_of_global)
lemma phase3_sPre_reach {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b) :
    let D := b * b - 1 + h * b + 1
    let d := h * b
    let u := h - 1
    ∃ (sPre : Config (b * b - 1 + h * b))
      (initHQ : Fin b → List (Fin D))
      (initLQ : Fin u → List (Fin D))
      (initFreeH : Fin b → Fin D)
      (initFreeL : Fin u → Fin D),
      ReachLe (b * b - 1 + h * b)
        (300 * (4 * b * b * b / D + 1) * D * bitLen D)
        (init (b * b - 1 + h * b)) sPre ∧
      sPre 0 = [] ∧
      ((List.finRange b).flatMap initHQ ++ (List.finRange u).flatMap initLQ ++
        (List.finRange b).map initFreeH ++ (List.finRange u).map initFreeL = sec3SeatList hb hh2 hhb) ∧
      (∀ p : Fin b, (initHQ p).length = sec3Zp b h p) ∧
      (∀ r : Fin u, (initLQ r).length = sec3Wr h r) ∧
      (∀ x ∈ (List.finRange b).map initFreeH ++ (List.finRange u).map initFreeL,
        sPre x = (List.finRange D).take (D - b) ++ sec3OrigTop b h) ∧
      (∀ p : Fin b, ∀ k (hk : k < (initHQ p).length),
        sPre ((initHQ p)[k]'hk) = (List.finRange D).take (D - b) ++ (highGroupSeq (by omega) highBatch p).reverse) ∧
      (∀ r : Fin u, ∀ k (hk : k < (initLQ r).length),
        sPre ((initLQ r)[k]'hk) = (List.finRange D).take (D - b) ++ (lowGroup (h := h) (by omega) ⟨r.val, by have := r.isLt; omega⟩).reverse) ∧
      (∀ j : Fin (b * b), j.val ≠ 0 → h2Core (by omega) j ∉ sec3SeatList hb hh2 hhb →
        sPre (h2Core (by omega) j) = List.finRange D) ∧
      (∀ i : Fin d, sPre (h2Aux (by omega) i) = sec3AuxPre (by omega) hh2 highBatch hcard i) := by
  intro D_top d_top u_top
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let g := Nat.gcd b u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have hh_eq : h = u + 1 := by omega
    rw [hh_eq, Nat.add_mul, one_mul]
  have hD_sub : D - b = b * b + u * b := by omega
  have hu_pos : 1 ≤ u := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right b hu_pos
  have hg_le : g ≤ u := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right b u)
  let zp : Fin b → ℕ := fun p => b - 1 - p.val + (g - 1)
  let wr : Fin u → ℕ := fun r => u - 1 - r.val
  have hzp_le : ∀ p : Fin b, zp p ≤ d := by
    intro p
    have : zp p ≤ b + u := by dsimp [zp]; omega
    have : 2 * b ≤ d := Nat.mul_le_mul_right b hh2
    omega
  have hwr_le : ∀ r : Fin u, wr r ≤ u * b := by
    intro r
    have : wr r ≤ u := by dsimp [wr, sec3Wr]; omega
    have : u ≤ u * b := Nat.le_mul_of_pos_right u hb1
    omega
  let sumZp := Finset.univ.sum zp
  let sumWr := Finset.univ.sum wr
  let N_seats := sumZp + sumWr + b + u
  have hN_le : N_seats ≤ y := sec3_seats_bound hb hh2 hhb
  let core0 : Fin (z + 1) := h2Core hb1 ⟨0, hb2⟩
  have hcore0_eq : core0 = 0 := by ext; rfl
  let seatList : List (Fin (z + 1)) :=
    (List.finRange N_seats).map (fun k => h2Core hb1 ⟨k.val + 1, by omega⟩)
  have hseat_len : seatList.length = N_seats := by simp [seatList]
  have hseat_nod : seatList.Nodup := by
    apply List.Nodup.map
    · intro a b' hab
      have := h2Core_inj hb1 hab
      ext; have := congrArg Fin.val this; dsimp at this; omega
    · exact List.nodup_finRange _
  have hseat_in_core : ∀ x ∈ seatList, x.val < b * b ∧ x ≠ 0 := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by dsimp [h2Core]; omega, ?_⟩
    intro h0; have := congrArg Fin.val h0; dsimp [h2Core] at this; omega
  have hseat_ne_aux : ∀ x ∈ seatList, ∀ i : Fin d, x ≠ h2Aux hb1 i := by
    intro x hx i
    have hlt := (hseat_in_core x hx).1
    intro heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  -- Slice seatList into initHQ, initLQ, initFreeHList, initFreeLList
  let zpLens : List ℕ := (List.finRange b).map zp
  let wrLens : List ℕ := (List.finRange u).map wr
  have hzp_sum : zpLens.sum = sumZp := list_finRange_map_sum b zp
  have hwr_sum : wrLens.sum = sumWr := list_finRange_map_sum u wr
  let hqSlices := sliceList zpLens (seatList.take sumZp)
  let restAfterH := seatList.drop sumZp
  let lqSlices := sliceList wrLens (restAfterH.take sumWr)
  let restAfterL := restAfterH.drop sumWr
  let initFreeHList := restAfterL.take b
  let initFreeLList := restAfterL.drop b
  have hhq_len : hqSlices.length = b := by simp [hqSlices, sliceList_length, zpLens]
  have hlq_len : lqSlices.length = u := by simp [lqSlices, sliceList_length, wrLens]
  have hfh_len : initFreeHList.length = b := by
    simp [initFreeHList, restAfterL, restAfterH, hseat_len]; omega
  have hfl_len : initFreeLList.length = u := by
    simp [initFreeLList, restAfterL, restAfterH, hseat_len]; omega
  let initHQ : Fin b → List (Fin (z + 1)) := fun p => hqSlices[p.val]'(by rw [hhq_len]; exact p.isLt)
  let initLQ : Fin u → List (Fin (z + 1)) := fun r => lqSlices[r.val]'(by rw [hlq_len]; exact r.isLt)
  let initFreeH : Fin b → Fin (z + 1) := fun p => initFreeHList[p.val]'(by rw [hfh_len]; exact p.isLt)
  let initFreeL : Fin u → Fin (z + 1) := fun r => initFreeLList[r.val]'(by rw [hfl_len]; exact r.isLt)
  have hinitHQ_len : ∀ p : Fin b, (initHQ p).length = zp p := by
    intro p; dsimp [initHQ]
    have hsum : zpLens.sum = (seatList.take sumZp).length := by rw [hzp_sum]; simp [hseat_len]; omega
    simpa [zpLens] using sliceList_getElem_length zpLens (seatList.take sumZp) hsum p.val (by simp [zpLens])
  have hinitLQ_len : ∀ r : Fin u, (initLQ r).length = wr r := by
    intro r; dsimp [initLQ]
    have hsum : wrLens.sum = (restAfterH.take sumWr).length := by
      rw [hwr_sum]; simp [restAfterH, hseat_len]; omega
    simpa [wrLens] using sliceList_getElem_length wrLens (restAfterH.take sumWr) hsum r.val (by simp [wrLens])
  have hall_seats_eq :
      (List.finRange b).flatMap initHQ ++ (List.finRange u).flatMap initLQ ++
      (List.finRange b).map initFreeH ++ (List.finRange u).map initFreeL = seatList := by
    have h1 : (List.finRange b).flatMap initHQ = seatList.take sumZp := by
      have hm : (List.finRange b).map initHQ = hqSlices := by
        apply List.ext_getElem (by simp [hhq_len])
        intro i hi1 hi2; simp [initHQ]
      rw [list_flatMap_eq_flatten_map, hm]
      exact sliceList_flatten zpLens (seatList.take sumZp) (by rw [hzp_sum]; simp [hseat_len]; omega)
    have h2 : (List.finRange u).flatMap initLQ = restAfterH.take sumWr := by
      have hm : (List.finRange u).map initLQ = lqSlices := by
        apply List.ext_getElem (by simp [hlq_len])
        intro i hi1 hi2; simp [initLQ]
      rw [list_flatMap_eq_flatten_map, hm]
      exact sliceList_flatten wrLens (restAfterH.take sumWr) (by rw [hwr_sum]; simp [restAfterH, hseat_len]; omega)
    have h3 : (List.finRange b).map initFreeH = initFreeHList := by
      apply List.ext_getElem (by simp [hfh_len])
      intro i hi1 hi2; simp [initFreeH]
    have h4 : (List.finRange u).map initFreeL = initFreeLList := by
      apply List.ext_getElem (by simp [hfl_len])
      intro i hi1 hi2; simp [initFreeL]
    rw [h1, h2, h3, h4]
    have ha : initFreeHList ++ initFreeLList = restAfterL := List.take_append_drop _ _
    have hb' : restAfterH.take sumWr ++ restAfterL = restAfterH := List.take_append_drop _ _
    have hc : seatList.take sumZp ++ restAfterH = seatList := List.take_append_drop _ _
    rw [List.append_assoc (seatList.take sumZp ++ restAfterH.take sumWr), ha, List.append_assoc, hb', hc]
  -- ==========================================================================
  -- Clean auxPre = auxPreBot ++ expTop ++ auxPreHigh
  -- ==========================================================================
  let origSeatTop : List (Fin (z + 1)) := (List.finRange D).drop (D - b)
  have horigSeatTop_len : origSeatTop.length = b := by simp [origSeatTop]; omega
  let highRank (c : Fin (b * b)) : ℕ :=
    ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).idxOf c
  have hhighRank_lt : ∀ c : Fin (b * b), highRank c < b := by
    intro c
    have hmem : c ∈ (List.finRange (b * b)).filter (fun x => highBatch x == highBatch c) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, by simp⟩
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen : ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).length = b := by
      have := hcard (highBatch c); unfold highGroupSeq at this; simpa using this
    dsimp only [highRank]; omega
  let auxPreBot (i : Fin d) : List (Fin (z + 1)) :=
    (List.finRange u).flatMap (fun r =>
      if i.val < u * b ∧ u * b - wr r ≤ i.val then origSeatTop
      else lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)
  let auxPreHigh (i : Fin d) : List (Fin (z + 1)) :=
    (List.finRange (b * b)).map (fun c =>
      if d - zp (highBatch c) ≤ i.val then
        origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
      else h2HighCol hb1 c)
  let auxPre (i : Fin d) : List (Fin (z + 1)) :=
    auxPreBot i ++ expTop hb1 hh2 ++ auxPreHigh i
  have hauxPreBot_len : ∀ i : Fin d, (auxPreBot i).length = u * b := by
    intro i; unfold auxPreBot
    rw [List.length_flatMap]
    have : (List.finRange u).map (fun r =>
        (if i.val < u * b ∧ u * b - wr r ≤ i.val then origSeatTop else lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩).length) =
        (List.finRange u).map (fun _ => b) := by
      apply List.map_congr_left
      intro r _; split_ifs <;> simp [horigSeatTop_len, lowGroup_length]
    rw [this]; simp
  have hauxPreHigh_len : ∀ i : Fin d, (auxPreHigh i).length = b * b := by
    intro i; simp [auxPreHigh]
  have hauxPre_len : ∀ i : Fin d, (auxPre i).length = D := by
    intro i
    simp only [auxPre, List.length_append, hauxPreBot_len, hauxPreHigh_len, expTop, lowGroup_length]
    omega
  -- For untouched aux i (outside last b+u and last u of u*b), auxPre i = List.finRange D!
  have hauxPre_untouched : ∀ i : Fin d,
      ¬ (d - (b + u) ≤ i.val ∨ (i.val < u * b ∧ u * b - u ≤ i.val)) →
      auxPre i = List.finRange D := by
    intro i hnot
    push_neg at hnot
    have hbot : auxPreBot i = specBot hb1 hh2 := by
      unfold auxPreBot specBot; dsimp only [u]
      rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
      congr 1; apply List.map_congr_left
      intro r _
      have hw : sec3Wr h r ≤ h - 1 := by dsimp [sec3Wr]; omega
      have hcond : ¬ (i.val < (h - 1) * b ∧ (h - 1) * b - sec3Wr h r ≤ i.val) := by
        intro hc; have h2 := hnot.2; dsimp only [u] at h2; have := h2 hc.1; omega
      rw [if_neg hcond]
    have hhigh : auxPreHigh i = (List.finRange (b * b)).map (h2HighCol hb1) := by
      unfold auxPreHigh
      apply List.map_congr_left
      intro c _
      have hzp_bd : zp (highBatch c) ≤ b + u := by dsimp [zp]; omega
      have hcond : ¬ (d - zp (highBatch c) ≤ i.val) := by omega
      simp [hcond]
    rw [show auxPre i = auxPreBot i ++ expTop hb1 hh2 ++ auxPreHigh i from rfl,
      hbot, hhigh, ← lowListH2_eq_specBot_append_expTop hb1 hh2, ← finRange_eq_low_append_high_h2 hb1]
  -- Define sPre : Config z directly!
  let hqAll := (List.finRange b).flatMap initHQ
  let lqAll := (List.finRange u).flatMap initLQ
  have hqAll_nod : (hqAll ++ lqAll).Nodup := by
    have hnod := hseat_nod
    rw [← hall_seats_eq, List.append_assoc, List.nodup_append] at hnod
    exact hnod.1
  have hq_disj_lq : ∀ x ∈ hqAll, x ∉ lqAll := by
    rw [List.nodup_append] at hqAll_nod
    intro x hx hl; exact hqAll_nod.2.2 x hx x hl rfl
  have hq_uniq : ∀ p1 p2 : Fin b, ∀ x, x ∈ initHQ p1 → x ∈ initHQ p2 → p1 = p2 := by
    intro p1 p2 x hx1 hx2
    by_contra hne
    have hnod_hq : hqAll.Nodup := (List.nodup_append.mp hqAll_nod).1
    have hpair : ∀ (L : List (Fin b)), L.Nodup → (L.flatMap initHQ).Nodup →
        ∀ a ∈ L, ∀ c ∈ L, a ≠ c → x ∈ initHQ a → x ∈ initHQ c → False := by
      intro L
      induction L with
      | nil => intro _ _ a ha; simp at ha
      | cons hd tl ihtl =>
        intro hLn hfn a ha c hc hac hxa hxc
        rw [List.nodup_cons] at hLn
        rw [List.flatMap_cons, List.nodup_append] at hfn
        rcases List.mem_cons.mp ha with rfl | hatl
        · rcases List.mem_cons.mp hc with rfl | hctl
          · exact hac rfl
          · exact hfn.2.2 x hxa x (List.mem_flatMap.mpr ⟨c, hctl, hxc⟩) rfl
        · rcases List.mem_cons.mp hc with rfl | hctl
          · exact hfn.2.2 x hxc x (List.mem_flatMap.mpr ⟨a, hatl, hxa⟩) rfl
          · exact ihtl hLn.2 hfn.2.1 a hatl c hctl hac hxa hxc
    exact hpair (List.finRange b) (List.nodup_finRange b) hnod_hq p1 (List.mem_finRange p1)
      p2 (List.mem_finRange p2) hne hx1 hx2
  have lq_uniq : ∀ r1 r2 : Fin u, ∀ x, x ∈ initLQ r1 → x ∈ initLQ r2 → r1 = r2 := by
    intro r1 r2 x hx1 hx2
    by_contra hne
    have hnod_lq : lqAll.Nodup := (List.nodup_append.mp hqAll_nod).2.1
    have hpair : ∀ (L : List (Fin u)), L.Nodup → (L.flatMap initLQ).Nodup →
        ∀ a ∈ L, ∀ c ∈ L, a ≠ c → x ∈ initLQ a → x ∈ initLQ c → False := by
      intro L
      induction L with
      | nil => intro _ _ a ha; simp at ha
      | cons hd tl ihtl =>
        intro hLn hfn a ha c hc hac hxa hxc
        rw [List.nodup_cons] at hLn
        rw [List.flatMap_cons, List.nodup_append] at hfn
        rcases List.mem_cons.mp ha with rfl | hatl
        · rcases List.mem_cons.mp hc with rfl | hctl
          · exact hac rfl
          · exact hfn.2.2 x hxa x (List.mem_flatMap.mpr ⟨c, hctl, hxc⟩) rfl
        · rcases List.mem_cons.mp hc with rfl | hctl
          · exact hfn.2.2 x hxc x (List.mem_flatMap.mpr ⟨a, hatl, hxa⟩) rfl
          · exact ihtl hLn.2 hfn.2.1 a hatl c hctl hac hxa hxc
    exact hpair (List.finRange u) (List.nodup_finRange u) hnod_lq r1 (List.mem_finRange r1)
      r2 (List.mem_finRange r2) hne hx1 hx2
  let sPre : Config z := fun idx =>
    if hlt : idx.val < b * b then
      if idx.val = 0 then []
      else if hq : ∃ p : Fin b, idx ∈ initHQ p then
        (List.finRange D).take (D - b) ++ (highGroupSeq hb1 highBatch (Classical.choose hq)).reverse
      else if hl : ∃ r : Fin u, idx ∈ initLQ r then
        (List.finRange D).take (D - b) ++ (lowGroup hb1 ⟨(Classical.choose hl).val, by omega⟩).reverse
      else List.finRange D
    else
      auxPre ⟨idx.val - b * b, by omega⟩
  -- Prove Step 3.1: ReachLe from init z to sPre via top_slice_perm_of_global!
  have hsPre_e : sPre 0 = [] := by simp [sPre, show 0 < b * b by omega]
  have hsPre_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sPre idx).length = D := by
    intro idx hne
    dsimp [sPre]
    split_ifs with hlt h0 hq hl
    · exfalso; exact hne (by ext; exact h0)
    · rw [List.length_append, List.length_take, List.length_finRange, List.length_reverse, hcard]; omega
    · rw [List.length_append, List.length_take, List.length_finRange, List.length_reverse, lowGroup_length]; omega
    · simp
    · exact hauxPre_len _
  have hsPre_glob : Finset.univ.sum (fun idx => Multiset.ofList (init z idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (sPre idx)) := by
    -- Split into core and aux!
    have hsplit_univ : ∀ (f : Fin (z + 1) → Multiset (Fin (z + 1))),
        Finset.univ.sum f =
          Finset.univ.sum (fun j : Fin (b * b) => f (h2Core hb1 j)) +
          Finset.univ.sum (fun i : Fin d => f (h2Aux hb1 i)) := by
      intro f
      have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb1)) (Finset.univ.image (h2Aux (h := h) hb1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
        exact h2Core_ne_aux hb1 j i hi.symm
      have hunion : Finset.univ.image (h2Core (h := h) hb1) ∪ Finset.univ.image (h2Aux (h := h) hb1) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x.val < b * b
        · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
        · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ c _ h => h2Core_inj hb1 h),
        Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
    -- Core balance:
    -- ∑_core sPre + (sumZp + sumWr) • origSeatTop = ∑_core init + ∑_p (zp p • highGroupSeq p) + ∑_r (wr r • lowGroup r)
    let M_H : Multiset (Fin (z + 1)) := Finset.univ.sum (fun p : Fin b => zp p • Multiset.ofList (highGroupSeq hb1 highBatch p))
    let M_L : Multiset (Fin (z + 1)) := Finset.univ.sum (fun r : Fin u => wr r • Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩))
    let M_O : Multiset (Fin (z + 1)) := (sumZp + sumWr) • Multiset.ofList origSeatTop
    have hcore_bal :
        Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sPre (h2Core hb1 j))) + M_O =
        Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (init z (h2Core hb1 j))) + M_H + M_L := by
      -- Express both sides over Fin (b*b) by splitting hqAll, lqAll, and the rest!
      let hqFin : Finset (Fin (b * b)) := Finset.univ.filter (fun j => h2Core hb1 j ∈ hqAll)
      let lqFin : Finset (Fin (b * b)) := Finset.univ.filter (fun j => h2Core hb1 j ∈ lqAll)
      have hdisj_hl : Disjoint hqFin lqFin := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact hq_disj_lq (h2Core hb1 j) (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have hcore_diff : ∀ (f : Fin (b * b) → Multiset (Fin (z + 1))),
          Finset.univ.sum f = hqFin.sum f + lqFin.sum f + (Finset.univ \ (hqFin ∪ lqFin)).sum f := by
        intro f
        have hsub : hqFin ∪ lqFin ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj_hl]; abel
      rw [hcore_diff (fun j => Multiset.ofList (sPre (h2Core hb1 j))),
        hcore_diff (fun j => Multiset.ofList (init z (h2Core hb1 j)))]
      have hrest_eq : (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) =
          (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hnot : j ∉ hqFin ∧ j ∉ lqFin := by simpa using (Finset.mem_sdiff.mp hj).2
        have hnot_hq : ¬ ∃ p : Fin b, h2Core hb1 j ∈ initHQ p := by
          intro ⟨p, hp⟩; exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩⟩)
        have hnot_lq : ¬ ∃ r : Fin u, h2Core hb1 j ∈ initLQ r := by
          intro ⟨r, hr⟩; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hr⟩⟩)
        by_cases hj0 : j.val = 0
        · have hjz : h2Core (h := h) hb1 j = 0 := by ext; exact hj0
          rw [hjz]; simp [sPre, init, show 0 < b * b by omega]
        · have hjz : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj0 (congrArg Fin.val h0)
          have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
          have hjv0 : (h2Core (h := h) hb1 j).val ≠ 0 := hj0
          dsimp only [sPre]; simp only [hjlt, ↓reduceDIte, hjv0, ↓reduceIte, hnot_hq, hnot_lq, init, hjz, D]
      -- On hqFin: sPre replaces origSeatTop with highGroupSeq p
      have hq_bal : hqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) + sumZp • Multiset.ofList origSeatTop =
          hqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) + M_H := by
        -- Biject hqFin with hqAll via h2Core, and sum over p : Fin b!
        have hcard_hq : hqFin.card = sumZp := by
          have himg : hqFin.image (h2Core (h := h) hb1) = hqAll.toFinset := by
            ext x; simp only [Finset.mem_image, hqFin, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hx_s : x ∈ seatList := by rw [← hall_seats_eq]; simp [hqAll, hx]
              exact ⟨⟨x.val, (hseat_in_core x hx_s).1⟩, by simpa [h2Core] using hx, by ext; rfl⟩
          rw [← Finset.card_image_of_injective hqFin (h2Core_inj hb1), himg,
            List.toFinset_card_of_nodup (List.nodup_append.mp hqAll_nod).1]
          simp only [hqAll, List.length_flatMap]
          have : (List.finRange b).map (fun p => (initHQ p).length) = zpLens := by
            apply List.map_congr_left; intro p _; exact hinitHQ_len p
          rw [this, hzp_sum]
        have hsum_step : ∀ j (hj : j ∈ hqFin),
            Multiset.ofList (sPre (h2Core hb1 j)) + Multiset.ofList origSeatTop =
            Multiset.ofList (init z (h2Core hb1 j)) +
              Multiset.ofList (highGroupSeq hb1 highBatch (Classical.choose (show ∃ p : Fin b, h2Core hb1 j ∈ initHQ p from by
                have := (Finset.mem_filter.mp hj).2
                obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp this; exact ⟨p, hp⟩))) := by
          intro j hj
          have hmem : h2Core hb1 j ∈ hqAll := (Finset.mem_filter.mp hj).2
          have hmem_s : h2Core hb1 j ∈ seatList := by rw [← hall_seats_eq]; simp [hqAll, hmem]
          have hne0 : h2Core hb1 j ≠ 0 := (hseat_in_core _ hmem_s).2
          have hj0 : j.val ≠ 0 := fun h0 => hne0 (by ext; exact h0)
          have hex : ∃ p : Fin b, h2Core hb1 j ∈ initHQ p := by
            obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hmem; exact ⟨p, hp⟩
          have hsPre_j : sPre (h2Core hb1 j) =
              (List.finRange D).take (D - b) ++ (highGroupSeq hb1 highBatch (Classical.choose hex)).reverse := by
            have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
            have hjv0 : (h2Core (h := h) hb1 j).val ≠ 0 := hj0
            dsimp only [sPre]
            simp only [hjlt, ↓reduceDIte, hjv0, ↓reduceIte, hex]
          rw [hsPre_j]
          have hinit_j : init z (h2Core hb1 j) = (List.finRange D).take (D - b) ++ origSeatTop := by
            simp only [init, hne0, ↓reduceIte, origSeatTop]
            exact (List.take_append_drop (D - b) (List.finRange D)).symm
          rw [hinit_j]
          simp only [← Multiset.coe_add, Multiset.coe_reverse]
          abel
        have hsum_add : hqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) +
            hqFin.sum (fun _ => Multiset.ofList origSeatTop) =
            hqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) +
            hqFin.sum (fun j => if hex : ∃ p : Fin b, h2Core hb1 j ∈ initHQ p then
              Multiset.ofList (highGroupSeq hb1 highBatch (Classical.choose hex)) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hex : ∃ p : Fin b, h2Core hb1 j ∈ initHQ p := by
            obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp (Finset.mem_filter.mp hj).2; exact ⟨p, hp⟩
          simpa [hex] using hsum_step j hj
        rw [Finset.sum_const, hcard_hq] at hsum_add
        rw [hsum_add]
        congr 1
        -- Show fiber sum over hqFin equals M_H!
        have hfib : hqFin.sum (fun j => if hex : ∃ p : Fin b, h2Core hb1 j ∈ initHQ p then
            Multiset.ofList (highGroupSeq hb1 highBatch (Classical.choose hex)) else 0) = M_H := by
          let f_p : Fin (b * b) → Fin b := fun j =>
            if hex : ∃ p : Fin b, h2Core hb1 j ∈ initHQ p then Classical.choose hex else ⟨0, hb1⟩
          rw [← Finset.sum_fiberwise_of_maps_to (g := f_p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro p _
          have hfib_eq : hqFin.filter (fun j => f_p j = p) =
              Finset.univ.filter (fun j : Fin (b * b) => h2Core hb1 j ∈ initHQ p) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqFin]
            constructor
            · rintro ⟨hj, hfp⟩
              have hex : ∃ p' : Fin b, h2Core hb1 j ∈ initHQ p' := by
                obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hj; exact ⟨p', hp'⟩
              have hch : Classical.choose hex = p := by simpa [f_p, hex] using hfp
              rw [← hch]; exact Classical.choose_spec hex
            · intro hmem
              have hj : h2Core hb1 j ∈ hqAll := List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hmem⟩
              have hex : ∃ p' : Fin b, h2Core hb1 j ∈ initHQ p' := ⟨p, hmem⟩
              refine ⟨hj, ?_⟩
              simp only [f_p, hex, ↓reduceDIte]
              exact hq_uniq _ p _ (Classical.choose_spec hex) hmem
          have hfib_sum : (hqFin.filter (fun j => f_p j = p)).sum (fun j =>
              if hex : ∃ p' : Fin b, h2Core hb1 j ∈ initHQ p' then
                Multiset.ofList (highGroupSeq (h := h) hb1 highBatch (Classical.choose hex)) else 0) =
              (hqFin.filter (fun j => f_p j = p)).sum (fun _ => Multiset.ofList (highGroupSeq (h := h) hb1 highBatch p)) := by
            apply Finset.sum_congr rfl
            intro j hj
            have h1 := (Finset.mem_filter.mp hj)
            have hex : ∃ p' : Fin b, h2Core hb1 j ∈ initHQ p' := by
              obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp (Finset.mem_filter.mp h1.1).2; exact ⟨p', hp'⟩
            have hch : Classical.choose hex = p := by simpa [f_p, hex] using h1.2
            simp [hex, hch]
          rw [hfib_sum, Finset.sum_const, hfib_eq]
          congr 1
          have himg : (Finset.univ.filter (fun j : Fin (b * b) => h2Core hb1 j ∈ initHQ p)).image (h2Core (h := h) hb1) =
              (initHQ p).toFinset := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hx_s : x ∈ seatList := by
                rw [← hall_seats_eq]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx⟩)))
              exact ⟨⟨x.val, (hseat_in_core x hx_s).1⟩, by simpa [h2Core] using hx, by ext; rfl⟩
          have hnod_p : (initHQ p).Nodup := by
            have hnod_hq : hqAll.Nodup := (List.nodup_append.mp hqAll_nod).1
            have haux : ∀ (L : List (Fin b)), (L.flatMap initHQ).Nodup → ∀ q ∈ L, (initHQ q).Nodup := by
              intro L; induction L with
              | nil => intro _ q hq; simp at hq
              | cons a tl ihtl =>
                intro hn q hq
                rw [List.flatMap_cons, List.nodup_append] at hn
                rcases List.mem_cons.mp hq with rfl | hqtl
                · exact hn.1
                · exact ihtl hn.2.1 q hqtl
            exact haux (List.finRange b) hnod_hq p (List.mem_finRange p)
          rw [← Finset.card_image_of_injective _ (h2Core_inj hb1), himg, List.toFinset_card_of_nodup hnod_p, hinitHQ_len p]
        exact hfib
      -- On lqFin: exact same argument for lowGroup r!
      have lq_bal : lqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) + sumWr • Multiset.ofList origSeatTop =
          lqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) + M_L := by
        have hcard_lq : lqFin.card = sumWr := by
          have himg : lqFin.image (h2Core (h := h) hb1) = lqAll.toFinset := by
            ext x; simp only [Finset.mem_image, lqFin, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hx_s : x ∈ seatList := by rw [← hall_seats_eq]; simp [lqAll, hx]
              exact ⟨⟨x.val, (hseat_in_core x hx_s).1⟩, by simpa [h2Core] using hx, by ext; rfl⟩
          rw [← Finset.card_image_of_injective lqFin (h2Core_inj hb1), himg,
            List.toFinset_card_of_nodup (List.nodup_append.mp hqAll_nod).2.1]
          simp only [lqAll, List.length_flatMap]
          have : (List.finRange u).map (fun r => (initLQ r).length) = wrLens := by
            apply List.map_congr_left; intro r _; exact hinitLQ_len r
          rw [this, hwr_sum]
        have hsum_add : lqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) +
            lqFin.sum (fun _ => Multiset.ofList origSeatTop) =
            lqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) +
            lqFin.sum (fun j => if hex : ∃ r : Fin u, h2Core hb1 j ∈ initLQ r then
              Multiset.ofList (lowGroup hb1 ⟨(Classical.choose hex).val, by have := (Classical.choose hex).isLt; omega⟩) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hmem : h2Core hb1 j ∈ lqAll := (Finset.mem_filter.mp hj).2
          have hmem_s : h2Core hb1 j ∈ seatList := by rw [← hall_seats_eq]; simp [lqAll, hmem]
          have hne0 : h2Core hb1 j ≠ 0 := (hseat_in_core _ hmem_s).2
          have hj0 : j.val ≠ 0 := fun h0 => hne0 (by ext; exact h0)
          have hnot_hq : ¬ ∃ p : Fin b, h2Core hb1 j ∈ initHQ p := by
            intro ⟨p, hp⟩
            exact hq_disj_lq (h2Core hb1 j) (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩) hmem
          have hex : ∃ r : Fin u, h2Core hb1 j ∈ initLQ r := by
            obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hmem; exact ⟨r, hr⟩
          have hsPre_j : sPre (h2Core hb1 j) =
              (List.finRange D).take (D - b) ++ (lowGroup hb1 ⟨(Classical.choose hex).val, by have := (Classical.choose hex).isLt; omega⟩).reverse := by
            have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
            have hjv0 : (h2Core (h := h) hb1 j).val ≠ 0 := hj0
            dsimp only [sPre]
            simp only [hjlt, ↓reduceDIte, hjv0, ↓reduceIte, hnot_hq, hex]
          have hinit_j : init z (h2Core hb1 j) = (List.finRange D).take (D - b) ++ origSeatTop := by
            simp only [init, hne0, ↓reduceIte, origSeatTop]
            exact (List.take_append_drop (D - b) (List.finRange D)).symm
          rw [hsPre_j, hinit_j]
          simp only [hex, ↓reduceDIte, ← Multiset.coe_add, Multiset.coe_reverse]
          abel
        rw [Finset.sum_const, hcard_lq] at hsum_add
        rw [hsum_add]
        congr 1
        let f_r : Fin (b * b) → Fin u := fun j =>
          if hex : ∃ r : Fin u, h2Core hb1 j ∈ initLQ r then Classical.choose hex else ⟨0, hu_pos⟩
        rw [← Finset.sum_fiberwise_of_maps_to (g := f_r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro r _
        have hfib_eq : lqFin.filter (fun j => f_r j = r) =
            Finset.univ.filter (fun j : Fin (b * b) => h2Core hb1 j ∈ initLQ r) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lqFin]
          constructor
          · rintro ⟨hj, hfr⟩
            have hex : ∃ r' : Fin u, h2Core hb1 j ∈ initLQ r' := by
              obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp hj; exact ⟨r', hr'⟩
            have hch : Classical.choose hex = r := by simpa [f_r, hex] using hfr
            rw [← hch]; exact Classical.choose_spec hex
          · intro hmem
            have hj : h2Core hb1 j ∈ lqAll := List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hmem⟩
            have hex : ∃ r' : Fin u, h2Core hb1 j ∈ initLQ r' := ⟨r, hmem⟩
            refine ⟨hj, ?_⟩
            simp only [f_r, hex, ↓reduceDIte]
            exact lq_uniq _ r _ (Classical.choose_spec hex) hmem
        have hfib_sum : (lqFin.filter (fun j => f_r j = r)).sum (fun j =>
            if hex : ∃ r' : Fin u, h2Core hb1 j ∈ initLQ r' then
              Multiset.ofList (lowGroup (h := h) hb1 ⟨(Classical.choose hex).val, by have := (Classical.choose hex).isLt; omega⟩) else 0) =
            (lqFin.filter (fun j => f_r j = r)).sum (fun _ => Multiset.ofList (lowGroup (h := h) hb1 ⟨r.val, by have := r.isLt; omega⟩)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have h1 := Finset.mem_filter.mp hj
          have hex : ∃ r' : Fin u, h2Core hb1 j ∈ initLQ r' := by
            obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp (Finset.mem_filter.mp h1.1).2; exact ⟨r', hr'⟩
          have hch : Classical.choose hex = r := by simpa [f_r, hex] using h1.2
          simp [hex, hch]
        trans (lqFin.filter (fun j => f_r j = r)).sum (fun _ => Multiset.ofList (lowGroup (h := h) hb1 ⟨r.val, by have := r.isLt; omega⟩))
        · exact hfib_sum
        rw [Finset.sum_const, hfib_eq]
        congr 1
        have himg : (Finset.univ.filter (fun j : Fin (b * b) => h2Core hb1 j ∈ initLQ r)).image (h2Core (h := h) hb1) =
            (initLQ r).toFinset := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hx_s : x ∈ seatList := by
              rw [← hall_seats_eq]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx⟩)))
            exact ⟨⟨x.val, (hseat_in_core x hx_s).1⟩, by simpa [h2Core] using hx, by ext; rfl⟩
        have hnod_r : (initLQ r).Nodup := by
          have hnod_lq : lqAll.Nodup := (List.nodup_append.mp hqAll_nod).2.1
          have haux : ∀ (L : List (Fin u)), (L.flatMap initLQ).Nodup → ∀ q ∈ L, (initLQ q).Nodup := by
            intro L; induction L with
            | nil => intro _ q hq; simp at hq
            | cons a tl ihtl =>
              intro hn q hq
              rw [List.flatMap_cons, List.nodup_append] at hn
              rcases List.mem_cons.mp hq with rfl | hqtl
              · exact hn.1
              · exact ihtl hn.2.1 q hqtl
          exact haux (List.finRange u) hnod_lq r (List.mem_finRange r)
        rw [← Finset.card_image_of_injective _ (h2Core_inj hb1), himg, List.toFinset_card_of_nodup hnod_r, hinitLQ_len r]
      rw [hrest_eq]
      have hMO : M_O = sumZp • Multiset.ofList origSeatTop + sumWr • Multiset.ofList origSeatTop := add_smul _ _ _
      rw [hMO]
      calc hqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) +
            lqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) +
            (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) +
            (sumZp • Multiset.ofList origSeatTop + sumWr • Multiset.ofList origSeatTop)
          = (hqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) + sumZp • Multiset.ofList origSeatTop) +
            (lqFin.sum (fun j => Multiset.ofList (sPre (h2Core hb1 j))) + sumWr • Multiset.ofList origSeatTop) +
            (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) := by abel
        _ = (hqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) + M_H) +
            (lqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) + M_L) +
            (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) := by
              rw [hq_bal, lq_bal]
        _ = hqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) +
            lqFin.sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) +
            (Finset.univ \ (hqFin ∪ lqFin)).sum (fun j => Multiset.ofList (init z (h2Core hb1 j))) + M_H + M_L := by abel
    -- Aux balance:
    -- ∑_aux sPre + M_H + M_L = ∑_aux init + M_O!
    have haux_bal :
        Finset.univ.sum (fun i : Fin d => Multiset.ofList (sPre (h2Aux hb1 i))) + M_H + M_L =
        Finset.univ.sum (fun i : Fin d => Multiset.ofList (init z (h2Aux hb1 i))) + M_O := by
      have hsPre_aux : ∀ i : Fin d, sPre (h2Aux hb1 i) = auxPre i := by
        intro i; dsimp [sPre, h2Aux]
        have hnot : ¬ (b * b + i.val < b * b) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hinit_aux : ∀ i : Fin d, init z (h2Aux hb1 i) =
          specBot hb1 hh2 ++ expTop hb1 hh2 ++ (List.finRange (b * b)).map (h2HighCol hb1) := by
        intro i
        have hne : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        dsimp only [z]
        rw [init, if_neg hne, finRange_eq_low_append_high_h2 hb1, lowListH2_eq_specBot_append_expTop hb1 hh2]
      simp_rw [hsPre_aux, hinit_aux, auxPre, ← Multiset.coe_add, Finset.sum_add_distrib]
      -- Part A (bot): ∑_i auxPreBot i + M_L = ∑_i specBot + sumWr • origSeatTop!
      have hbot_bal : Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreBot i)) + M_L =
          Finset.univ.sum (fun _ : Fin d => Multiset.ofList (specBot hb1 hh2)) + sumWr • Multiset.ofList origSeatTop := by
        have hbot_i : ∀ i : Fin d, Multiset.ofList (auxPreBot i) =
            Finset.univ.sum (fun r : Fin u =>
              if i.val < u * b ∧ u * b - wr r ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) := by
          intro i; unfold auxPreBot
          rw [multiset_flatMap_eq_sum, list_finRange_map_sum]
          apply Finset.sum_congr rfl; intro r _; split_ifs <;> rfl
        have hspec_i : Multiset.ofList (specBot hb1 hh2) =
            Finset.univ.sum (fun r : Fin u => Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) := by
          unfold specBot; rw [multiset_flatMap_eq_sum, list_finRange_map_sum]
        simp_rw [hbot_i, hspec_i]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        have hML_sum : M_L = Finset.univ.sum (fun r : Fin u => wr r • Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) := rfl
        have hsumWr_smul : sumWr • Multiset.ofList origSeatTop =
            Finset.univ.sum (fun r : Fin u => wr r • Multiset.ofList origSeatTop) := by
          dsimp [sumWr]; rw [Finset.sum_smul]
        rw [hML_sum, hsumWr_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        let S_r := Finset.univ.filter (fun i : Fin d => i.val < u * b ∧ u * b - wr r ≤ i.val)
        have hcard_Sr : S_r.card = wr r := by
          have himg : S_r.image Fin.val = Finset.Ico (u * b - wr r) (u * b) := by
            ext x; simp only [Finset.mem_image, S_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
            constructor
            · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
            · rintro ⟨h1, h2⟩
              exact ⟨⟨x, by omega⟩, ⟨h2, h1⟩, rfl⟩
          rw [← Finset.card_image_of_injective S_r Fin.val_injective, himg, Nat.card_Ico]
          have := hwr_le r; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < u * b ∧ u * b - wr r ≤ i.val)]
        have h1 : (Finset.univ.filter (fun i : Fin d => i.val < u * b ∧ u * b - wr r ≤ i.val)).sum
            (fun i => if i.val < u * b ∧ u * b - wr r ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) = wr r • Multiset.ofList origSeatTop := by
          rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_filter.mp hi).2), Finset.sum_const, hcard_Sr]
        have h2 : (Finset.univ.filter (fun i : Fin d => ¬ (i.val < u * b ∧ u * b - wr r ≤ i.val))).sum
            (fun i => if i.val < u * b ∧ u * b - wr r ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) + wr r • Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩) =
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) := by
          rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)]
          let lgR : Multiset (Fin (z + 1)) := Multiset.ofList (lowGroup (h := h) hb1 ⟨r.val, by have := r.isLt; omega⟩)
          have hsplit_r := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
            (fun i : Fin d => i.val < u * b ∧ u * b - wr r ≤ i.val) (fun _ => lgR)
          have hS_const : S_r.sum (fun _ => lgR) = wr r • lgR := by rw [Finset.sum_const, hcard_Sr]
          calc (Finset.univ.filter (fun i : Fin d => ¬ (i.val < u * b ∧ u * b - wr r ≤ i.val))).sum (fun _ => lgR) + wr r • lgR
              = (Finset.univ.filter (fun i : Fin d => ¬ (i.val < u * b ∧ u * b - wr r ≤ i.val))).sum (fun _ => lgR) + S_r.sum (fun _ => lgR) := by rw [hS_const]
            _ = S_r.sum (fun _ => lgR) + (Finset.univ.filter (fun i : Fin d => ¬ (i.val < u * b ∧ u * b - wr r ≤ i.val))).sum (fun _ => lgR) := add_comm _ _
            _ = Finset.univ.sum (fun _ => lgR) := hsplit_r
        rw [h1]
        calc wr r • Multiset.ofList origSeatTop +
              (Finset.univ.filter (fun i : Fin d => ¬(i.val < u * b ∧ u * b - wr r ≤ i.val))).sum
                (fun i => if i.val < u * b ∧ u * b - wr r ≤ i.val then Multiset.ofList origSeatTop
                  else Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) +
              wr r • Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)
            = ((Finset.univ.filter (fun i : Fin d => ¬(i.val < u * b ∧ u * b - wr r ≤ i.val))).sum
                (fun i => if i.val < u * b ∧ u * b - wr r ≤ i.val then Multiset.ofList origSeatTop
                  else Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) +
                wr r • Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) +
              wr r • Multiset.ofList origSeatTop := by abel
          _ = Finset.univ.sum (fun _ : Fin d => Multiset.ofList (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩)) +
              wr r • Multiset.ofList origSeatTop := by rw [h2]
      -- Part B (high): ∑_i auxPreHigh i + M_H = ∑_i highList + sumZp • origSeatTop!
      have hhigh_bal : Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreHigh i)) + M_H =
          Finset.univ.sum (fun _ : Fin d => Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb1))) +
          sumZp • Multiset.ofList origSeatTop := by
        -- For each p : Fin b, mapping highRank over {c | highBatch c = p} is a bijection to Fin b!
        have hhigh_i : ∀ i : Fin d, Multiset.ofList (auxPreHigh i) =
            Finset.univ.sum (fun p : Fin b =>
              if d - zp p ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (highGroupSeq hb1 highBatch p)) := by
          intro i
          -- Express auxPreHigh i as sum over c : Fin (b*b) of singleton, then fiberwise over p = highBatch c!
          have hsing : ∀ (L : List (Fin (b * b))) (g : Fin (b * b) → Fin (z + 1)),
              Multiset.ofList (L.map g) = (L.map (fun c => ({g c} : Multiset (Fin (z + 1))))).sum := by
            intro L g; induction L with
            | nil => simp
            | cons a tl ihtl => simp [← ihtl]
          unfold auxPreHigh
          rw [hsing, list_finRange_map_sum,
            ← Finset.sum_fiberwise_of_maps_to (g := highBatch) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro p _
          let Fp := Finset.univ.filter (fun c : Fin (b * b) => highBatch c = p)
          let Lp := (List.finRange (b * b)).filter (fun c => highBatch c == p)
          have hLp_nod : Lp.Nodup := (List.nodup_finRange _).filter _
          have hLp_len : Lp.length = b := by
            have := hcard p; unfold highGroupSeq at this; simpa [Lp] using this
          have hLp_toFinset : Lp.toFinset = Fp := by ext c; simp [Lp, Fp]
          by_cases hcond : d - zp p ≤ i.val
          · simp only [hcond, ↓reduceIte]
            -- Easier: rewrite Fp = Lp.toFinset, sum over Fin b via Lp[k]!
            have hsum_Lp : Fp.sum (fun c => ({if d - zp (highBatch c) ≤ i.val then
                origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
                else h2HighCol hb1 c} : Multiset (Fin (z + 1)))) =
                Finset.univ.sum (fun k : Fin b => ({origSeatTop[k.val]'(by rw [horigSeatTop_len]; exact k.isLt)} : Multiset (Fin (z + 1)))) := by
              refine Finset.sum_nbij'
                (fun c => ⟨highRank c, hhighRank_lt c⟩)
                (fun k => Lp[k.val]'(by rw [hLp_len]; exact k.isLt)) ?_ ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro k _
                rw [← hLp_toFinset, List.mem_toFinset]; exact List.getElem_mem _
              · intro c hc
                have hpc : highBatch c = p := (Finset.mem_filter.mp hc).2
                have hrk : highRank c = Lp.idxOf c := by simp [highRank, Lp, hpc]
                have hmem : c ∈ Lp := by rw [← List.mem_toFinset, hLp_toFinset]; exact hc
                simp only [hrk]
                exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
              · intro k _
                have hmem : Lp[k.val]'(by rw [hLp_len]; exact k.isLt) ∈ Lp := List.getElem_mem _
                have hpc : highBatch (Lp[k.val]'(by rw [hLp_len]; exact k.isLt)) = p := by
                  simpa [Lp] using (List.mem_filter.mp hmem).2
                ext; dsimp [highRank]
                have : (List.finRange (b * b)).filter (fun x => highBatch x == highBatch (Lp[k.val]'(by rw [hLp_len]; exact k.isLt))) = Lp := by
                  simp [Lp, hpc]
                rw [this]
                exact List.Nodup.idxOf_getElem hLp_nod k.val (by rw [hLp_len]; exact k.isLt)
              · intro c hc
                have hpc : highBatch c = p := (Finset.mem_filter.mp hc).2
                simp [hpc, hcond]
            rw [hsum_Lp]
            have htop_eq : origSeatTop = (List.finRange b).map (fun k => origSeatTop[k.val]'(by rw [horigSeatTop_len]; exact k.isLt)) := by
              apply List.ext_getElem (by simp [horigSeatTop_len])
              intro k hk1 hk2; simp
            have hsing_b : ∀ (L : List (Fin b)) (g : Fin b → Fin (z + 1)),
                Multiset.ofList (L.map g) = (L.map (fun c => ({g c} : Multiset (Fin (z + 1))))).sum := by
              intro L g; induction L with
              | nil => simp
              | cons a tl ihtl => simp [← ihtl]
            conv_rhs => rw [htop_eq]
            rw [hsing_b, list_finRange_map_sum]
          · simp only [hcond, ↓reduceIte]
            have hsum_Lp : Fp.sum (fun c => ({if d - zp (highBatch c) ≤ i.val then
                origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
                else h2HighCol hb1 c} : Multiset (Fin (z + 1)))) =
                Fp.sum (fun c => ({h2HighCol hb1 c} : Multiset (Fin (z + 1)))) := by
              apply Finset.sum_congr rfl
              intro c hc
              have hpc : highBatch c = p := (Finset.mem_filter.mp hc).2
              simp [hpc, hcond]
            rw [hsum_Lp, ← hLp_toFinset]
            have hperm : Lp.toFinset.toList.Perm Lp :=
              (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hLp_nod).mpr (fun x => by simp)
            rw [← Finset.sum_map_toList, (hperm.map _).sum_eq]
            unfold highGroupSeq
            rw [hsing]
        have hhigh_orig : Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb1)) =
            Finset.univ.sum (fun p : Fin b => Multiset.ofList (highGroupSeq (h := h) hb1 highBatch p)) := by
          have hsing : ∀ (L : List (Fin (b * b))) (g : Fin (b * b) → Fin (z + 1)),
              Multiset.ofList (L.map g) = (L.map (fun c => ({g c} : Multiset (Fin (z + 1))))).sum := by
            intro L g; induction L with
            | nil => simp
            | cons a tl ihtl => simp [← ihtl]
          rw [hsing, list_finRange_map_sum,
            ← Finset.sum_fiberwise_of_maps_to (g := highBatch) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro p _
          let Lp := (List.finRange (b * b)).filter (fun c => highBatch c == p)
          have hLp_nod : Lp.Nodup := (List.nodup_finRange _).filter _
          have hLp_toFinset : Lp.toFinset = Finset.univ.filter (fun c : Fin (b * b) => highBatch c = p) := by
            ext c; simp [Lp]
          rw [← hLp_toFinset, ← Finset.sum_map_toList]
          have hperm : Lp.toFinset.toList.Perm Lp :=
            (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hLp_nod).mpr (fun x => by simp)
          rw [(hperm.map _).sum_eq]; unfold highGroupSeq; rw [hsing]
        simp_rw [hhigh_i, hhigh_orig]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        have hMH_sum : M_H = Finset.univ.sum (fun p : Fin b => zp p • Multiset.ofList (highGroupSeq hb1 highBatch p)) := rfl
        have hsumZp_smul : sumZp • Multiset.ofList origSeatTop =
            Finset.univ.sum (fun p : Fin b => zp p • Multiset.ofList origSeatTop) := by
          dsimp [sumZp]; rw [Finset.sum_smul]
        rw [hMH_sum, hsumZp_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        let S_p := Finset.univ.filter (fun i : Fin d => d - zp p ≤ i.val)
        have hcard_Sp : S_p.card = zp p := by
          have himg : S_p.image Fin.val = Finset.Ico (d - zp p) d := by
            ext x; simp only [Finset.mem_image, S_p, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
            constructor
            · rintro ⟨i, h1, rfl⟩; exact ⟨h1, i.isLt⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
          rw [← Finset.card_image_of_injective S_p Fin.val_injective, himg, Nat.card_Ico]
          have := hzp_le p; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => d - zp p ≤ i.val)]
        have h1 : (Finset.univ.filter (fun i : Fin d => d - zp p ≤ i.val)).sum
            (fun i => if d - zp p ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (highGroupSeq hb1 highBatch p)) = zp p • Multiset.ofList origSeatTop := by
          rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_filter.mp hi).2), Finset.sum_const, hcard_Sp]
        have h2 : (Finset.univ.filter (fun i : Fin d => ¬ (d - zp p ≤ i.val))).sum
            (fun i => if d - zp p ≤ i.val then Multiset.ofList origSeatTop
              else Multiset.ofList (highGroupSeq hb1 highBatch p)) + zp p • Multiset.ofList (highGroupSeq hb1 highBatch p) =
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (highGroupSeq hb1 highBatch p)) := by
          rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)]
          let hgP : Multiset (Fin (z + 1)) := Multiset.ofList (highGroupSeq (h := h) hb1 highBatch p)
          have hsplit_p := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
            (fun i : Fin d => d - zp p ≤ i.val) (fun _ => hgP)
          have hS_const : S_p.sum (fun _ => hgP) = zp p • hgP := by rw [Finset.sum_const, hcard_Sp]
          calc (Finset.univ.filter (fun i : Fin d => ¬ (d - zp p ≤ i.val))).sum (fun _ => hgP) + zp p • hgP
              = (Finset.univ.filter (fun i : Fin d => ¬ (d - zp p ≤ i.val))).sum (fun _ => hgP) + S_p.sum (fun _ => hgP) := by rw [hS_const]
            _ = S_p.sum (fun _ => hgP) + (Finset.univ.filter (fun i : Fin d => ¬ (d - zp p ≤ i.val))).sum (fun _ => hgP) := add_comm _ _
            _ = Finset.univ.sum (fun _ => hgP) := hsplit_p
        rw [h1]
        calc zp p • Multiset.ofList origSeatTop +
              (Finset.univ.filter (fun i : Fin d => ¬(d - zp p ≤ i.val))).sum
                (fun i => if d - zp p ≤ i.val then Multiset.ofList origSeatTop
                  else Multiset.ofList (highGroupSeq hb1 highBatch p)) +
              zp p • Multiset.ofList (highGroupSeq hb1 highBatch p)
            = ((Finset.univ.filter (fun i : Fin d => ¬(d - zp p ≤ i.val))).sum
                (fun i => if d - zp p ≤ i.val then Multiset.ofList origSeatTop
                  else Multiset.ofList (highGroupSeq hb1 highBatch p)) +
                zp p • Multiset.ofList (highGroupSeq hb1 highBatch p)) +
              zp p • Multiset.ofList origSeatTop := by abel
          _ = Finset.univ.sum (fun _ : Fin d => Multiset.ofList (highGroupSeq hb1 highBatch p)) +
              zp p • Multiset.ofList origSeatTop := by rw [h2]
      have hMO : M_O = sumZp • Multiset.ofList origSeatTop + sumWr • Multiset.ofList origSeatTop := add_smul _ _ _
      rw [hMO]
      calc Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreBot i)) +
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (expTop hb1 hh2)) +
            Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreHigh i)) + M_H + M_L
          = (Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreBot i)) + M_L) +
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (expTop hb1 hh2)) +
            (Finset.univ.sum (fun i : Fin d => Multiset.ofList (auxPreHigh i)) + M_H) := by abel
        _ = (Finset.univ.sum (fun _ : Fin d => Multiset.ofList (specBot hb1 hh2)) + sumWr • Multiset.ofList origSeatTop) +
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (expTop hb1 hh2)) +
            (Finset.univ.sum (fun _ : Fin d => Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb1))) +
              sumZp • Multiset.ofList origSeatTop) := by rw [hbot_bal, hhigh_bal]
        _ = Finset.univ.sum (fun _ : Fin d => Multiset.ofList (specBot hb1 hh2)) +
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList (expTop hb1 hh2)) +
            Finset.univ.sum (fun _ : Fin d => Multiset.ofList ((List.finRange (b * b)).map (h2HighCol hb1))) +
            (sumZp • Multiset.ofList origSeatTop + sumWr • Multiset.ofList origSeatTop) := by abel
    rw [hsplit_univ, hsplit_univ]
    apply add_right_cancel (b := M_O + M_H + M_L)
    calc Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (init z (h2Core hb1 j))) +
          Finset.univ.sum (fun i : Fin d => Multiset.ofList (init z (h2Aux hb1 i))) + (M_O + M_H + M_L)
        = (Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (init z (h2Core hb1 j))) + M_H + M_L) +
          (Finset.univ.sum (fun i : Fin d => Multiset.ofList (init z (h2Aux hb1 i))) + M_O) := by abel
      _ = (Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sPre (h2Core hb1 j))) + M_O) +
          (Finset.univ.sum (fun i : Fin d => Multiset.ofList (sPre (h2Aux hb1 i))) + M_H + M_L) := by
            rw [← hcore_bal, ← haux_bal]
      _ = Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sPre (h2Core hb1 j))) +
          Finset.univ.sum (fun i : Fin d => Multiset.ofList (sPre (h2Aux hb1 i))) + (M_O + M_H + M_L) := by abel
  -- Call top_slice_perm_of_global for Step 3.1 (init z -> sPre)!
  let lenPre : Fin (z + 1) → ℕ := fun idx =>
    if hlt : idx.val < b * b then
      if idx.val = 0 then 0
      else if idx ∈ hqAll ∨ idx ∈ lqAll then b else 0
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      if d - (b + u) ≤ i.val ∨ (i.val < u * b ∧ u * b - u ≤ i.val) then D else 0
  have hlenPre_le : ∀ idx, lenPre idx ≤ D := by
    intro idx; dsimp [lenPre]; split_ifs <;> omega
  have hbotPre : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
      (init z idx).take (D - lenPre idx) = (sPre idx).take (D - lenPre idx) := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · have h0 : idx.val ≠ 0 := fun h => hne (by ext; exact h)
      by_cases hmem : idx ∈ hqAll ∨ idx ∈ lqAll
      · have hlen_eq : lenPre idx = b := by dsimp only [lenPre]; simp [hlt, h0, hmem]
        rw [hlen_eq]
        simp only [init, hne, ↓reduceIte]
        have htk_len : ((List.finRange D).take (D - b)).length = D - b := by simp
        dsimp only [sPre]; simp only [hlt, ↓reduceDIte, h0, ↓reduceIte]
        split_ifs with hq hl
        · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
        · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
        · exfalso
          rcases hmem with hm | hm
          · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm; exact hq ⟨p, hp⟩
          · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hm; exact hl ⟨r, hr⟩
      · have hlen_eq : lenPre idx = 0 := by dsimp only [lenPre]; rw [dif_pos hlt, if_neg h0, if_neg hmem]
        rw [hlen_eq, Nat.sub_zero]
        have hnot_hq : ¬ ∃ p : Fin b, idx ∈ initHQ p := fun ⟨p, hp⟩ => hmem (Or.inl (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩))
        have hnot_lq : ¬ ∃ r : Fin u, idx ∈ initLQ r := fun ⟨r, hr⟩ => hmem (Or.inr (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hr⟩))
        simp only [init, hne, ↓reduceIte]; dsimp only [sPre]; rw [dif_pos hlt, if_neg h0, dif_neg hnot_hq, dif_neg hnot_lq]
    · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
      by_cases htouch : d - (b + u) ≤ ii.val ∨ (ii.val < u * b ∧ u * b - u ≤ ii.val)
      · have hlen_eq : lenPre idx = D := by dsimp only [lenPre]; rw [dif_neg hlt, if_pos htouch]
        rw [hlen_eq, Nat.sub_self]; simp
      · have hlen_eq : lenPre idx = 0 := by dsimp only [lenPre]; rw [dif_neg hlt, if_neg htouch]
        rw [hlen_eq, Nat.sub_zero]
        simp only [init, hne, ↓reduceIte, sPre, hlt, ↓reduceDIte]
        rw [hauxPre_untouched ii htouch]
  have hVPre : (Finset.univ.erase (0 : Fin (z + 1))).sum lenPre ≤ 4 * b * b * b := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (z + 1))) (fun idx => idx.val < b * b)]
    let corePart := (Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => idx.val < b * b)
    let auxPart := (Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ (idx.val < b * b))
    have hcore_le : corePart.sum lenPre ≤ b * b * b := by
      calc corePart.sum lenPre
          ≤ corePart.sum (fun _ => b) := Finset.sum_le_sum (fun idx hidx => by
              have hlt : idx.val < b * b := (Finset.mem_filter.mp hidx).2
              dsimp [lenPre]; simp only [hlt, ↓reduceDIte]; split_ifs <;> omega)
        _ = corePart.card * b := by simp
        _ ≤ (b * b) * b := by
            apply Nat.mul_le_mul_right b
            have : corePart.card ≤ (Finset.univ.image (h2Core (h := h) hb1)).card := by
              apply Finset.card_le_card; intro x hx
              exact Finset.mem_image.mpr ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, by ext; rfl⟩
            exact this.trans (Finset.card_image_le.trans (by simp))
        _ = b * b * b := by ring
    have haux_le : auxPart.sum lenPre ≤ (b + 2 * u) * D := by
      let touched := auxPart.filter (fun idx =>
        d - (b + u) ≤ idx.val - b * b ∨ (idx.val - b * b < u * b ∧ u * b - u ≤ idx.val - b * b))
      have hsum_eq : auxPart.sum lenPre = touched.sum lenPre := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro idx hidx hnot
        have hge : ¬ (idx.val < b * b) := (Finset.mem_filter.mp hidx).2
        have hc : ¬ (d - (b + u) ≤ idx.val - b * b ∨ (idx.val - b * b < u * b ∧ u * b - u ≤ idx.val - b * b)) :=
          fun hc => hnot (Finset.mem_filter.mpr ⟨hidx, hc⟩)
        dsimp [lenPre]; simp only [hge, ↓reduceDIte, hc, ↓reduceIte]
      rw [hsum_eq]
      have hcard_t : touched.card ≤ b + 2 * u := by
        let S1 := Finset.Ico (b * b + (d - (b + u))) (b * b + d)
        let S2 := Finset.Ico (b * b + (u * b - u)) (b * b + u * b)
        have hsub : touched.image Fin.val ⊆ S1 ∪ S2 := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
          have h1 := Finset.mem_filter.mp hidx
          have hge : ¬ (idx.val < b * b) := (Finset.mem_filter.mp h1.1).2
          have hltD : idx.val < b * b + d := by have := idx.isLt; omega
          rcases h1.2 with ha | hb'
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hltD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [← Finset.card_image_of_injective touched Fin.val_injective]
        calc (touched.image Fin.val).card
            ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
          _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
          _ ≤ (b + u) + u := by simp only [S1, S2, Nat.card_Ico]; omega
          _ = b + 2 * u := by ring
      calc touched.sum lenPre
          ≤ touched.sum (fun _ => D) := Finset.sum_le_sum (fun idx _ => hlenPre_le idx)
        _ = touched.card * D := by simp
        _ ≤ (b + 2 * u) * D := Nat.mul_le_mul_right D hcard_t
    have h4 : 4 * (b + 2 * u) ≤ 6 * b := by omega
    have h5 : 4 * D ≤ 5 * (b * b) := by
      have : 4 * (h * b) ≤ b * b := by have := Nat.mul_le_mul_right b hhb; linarith
      omega
    have h6 : (b + 2 * u) * D ≤ 3 * b * b * b := by nlinarith only [h4, h5]
    have h7 : corePart.sum lenPre + auxPart.sum lenPre ≤ 4 * b * b * b := by linarith only [hcore_le, haux_le, h6]
    exact h7
  have hroom_pre : 5 * (4 * b * b * b / D + 1) + 3 ≤ z := by
    have hdiv : 4 * b * b * b / D ≤ 4 * b :=
      Nat.div_le_of_le_mul (by
      have hbbD : b * b ≤ D := by omega
      nlinarith only [hbbD])
    have h20 : 20 * b + 9 ≤ b * b := by nlinarith only [hb]
    have : 20 * b + 8 ≤ b * b - 1 := by omega
    omega
  have hr_pre : ReachLe z (300 * (4 * b * b * b / D + 1) * D * bitLen D) (init z) sPre :=
    top_slice_perm_of_global (e := (0 : Fin (z + 1))) (by simp [init]) hsPre_e
      (fun idx hne => by simp [init, hne, D]) hsPre_full hsPre_glob
      lenPre hlenPre_le hbotPre (4 * b * b * b) hVPre hroom_pre

  refine ⟨sPre, initHQ, initLQ, initFreeH, initFreeL, hr_pre, hsPre_e, hall_seats_eq, hinitHQ_len, hinitLQ_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_s : x ∈ seatList := by
      rw [← hall_seats_eq]
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h2
    have hx_core := hseat_in_core x hx_s
    have hnot_hl : x ∉ hqAll ++ lqAll := by
      have hnod := hseat_nod
      rw [← hall_seats_eq, List.append_assoc, List.nodup_append] at hnod
      intro hm; exact hnod.2.2 x hm x hx rfl
    have hnot_hq : ¬ ∃ p : Fin b, x ∈ initHQ p := fun ⟨p, hp⟩ => hnot_hl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩))
    have hnot_lq : ¬ ∃ r : Fin u, x ∈ initLQ r := fun ⟨r, hr⟩ => hnot_hl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hr⟩))
    have hx0 : x.val ≠ 0 := fun h0 => hx_core.2 (by ext; exact h0)
    dsimp only [sPre]; rw [dif_pos hx_core.1, if_neg hx0, dif_neg hnot_hq, dif_neg hnot_lq]
    exact (List.take_append_drop (D - b) (List.finRange D)).symm
  · intro p k hk
    have hx_mem : (initHQ p)[k]'hk ∈ initHQ p := List.getElem_mem hk
    have hx_hq : (initHQ p)[k]'hk ∈ hqAll := List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx_mem⟩
    have hx_s : (initHQ p)[k]'hk ∈ seatList := by rw [← hall_seats_eq]; simp [hqAll, hx_hq]
    have hx_core := hseat_in_core _ hx_s
    have hx0 : ((initHQ p)[k]'hk).val ≠ 0 := fun h0 => hx_core.2 (by ext; exact h0)
    have hex : ∃ p' : Fin b, (initHQ p)[k]'hk ∈ initHQ p' := ⟨p, hx_mem⟩
    have hch : Classical.choose hex = p := hq_uniq _ p _ (Classical.choose_spec hex) hx_mem
    dsimp only [sPre]; rw [dif_pos hx_core.1, if_neg hx0, dif_pos hex, hch]
  · intro r k hk
    have hx_mem : (initLQ r)[k]'hk ∈ initLQ r := List.getElem_mem hk
    have hx_lq : (initLQ r)[k]'hk ∈ lqAll := List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩
    have hx_s : (initLQ r)[k]'hk ∈ seatList := by rw [← hall_seats_eq]; simp [lqAll, hx_lq]
    have hx_core := hseat_in_core _ hx_s
    have hx0 : ((initLQ r)[k]'hk).val ≠ 0 := fun h0 => hx_core.2 (by ext; exact h0)
    have hnot_hq : ¬ ∃ p : Fin b, (initLQ r)[k]'hk ∈ initHQ p := by
      rintro ⟨p, hp⟩; exact hq_disj_lq _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩) hx_lq
    have hex : ∃ r' : Fin u, (initLQ r)[k]'hk ∈ initLQ r' := ⟨r, hx_mem⟩
    have hch : Classical.choose hex = r := lq_uniq _ r _ (Classical.choose_spec hex) hx_mem
    dsimp only [sPre]; rw [dif_pos hx_core.1, if_neg hx0, dif_neg hnot_hq, dif_pos hex]
    congr 2; congr 1; ext; have := congrArg Fin.val hch; exact this
  · intro j hj hnot
    have hnot_hq : ¬ ∃ p : Fin b, h2Core hb1 j ∈ initHQ p := by
      rintro ⟨p, hp⟩
      exact hnot (by change h2Core hb1 j ∈ seatList; rw [← hall_seats_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hp⟩))))
    have hnot_lq : ¬ ∃ r : Fin u, h2Core hb1 j ∈ initLQ r := by
      rintro ⟨r, hr⟩
      exact hnot (by change h2Core hb1 j ∈ seatList; rw [← hall_seats_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hr⟩))))
    have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
    have hjv0 : (h2Core (h := h) hb1 j).val ≠ 0 := hj
    dsimp only [sPre]; rw [dif_pos hjlt, if_neg hjv0, dif_neg hnot_hq, dif_neg hnot_lq]
  · intro i
    have hnot : ¬ ((h2Aux (h := h) hb1 i).val < b * b) := by dsimp [h2Aux]; omega
    dsimp only [sPre]; rw [dif_neg hnot]
    congr 1; ext; dsimp [h2Aux]; omega

-- Lemma 1b: Step 3.2 (move b + u free seats into core 0 and establish Sec3Inv 0)
lemma phase3_init_step {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b) :
    ∃ (s0 : Config (b * b - 1 + h * b))
      (initHQ : Fin b → List (Fin (b * b - 1 + h * b + 1)))
      (initLQ : Fin (h - 1) → List (Fin (b * b - 1 + h * b + 1)))
      (initFreeH : Fin b → Fin (b * b - 1 + h * b + 1))
      (initFreeL : Fin (h - 1) → Fin (b * b - 1 + h * b + 1)),
      ReachLe (b * b - 1 + h * b)
        (300 * (4 * b * b * b / (b * b - 1 + h * b + 1) + 1) * (b * b - 1 + h * b + 1) * bitLen (b * b - 1 + h * b + 1) +
          (b * b - 1 + h * b + 1 - b))
        (init (b * b - 1 + h * b)) s0 ∧
      Sec3Inv hb hh2 hhb highBatch hcard 0 s0 initHQ initLQ initFreeH initFreeL := by
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have hh_eq : h = u + 1 := by omega
    rw [hh_eq, Nat.add_mul, one_mul]
  have hD_sub : D - b = b * b + u * b := by omega
  let seatList : List (Fin (z + 1)) := sec3SeatList hb hh2 hhb
  have hseat_nod : seatList.Nodup := by
    unfold seatList sec3SeatList
    apply List.Nodup.map
    · intro a b' hab; have := h2Core_inj hb1 hab; ext; have := congrArg Fin.val this; dsimp at this; omega
    · exact List.nodup_finRange _
  have hN_le : sec3NSeats b h ≤ y := sec3_seats_bound hb hh2 hhb
  have hseat_in_core : ∀ x ∈ seatList, x.val < b * b ∧ x ≠ 0 := by
    intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by dsimp [h2Core]; have := k.isLt; omega, ?_⟩
    intro h0; have := congrArg Fin.val h0; dsimp [h2Core] at this; omega
  have hseat_ne_aux : ∀ x ∈ seatList, ∀ i : Fin d, x ≠ h2Aux hb1 i := by
    intro x hx i; have hlt := (hseat_in_core x hx).1
    intro heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  let origSeatTop : List (Fin (z + 1)) := sec3OrigTop b h
  have horigSeatTop_len : origSeatTop.length = b := by simp [origSeatTop, sec3OrigTop]; omega
  obtain ⟨sPre, initHQ, initLQ, initFreeH, initFreeL, hr_pre, hsPre_e, hall_seats_eq0,
      hinitHQ_len, hinitLQ_len, hinitFreeAll_val, hsPre_HQ, hsPre_LQ, hsPre_core, hsPre_aux⟩ :=
    phase3_sPre_reach hb hh2 hhb highBatch hcard
  have hall_seats_eq : (List.finRange b).flatMap initHQ ++ (List.finRange u).flatMap initLQ ++
      (List.finRange b).map initFreeH ++ (List.finRange u).map initFreeL = seatList := hall_seats_eq0
  let initFreeAll := (List.finRange b).map initFreeH ++ (List.finRange u).map initFreeL
  have hinitFreeAll_nod : initFreeAll.Nodup := by
    have hnod := hseat_nod
    rw [← hall_seats_eq, List.append_assoc, List.nodup_append] at hnod
    exact hnod.2.1
  have hinitFreeAll_len : initFreeAll.length = b + u := by simp [initFreeAll]
  have hinitFreeAll_ne0 : (0 : Fin (z + 1)) ∉ initFreeAll := by
    intro hm
    have hm_s : (0 : Fin (z + 1)) ∈ seatList := by
      rw [← hall_seats_eq]
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h2
    exact (hseat_in_core 0 hm_s).2 rfl
  let freeSrcs := initFreeAll.map (fun x => (x, origSeatTop))
  have hfreeSrcs_fst : freeSrcs.map Prod.fst = initFreeAll := by simp [freeSrcs, Function.comp_def]
  have hfreeSrcs_sum : (freeSrcs.map (fun p => p.2.length)).sum = D - b := by
    simp only [freeSrcs, List.map_map, Function.comp_def, horigSeatTop_len, List.map_const',
      List.sum_replicate, smul_eq_mul, hinitFreeAll_len]
    have : (b + u) * b = b * b + u * b := by ring
    omega
  obtain ⟨s0, hr_init_free, hs0_e, hs0_free, hs0_other⟩ :=
    pop_slices_to_one (dst := (0 : Fin (z + 1))) freeSrcs sPre
      (hfreeSrcs_fst.symm ▸ hinitFreeAll_nod) (hfreeSrcs_fst.symm ▸ hinitFreeAll_ne0)
      (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact ⟨(List.finRange D).take (D - b), hinitFreeAll_val x hx⟩)
      (by rw [hsPre_e, List.length_nil, zero_add, hfreeSrcs_sum]; omega)
  refine ⟨s0, initHQ, initLQ, initFreeH, initFreeL, ?_, ?_⟩
  · have h1 := reachLe_trans hr_pre hr_init_free
    rw [hfreeSrcs_sum] at h1
    exact h1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs0_e, hsPre_e, List.nil_append, List.length_flatMap]
      have : (freeSrcs.map (fun p => p.2.reverse.length)).sum = (freeSrcs.map (fun p => p.2.length)).sum := by
        congr 1; apply List.map_congr_left; intro p _; simp
      rw [this, hfreeSrcs_sum]
    · rw [hall_seats_eq]
    · intro p
      have hmem : initFreeH p ∈ initFreeAll := List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange p))
      rw [hs0_free (initFreeH p, origSeatTop) (List.mem_map_of_mem hmem),
        hinitFreeAll_val _ hmem, horigSeatTop_len, List.length_append, List.length_take, List.length_finRange, horigSeatTop_len]
      have hlen_tot : min (D - b) D + b - b = D - b := by omega
      change ((List.finRange D).take (D - b) ++ origSeatTop).take (min (D - b) D + b - b) = (List.finRange D).take (D - b)
      rw [hlen_tot, List.take_append_of_le_length (by simp), List.take_take, min_self]
    · intro r
      have hmem : initFreeL r ∈ initFreeAll := List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange r))
      rw [hs0_free (initFreeL r, origSeatTop) (List.mem_map_of_mem hmem),
        hinitFreeAll_val _ hmem, horigSeatTop_len, List.length_append, List.length_take, List.length_finRange, horigSeatTop_len]
      have hlen_tot : min (D - b) D + b - b = D - b := by omega
      change ((List.finRange D).take (D - b) ++ origSeatTop).take (min (D - b) D + b - b) = (List.finRange D).take (D - b)
      rw [hlen_tot, List.take_append_of_le_length (by simp), List.take_take, min_self]
    · intro p; simp [sec3PoppedH, hinitHQ_len]
    · intro p k hk
      have hx_mem : (initHQ p)[k]'hk ∈ initHQ p := List.getElem_mem hk
      have hx_hq : (initHQ p)[k]'hk ∈ (List.finRange b).flatMap initHQ := List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx_mem⟩
      have hx_s : (initHQ p)[k]'hk ∈ seatList := by rw [← hall_seats_eq]; simp [hx_hq]
      have hx_not_free : (initHQ p)[k]'hk ∉ initFreeAll := by
        have hnod := hseat_nod
        rw [← hall_seats_eq, List.append_assoc, List.nodup_append] at hnod
        intro hm; exact hnod.2.2 _ (List.mem_append_left _ hx_hq) _ hm rfl
      have hne0 : (initHQ p)[k]'hk ≠ 0 := (hseat_in_core _ hx_s).2
      rw [hs0_other _ hne0 (hfreeSrcs_fst.symm ▸ hx_not_free), hsPre_HQ p k hk]
      have htk_len : ((List.finRange D).take (D - b)).length = D - b := by simp
      refine ⟨⟨by rw [List.length_append, htk_len, List.length_reverse, hcard]; omega, ?_⟩, fun _ => ?_⟩
      · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
      · rw [List.drop_append, htk_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq htk_len), List.nil_append]
    · intro r; simp [sec3PoppedL, hinitLQ_len]
    · intro r k hk
      have hx_mem : (initLQ r)[k]'hk ∈ initLQ r := List.getElem_mem hk
      have hx_lq : (initLQ r)[k]'hk ∈ (List.finRange u).flatMap initLQ := List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩
      have hx_s : (initLQ r)[k]'hk ∈ seatList := by rw [← hall_seats_eq]; simp [hx_lq]
      have hx_not_free : (initLQ r)[k]'hk ∉ initFreeAll := by
        have hnod := hseat_nod
        rw [← hall_seats_eq, List.append_assoc, List.nodup_append] at hnod
        intro hm; exact hnod.2.2 _ (List.mem_append_right _ hx_lq) _ hm rfl
      have hne0 : (initLQ r)[k]'hk ≠ 0 := (hseat_in_core _ hx_s).2
      rw [hs0_other _ hne0 (hfreeSrcs_fst.symm ▸ hx_not_free), hsPre_LQ r k hk]
      have htk_len : ((List.finRange D).take (D - b)).length = D - b := by simp
      refine ⟨⟨by rw [List.length_append, htk_len, List.length_reverse, lowGroup_length]; omega, ?_⟩, fun _ => ?_⟩
      · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
      · rw [List.drop_append, htk_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq htk_len), List.nil_append]
    · intro j hj hnot
      have hne0 : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj (congrArg Fin.val h0)
      have hnot_free : h2Core hb1 j ∉ initFreeAll := fun hm =>
        hnot (by
          change h2Core hb1 j ∈ seatList
          rw [← hall_seats_eq]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_right _ h1)
          · exact List.mem_append_right _ h2)
      rw [hs0_other _ hne0 (hfreeSrcs_fst.symm ▸ hnot_free), hsPre_core j hj hnot]
    · intro i hi; omega
    · intro i _
      have hne0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      have hnot_free : h2Aux hb1 i ∉ initFreeAll := fun hm =>
        hseat_ne_aux _ (by
          rw [← hall_seats_eq]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_right _ h1)
          · exact List.mem_append_right _ h2) i rfl
      rw [hs0_other _ hne0 (hfreeSrcs_fst.symm ▸ hnot_free), hsPre_aux i]

-- Lemma 2: Single step of the Section III main loop (step -> step + 1)
lemma phase3_loop_step {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b)
    (step : ℕ) (hstep : step < h * b) (s : Config (b * b - 1 + h * b))
    (HQ : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (LQ : Fin (h - 1) → List (Fin (b * b - 1 + h * b + 1)))
    (freeH : Fin b → Fin (b * b - 1 + h * b + 1))
    (freeL : Fin (h - 1) → Fin (b * b - 1 + h * b + 1))
    (hinv : Sec3Inv hb hh2 hhb highBatch hcard step s HQ LQ freeH freeL) :
    ∃ (s' : Config (b * b - 1 + h * b))
      (HQ' : Fin b → List (Fin (b * b - 1 + h * b + 1)))
      (LQ' : Fin (h - 1) → List (Fin (b * b - 1 + h * b + 1)))
      (freeH' : Fin b → Fin (b * b - 1 + h * b + 1))
      (freeL' : Fin (h - 1) → Fin (b * b - 1 + h * b + 1)),
      ReachLe (b * b - 1 + h * b)
        (2 * b * b + 2 * b + if step < (h - 1) * b then 2 * (h - 1) * b else 0) s s' ∧
      Sec3Inv hb hh2 hhb highBatch hcard (step + 1) s' HQ' LQ' freeH' freeL' := by
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let g := Nat.gcd b u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have hh_eq : h = u + 1 := by omega
    rw [hh_eq, Nat.add_mul, one_mul]
  have hD_sub : D - b = b * b + u * b := by omega
  have hu_pos : 1 ≤ u := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right b hu_pos
  have hg_le : g ≤ u := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right b u)
  let zp : Fin b → ℕ := sec3Zp b h
  let wr : Fin u → ℕ := sec3Wr h
  have hzp_le : ∀ p : Fin b, zp p ≤ d := by
    intro p; have hgu : Nat.gcd b (h - 1) ≤ u := hg_le; have : zp p ≤ b + u := by dsimp [zp, sec3Zp]; omega
    have : 2 * b ≤ d := Nat.mul_le_mul_right b hh2; omega
  have hwr_le : ∀ r : Fin u, wr r ≤ u * b := by
    intro r; have : wr r ≤ u := by dsimp [wr, sec3Wr]; omega
    have : u ≤ u * b := Nat.le_mul_of_pos_right u hb1; omega
  let N_seats := sec3NSeats b h
  have hN_le : N_seats ≤ y := sec3_seats_bound hb hh2 hhb
  let core0 : Fin (z + 1) := h2Core hb1 ⟨0, hb2⟩
  have hcore0_eq : core0 = 0 := by ext; rfl
  let seatList : List (Fin (z + 1)) := sec3SeatList hb hh2 hhb
  have hseat_len : seatList.length = N_seats := by simp [seatList, sec3SeatList, N_seats]
  have hseat_nod : seatList.Nodup := by
    unfold seatList sec3SeatList
    apply List.Nodup.map
    · intro a b' hab; have := h2Core_inj hb1 hab; ext; have := congrArg Fin.val this; dsimp at this; omega
    · exact List.nodup_finRange _
  have hseat_in_core : ∀ x ∈ seatList, x.val < b * b ∧ x ≠ 0 := by
    intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by dsimp [h2Core]; omega, ?_⟩
    intro h0; have := congrArg Fin.val h0; dsimp [h2Core] at this; omega
  have hseat_ne_aux : ∀ x ∈ seatList, ∀ i : Fin d, x ≠ h2Aux hb1 i := by
    intro x hx i; have hlt := (hseat_in_core x hx).1
    intro heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  let origSeatTop : List (Fin (z + 1)) := sec3OrigTop b h
  have horigSeatTop_len : origSeatTop.length = b := by simp [origSeatTop, sec3OrigTop]; omega
  let highRank : Fin (b * b) → ℕ := sec3HighRank highBatch
  have hhighRank_lt : ∀ c : Fin (b * b), highRank c < b := by
    intro c
    have hmem : c ∈ (List.finRange (b * b)).filter (fun x => highBatch x == highBatch c) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, by simp⟩
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen : ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).length = b := by
      have := hcard (highBatch c); unfold highGroupSeq at this; simpa using this
    dsimp only [highRank, sec3HighRank]; omega
  let auxPreBot : Fin d → List (Fin (z + 1)) := sec3AuxPreBot hb1
  let auxPreHigh : Fin d → List (Fin (z + 1)) := sec3AuxPreHigh hb1 highBatch hcard
  let auxPre : Fin d → List (Fin (z + 1)) := sec3AuxPre hb1 hh2 highBatch hcard
  let poppedH : ℕ → Fin b → ℕ := sec3PoppedH b h
  let poppedL : ℕ → Fin u → ℕ := sec3PoppedL b h

  obtain ⟨h0_len, hpart, hfreeH, hfreeL, hHQ_len, hHQ_top, hLQ_len, hLQ_top, hcore_other, haux_done, haux_todo⟩ := hinv
  change ∀ p : Fin b, (HQ p).length = zp p + step - poppedH step p * b at hHQ_len
  change ∀ r : Fin u, (LQ r).length = wr r + min step (u * b) - poppedL step r * u at hLQ_len
  have hpopL_def : ∀ s (r : Fin u), poppedL s r = ((List.range (min s (u * b))).filter (fun j => j % u == r.val)).length := fun _ _ => rfl
  have hpopH_def : ∀ s (p : Fin b), poppedH s p = ((List.range s).filter (fun j => pOf b h j == p.val)).length := fun _ _ => rfl
  let ai : Fin d := ⟨step, hstep⟩
  let auxI : Fin (z + 1) := h2Aux hb1 ai
  have hpart_nod : ((List.finRange b).flatMap HQ ++ (List.finRange u).flatMap LQ ++
      (List.finRange b).map freeH ++ (List.finRange u).map freeL).Nodup :=
    (hpart.nodup_iff).mpr hseat_nod
  have hmem_seat : ∀ x, x ∈ (List.finRange b).flatMap HQ ++ (List.finRange u).flatMap LQ ++
      (List.finRange b).map freeH ++ (List.finRange u).map freeL → x ∈ seatList :=
    fun x hx => hpart.subset hx
  have hfreeH_inj : Function.Injective freeH := by
    intro p1 p2 heq
    have hnod_fh : ((List.finRange b).map freeH).Nodup := by
      rw [List.nodup_append] at hpart_nod
      exact (List.nodup_append.mp hpart_nod.1).2.1
    have h1 : (List.finRange b).map freeH = (List.finRange b).map freeH := rfl
    by_contra hne
    have hget : ((List.finRange b).map freeH)[p1.val]'(by simp) = ((List.finRange b).map freeH)[p2.val]'(by simp) := by simpa using heq
    have hval := (List.Nodup.getElem_inj_iff hnod_fh).mp hget
    exact hne (Fin.ext hval)
  have hfreeL_inj : Function.Injective freeL := by
    intro r1 r2 heq
    have hnod_fl : ((List.finRange u).map freeL).Nodup := (List.nodup_append.mp hpart_nod).2.1
    by_contra hne
    have hget : ((List.finRange u).map freeL)[r1.val]'(by rw [List.length_map, List.length_finRange]; exact r1.isLt) = ((List.finRange u).map freeL)[r2.val]'(by rw [List.length_map, List.length_finRange]; exact r2.isLt) := by simpa using heq
    have hval := (List.Nodup.getElem_inj_iff hnod_fl).mp hget
    exact hne (Fin.ext hval)
  have hauxI_ne0 : auxI ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [auxI, h2Aux] at this; omega
  have hauxI_not_seat : auxI ∉ seatList := fun hm => hseat_ne_aux auxI hm ai rfl
  -- Step 1: pop auxPreHigh ai (b*b balls) from auxI into freeH using pop_to_targets!
  let highItems : List (Fin (z + 1) × Fin (z + 1)) :=
    (List.finRange (b * b)).reverse.map (fun c =>
      ((if d - zp (highBatch c) ≤ step then
          origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
        else h2HighCol hb1 c), freeH (highBatch c)))
  have hhighItems_len : highItems.length = b * b := by simp [highItems]
  have hhighItems_fst : (highItems.map Prod.fst).reverse = auxPreHigh ai := by
    simp only [highItems, List.map_map, Function.comp_def, List.map_reverse, List.reverse_reverse, auxPreHigh, sec3AuxPreHigh, ai, d, zp, origSeatTop, highRank]
  have hhighItems_ne : ∀ q ∈ highItems, q.2 ≠ auxI := by
    intro q hq
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    have hms : freeH (highBatch c) ∈ seatList :=
      hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))))
    exact hseat_ne_aux _ hms ai
  have hhighItems_filt : ∀ p : Fin b,
      (highItems.filter (fun q => q.2 == freeH p)).map Prod.fst =
        ((List.finRange (b * b)).filter (fun c => highBatch c == p)).reverse.map (fun c =>
          if d - zp (highBatch c) ≤ step then
            origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
          else h2HighCol hb1 c) := by
    intro p
    unfold highItems
    rw [List.filter_map, List.map_map]
    have hf : ((List.finRange (b * b)).reverse).filter
        ((fun q : Fin (z + 1) × Fin (z + 1) => q.2 == freeH p) ∘
          (fun c => ((if d - zp (highBatch c) ≤ step then
            origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
            else h2HighCol hb1 c), freeH (highBatch c)))) =
        ((List.finRange (b * b)).filter (fun c => highBatch c == p)).reverse := by
      rw [List.filter_reverse]
      congr 1
      apply List.filter_congr
      intro c _
      simp only [Function.comp_def, beq_iff_eq]
      simp [hfreeH_inj.eq_iff]
    rw [hf]; rfl
  have hhighItems_cap : ∀ j : Fin (z + 1), (s j).length + (highItems.filter (fun q => q.2 == j)).length ≤ D := by
    intro j
    by_cases hj : ∃ p : Fin b, j = freeH p
    · obtain ⟨p, rfl⟩ := hj
      rw [hfreeH p, List.length_take, List.length_finRange]
      have hflen : (highItems.filter (fun q => q.2 == freeH p)).length = b := by
        have := congrArg List.length (hhighItems_filt p)
        simp only [List.length_map, List.length_reverse] at this
        have hc := hcard p; unfold highGroupSeq at hc; simp only [List.length_map] at hc
        omega
      omega
    · have hzero : (highItems.filter (fun q => q.2 == j)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
        simp only [beq_iff_eq]; intro hEq; exact hj ⟨highBatch c, hEq.symm⟩
      rw [hzero, add_zero]
      -- Length of s j is <= D for all j!
      by_cases hj0 : j = 0
      · subst hj0; omega
      · by_cases hjs : j ∈ seatList
        · have hmp := hpart.symm.subset hjs
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmp
          rcases hmp with ((⟨p, hp⟩ | ⟨r, hr⟩) | ⟨p, rfl⟩) | ⟨r, rfl⟩
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
            exact le_of_eq (hHQ_top p k hk).1.1
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
            exact le_of_eq (hLQ_top r k hk).1.1
          · rw [hfreeH p]; simp; omega
          · rw [hfreeL r]; simp; omega
        · by_cases hjc : j.val < b * b
          · have hj_ne0 : (⟨j.val, hjc⟩ : Fin (b * b)).val ≠ 0 := fun h0 => hj0 (by ext; dsimp at h0; exact h0)
            have hj_eq : h2Core (h := h) hb1 ⟨j.val, hjc⟩ = j := by ext; rfl
            rw [← hj_eq, hcore_other ⟨j.val, hjc⟩ hj_ne0 (hj_eq.symm ▸ hjs), List.length_finRange]
          · let ii : Fin d := ⟨j.val - b * b, by omega⟩
            have hj_eq : h2Aux hb1 ii = j := by ext; dsimp [h2Aux, ii]; omega
            rw [← hj_eq]
            by_cases hlt : ii.val < step
            · rw [haux_done ii hlt]; unfold sec3Aux
              simp only [List.length_append, expMid_length hb1 highBatch _ (hcard _), expTop, lowGroup_length]
              have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
              split_ifs <;> simp [expBot_length, specBot_length] <;> omega
            · rw [haux_todo ii (by omega), sec3AuxPre_length hb1 hh2 highBatch hcard ii]
  have hs_auxI : s auxI = (auxPreBot ai ++ expTop hb1 hh2) ++ (highItems.map Prod.fst).reverse := by
    rw [haux_todo ai le_rfl, hhighItems_fst]
  obtain ⟨s1, hr1, hs1_auxI, hs1_j⟩ :=
    pop_to_targets (src := auxI) highItems s (auxPreBot ai ++ expTop hb1 hh2) hhighItems_ne hs_auxI hhighItems_cap
  -- Step 2: bulk_move expTop (b balls) from auxI into core 0!
  have hs1_0 : s1 0 = s 0 := by
    rw [hs1_j 0 hauxI_ne0.symm]
    have hzero : (highItems.filter (fun q => q.2 == 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
      simp only [beq_iff_eq]
      exact (hseat_in_core _ (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_finRange _)))))).2
    rw [List.length_eq_zero_iff.mp hzero]; simp
  have hcap2 : (s1 0).length + (expTop hb1 hh2).length ≤ D := by
    rw [hs1_0, h0_len, expTop, lowGroup_length]; omega
  have hr2 := bulk_move hauxI_ne0 (auxPreBot ai) (expTop hb1 hh2) hs1_auxI hcap2
  set s2 := Function.update (Function.update s1 auxI (auxPreBot ai)) 0 (s1 0 ++ (expTop hb1 hh2).reverse)
  have hs2_auxI : s2 auxI = auxPreBot ai := by simp [s2, hauxI_ne0]
  have hs2_0 : s2 0 = s 0 ++ (expTop hb1 hh2).reverse := by simp [s2, hs1_0]
  -- Update HQ by appending freeH p to each HQ p!
  let HQ1 : Fin b → List (Fin (z + 1)) := fun p => HQ p ++ [freeH p]
  -- Step 3 & 4: branch on step < u * b!
  have hmid_step : ∃ s4 LQ' freeL',
      ReachLe z (if step < u * b then 2 * u * b else 0) s2 s4 ∧
      s4 auxI = (if step < u * b then expBot hb1 ⟨rOf b h step, rOf_lt hh2 step⟩ else specBot hb1 hh2) ∧
      s4 0 = s 0 ++ (expTop hb1 hh2).reverse ∧
      ((List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ' ++ (List.finRange u).map freeL').Perm seatList ∧
      (∀ r : Fin u, s4 (freeL' r) = (List.finRange D).take (D - b)) ∧
      (∀ p : Fin b, ∀ x ∈ HQ1 p, s4 x = s2 x) ∧
      (∀ r : Fin u, (LQ' r).length = wr r + min (step + 1) (u * b) - poppedL (step + 1) r * u) ∧
      (∀ r : Fin u, ∀ k (hk : k < (LQ' r).length),
        ((s4 ((LQ' r)[k]'hk)).length = D ∧ (s4 ((LQ' r)[k]'hk)).take (D - b) = (List.finRange D).take (D - b)) ∧
        (k + poppedL (step + 1) r * u < min (u * b) (wr r + min (step + 1) (u * b)) →
          (s4 ((LQ' r)[k]'hk)).drop (D - b) = (lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩).reverse)) ∧
      (∀ j : Fin (b * b), j.val ≠ 0 → h2Core hb1 j ∉ seatList → s4 (h2Core hb1 j) = List.finRange D) ∧
      (∀ i : Fin d, i.val < step → s4 (h2Aux hb1 i) = sec3Aux hb1 hh2 highBatch i) ∧
      (∀ i : Fin d, step + 1 ≤ i.val → s4 (h2Aux hb1 i) = auxPre i) := by
    -- Prove the permutation identity for HQ1 first:
    have hHQ1_perm : ((List.finRange b).flatMap HQ1).Perm ((List.finRange b).flatMap HQ ++ (List.finRange b).map freeH) := by
      have haux : ∀ L : List (Fin b),
          (L.flatMap (fun p => HQ p ++ [freeH p])).Perm (L.flatMap HQ ++ L.map freeH) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.flatMap_cons, List.map_cons, List.append_assoc]
          refine (List.Perm.append_left (HQ a) ?_)
          exact (List.Perm.append_left _ ihtl).trans (by simpa using List.perm_middle.symm)
      exact haux (List.finRange b)
    have hpart1 : ((List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ ++ (List.finRange u).map freeL).Perm seatList := by
      refine ((hHQ1_perm.append_right _).append_right _).trans (List.Perm.trans ?_ hpart)
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    -- Helper: s2 agrees with s on everything outside {auxI, 0} ∪ image(freeH)!
    have hs2_unch : ∀ x, x ≠ auxI → x ≠ 0 → (∀ p : Fin b, x ≠ freeH p) → s2 x = s x := by
      intro x hx1 hx2 hx3
      simp only [s2, Function.update_of_ne hx2, Function.update_of_ne hx1]
      rw [hs1_j x hx1]
      have hzero : (highItems.filter (fun q => q.2 == x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
        simp only [beq_iff_eq]; exact (hx3 (highBatch c)).symm
      rw [List.length_eq_zero_iff.mp hzero]; simp
    by_cases hreg : step < u * b
    · -- REGULAR STEP: Step 3 (push auxPreBot into freeL) + Step 4 (interleave_pop u seats from LQ r0)!
      let r0 : Fin u := ⟨step % u, Nat.mod_lt step hu_pos⟩
      -- Build dsts for push_slices_from_one: [(freeL (u-1), slice_{u-1}.reverse), ..., (freeL 0, slice_0.reverse)]
      let sliceL (r : Fin u) : List (Fin (z + 1)) :=
        if step < u * b ∧ u * b - wr r ≤ step then origSeatTop else lowGroup hb1 ⟨r.val, by have := r.isLt; omega⟩
      let dstsL : List (Fin (z + 1) × List (Fin (z + 1))) :=
        (List.finRange u).reverse.map (fun r => (freeL r, (sliceL r).reverse))
      have hdstsL_fst : dstsL.map Prod.fst = ((List.finRange u).map freeL).reverse := by
        simp [dstsL, List.map_map, Function.comp_def, List.map_reverse]
      have hdstsL_nod : (dstsL.map Prod.fst).Nodup := by
        rw [hdstsL_fst, List.nodup_reverse]
        exact (List.nodup_append.mp hpart_nod).2.1
      have hdstsL_ne_aux : auxI ∉ dstsL.map Prod.fst := by
        rw [hdstsL_fst, List.mem_reverse]
        intro hm; exact hauxI_not_seat (hmem_seat _ (List.mem_append_right _ hm))
      have hdstsL_sum : (dstsL.map (fun p => p.2.length)).sum = u * b := by
        simp only [dstsL, List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse]
        have : (List.finRange u).map (fun r => (sliceL r).reverse.length) = (List.finRange u).map (fun _ => b) := by
          apply List.map_congr_left; intro r _; dsimp [sliceL]; split_ifs <;> simp [horigSeatTop_len, lowGroup_length]
        rw [this]; simp
      have hs2_auxI_eq : s2 auxI = [] ++ dstsL.reverse.flatMap (fun p => p.2.reverse) := by
        rw [hs2_auxI, List.nil_append]
        simp only [dstsL, List.map_reverse, List.reverse_reverse, List.flatMap_map, Function.comp_def,
          List.reverse_reverse]
        rfl
      have hfreeL_s2 : ∀ r : Fin u, s2 (freeL r) = (List.finRange D).take (D - b) := by
        intro r
        have hmem_fl : freeL r ∈ (List.finRange u).map freeL := List.mem_map_of_mem (List.mem_finRange r)
        have hne_aux : freeL r ≠ auxI := hseat_ne_aux _ (hmem_seat _ (List.mem_append_right _ hmem_fl)) ai
        have hne_0 : freeL r ≠ 0 := (hseat_in_core _ (hmem_seat _ (List.mem_append_right _ hmem_fl))).2
        have hne_fh : ∀ p : Fin b, freeL r ≠ freeH p := by
          intro p heq
          have hn := List.nodup_append.mp hpart_nod
          exact hn.2.2 (freeL r) (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))) (freeL r) hmem_fl rfl
        rw [hs2_unch _ hne_aux hne_0 hne_fh, hfreeL r]
      have hcap3 : ∀ q ∈ dstsL, (s2 q.1).length + q.2.length ≤ D := by
        intro q hq
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
        rw [hfreeL_s2 r, List.length_take, List.length_finRange, List.length_reverse]
        have hlen_sl : (sliceL r).length = b := by dsimp [sliceL]; split_ifs <;> simp [horigSeatTop_len, lowGroup_length]
        omega
      obtain ⟨s3, hr3, hs3_auxI, hs3_fl, hs3_other⟩ :=
        push_slices_from_one dstsL s2 [] hdstsL_nod hdstsL_ne_aux hs2_auxI_eq hcap3
      -- Now s3 auxI = [], and each freeL r has s3 (freeL r) = take (D-b) ++ (sliceL r).reverse!
      -- Append freeL r to LQ r -> LQ_mid r!
      let LQ_mid : Fin u → List (Fin (z + 1)) := fun r => LQ r ++ [freeL r]
      have hLQ_mid_len : ∀ r : Fin u, (LQ_mid r).length = wr r + step + 1 - poppedL step r * u := by
        intro r
        have hlen := hLQ_len r
        have hm1 : min step (u * b) = step := Nat.min_eq_left (by omega)
        rw [hm1] at hlen
        -- Note: poppedL step r * u <= wr r + step ALWAYS!
        have hle_pop : poppedL step r * u ≤ wr r + step := by
          have hcnt : poppedL step r ≤ step / u + 1 := by
            -- Direct upper bound via low_queue_count_at_hit at next hit or simple <=
            have hsub : ((List.range step).filter (fun j => j % u == r.val)).length ≤
                ((List.range ((step / u + 1) * u)).filter (fun j => j % u == r.val)).length := by
              have hsp : (step / u + 1) * u = step + ((step / u + 1) * u - step) := by
                have h1 : step < (step / u + 1) * u := by
                  have := Nat.lt_div_mul_add (a := step) hu_pos
                  have : (step / u + 1) * u = step / u * u + u := by ring
                  omega
                omega
              rw [hsp, List.range_add, List.filter_append, List.length_append]; omega
            have hhit := low_queue_count_at_hit hu_pos ((step / u + 1) * u + r.val)
            have hmod : ((step / u + 1) * u + r.val) % u = r.val := by
              rw [mul_comm _ u, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            have hdiv : ((step / u + 1) * u + r.val) / u = step / u + 1 := by
              rw [mul_comm _ u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt r.isLt, add_zero]
            rw [hmod, hdiv] at hhit
            have hsub2 : ((List.range ((step / u + 1) * u)).filter (fun j => j % u == r.val)).length ≤
                ((List.range ((step / u + 1) * u + r.val)).filter (fun j => j % u == r.val)).length := by
              rw [List.range_add, List.filter_append, List.length_append]; omega
            have hpop_eq : poppedL step r = ((List.range step).filter (fun j => j % u == r.val)).length := by
              rw [hpopL_def, hm1]
            omega
          -- Even simpler: if step % u <= r then poppedL step r = step / u, else step / u + 1!
          have hstep_eq : step = (step / u) * u + step % u := by have := Nat.div_add_mod step u; rw [mul_comm] at this; exact this.symm
          by_cases hmr : step % u ≤ r.val
          · -- No hit in [(step/u)*u .. step - 1] since j % u < step % u <= r!
            have hpop_le : poppedL step r ≤ step / u := by
              have hpop_eq : poppedL step r = ((List.range step).filter (fun j => j % u == r.val)).length := by
                rw [hpopL_def, hm1]
              conv_lhs => rw [hpop_eq, hstep_eq, List.range_add, List.filter_append, List.length_append]
              have h0 : (((List.range (step % u)).map ((step / u) * u + ·)).filter (fun j => j % u == r.val)).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro j hj; obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hj
                have hs'_lt : s' < step % u := List.mem_range.mp hs'
                rw [mul_comm _ u, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp only [beq_iff_eq]; omega
              rw [h0, add_zero]
              have hhit := low_queue_count_at_hit hu_pos ((step / u) * u + r.val)
              have hmod : ((step / u) * u + r.val) % u = r.val := by rw [mul_comm _ u, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
              have hdiv : ((step / u) * u + r.val) / u = step / u := by rw [mul_comm _ u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt r.isLt, add_zero]
              simp_rw [hmod, hdiv] at hhit
              have hle_r : ((List.range ((step / u) * u)).filter (fun j => j % u == r.val)).length ≤
                  ((List.range ((step / u) * u + r.val)).filter (fun j => j % u == r.val)).length := by
                rw [List.range_add, List.filter_append, List.length_append]; omega
              exact hle_r.trans (le_of_eq hhit)
            have : poppedL step r * u ≤ (step / u) * u := Nat.mul_le_mul_right u hpop_le
            omega
          · have : (step / u + 1) * u = (step / u) * u + u := by ring
            have : wr r = u - 1 - r.val := rfl
            have : poppedL step r * u ≤ (step / u + 1) * u := Nat.mul_le_mul_right u hcnt
            omega
        simp only [LQ_mid, List.length_append, List.length_singleton, hlen]; omega
      -- Check supply at r0: u <= (LQ_mid r0).length, and ALL u seats in (LQ_mid r0).take u are REAL!
      have hpop_r0 : poppedL step r0 = step / u := by
        have hm1 : min step (u * b) = step := Nat.min_eq_left (by omega)
        rw [hpopL_def, hm1]
        exact low_queue_count_at_hit hu_pos step
      have hsup_r0 := low_queue_supply_ok hh2 hreg
      have hLQ_mid_r0_ge : u ≤ (LQ_mid r0).length := by
        rw [hLQ_mid_len r0, hpop_r0]
        have h1 : (step / u + 1) * u ≤ wr r0 + step + 1 := (le_min_iff.mp hsup_r0).2
        have hsp : (step / u + 1) * u = (step / u) * u + u := by ring
        omega
      let takeL := (LQ_mid r0).take u
      have htakeL_len : takeL.length = u := by simp [takeL]; omega
      -- Verify perm of (HQ1 ++ LQ_mid) = seatList, hence takeL.Nodup!
      have hLQ_mid_perm : ((List.finRange u).flatMap LQ_mid).Perm ((List.finRange u).flatMap LQ ++ (List.finRange u).map freeL) := by
        have haux : ∀ L : List (Fin u),
            (L.flatMap (fun r => LQ r ++ [freeL r])).Perm (L.flatMap LQ ++ L.map freeL) := by
          intro L; induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons, List.map_cons, List.append_assoc]
            refine List.Perm.append_left (LQ a) ?_
            exact (List.Perm.append_left _ ihtl).trans (by simpa using List.perm_middle.symm)
        exact haux (List.finRange u)
      have hpart_mid : ((List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ_mid).Perm seatList := by
        refine (List.Perm.append_left _ hLQ_mid_perm).trans ?_
        rw [← List.append_assoc]; exact hpart1
      have hpart_mid_nod : ((List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ_mid).Nodup :=
        hpart_mid.nodup_iff.mpr hseat_nod
      have htakeL_nod : takeL.Nodup := by
        have hnod_lq : ((List.finRange u).flatMap LQ_mid).Nodup := (List.nodup_append.mp hpart_mid_nod).2.1
        have hnod_r0 : (LQ_mid r0).Nodup := by
          have haux : ∀ L : List (Fin u), (L.flatMap LQ_mid).Nodup → ∀ q ∈ L, (LQ_mid q).Nodup := by
            intro L; induction L with
            | nil => intro _ q hq; simp at hq
            | cons a tl ihtl =>
              intro hn q hq
              rw [List.flatMap_cons, List.nodup_append] at hn
              rcases List.mem_cons.mp hq with rfl | hqtl
              · exact hn.1
              · exact ihtl hn.2.1 q hqtl
          exact haux (List.finRange u) hnod_lq r0 (List.mem_finRange r0)
        exact hnod_r0.take
      have htakeL_ne_aux : auxI ∉ takeL := by
        intro hm
        have hmem_m : auxI ∈ (List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ_mid :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩)
        exact hauxI_not_seat (hpart_mid.subset hmem_m)
      -- Every seat in takeL holds take (D-b) ++ (lowGroup r0).reverse in s3!
      have htakeL_real : ∀ x ∈ takeL, s3 x = (List.finRange D).take (D - b) ++ (lowGroup hb1 ⟨r0.val, by omega⟩).reverse := by
        intro x hx
        obtain ⟨k, hk_tk, rfl⟩ := List.getElem_of_mem hx
        have hk_u : k < u := by omega
        have hk_mid : k < (LQ_mid r0).length := by omega
        have hget_tk : takeL[k]'hk_tk = (LQ_mid r0)[k]'hk_mid := List.getElem_take
        rw [hget_tk]
        -- Check k < (LQ r0).length vs k = (LQ r0).length (which is freeL r0!)
        by_cases hkl : k < (LQ r0).length
        · have hget_l : (LQ_mid r0)[k]'hk_mid = (LQ r0)[k]'hkl := List.getElem_append_left hkl
          rw [hget_l]
          have hx_mem : (LQ r0)[k]'hkl ∈ LQ r0 := List.getElem_mem hkl
          have hx_s : (LQ r0)[k]'hkl ∈ seatList :=
            hmem_seat _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, hx_mem⟩))))
          have hne_aux : (LQ r0)[k]'hkl ≠ auxI := hseat_ne_aux _ hx_s ai
          have hne_0 : (LQ r0)[k]'hkl ≠ 0 := (hseat_in_core _ hx_s).2
          have hne_fl : (LQ r0)[k]'hkl ∉ dstsL.map Prod.fst := by
            rw [hdstsL_fst, List.mem_reverse]
            intro hm
            have hn := List.nodup_append.mp hpart_nod
            exact hn.2.2 _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, hx_mem⟩))) _ hm rfl
          have hne_fh : ∀ p : Fin b, (LQ r0)[k]'hkl ≠ freeH p := by
            intro p heq
            have hn1 := (List.nodup_append.mp hpart_nod).1
            have hn2 := List.nodup_append.mp hn1
            exact hn2.2.2 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, hx_mem⟩))
              _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p)) rfl
          rw [hs3_other _ hne_aux hne_fl, hs2_unch _ hne_aux hne_0 hne_fh]
          have ht := hLQ_top r0 k hkl
          have hreal_cond : k + poppedL step r0 * u < min (u * b) (wr r0 + min step (u * b)) := by
            have hlen_r0 := hLQ_len r0
            rw [Nat.min_eq_left (Nat.le_of_lt hreg), hpop_r0] at hlen_r0
            rw [hpop_r0, Nat.min_eq_left (Nat.le_of_lt hreg)]
            have h1 : (step / u + 1) * u ≤ u * b := (le_min_iff.mp hsup_r0).1
            have hsp : (step / u + 1) * u = (step / u) * u + u := by ring
            exact lt_min (by omega) (by omega)
          rw [← List.take_append_drop (D - b) (s ((LQ r0)[k]'hkl)), ht.1.2, ht.2 hreal_cond]
        · have hkeq : k = (LQ r0).length := by simp only [LQ_mid, List.length_append, List.length_singleton] at hk_mid; omega
          have hget_f : (LQ_mid r0)[k]'hk_mid = freeL r0 := by
            simp only [LQ_mid, hkeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          rw [hget_f]
          have hq_mem : (freeL r0, (sliceL r0).reverse) ∈ dstsL :=
            List.mem_map.mpr ⟨r0, List.mem_reverse.mpr (List.mem_finRange r0), rfl⟩
          rw [hs3_fl _ hq_mem, hfreeL_s2 r0]
          -- Prove step < u * b - wr r0! Because k = (LQ r0).length < u and k + (step/u)*u < min(u*b, wr r0 + step + 1)
          -- actually (step/u + 1) * u <= u*b AND step = (step/u)*u + r0, so step + wr r0 = (step/u)*u + u - 1 < u*b!
          have hlt_wr : step < u * b - wr r0 := by
            have h1 := (le_min_iff.mp hsup_r0).1
            have hstep_eq : step = (step / u) * u + r0.val := by
              have := Nat.div_add_mod step u; rw [mul_comm] at this; dsimp [r0]; exact this.symm
            have hsp : (step / u + 1) * u = (step / u) * u + u := by ring
            have hwr0 : wr r0 = u - 1 - r0.val := rfl
            have hr0_lt : r0.val < u := r0.isLt
            have h1 : (step / u + 1) * u ≤ u * b := (le_min_iff.mp hsup_r0).1
            omega
          have hcond : ¬ (step < u * b ∧ u * b - wr r0 ≤ step) := by omega
          dsimp only [sliceL]; rw [if_neg hcond]
      -- Step 4: interleave_pop takeL (u seats) into auxI (u * b moves)!
      obtain ⟨s4, hr4, hs4_auxI, hs4_take, hs4_other⟩ :=
        interleave_pop (dst := auxI) htakeL_nod htakeL_ne_aux (lowGroup hb1 ⟨r0.val, by omega⟩) s3
          (fun x hx => ⟨(List.finRange D).take (D - b), htakeL_real x hx⟩)
          (by rw [hs3_auxI, List.length_nil, zero_add, htakeL_len, lowGroup_length]; omega)
      -- Define LQ' and freeL'
      let LQ' : Fin u → List (Fin (z + 1)) := fun r => if r = r0 then (LQ_mid r0).drop u else LQ_mid r
      let freeL' : Fin u → Fin (z + 1) := fun r => takeL[r.val]'(by rw [htakeL_len]; exact r.isLt)
      refine ⟨s4, LQ', freeL', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hreg, ↓reduceIte]
        have htot := reachLe_trans hr3 hr4
        rw [hdstsL_sum, htakeL_len, lowGroup_length] at htot
        refine reachLe_mono ?_ htot
        have h1 : u * b + u * b = 2 * u * b := by ring
        have h2 : b * u + u * b = 2 * u * b := by ring
        dsimp only [u] at h1 h2 ⊢; omega
      · simp only [hreg, ↓reduceIte, hs4_auxI, hs3_auxI, List.nil_append, htakeL_len]
        have hrOf_eq : (⟨rOf b h step, rOf_lt hh2 step⟩ : Fin h) = ⟨r0.val, by omega⟩ := by
          ext; simp [rOf, u, hreg, r0]
        rw [hrOf_eq]; rfl
      · have h0_not_tk : (0 : Fin (z + 1)) ∉ takeL := fun hm =>
          (hseat_in_core 0 (hpart_mid.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩)))).2 rfl
        have h0_not_fl : (0 : Fin (z + 1)) ∉ dstsL.map Prod.fst := by
          rw [hdstsL_fst, List.mem_reverse]; intro hm
          exact (hseat_in_core 0 (hmem_seat 0 (List.mem_append_right _ hm))).2 rfl
        rw [hs4_other 0 hauxI_ne0.symm h0_not_tk, hs3_other 0 hauxI_ne0.symm h0_not_fl, hs2_0]
      · -- Perm: HQ1 ++ LQ' ++ freeL' ~ HQ1 ++ LQ_mid ~ seatList!
        have hmap_fl' : (List.finRange u).map freeL' = takeL := by
          apply List.ext_getElem (by simp [htakeL_len])
          intro k hk1 hk2; simp [freeL']
        have hlq_perm : ((List.finRange u).flatMap LQ' ++ takeL).Perm ((List.finRange u).flatMap LQ_mid) := by
          have haux : ∀ (L : List (Fin u)), L.Nodup → r0 ∈ L →
              (L.flatMap LQ' ++ takeL).Perm (L.flatMap LQ_mid) := by
            intro L; induction L with
            | nil => intro _ hr; simp at hr
            | cons a tl ihtl =>
              intro hLn hr
              rw [List.nodup_cons] at hLn
              simp only [List.flatMap_cons]
              rcases List.mem_cons.mp hr with rfl | hrtl
              · have htl_eq : tl.flatMap LQ' = tl.flatMap LQ_mid := by
                  apply List.flatMap_congr; intro r hr_tl
                  have hne : r ≠ r0 := fun h => hLn.1 (h ▸ hr_tl)
                  simp [LQ', hne]
                rw [htl_eq]
                simp only [LQ', ↓reduceIte]
                rw [List.append_assoc]
                refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
                rw [← List.append_assoc]
                refine (List.Perm.append_right _ List.perm_append_comm).trans ?_
                rw [List.take_append_drop]
              · have hne : a ≠ r0 := fun h => hLn.1 (h ▸ hrtl)
                simp only [LQ', hne, ↓reduceIte, List.append_assoc]
                exact List.Perm.append_left (LQ_mid a) (ihtl hLn.2 hrtl)
          exact haux (List.finRange u) (List.nodup_finRange u) (List.mem_finRange r0)
        rw [hmap_fl', List.append_assoc]
        exact (List.Perm.append_left _ hlq_perm).trans hpart_mid
      · intro r
        have hmem_tk : freeL' r ∈ takeL := List.getElem_mem _
        rw [hs4_take _ hmem_tk, htakeL_real _ hmem_tk, List.length_append, List.length_take,
          List.length_finRange, List.length_reverse, lowGroup_length]
        have h1 : min (D - b) D + b - b = D - b := by omega
        rw [h1, List.take_append_of_le_length (by simp)]
        simp
      · intro p x hx
        have hx_ne_aux : x ≠ auxI := hseat_ne_aux x (hpart_mid.subset (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx⟩))) ai
        have hx_not_tk : x ∉ takeL := fun hm =>
          (List.nodup_append.mp hpart_mid_nod).2.2 x (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx⟩)
            x (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩) rfl
        have hx_not_fl : x ∉ dstsL.map Prod.fst := by
          rw [hdstsL_fst, List.mem_reverse]; intro hm
          have hn := List.nodup_append.mp (hpart1.nodup_iff.mpr hseat_nod)
          exact hn.2.2 x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx⟩)) x hm rfl
        rw [hs4_other x hx_ne_aux hx_not_tk, hs3_other x hx_ne_aux hx_not_fl]
      · intro r
        have hm1 : min (step + 1) (u * b) = step + 1 := Nat.min_eq_left (by omega)
        have hpop_succ : poppedL (step + 1) r = poppedL step r + if r = r0 then 1 else 0 := by
          rw [hpopL_def, hpopL_def, hm1, Nat.min_eq_left (by omega : step ≤ u * b),
            List.range_succ, List.filter_append, List.length_append]
          congr 1
          by_cases hrr0 : r = r0
          · subst hrr0; simp [r0]
          · have hne : ¬ (step % u = r.val) := fun h => hrr0 (by ext; exact h.symm)
            simp [hrr0, hne]
        rw [hm1, hpop_succ]
        by_cases hrr0 : r = r0
        · subst hrr0
          simp only [LQ', ↓reduceIte, List.length_drop, hLQ_mid_len r0]
          have hmul : (poppedL step r0 + 1) * u = poppedL step r0 * u + u := by ring
          omega
        · simp only [LQ', hrr0, ↓reduceIte, add_zero, hLQ_mid_len r]; omega
      · intro r k hk
        have hm1 : min (step + 1) (u * b) = step + 1 := Nat.min_eq_left (by omega)
        have hpop_succ : poppedL (step + 1) r = poppedL step r + if r = r0 then 1 else 0 := by
          rw [hpopL_def, hpopL_def, hm1, Nat.min_eq_left (by omega : step ≤ u * b),
            List.range_succ, List.filter_append, List.length_append]
          congr 1
          by_cases hrr0 : r = r0
          · subst hrr0; simp [r0]
          · have hne : ¬ (step % u = r.val) := fun h => hrr0 (by ext; exact h.symm)
            simp [hrr0, hne]
        -- Express (LQ' r)[k] as (LQ_mid r)[k'] where k' = k + (if r = r0 then u else 0)!
        let k' := k + if r = r0 then u else 0
        have hk'_lt : k' < (LQ_mid r).length := by
          by_cases hrr0 : r = r0
          · subst hrr0; simp only [LQ', ↓reduceIte, List.length_drop] at hk; dsimp only [k']; simp only [↓reduceIte]; omega
          · simp only [LQ', hrr0, ↓reduceIte] at hk; dsimp only [k']; simp only [hrr0, ↓reduceIte]; omega
        have hget_eq : (LQ' r)[k]'hk = (LQ_mid r)[k']'hk'_lt := by
          by_cases hrr0 : r = r0
          · subst hrr0; simp only [LQ', ↓reduceIte, List.getElem_drop, k']; congr 1; omega
          · simp only [LQ', hrr0, ↓reduceIte, k', add_zero]
        rw [hget_eq]
        -- Show (LQ_mid r)[k'] is NOT in takeL, so s4 = s3 on it!
        have hx_not_tk : (LQ_mid r)[k']'hk'_lt ∉ takeL := by
          by_cases hrr0 : r = r0
          · subst hrr0
            intro hm
            obtain ⟨j, hj_tk, hj_eq⟩ := List.getElem_of_mem hm
            have hnod_r0 : (LQ_mid r0).Nodup := by
              have hnod_lq : ((List.finRange u).flatMap LQ_mid).Nodup := (List.nodup_append.mp hpart_mid_nod).2.1
              have haux : ∀ L : List (Fin u), (L.flatMap LQ_mid).Nodup → ∀ q ∈ L, (LQ_mid q).Nodup := by
                intro L; induction L with
                | nil => intro _ q hq; simp at hq
                | cons a tl ihtl =>
                  intro hn q hq; rw [List.flatMap_cons, List.nodup_append] at hn
                  rcases List.mem_cons.mp hq with rfl | hqtl
                  · exact hn.1
                  · exact ihtl hn.2.1 q hqtl
              exact haux (List.finRange u) hnod_lq r0 (List.mem_finRange r0)
            have hj_lt : j < (LQ_mid r0).length := by omega
            have hget_j : takeL[j]'hj_tk = (LQ_mid r0)[j]'hj_lt := List.getElem_take
            rw [hget_j] at hj_eq
            have hjk := (List.Nodup.getElem_inj_iff hnod_r0).mp hj_eq
            have hj_u : j < u := by omega
            have hk'_ge : u ≤ k' := by dsimp only [k']; simp only [↓reduceIte]; omega
            omega
          · intro hm
            have hnod_lq : ((List.finRange u).flatMap LQ_mid).Nodup := (List.nodup_append.mp hpart_mid_nod).2.1
            have hdisj_r : ∀ (L : List (Fin u)), L.Nodup → (L.flatMap LQ_mid).Nodup →
                ∀ a ∈ L, ∀ c ∈ L, a ≠ c → ∀ y ∈ LQ_mid a, y ∉ LQ_mid c := by
              intro L; induction L with
              | nil => intro _ _ a ha; simp at ha
              | cons hd tl ihtl =>
                intro hLn hfn a ha c hc hac y hya hyc
                rw [List.nodup_cons] at hLn; rw [List.flatMap_cons, List.nodup_append] at hfn
                rcases List.mem_cons.mp ha with rfl | hatl
                · rcases List.mem_cons.mp hc with rfl | hctl
                  · exact hac rfl
                  · exact hfn.2.2 y hya y (List.mem_flatMap.mpr ⟨c, hctl, hyc⟩) rfl
                · rcases List.mem_cons.mp hc with rfl | hctl
                  · exact hfn.2.2 y hyc y (List.mem_flatMap.mpr ⟨a, hatl, hya⟩) rfl
                  · exact ihtl hLn.2 hfn.2.1 a hatl c hctl hac y hya hyc
            exact hdisj_r (List.finRange u) (List.nodup_finRange u) hnod_lq r (List.mem_finRange r)
              r0 (List.mem_finRange r0) hrr0 _ (List.getElem_mem hk'_lt) (List.mem_of_mem_take hm)
        have hx_ne_aux : (LQ_mid r)[k']'hk'_lt ≠ auxI := hseat_ne_aux _
          (hpart_mid.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.getElem_mem hk'_lt⟩))) ai
        rw [hs4_other _ hx_ne_aux hx_not_tk]
        -- Case k' < (LQ r).length vs k' = (LQ r).length (freeL r)!
        by_cases hk'l : k' < (LQ r).length
        · have hget_l : (LQ_mid r)[k']'hk'_lt = (LQ r)[k']'hk'l := List.getElem_append_left hk'l
          rw [hget_l]
          have hx_mem : (LQ r)[k']'hk'l ∈ LQ r := List.getElem_mem hk'l
          have hx_s : (LQ r)[k']'hk'l ∈ seatList :=
            hmem_seat _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩))))
          have hne_0 : (LQ r)[k']'hk'l ≠ 0 := (hseat_in_core _ hx_s).2
          have hne_fl : (LQ r)[k']'hk'l ∉ dstsL.map Prod.fst := by
            rw [hdstsL_fst, List.mem_reverse]; intro hm
            exact (List.nodup_append.mp hpart_nod).2.2 _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩))) _ hm rfl
          have hne_fh : ∀ p : Fin b, (LQ r)[k']'hk'l ≠ freeH p := by
            intro p heq
            have hn2 := List.nodup_append.mp (List.nodup_append.mp hpart_nod).1
            exact hn2.2.2 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩))
              _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p)) rfl
          rw [hs3_other _ (hget_l ▸ hx_ne_aux) hne_fl, hs2_unch _ (hget_l ▸ hx_ne_aux) hne_0 hne_fh]
          have ht := hLQ_top r k' hk'l
          refine ⟨ht.1, fun hcond => ht.2 ?_⟩
          change k' + poppedL step r * u < min (u * b) (wr r + min step (u * b))
          rw [Nat.min_eq_left (by omega : step ≤ u * b)]
          rw [hm1, hpop_succ] at hcond
          have hsum_eq : k' + poppedL step r * u = k + (poppedL step r + if r = r0 then 1 else 0) * u := by
            dsimp [k']; split_ifs <;> ring
          have hlen_r := hLQ_len r
          rw [Nat.min_eq_left (by omega : step ≤ u * b)] at hlen_r
          have h1 : k + (poppedL step r + if r = r0 then 1 else 0) * u < u * b := (lt_min_iff.mp hcond).1
          exact lt_min (by omega) (by omega)
        · have hk'eq : k' = (LQ r).length := by
            simp only [LQ_mid, List.length_append, List.length_singleton] at hk'_lt; omega
          have hget_f : (LQ_mid r)[k']'hk'_lt = freeL r := by
            simp only [LQ_mid, hk'eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          rw [hget_f]
          have hq_mem : (freeL r, (sliceL r).reverse) ∈ dstsL :=
            List.mem_map.mpr ⟨r, List.mem_reverse.mpr (List.mem_finRange r), rfl⟩
          rw [hs3_fl _ hq_mem, hfreeL_s2 r]
          have htk_len : ((List.finRange D).take (D - b)).length = D - b := by simp
          have hsl_len : (sliceL r).length = b := by dsimp [sliceL]; split_ifs <;> simp [horigSeatTop_len, lowGroup_length]
          refine ⟨⟨by rw [List.length_append, htk_len, List.length_reverse, hsl_len]; omega, ?_⟩, fun hcond => ?_⟩
          · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
          · rw [List.drop_append, htk_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq htk_len), List.nil_append]
            simp only [List.reverse_reverse]
            -- Show step < u * b - wr r from hcond!
            rw [hm1, hpop_succ] at hcond
            have hsum_eq : k' + poppedL step r * u = k + (poppedL step r + if r = r0 then 1 else 0) * u := by
              dsimp [k']; split_ifs <;> ring
            have hlen_r := hLQ_len r
            rw [Nat.min_eq_left (by omega : step ≤ u * b)] at hlen_r
            have h1 := (lt_min_iff.mp hcond).1
            have hlt_ub : wr r + step < u * b := by omega
            have hnot_c : ¬ (step < u * b ∧ u * b - wr r ≤ step) := by omega
            dsimp only [sliceL]; rw [if_neg hnot_c]
      · intro j hj hnot
        have hne_aux : h2Core hb1 j ≠ auxI := h2Core_ne_aux hb1 j ai
        have hne_0 : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj (congrArg Fin.val h0)
        have hnot_tk : h2Core hb1 j ∉ takeL := fun hm =>
          hnot (hpart_mid.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩)))
        have hnot_fl : h2Core hb1 j ∉ dstsL.map Prod.fst := by
          rw [hdstsL_fst, List.mem_reverse]; intro hm; exact hnot (hmem_seat _ (List.mem_append_right _ hm))
        have hne_fh : ∀ p : Fin b, h2Core hb1 j ≠ freeH p := fun p heq =>
          hnot (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p)))))
        rw [hs4_other _ hne_aux hnot_tk, hs3_other _ hne_aux hnot_fl, hs2_unch _ hne_aux hne_0 hne_fh, hcore_other j hj hnot]
      · intro i hi
        have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
        have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hnot_tk : h2Aux hb1 i ∉ takeL := fun hm =>
          hseat_ne_aux _ (hpart_mid.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩))) i rfl
        have hnot_fl : h2Aux hb1 i ∉ dstsL.map Prod.fst := by
          rw [hdstsL_fst, List.mem_reverse]; intro hm; exact hseat_ne_aux _ (hmem_seat _ (List.mem_append_right _ hm)) i rfl
        have hne_fh : ∀ p : Fin b, h2Aux hb1 i ≠ freeH p := fun p heq =>
          hseat_ne_aux _ (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))))) i rfl
        rw [hs4_other _ hne_aux hnot_tk, hs3_other _ hne_aux hnot_fl, hs2_unch _ hne_aux hne_0 hne_fh, haux_done i hi]
      · intro i hi
        have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
        have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hnot_tk : h2Aux hb1 i ∉ takeL := fun hm =>
          hseat_ne_aux _ (hpart_mid.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange r0, List.mem_of_mem_take hm⟩))) i rfl
        have hnot_fl : h2Aux hb1 i ∉ dstsL.map Prod.fst := by
          rw [hdstsL_fst, List.mem_reverse]; intro hm; exact hseat_ne_aux _ (hmem_seat _ (List.mem_append_right _ hm)) i rfl
        have hne_fh : ∀ p : Fin b, h2Aux hb1 i ≠ freeH p := fun p heq =>
          hseat_ne_aux _ (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))))) i rfl
        rw [hs4_other _ hne_aux hnot_tk, hs3_other _ hne_aux hnot_fl, hs2_unch _ hne_aux hne_0 hne_fh, haux_todo i (by omega)]
    · -- SPECIAL STEP (step >= u * b): skip Steps 3 & 4! Zero moves, LQ and freeL unchanged!
      have hm_eq : min (step + 1) (u * b) = min step (u * b) := by omega
      have hpop_eq : ∀ r : Fin u, poppedL (step + 1) r = poppedL step r := by intro r; rw [hpopL_def, hpopL_def, hm_eq]
      have hbot_spec : auxPreBot ai = specBot hb1 hh2 := by
        unfold auxPreBot specBot sec3AuxPreBot
        rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
        congr 1; apply List.map_congr_left; intro r _
        have hnc : ¬ (ai.val < (h - 1) * b ∧ (h - 1) * b - sec3Wr h r ≤ ai.val) := fun hc => hreg hc.1
        rw [if_neg hnc]
      refine ⟨s2, LQ, freeL, by simp [hreg, reachLe_refl], by simp [hreg, hs2_auxI, hbot_spec], hs2_0, hpart1,
        ?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        have hmem_fl : freeL r ∈ (List.finRange u).map freeL := List.mem_map_of_mem (List.mem_finRange r)
        have hne_aux : freeL r ≠ auxI := hseat_ne_aux _ (hmem_seat _ (List.mem_append_right _ hmem_fl)) ai
        have hne_0 : freeL r ≠ 0 := (hseat_in_core _ (hmem_seat _ (List.mem_append_right _ hmem_fl))).2
        have hne_fh : ∀ p : Fin b, freeL r ≠ freeH p := fun p heq =>
          (List.nodup_append.mp hpart_nod).2.2 _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))) _ hmem_fl rfl
        rw [hs2_unch _ hne_aux hne_0 hne_fh, hfreeL r]
      · intro r; rw [hm_eq, hpop_eq r]; exact hLQ_len r
      · intro r k hk
        have hx_mem : (LQ r)[k]'hk ∈ LQ r := List.getElem_mem hk
        have hx_s : (LQ r)[k]'hk ∈ seatList :=
          hmem_seat _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩))))
        have hne_aux : (LQ r)[k]'hk ≠ auxI := hseat_ne_aux _ hx_s ai
        have hne_0 : (LQ r)[k]'hk ≠ 0 := (hseat_in_core _ hx_s).2
        have hne_fh : ∀ p : Fin b, (LQ r)[k]'hk ≠ freeH p := fun p heq =>
          (List.nodup_append.mp (List.nodup_append.mp hpart_nod).1).2.2 _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hx_mem⟩))
            _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p)) rfl
        rw [hs2_unch _ hne_aux hne_0 hne_fh, hm_eq, hpop_eq r]
        exact hLQ_top r k hk
      · intro j hj hnot
        have hne_aux : h2Core hb1 j ≠ auxI := h2Core_ne_aux hb1 j ai
        have hne_0 : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj (congrArg Fin.val h0)
        have hne_fh : ∀ p : Fin b, h2Core hb1 j ≠ freeH p := fun p heq =>
          hnot (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p)))))
        rw [hs2_unch _ hne_aux hne_0 hne_fh, hcore_other j hj hnot]
      · intro i hi
        have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
        have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hne_fh : ∀ p : Fin b, h2Aux hb1 i ≠ freeH p := fun p heq =>
          hseat_ne_aux _ (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))))) i rfl
        rw [hs2_unch _ hne_aux hne_0 hne_fh, haux_done i hi]
      · intro i hi
        have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
        have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hne_fh : ∀ p : Fin b, h2Aux hb1 i ≠ freeH p := fun p heq =>
          hseat_ne_aux _ (hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange p))))) i rfl
        rw [hs2_unch _ hne_aux hne_0 hne_fh, haux_todo i (by omega)]
  obtain ⟨s4, LQ', freeL', hr_mid, hs4_auxI, hs4_0, hpart4, hs4_freeL, hs4_HQ1, hs4_LQ_len, hs4_LQ_top,
    hs4_core, hs4_done, hs4_todo⟩ := hmid_step
  -- Step 5: interleave_pop b seats from front of HQ1 p0 into auxI (b * b moves)!
  let p0 : Fin b := ⟨pOf b h step, pOf_lt hb1 step⟩
  have hHQ1_len : ∀ p : Fin b, (HQ1 p).length = zp p + step + 1 - poppedH step p * b := by
    intro p
    have hlen := hHQ_len p
    -- poppedH step p * b <= zp p + step!
    have hpop_le : poppedH step p * b ≤ zp p + step := by
      let lam := step / b
      have hlam_lt : lam < h := (Nat.div_lt_iff_lt_mul hb1).mpr hstep
      have hcnt_full := pOf_count_full_blocks (h := h) hb1 p (lam + 1) (by omega)
      have hstep_lt : step < (lam + 1) * b := by
        have hlt1 := Nat.lt_div_mul_add (a := step) hb1
        have hsp : (lam + 1) * b = lam * b + b := by ring
        dsimp only [lam] at hsp ⊢; omega
      have hpop_le1 : poppedH step p ≤ lam + 1 := by
        have hsp : (lam + 1) * b = step + ((lam + 1) * b - step) := by omega
        rw [hsp, List.range_add, List.filter_append, List.length_append] at hcnt_full
        rw [hpopH_def]; omega
      -- Check whether p was hit in [lam*b .. step - 1]
      by_cases hhit_cur : poppedH step p ≤ lam
      · have : poppedH step p * b ≤ lam * b := Nat.mul_le_mul_right b hhit_cur
        have : lam * b ≤ step := Nat.div_mul_le_self step b
        omega
      · -- p WAS hit at some j in [lam*b .. step - 1], so by high_queue_supply_ok at j:
        -- (lam + 1) * b <= zp p + j + 1 <= zp p + step!
        have hcnt_lam := pOf_count_full_blocks (h := h) hb1 p lam (by omega)
        have hstep_eq : step = lam * b + step % b := by dsimp only [lam]; have := Nat.div_add_mod step b; rw [mul_comm] at this; exact this.symm
        have hex_j : ∃ j, lam * b ≤ j ∧ j < step ∧ pOf b h j = p.val := by
          by_contra hno
          push_neg at hno
          have h0 : (((List.range (step % b)).map (lam * b + ·)).filter (fun j => pOf b h j == p.val)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro j hj; obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hj
            have ht'_lt : t' < step % b := List.mem_range.mp ht'
            simp only [beq_iff_eq]; exact hno (lam * b + t') (by omega) (by omega)
          have hpop_eq : poppedH step p = lam := by
            rw [hpopH_def, hstep_eq, List.range_add, List.filter_append, List.length_append, hcnt_lam, h0, add_zero]
          omega
        obtain ⟨j, hj1, hj2, hjp⟩ := hex_j
        have hsup_j := high_queue_supply_ok hb1 hh2 (show j < h * b by omega)
        have hj_div : j / b = lam := by
          have h1 : lam ≤ j / b := (Nat.le_div_iff_mul_le hb1).mpr hj1
          have h2 : j / b < lam + 1 := (Nat.div_lt_iff_lt_mul hb1).mpr (by omega)
          omega
        have hle_j := (le_min_iff.mp hsup_j).2
        simp only [hj_div, hjp] at hle_j
        have hpop_eq : poppedH step p = lam + 1 := by omega
        rw [hpop_eq]
        have hsp : (lam + 1) * b = lam * b + b := by ring
        dsimp only [zp, sec3Zp] at hle_j ⊢
        omega
    simp only [HQ1, List.length_append, List.length_singleton, hlen]; omega
  have hpop_p0 : poppedH step p0 = step / b := pOf_count_at_hit hb1 hstep
  have hsup_p0 := high_queue_supply_ok hb1 hh2 hstep
  have hHQ1_p0_ge : b ≤ (HQ1 p0).length := by
    rw [hHQ1_len p0, hpop_p0]
    have h2 := (le_min_iff.mp hsup_p0).2
    have : (step / b + 1) * b = (step / b) * b + b := by ring
    dsimp [p0, zp, sec3Zp, g, u] at h2 ⊢; omega
  let takeH := (HQ1 p0).take b
  have htakeH_len : takeH.length = b := by simp [takeH]; omega
  have hpart4_nod : ((List.finRange b).flatMap HQ1 ++ (List.finRange u).flatMap LQ' ++ (List.finRange u).map freeL').Nodup :=
    hpart4.nodup_iff.mpr hseat_nod
  have htakeH_nod : takeH.Nodup := by
    have hnod_hq : ((List.finRange b).flatMap HQ1).Nodup := (List.nodup_append.mp (List.nodup_append.mp hpart4_nod).1).1
    have hnod_p0 : (HQ1 p0).Nodup := by
      have haux : ∀ L : List (Fin b), (L.flatMap HQ1).Nodup → ∀ q ∈ L, (HQ1 q).Nodup := by
        intro L; induction L with
        | nil => intro _ q hq; simp at hq
        | cons a tl ihtl =>
          intro hn q hq; rw [List.flatMap_cons, List.nodup_append] at hn
          rcases List.mem_cons.mp hq with rfl | hqtl
          · exact hn.1
          · exact ihtl hn.2.1 q hqtl
      exact haux (List.finRange b) hnod_hq p0 (List.mem_finRange p0)
    exact hnod_p0.take
  have htakeH_ne_aux : auxI ∉ takeH := by
    intro hm
    exact hauxI_not_seat (hpart4.subset (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩))))
  -- Every seat in HQ1 p has its exact s4 content = s2 content!
  have hHQ1_s4_info : ∀ p : Fin b, ∀ k (hk : k < (HQ1 p).length),
      ((s4 ((HQ1 p)[k]'hk)).length = D ∧ (s4 ((HQ1 p)[k]'hk)).take (D - b) = (List.finRange D).take (D - b)) ∧
      (k + poppedH step p * b < min d (zp p + step + 1) →
        (s4 ((HQ1 p)[k]'hk)).drop (D - b) = (highGroupSeq hb1 highBatch p).reverse) := by
    intro p k hk
    rw [hs4_HQ1 p _ (List.getElem_mem hk)]
    by_cases hkl : k < (HQ p).length
    · have hget_h : (HQ1 p)[k]'hk = (HQ p)[k]'hkl := List.getElem_append_left hkl
      rw [hget_h]
      have hx_mem : (HQ p)[k]'hkl ∈ HQ p := List.getElem_mem hkl
      have hx_s : (HQ p)[k]'hkl ∈ seatList :=
        hmem_seat _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx_mem⟩))))
      have hne_aux : (HQ p)[k]'hkl ≠ auxI := hseat_ne_aux _ hx_s ai
      have hne_0 : (HQ p)[k]'hkl ≠ 0 := (hseat_in_core _ hx_s).2
      have hne_fh : ∀ q : Fin b, (HQ p)[k]'hkl ≠ freeH q := fun q heq =>
        (List.nodup_append.mp (List.nodup_append.mp hpart_nod).1).2.2 _
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hx_mem⟩))
          _ (by rw [heq]; exact List.mem_map_of_mem (List.mem_finRange q)) rfl
      have hs2_eq : s2 ((HQ p)[k]'hkl) = s ((HQ p)[k]'hkl) := by
        simp only [s2, Function.update_of_ne hne_0, Function.update_of_ne hne_aux]
        rw [hs1_j _ hne_aux]
        have hzero : (highItems.filter (fun q => q.2 == (HQ p)[k]'hkl)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
          simp only [beq_iff_eq]; exact (hne_fh (highBatch c)).symm
        rw [List.length_eq_zero_iff.mp hzero]; simp
      rw [hs2_eq]
      have ht := hHQ_top p k hkl
      refine ⟨ht.1, fun hcond => ht.2 ?_⟩
      change k + poppedH step p * b < min d (zp p + step)
      have hlen_p := hHQ_len p
      have h1 : k + poppedH step p * b < d := (lt_min_iff.mp hcond).1
      exact lt_min (by omega) (by omega)
    · have hkeq : k = (HQ p).length := by simp only [HQ1, List.length_append, List.length_singleton] at hk; omega
      have hget_f : (HQ1 p)[k]'hk = freeH p := by
        simp only [HQ1, hkeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [hget_f]
      have hfh_s : freeH p ∈ seatList :=
        hmem_seat _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange p))))
      have hne_aux : freeH p ≠ auxI := hseat_ne_aux _ hfh_s ai
      have hne_0 : freeH p ≠ 0 := (hseat_in_core _ hfh_s).2
      have hs2_fh : s2 (freeH p) = (List.finRange D).take (D - b) ++
          ((List.finRange (b * b)).filter (fun c => highBatch c == p)).reverse.map (fun c =>
            if d - zp (highBatch c) ≤ step then
              origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
            else h2HighCol hb1 c) := by
        simp only [s2, Function.update_of_ne hne_0, Function.update_of_ne hne_aux]
        rw [hs1_j _ hne_aux, hfreeH p, hhighItems_filt p]
      rw [hs2_fh]
      have htk_len : ((List.finRange D).take (D - b)).length = D - b := by simp
      have hfilt_len : (((List.finRange (b * b)).filter (fun c => highBatch c == p)).reverse.map (fun c =>
          if d - zp (highBatch c) ≤ step then
            origSeatTop[highRank c]'(by rw [horigSeatTop_len]; exact hhighRank_lt c)
          else h2HighCol hb1 c)).length = b := by
        rw [List.length_map, List.length_reverse]
        have hc := hcard p; unfold highGroupSeq at hc; simpa using hc
      refine ⟨⟨by rw [List.length_append, htk_len, hfilt_len]; omega, ?_⟩, fun hcond => ?_⟩
      · rw [List.take_append_of_le_length (le_of_eq htk_len.symm), List.take_take, min_self]
      · rw [List.drop_append, htk_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq htk_len), List.nil_append]
        -- Show step < d - zp p from hcond!
        have hlen_p := hHQ_len p
        have h1 := hHQ1_len p
        have hlt_d : zp p + step < d := by omega
        have hnot_c : ¬ (d - zp p ≤ step) := by omega
        unfold highGroupSeq
        rw [← List.map_reverse]
        apply List.map_congr_left
        intro c hc
        have hpc : highBatch c = p := by simpa using (List.mem_filter.mp (List.mem_reverse.mp hc)).2
        simp [hpc, hnot_c]
  have htakeH_real : ∀ x ∈ takeH, s4 x = (List.finRange D).take (D - b) ++ (highGroupSeq hb1 highBatch p0).reverse := by
    intro x hx
    obtain ⟨k, hk_tk, rfl⟩ := List.getElem_of_mem hx
    have hk_h : k < (HQ1 p0).length := by omega
    have hget : takeH[k]'hk_tk = (HQ1 p0)[k]'hk_h := List.getElem_take
    rw [hget]
    have ht := hHQ1_s4_info p0 k hk_h
    have hcond : k + poppedH step p0 * b < min d (zp p0 + step + 1) := by
      rw [hpop_p0]
      have h1 := (le_min_iff.mp hsup_p0).1
      have h2 := (le_min_iff.mp hsup_p0).2
      have : (step / b + 1) * b = (step / b) * b + b := by ring
      dsimp [p0, zp, sec3Zp, g, u] at h1 h2 ⊢; omega
    rw [← List.take_append_drop (D - b) (s4 ((HQ1 p0)[k]'hk_h)), ht.1.2, ht.2 hcond]
  obtain ⟨s5, hr5, hs5_auxI, hs5_take, hs5_other⟩ :=
    interleave_pop (dst := auxI) htakeH_nod htakeH_ne_aux (highGroupSeq hb1 highBatch p0) s4
      (fun x hx => ⟨(List.finRange D).take (D - b), htakeH_real x hx⟩)
      (by
        rw [hs4_auxI, htakeH_len, hcard p0]
        have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
        split_ifs <;> simp [expBot_length, specBot_length] <;> omega)
  -- Step 6: bulk_move (expTop).reverse (b balls) from core 0 back to auxI!
  have h0_not_tkH : (0 : Fin (z + 1)) ∉ takeH := fun hm =>
    (hseat_in_core 0 (hpart4.subset (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩))))).2 rfl
  have hs5_0 : s5 0 = s 0 ++ (expTop hb1 hh2).reverse := by
    rw [hs5_other 0 hauxI_ne0.symm h0_not_tkH, hs4_0]
  have hcap6 : (s5 auxI).length + (expTop hb1 hh2).reverse.length ≤ D := by
    rw [hs5_auxI, hs4_auxI, List.length_append, List.length_reverse, htakeH_len]
    have hmid_l : (List.flatMap (fun c => List.replicate b c) (highGroupSeq hb1 highBatch p0)).length = b * b := expMid_length hb1 highBatch p0 (hcard p0)
    rw [hmid_l]
    have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
    split_ifs <;> simp [expBot_length, specBot_length, expTop, lowGroup_length] <;> omega
  have hr6 := bulk_move hauxI_ne0.symm (s 0) (expTop hb1 hh2).reverse hs5_0 hcap6
  set s6 := Function.update (Function.update s5 0 (s 0)) auxI (s5 auxI ++ (expTop hb1 hh2).reverse.reverse)
  -- Define HQ' and freeH'
  let HQ' : Fin b → List (Fin (z + 1)) := fun p => if p = p0 then (HQ1 p0).drop b else HQ1 p
  let freeH' : Fin b → Fin (z + 1) := fun p => takeH[p.val]'(by rw [htakeH_len]; exact p.isLt)
  refine ⟨s6, HQ', LQ', freeH', freeL', ?_, ?_⟩
  · have h12 := reachLe_trans hr1 hr2
    have h124 := reachLe_trans h12 hr_mid
    have h1245 := reachLe_trans h124 hr5
    have hall := reachLe_trans h1245 hr6
    refine reachLe_mono ?_ hall
    rw [hhighItems_len, htakeH_len, hcard p0, List.length_reverse, expTop, lowGroup_length]
    by_cases hreg : step < u * b
    · have hreg' : step < (h - 1) * b := hreg
      simp only [hreg, hreg', ↓reduceIte]
      have : b * b + b + (b * b + b) = 2 * b * b + 2 * b := by ring
      dsimp only [u]; omega
    · have hreg' : ¬ (step < (h - 1) * b) := hreg
      simp only [hreg, hreg', ↓reduceIte]
      have : b * b + b + (b * b + b) = 2 * b * b + 2 * b := by ring
      omega
  · -- Verify Sec3Inv (step + 1) s6 HQ' LQ' freeH' freeL'!
    have hpopH_succ : ∀ p : Fin b, poppedH (step + 1) p = poppedH step p + if p = p0 then 1 else 0 := by
      intro p
      rw [hpopH_def, hpopH_def, List.range_succ, List.filter_append, List.length_append]
      congr 1
      by_cases hpp0 : p = p0
      · subst hpp0; simp [p0]
      · have hne : ¬ (pOf b h step = p.val) := fun h => hpp0 (by ext; exact h.symm)
        simp [hpp0, hne]
    have hs6_unch : ∀ x, x ≠ auxI → x ≠ 0 → x ∉ takeH → s6 x = s4 x := by
      intro x hx1 hx2 hx3
      simp only [s6, Function.update_of_ne hx1, Function.update_of_ne hx2]
      exact hs5_other x hx1 hx3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs4_LQ_len, ?_, ?_, ?_, ?_⟩
    · simp [s6, hauxI_ne0.symm, h0_len]
    · -- Perm: HQ' ++ LQ' ++ freeH' ++ freeL' ~ HQ1 ++ LQ' ++ freeL' ~ seatList!
      have hmap_fh' : (List.finRange b).map freeH' = takeH := by
        apply List.ext_getElem (by simp [htakeH_len])
        intro k hk1 hk2; simp [freeH']
      have hq_perm : ((List.finRange b).flatMap HQ' ++ takeH).Perm ((List.finRange b).flatMap HQ1) := by
        have haux : ∀ (L : List (Fin b)), L.Nodup → p0 ∈ L →
            (L.flatMap HQ' ++ takeH).Perm (L.flatMap HQ1) := by
          intro L; induction L with
          | nil => intro _ hp; simp at hp
          | cons a tl ihtl =>
            intro hLn hp
            rw [List.nodup_cons] at hLn
            simp only [List.flatMap_cons]
            rcases List.mem_cons.mp hp with rfl | hptl
            · have htl_eq : tl.flatMap HQ' = tl.flatMap HQ1 := by
                apply List.flatMap_congr; intro p hp_tl
                have hne : p ≠ p0 := fun h => hLn.1 (h ▸ hp_tl)
                simp [HQ', hne]
              rw [htl_eq]; simp only [HQ', ↓reduceIte]
              rw [List.append_assoc]
              refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
              rw [← List.append_assoc]
              refine (List.Perm.append_right _ List.perm_append_comm).trans ?_
              rw [List.take_append_drop]
            · have hne : a ≠ p0 := fun h => hLn.1 (h ▸ hptl)
              simp only [HQ', hne, ↓reduceIte, List.append_assoc]
              exact List.Perm.append_left (HQ1 a) (ihtl hLn.2 hptl)
        exact haux (List.finRange b) (List.nodup_finRange b) (List.mem_finRange p0)
      rw [hmap_fh']
      refine List.Perm.trans ?_ (((hq_perm.append_right _).append_right _).trans hpart4)
      apply List.Perm.append_right
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · intro p
      have hmem_tk : freeH' p ∈ takeH := List.getElem_mem _
      have hmem_s : freeH' p ∈ seatList := hpart4.subset (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hmem_tk⟩)))
      have hne_aux : freeH' p ≠ auxI := hseat_ne_aux _ hmem_s ai
      have hne_0 : freeH' p ≠ 0 := (hseat_in_core _ hmem_s).2
      simp only [s6, Function.update_of_ne hne_aux, Function.update_of_ne hne_0]
      rw [hs5_take _ hmem_tk, htakeH_real _ hmem_tk, List.length_append, List.length_take,
        List.length_finRange, List.length_reverse, hcard p0]
      have h1 : min (D - b) D + b - b = D - b := by omega
      rw [h1, List.take_append_of_le_length (by simp), List.take_take, min_self]
    · intro r
      have hmem_fl : freeL' r ∈ (List.finRange u).map freeL' := List.mem_map_of_mem (List.mem_finRange r)
      have hmem_s : freeL' r ∈ seatList := hpart4.subset (List.mem_append_right _ hmem_fl)
      have hne_aux : freeL' r ≠ auxI := hseat_ne_aux _ hmem_s ai
      have hne_0 : freeL' r ≠ 0 := (hseat_in_core _ hmem_s).2
      have hnot_tk : freeL' r ∉ takeH := fun hm =>
        (List.nodup_append.mp hpart4_nod).2.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩)) _ hmem_fl rfl
      rw [hs6_unch _ hne_aux hne_0 hnot_tk, hs4_freeL r]
    · intro p
      change (HQ' p).length = zp p + (step + 1) - poppedH (step + 1) p * b
      rw [hpopH_succ p]
      by_cases hpp0 : p = p0
      · subst hpp0
        simp only [HQ', ↓reduceIte, List.length_drop, hHQ1_len p0]
        have : (poppedH step p0 + 1) * b = poppedH step p0 * b + b := by ring
        omega
      · simp only [HQ', hpp0, ↓reduceIte, add_zero, hHQ1_len p]; omega
    · intro p k hk
      let k' := k + if p = p0 then b else 0
      have hk'_lt : k' < (HQ1 p).length := by
        by_cases hpp0 : p = p0
        · subst hpp0; simp only [HQ', ↓reduceIte, List.length_drop] at hk; dsimp only [k']; simp only [↓reduceIte]; omega
        · simp only [HQ', hpp0, ↓reduceIte] at hk; dsimp only [k']; simp only [hpp0, ↓reduceIte]; omega
      have hget_eq : (HQ' p)[k]'hk = (HQ1 p)[k']'hk'_lt := by
        by_cases hpp0 : p = p0
        · subst hpp0; simp only [HQ', ↓reduceIte, List.getElem_drop, k']; congr 1; omega
        · simp only [HQ', hpp0, ↓reduceIte, k', add_zero]
      rw [hget_eq]
      have hx_s : (HQ1 p)[k']'hk'_lt ∈ seatList :=
        hpart4.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, List.getElem_mem hk'_lt⟩)))
      have hne_aux : (HQ1 p)[k']'hk'_lt ≠ auxI := hseat_ne_aux _ hx_s ai
      have hne_0 : (HQ1 p)[k']'hk'_lt ≠ 0 := (hseat_in_core _ hx_s).2
      have hx_not_tk : (HQ1 p)[k']'hk'_lt ∉ takeH := by
        by_cases hpp0 : p = p0
        · subst hpp0; intro hm
          obtain ⟨j, hj_tk, hj_eq⟩ := List.getElem_of_mem hm
          have hnod_hq : ((List.finRange b).flatMap HQ1).Nodup := (List.nodup_append.mp (List.nodup_append.mp hpart4_nod).1).1
          have hnod_p0 : (HQ1 p0).Nodup := by
            have haux : ∀ L : List (Fin b), (L.flatMap HQ1).Nodup → ∀ q ∈ L, (HQ1 q).Nodup := by
              intro L; induction L with
              | nil => intro _ q hq; simp at hq
              | cons a tl ihtl =>
                intro hn q hq; rw [List.flatMap_cons, List.nodup_append] at hn
                rcases List.mem_cons.mp hq with rfl | hqtl
                · exact hn.1
                · exact ihtl hn.2.1 q hqtl
            exact haux (List.finRange b) hnod_hq p0 (List.mem_finRange p0)
          have hj_lt : j < (HQ1 p0).length := by omega
          have hget_j : takeH[j]'hj_tk = (HQ1 p0)[j]'hj_lt := List.getElem_take
          rw [hget_j] at hj_eq
          have hjk := (List.Nodup.getElem_inj_iff hnod_p0).mp hj_eq
          dsimp only [k'] at hjk; simp only [↓reduceIte] at hjk; omega
        · intro hm
          have hnod_hq : ((List.finRange b).flatMap HQ1).Nodup := (List.nodup_append.mp (List.nodup_append.mp hpart4_nod).1).1
          have hdisj_p : ∀ (L : List (Fin b)), L.Nodup → (L.flatMap HQ1).Nodup →
              ∀ a ∈ L, ∀ c ∈ L, a ≠ c → ∀ y ∈ HQ1 a, y ∉ HQ1 c := by
            intro L; induction L with
            | nil => intro _ _ a ha; simp at ha
            | cons hd tl ihtl =>
              intro hLn hfn a ha c hc hac y hya hyc
              rw [List.nodup_cons] at hLn; rw [List.flatMap_cons, List.nodup_append] at hfn
              rcases List.mem_cons.mp ha with rfl | hatl
              · rcases List.mem_cons.mp hc with rfl | hctl
                · exact hac rfl
                · exact hfn.2.2 y hya y (List.mem_flatMap.mpr ⟨c, hctl, hyc⟩) rfl
              · rcases List.mem_cons.mp hc with rfl | hctl
                · exact hfn.2.2 y hyc y (List.mem_flatMap.mpr ⟨a, hatl, hya⟩) rfl
                · exact ihtl hLn.2 hfn.2.1 a hatl c hctl hac y hya hyc
          exact hdisj_p (List.finRange b) (List.nodup_finRange b) hnod_hq p (List.mem_finRange p)
            p0 (List.mem_finRange p0) hpp0 _ (List.getElem_mem hk'_lt) (List.mem_of_mem_take hm)
      rw [hs6_unch _ hne_aux hne_0 hx_not_tk]
      have ht := hHQ1_s4_info p k' hk'_lt
      refine ⟨ht.1, fun hcond => ht.2 ?_⟩
      change k + poppedH (step + 1) p * b < min d (zp p + (step + 1)) at hcond
      rw [hpopH_succ p] at hcond
      have hsum_eq : k' + poppedH step p * b = k + (poppedH step p + if p = p0 then 1 else 0) * b := by
        dsimp [k']; split_ifs <;> ring
      omega
    · intro r k hk
      have hx_s : (LQ' r)[k]'hk ∈ seatList :=
        hpart4.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.getElem_mem hk⟩)))
      have hne_aux : (LQ' r)[k]'hk ≠ auxI := hseat_ne_aux _ hx_s ai
      have hne_0 : (LQ' r)[k]'hk ≠ 0 := (hseat_in_core _ hx_s).2
      have hnot_tk : (LQ' r)[k]'hk ∉ takeH := fun hm =>
        (List.nodup_append.mp (List.nodup_append.mp hpart4_nod).1).2.2 _
          (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩)
          _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.getElem_mem hk⟩) rfl
      rw [hs6_unch _ hne_aux hne_0 hnot_tk]
      exact hs4_LQ_top r k hk
    · intro j hj hnot
      have hne_aux : h2Core hb1 j ≠ auxI := h2Core_ne_aux hb1 j ai
      have hne_0 : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj (congrArg Fin.val h0)
      have hnot_tk : h2Core hb1 j ∉ takeH := fun hm =>
        hnot (hpart4.subset (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩))))
      rw [hs6_unch _ hne_aux hne_0 hnot_tk, hs4_core j hj hnot]
    · intro i hi
      by_cases hilt : i.val < step
      · have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
        have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hnot_tk : h2Aux hb1 i ∉ takeH := fun hm =>
          hseat_ne_aux _ (hpart4.subset (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩)))) i rfl
        rw [hs6_unch _ hne_aux hne_0 hnot_tk, hs4_done i hilt]
      · have hieq : i = ai := by ext; dsimp [ai]; omega
        subst hieq
        change s6 auxI = _
        simp only [s6, Function.update_self, List.reverse_reverse, hs5_auxI, hs4_auxI, htakeH_len]
        unfold sec3Aux expMid; rfl
    · intro i hi
      have hne_aux : h2Aux hb1 i ≠ auxI := fun h => by have := congrArg Fin.val (h2Aux_inj hb1 h); dsimp [ai] at this; omega
      have hne_0 : h2Aux (h := h) hb1 i ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      have hnot_tk : h2Aux hb1 i ∉ takeH := fun hm =>
        hseat_ne_aux _ (hpart4.subset (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0, List.mem_of_mem_take hm⟩)))) i rfl
      rw [hs6_unch _ hne_aux hne_0 hnot_tk, hs4_todo i hi]
-- Induct over step = 0 .. d!

-- Lemma 3: Complete Section III preparation lemma!
lemma phase3_prepare {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b) :
    ReachLe (b * b - 1 + h * b)
      (2 * h * b * b * b + 2 * (h - 1) * (h - 1) * b * b + 4000 * b * b * b * bitLen (b * b - 1 + h * b + 1))
      (init (b * b - 1 + h * b))
      (sec3Config (by omega) hh2 highBatch) := by
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let g := Nat.gcd b u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have hh_eq : h = u + 1 := by omega
    rw [hh_eq, Nat.add_mul, one_mul]
  have hD_sub : D - b = b * b + u * b := by omega
  have hu_pos : 1 ≤ u := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right b hu_pos
  have hg_le : g ≤ u := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right b u)
  let zp : Fin b → ℕ := sec3Zp b h
  let wr : Fin u → ℕ := sec3Wr h
  have hzp_le : ∀ p : Fin b, zp p ≤ d := by
    intro p; have hgu : Nat.gcd b (h - 1) ≤ u := hg_le; have : zp p ≤ b + u := by dsimp [zp, sec3Zp]; omega
    have : 2 * b ≤ d := Nat.mul_le_mul_right b hh2; omega
  have hwr_le : ∀ r : Fin u, wr r ≤ u * b := by
    intro r; have : wr r ≤ u := by dsimp [wr, sec3Wr]; omega
    have : u ≤ u * b := Nat.le_mul_of_pos_right u hb1; omega
  let N_seats := sec3NSeats b h
  have hN_le : N_seats ≤ y := sec3_seats_bound hb hh2 hhb
  let core0 : Fin (z + 1) := h2Core hb1 ⟨0, hb2⟩
  have hcore0_eq : core0 = 0 := by ext; rfl
  let seatList : List (Fin (z + 1)) := sec3SeatList hb hh2 hhb
  have hseat_len : seatList.length = N_seats := by simp [seatList, sec3SeatList, N_seats]
  have hseat_nod : seatList.Nodup := by
    unfold seatList sec3SeatList
    apply List.Nodup.map
    · intro a b' hab; have := h2Core_inj hb1 hab; ext; have := congrArg Fin.val this; dsimp at this; omega
    · exact List.nodup_finRange _
  have hseat_in_core : ∀ x ∈ seatList, x.val < b * b ∧ x ≠ 0 := by
    intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by dsimp [h2Core]; omega, ?_⟩
    intro h0; have := congrArg Fin.val h0; dsimp [h2Core] at this; omega
  have hseat_ne_aux : ∀ x ∈ seatList, ∀ i : Fin d, x ≠ h2Aux hb1 i := by
    intro x hx i; have hlt := (hseat_in_core x hx).1
    intro heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  let origSeatTop : List (Fin (z + 1)) := sec3OrigTop b h
  have horigSeatTop_len : origSeatTop.length = b := by simp [origSeatTop, sec3OrigTop]; omega
  let highRank : Fin (b * b) → ℕ := sec3HighRank highBatch
  have hhighRank_lt : ∀ c : Fin (b * b), highRank c < b := by
    intro c
    have hmem : c ∈ (List.finRange (b * b)).filter (fun x => highBatch x == highBatch c) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, by simp⟩
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen : ((List.finRange (b * b)).filter (fun x => highBatch x == highBatch c)).length = b := by
      have := hcard (highBatch c); unfold highGroupSeq at this; simpa using this
    dsimp only [highRank, sec3HighRank]; omega
  let auxPreBot : Fin d → List (Fin (z + 1)) := sec3AuxPreBot hb1
  let auxPreHigh : Fin d → List (Fin (z + 1)) := sec3AuxPreHigh hb1 highBatch hcard
  let auxPre : Fin d → List (Fin (z + 1)) := sec3AuxPre hb1 hh2 highBatch hcard
  let poppedH : ℕ → Fin b → ℕ := sec3PoppedH b h
  let poppedL : ℕ → Fin u → ℕ := sec3PoppedL b h

  obtain ⟨s0, initHQ, initLQ, initFreeH, initFreeL, hr_init, hinv0⟩ :=
    phase3_init_step hb hh2 hhb highBatch hcard
  have hloop : ∀ step (hstep : step ≤ d),
      ∃ s HQ LQ freeH freeL,
        ReachLe z (step * (2 * b * b + 2 * b) + min step (u * b) * (2 * u * b)) s0 s ∧
        Sec3Inv hb hh2 hhb highBatch hcard step s HQ LQ freeH freeL := by
    intro step
    induction step with
    | zero => intro _; exact ⟨s0, initHQ, initLQ, initFreeH, initFreeL, by simpa using reachLe_refl s0, hinv0⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, HQ, LQ, freeH, freeL, hr, hinv⟩ := ih (by omega)
      obtain ⟨s', HQ', LQ', freeH', freeL', hr_st, hinv'⟩ := phase3_loop_step hb hh2 hhb highBatch hcard m (by omega) s HQ LQ freeH freeL hinv
      refine ⟨s', HQ', LQ', freeH', freeL', ?_, hinv'⟩
      have htot := reachLe_trans hr hr_st
      refine reachLe_mono ?_ htot
      by_cases hlt : m < u * b
      · have hlt' : m < (h - 1) * b := hlt
        simp only [hlt', ↓reduceIte, Nat.min_eq_left (by omega : m ≤ u * b), Nat.min_eq_left (by omega : m + 1 ≤ u * b)]
        have h1 : (m + 1) * (2 * b * b + 2 * b) = m * (2 * b * b + 2 * b) + (2 * b * b + 2 * b) := by ring
        have h2 : (m + 1) * (2 * u * b) = m * (2 * u * b) + 2 * u * b := by ring
        rw [h1, h2]; dsimp only [u]; omega
      · have hlt' : ¬ (m < (h - 1) * b) := hlt
        simp only [hlt', ↓reduceIte, Nat.min_eq_right (by omega : u * b ≤ m), Nat.min_eq_right (by omega : u * b ≤ m + 1)]
        have h1 : (m + 1) * (2 * b * b + 2 * b) = m * (2 * b * b + 2 * b) + (2 * b * b + 2 * b) := by ring
        rw [h1]; omega
  obtain ⟨sEnd, HQe, LQe, freeHe, freeLe, hr_loop, hinvEnd⟩ := hloop d le_rfl
  obtain ⟨he0_len, hpartE, hfreeHe, hfreeLe, _, hHQe_top, _, hLQe_top, hcoreE, hauxE, _⟩ := hinvEnd
  -- ==========================================================================
  -- Step 3.4: Return (b + u) * b = D - b balls from core 0 into freeHe ++ freeLe!
  -- ==========================================================================
  let freeEndAll := (List.finRange b).map freeHe ++ (List.finRange u).map freeLe
  have hfreeEndAll_nod : freeEndAll.Nodup := by
    have hnod := hpartE.nodup_iff.mpr hseat_nod
    rw [List.append_assoc, List.nodup_append] at hnod
    exact hnod.2.1
  have hfreeEndAll_len : freeEndAll.length = b + u := by simp [freeEndAll]
  have hfreeEndAll_ne0 : (0 : Fin (z + 1)) ∉ freeEndAll := fun hm =>
    (hseat_in_core 0 (hpartE.subset (by rw [List.append_assoc]; exact List.mem_append_right _ hm))).2 rfl
  -- Slice sEnd 0 (length D - b = (b + u) * b) into (b + u) blocks of length b!
  let endLens := freeEndAll.map (fun _ => b)
  have hendLens_sum : endLens.sum = (sEnd 0).length := by
    simp only [endLens, List.map_const', List.sum_replicate, smul_eq_mul, hfreeEndAll_len, he0_len]
    have : (b + u) * b = b * b + u * b := by ring
    omega
  let endSlices := sliceList endLens (sEnd 0)
  have hendSlices_len : endSlices.length = freeEndAll.length := by simp [endSlices, sliceList_length, endLens]
  let endDsts : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (freeEndAll.zip endSlices.reverse).map (fun p => (p.1, p.2.reverse))
  have hendDsts_fst : endDsts.map Prod.fst = freeEndAll := by
    simp only [endDsts, List.map_map, Function.comp_def]
    exact List.map_fst_zip (by simp [hendSlices_len])
  have hendDsts_sum : (endDsts.map (fun p => p.2.length)).sum = D - b := by
    have h1 : endDsts.map (fun p => p.2.length) = endLens := by
      apply List.ext_getElem (by simp [endDsts, hendSlices_len, endLens])
      intro k hk1 hk2
      simp only [endDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : endSlices.length - 1 - k < endLens.length := by simp [endLens, hendSlices_len] at hk1 ⊢; omega
      have hlen := sliceList_getElem_length endLens (sEnd 0) hendLens_sum (endSlices.length - 1 - k) hk_e
      change endSlices[endSlices.length - 1 - k].length = endLens[endSlices.length - 1 - k] at hlen
      rw [hlen]; simp [endLens]
    rw [h1, hendLens_sum, he0_len]
  have hsEnd_0_eq : sEnd 0 = [] ++ endDsts.reverse.flatMap (fun p => p.2.reverse) := by
    rw [List.nil_append]
    have hmap : endDsts.reverse.map (fun p => p.2.reverse) = endSlices := by
      apply List.ext_getElem (by simp [endDsts, hendSlices_len])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_reverse, endDsts, List.getElem_zip, List.reverse_reverse]
      have : endSlices.length - 1 - (min freeEndAll.length endSlices.length - 1 - k) = k := by omega
      simp [this]
    rw [list_flatMap_eq_flatten_map, hmap]
    exact (sliceList_flatten endLens (sEnd 0) hendLens_sum).symm
  have hcap_ret : ∀ q ∈ endDsts, (sEnd q.1).length + q.2.length ≤ D := by
    intro q hq
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hk_f : k < freeEndAll.length := by simp [endDsts, hendSlices_len] at hk; omega
    have hq1 : q.1 = freeEndAll[k]'hk_f := by
      rw [← hqk]; simp [endDsts]
    have hq2_len : q.2.length = b := by
      rw [← hqk]; simp only [endDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : endSlices.length - 1 - k < endLens.length := by simp [endLens, hendSlices_len]; omega
      have hsl := sliceList_getElem_length endLens (sEnd 0) hendLens_sum (endSlices.length - 1 - k) hk_e
      change endSlices[endSlices.length - 1 - k].length = endLens[endSlices.length - 1 - k] at hsl
      rw [hsl]; simp [endLens]
    have hmem_f : q.1 ∈ freeEndAll := hq1 ▸ List.getElem_mem hk_f
    rcases List.mem_append.mp hmem_f with hm | hm
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp hm
      rw [← hp, hfreeHe p, List.length_take, List.length_finRange, hq2_len]; omega
    · obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
      rw [← hr, hfreeLe r, List.length_take, List.length_finRange, hq2_len]; omega
  obtain ⟨sRet, hr_ret, hsRet_0, hsRet_free, hsRet_other⟩ :=
    push_slices_from_one endDsts sEnd [] (hendDsts_fst.symm ▸ hfreeEndAll_nod) (hendDsts_fst.symm ▸ hfreeEndAll_ne0)
      hsEnd_0_eq hcap_ret
  -- ==========================================================================
  -- Step 3.5: ONE top_slice_perm_of_global restores ALL N_seats core tops to init z!
  -- ==========================================================================
  have hsRet_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sRet idx).length = D := by
    intro idx hne
    by_cases hmf : idx ∈ freeEndAll
    · obtain ⟨k, hk, hidx⟩ := List.getElem_of_mem hmf
      have hk_d : k < endDsts.length := by simp [endDsts, hendSlices_len]; exact hk
      have hq_mem : endDsts[k]'hk_d ∈ endDsts := List.getElem_mem hk_d
      have hq1 : (endDsts[k]'hk_d).1 = idx := by simp [endDsts, hidx]
      have hq2_len : (endDsts[k]'hk_d).2.length = b := by
        simp only [endDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
        have hk_e : endSlices.length - 1 - k < endLens.length := by simp [endLens, hendSlices_len]; omega
        have hsl := sliceList_getElem_length endLens (sEnd 0) hendLens_sum (endSlices.length - 1 - k) hk_e
        change endSlices[endSlices.length - 1 - k].length = endLens[endSlices.length - 1 - k] at hsl
        rw [hsl]; simp [endLens]
      have hr := hsRet_free _ hq_mem
      rw [hq1] at hr; rw [hr, List.length_append, hq2_len]
      rcases List.mem_append.mp hmf with hm | hm
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; rw [hfreeHe p]; simp; omega
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; rw [hfreeLe r]; simp; omega
    · rw [hsRet_other idx hne (hendDsts_fst.symm ▸ hmf)]
      by_cases hms : idx ∈ seatList
      · have hmp := hpartE.symm.subset hms
        rw [List.append_assoc] at hmp
        rcases List.mem_append.mp hmp with hhl | hfl
        · rcases List.mem_append.mp hhl with hh | hl
          · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
            exact (hHQe_top p k hk).1.1
          · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hl
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
            exact (hLQe_top r k hk).1.1
        · exact absurd hfl hmf
      · by_cases hlt : idx.val < b * b
        · have hj0 : (⟨idx.val, hlt⟩ : Fin (b * b)).val ≠ 0 := fun h0 => hne (by ext; dsimp at h0; exact h0)
          have hjeq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
          rw [← hjeq, hcoreE ⟨idx.val, hlt⟩ hj0 (hjeq.symm ▸ hms), List.length_finRange]
        · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
          have hieq : h2Aux hb1 ii = idx := by ext; dsimp [h2Aux, ii]; omega
          rw [← hieq, hauxE ii ii.isLt]
          unfold sec3Aux
          simp only [List.length_append, expMid_length hb1 highBatch _ (hcard _), expTop, lowGroup_length]
          have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
          split_ifs <;> simp [expBot_length, specBot_length] <;> omega
  have hr_to_ret : ReachLe z
      (300 * (4 * b * b * b / D + 1) * D * bitLen D + (D - b) +
        (d * (2 * b * b + 2 * b) + min d (u * b) * (2 * u * b)) + (D - b))
      (init z) sRet := by
    have h2 := reachLe_trans hr_init hr_loop
    have h3 := reachLe_trans h2 hr_ret
    rw [hendDsts_sum] at h3
    exact h3
  have hsRet_glob : Finset.univ.sum (fun idx => Multiset.ofList (sRet idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (sec3Config hb1 hh2 highBatch idx)) := by
    rw [reachLe_preserves_multiset hr_to_ret, ← sec3Config_multiset hb1 hh2 highBatch hcard]
  let lenRet : Fin (z + 1) → ℕ := fun idx => if idx ∈ seatList then b else 0
  have hlenRet_le : ∀ idx, lenRet idx ≤ D := by intro idx; dsimp [lenRet]; split_ifs <;> omega
  have hbotRet : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
      (sRet idx).take (D - lenRet idx) = (sec3Config hb1 hh2 highBatch idx).take (D - lenRet idx) := by
    intro idx hne
    by_cases hms : idx ∈ seatList
    · simp only [lenRet, hms, ↓reduceIte]
      have hcore := hseat_in_core idx hms
      have hj0 : idx.val ≠ 0 := fun h0 => hne (by ext; exact h0)
      have hsec3_idx : sec3Config hb1 hh2 highBatch idx = List.finRange D := by
        have hjeq : h2Core (h := h) hb1 ⟨idx.val, hcore.1⟩ = idx := by ext; rfl
        rw [← hjeq]; exact sec3Config_core hb1 hh2 highBatch ⟨idx.val, hcore.1⟩ hj0
      rw [hsec3_idx]
      by_cases hmf : idx ∈ freeEndAll
      · obtain ⟨k, hk, hidx⟩ := List.getElem_of_mem hmf
        have hk_d : k < endDsts.length := by simp [endDsts, hendSlices_len]; exact hk
        have hq_mem : endDsts[k]'hk_d ∈ endDsts := List.getElem_mem hk_d
        have hq1 : (endDsts[k]'hk_d).1 = idx := by simp [endDsts, hidx]
        have hr := hsRet_free _ hq_mem
        rw [hq1] at hr; rw [hr]
        have hsEnd_idx : sEnd idx = (List.finRange D).take (D - b) := by
          rcases List.mem_append.mp hmf with hm | hm
          · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; exact hfreeHe p
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; exact hfreeLe r
        rw [hsEnd_idx]
        have htk : ((List.finRange D).take (D - b)).length = D - b := by simp
        rw [List.take_append_of_le_length (le_of_eq htk.symm), List.take_take, min_self]
      · rw [hsRet_other idx hne (hendDsts_fst.symm ▸ hmf)]
        have hmp := hpartE.symm.subset hms
        rw [List.append_assoc] at hmp
        rcases List.mem_append.mp hmp with hhl | hfl
        · rcases List.mem_append.mp hhl with hh | hl
          · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
            exact (hHQe_top p k hk).1.2
          · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hl
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
            exact (hLQe_top r k hk).1.2
        · exact absurd hfl hmf
    · simp only [lenRet, hms, ↓reduceIte, Nat.sub_zero]
      have hnot_f : idx ∉ freeEndAll := fun hm =>
        hms (hpartE.subset (by rw [List.append_assoc]; exact List.mem_append_right _ hm))
      rw [hsRet_other idx hne (hendDsts_fst.symm ▸ hnot_f)]
      by_cases hlt : idx.val < b * b
      · have hj0 : (⟨idx.val, hlt⟩ : Fin (b * b)).val ≠ 0 := fun h0 => hne (by ext; exact h0)
        have hjeq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
        rw [← hjeq, hcoreE ⟨idx.val, hlt⟩ hj0 (hjeq.symm ▸ hms), sec3Config_core hb1 hh2 highBatch _ hj0]
      · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
        have hieq : h2Aux hb1 ii = idx := by ext; dsimp [h2Aux, ii]; omega
        rw [← hieq, hauxE ii ii.isLt, sec3Config_aux]
  have hVRet : (Finset.univ.erase (0 : Fin (z + 1))).sum lenRet ≤ b * b * b := by
    have hsub : (Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => idx ∈ seatList) ⊆ seatList.toFinset := by
      intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (z + 1))) (fun idx => idx ∈ seatList)]
    have hzero : ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => idx ∉ seatList)).sum lenRet = 0 :=
      Finset.sum_eq_zero (fun x hx => by simp [lenRet, (Finset.mem_filter.mp hx).2])
    rw [hzero, add_zero]
    calc ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => idx ∈ seatList)).sum lenRet
        = ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => idx ∈ seatList)).card * b := by
            rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul]
      _ ≤ seatList.toFinset.card * b := Nat.mul_le_mul_right b (Finset.card_le_card hsub)
      _ = N_seats * b := by rw [List.toFinset_card_of_nodup hseat_nod, hseat_len]
      _ ≤ (b * b) * b := Nat.mul_le_mul_right b (by omega)
      _ = b * b * b := by ring
  have hroom_ret : 5 * (b * b * b / D + 1) + 3 ≤ z := by
    have hdiv : b * b * b / D ≤ b :=
      Nat.div_le_of_le_mul (by
      have hbbD : b * b ≤ D := by omega
      nlinarith only [hbbD])
    have h5b : 5 * b + 9 ≤ b * b := by nlinarith only [hb]
    have : 5 * b + 8 ≤ b * b - 1 := by omega
    omega
  have hsec3_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sec3Config hb1 hh2 highBatch idx).length = D := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · have hj0 : (⟨idx.val, hlt⟩ : Fin (b * b)).val ≠ 0 := fun h0 => hne (by ext; dsimp at h0; exact h0)
      have hjeq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
      rw [← hjeq, sec3Config_core hb1 hh2 highBatch _ hj0, List.length_finRange]
    · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
      have hieq : h2Aux hb1 ii = idx := by ext; dsimp [h2Aux, ii]; omega
      rw [← hieq, sec3Config_aux]; unfold sec3Aux
      simp only [List.length_append, expMid_length hb1 highBatch _ (hcard _), expTop, lowGroup_length]
      have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
      split_ifs <;> simp [expBot_length, specBot_length] <;> omega
  have hr_restore := top_slice_perm_of_global (e := (0 : Fin (z + 1))) hsRet_0
    (by rw [← hcore0_eq]; exact sec3Config_core0 hb1 hh2 highBatch) hsRet_full hsec3_full hsRet_glob
    lenRet hlenRet_le hbotRet (b * b * b) hVRet hroom_ret
  -- Final move count arithmetic!
  have hr_all := reachLe_trans hr_to_ret hr_restore
  refine reachLe_mono ?_ hr_all
  have hmin_ub : min d (u * b) = u * b := Nat.min_eq_right (Nat.mul_le_mul_right b (by omega))
  rw [hmin_ub]
  have hdiv1 : 4 * b * b * b / D ≤ 4 * b :=
    Nat.div_le_of_le_mul (by
      have hbbD : b * b ≤ D := by omega
      nlinarith only [hbbD])
  have hdiv2 : b * b * b / D ≤ b :=
    Nat.div_le_of_le_mul (by
      have hbbD : b * b ≤ D := by omega
      nlinarith only [hbbD])
  have hD_le : D ≤ 2 * b * b := by
    have hhb2 : h * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    have h2bb : 2 * b * b = b * b + b * b := by ring
    omega
  have hbl_pos : 1 ≤ bitLen D := by unfold bitLen; omega
  have h1 : 300 * (4 * b * b * b / D + 1) * D * bitLen D ≤ 300 * (5 * b) * (2 * b * b) * bitLen D := by
    have : 4 * b * b * b / D + 1 ≤ 5 * b := by omega
    gcongr
  have h2 : 300 * (b * b * b / D + 1) * D * bitLen D ≤ 300 * (2 * b) * (2 * b * b) * bitLen D := by
    have : b * b * b / D + 1 ≤ 2 * b := by omega
    gcongr
  have h3 : (D - b) + d * (2 * b) + (D - b) ≤ 100 * b * b * b * bitLen D := by
    have hdb : d * (2 * b) ≤ 2 * b * b * b := by
      have h1 : h ≤ b := by omega
      have h2 : d ≤ b * b := Nat.mul_le_mul_right b h1
      nlinarith only [h2]
    have hD_b3 : D ≤ b * b * b := by nlinarith only [hD_le, hb]
    have h4b3 : 4 * b * b * b ≤ 100 * b * b * b * bitLen D := by
      have hm := Nat.mul_le_mul_left (100 * b * b * b) hbl_pos
      have h4le : 4 * b * b * b ≤ 100 * b * b * b := by have := Nat.mul_le_mul_right (b * b * b) (show 4 ≤ 100 by decide); linarith only [this]
      linarith only [hm, h4le]
    have h2D : (D - b) + (D - b) ≤ 2 * b * b * b := by
      have hsub : D - b ≤ D := Nat.sub_le D b
      linarith only [hsub, hD_b3]
    linarith only [hdb, h2D, h4b3]
  have hmain1 : d * (2 * b * b + 2 * b) = 2 * h * b * b * b + d * (2 * b) := by dsimp [d]; ring
  have hmain2 : u * b * (2 * u * b) = 2 * (h - 1) * (h - 1) * b * b := by dsimp [u]; ring
  have h4 : 300 * (5 * b) * (2 * b * b) * bitLen D + 300 * (2 * b) * (2 * b * b) * bitLen D + 100 * b * b * b * bitLen D
      = 4300 * b * b * b * bitLen D := by ring
  -- Tighter D <= 5/4 * b^2 gives 300 * 5 * (5/4) + 300 * 2 * (5/4) + 100 = 1875 + 750 + 100 = 2725 <= 4000!
  have h5D : 4 * D ≤ 5 * (b * b) := by
    have : 4 * (h * b) ≤ b * b := by have := Nat.mul_le_mul_right b hhb; linarith
    omega
  have h1' : 4 * (300 * (4 * b * b * b / D + 1) * D * bitLen D) ≤ 4 * (2000 * b * b * b * bitLen D) := by
    have : 4 * b * b * b / D + 1 ≤ 5 * b := by omega
    have hmul : (4 * b * b * b / D + 1) * (4 * D) ≤ (5 * b) * (5 * (b * b)) := Nat.mul_le_mul this h5D
    have h300 : 300 * ((5 * b) * (5 * (b * b))) ≤ 4 * (2000 * b * b * b) := by nlinarith only []
    have hstep1 : 4 * (300 * (4 * b * b * b / D + 1) * D * bitLen D) =
        300 * ((4 * b * b * b / D + 1) * (4 * D)) * bitLen D := by ring
    rw [hstep1]
    have hstep2 : 300 * ((4 * b * b * b / D + 1) * (4 * D)) ≤ 4 * (2000 * b * b * b) :=
      (Nat.mul_le_mul_left 300 hmul).trans h300
    have hstep3 := Nat.mul_le_mul_right (bitLen D) hstep2
    linarith
  have h2' : 4 * (300 * (b * b * b / D + 1) * D * bitLen D) ≤ 4 * (1000 * b * b * b * bitLen D) := by
    have : b * b * b / D + 1 ≤ 2 * b := by omega
    have hmul : (b * b * b / D + 1) * (4 * D) ≤ (2 * b) * (5 * (b * b)) := Nat.mul_le_mul this h5D
    have h300 : 300 * ((2 * b) * (5 * (b * b))) ≤ 4 * (1000 * b * b * b) := by nlinarith only []
    have hstep1 : 4 * (300 * (b * b * b / D + 1) * D * bitLen D) =
        300 * ((b * b * b / D + 1) * (4 * D)) * bitLen D := by ring
    rw [hstep1]
    have hstep2 : 300 * ((b * b * b / D + 1) * (4 * D)) ≤ 4 * (1000 * b * b * b) :=
      (Nat.mul_le_mul_left 300 hmul).trans h300
    have hstep3 := Nat.mul_le_mul_right (bitLen D) hstep2
    linarith
  rw [hmain1, hmain2]
  have h1'' : 300 * (4 * b * b * b / D + 1) * D * bitLen D ≤ 2000 * b * b * b * bitLen D := by linarith only [h1']
  have h2'' : 300 * (b * b * b / D + 1) * D * bitLen D ≤ 1000 * b * b * b * bitLen D := by linarith only [h2']
  have h4k : 2000 * b * b * b * bitLen D + 1000 * b * b * b * bitLen D + 100 * b * b * b * bitLen D ≤
      4000 * b * b * b * bitLen D := by
    have : 0 ≤ b * b * b * bitLen D := Nat.zero_le _
    linarith only [this]
  dsimp only [D, z, y, d] at h1'' h2'' h3 h4k ⊢
  linarith only [h1'', h2'', h3, h4k]

-- ============================================================================
-- Section 6: Sections IV & V (Core Simulation, Batch 0 Setup, Batch Exchange)
-- ============================================================================

-- Lift any segment [t1, t2] of a y-path directly onto core stacks in exact (t2 - t1) moves!
lemma sim_core_steps {b h L : ℕ} (hb : 1 ≤ b)
    {P : ℕ → Config (b * b - 1)} (hp : IsPath (b * b - 1) L P)
    (coreBot : Fin (b * b) → List (Fin (b * b - 1 + h * b + 1)))
    (hbot_len : ∀ j, (coreBot j).length = h * b) :
    ∀ (t1 t2 : ℕ), t1 ≤ t2 → t2 ≤ L →
      ∀ (s : Config (b * b - 1 + h * b)),
      (∀ j : Fin (b * b), s (h2Core hb j) = coreBot j ++
        (P t1 ⟨j.val, by have := Nat.mul_pos hb hb; omega⟩).map (fun c => h2HighCol hb ⟨c.val, by have := Nat.mul_pos hb hb; omega⟩)) →
      ∃ s',
        ReachLe (b * b - 1 + h * b) (t2 - t1) s s' ∧
        (∀ j : Fin (b * b), s' (h2Core hb j) = coreBot j ++
          (P t2 ⟨j.val, by have := Nat.mul_pos hb hb; omega⟩).map (fun c => h2HighCol hb ⟨c.val, by have := Nat.mul_pos hb hb; omega⟩)) ∧
        (∀ i : Fin (h * b), s' (h2Aux hb i) = s (h2Aux hb i)) := by
  intro t1 t2 hle hL
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb hb
  let colMap : Fin (b * b - 1 + 1) → Fin (b * b - 1 + h * b + 1) :=
    fun c => h2HighCol hb ⟨c.val, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [Nat.add_sub_cancel_left]
  induction k generalizing t1 with
  | zero =>
    intro s hs
    exact ⟨s, reachLe_refl s, hs, fun _ => rfl⟩
  | succ k ih =>
    intro s hs
    have hmv : Move (b * b - 1) (P t1) (P (t1 + 1)) := hp t1 (by omega)
    obtain ⟨ia, ib, hab, hne, hroom, hupd⟩ := hmv
    let ja : Fin (b * b) := ⟨ia.val, by omega⟩
    let jb : Fin (b * b) := ⟨ib.val, by omega⟩
    have hjab : h2Core (h := h) hb ja ≠ h2Core hb jb := fun heq =>
      hab (by ext; have := congrArg Fin.val (h2Core_inj hb heq); exact this)
    have hgl : P t1 ia = (P t1 ia).dropLast ++ [(P t1 ia).getLast!] := by
      have haux : ∀ L : List (Fin (b * b - 1 + 1)), L ≠ [] → L = L.dropLast ++ [L.getLast!] := by
        intro L hL0
        induction L with
        | nil => exact absurd rfl hL0
        | cons a tl ihtl =>
          cases tl with
          | nil => rfl
          | cons c tl' =>
            have hne' : c :: tl' ≠ [] := List.cons_ne_nil _ _
            have hrec := ihtl hne'
            simp only [List.dropLast_cons_of_ne_nil hne', List.cons_append]
            have hgl_c : (a :: c :: tl').getLast! = (c :: tl').getLast! := by simp [List.getLast!]
            rw [hgl_c, ← hrec]
      exact haux (P t1 ia) hne
    have hja_eq : (⟨ja.val, by omega⟩ : Fin (b * b - 1 + 1)) = ia := by ext; rfl
    have hjb_eq : (⟨jb.val, by omega⟩ : Fin (b * b - 1 + 1)) = ib := by ext; rfl
    have hs_ja : s (h2Core hb ja) =
        (coreBot ja ++ ((P t1 ia).dropLast).map colMap) ++ [colMap (P t1 ia).getLast!] := by
      rw [hs ja, hja_eq]
      conv_lhs => rw [hgl]
      simp [List.append_assoc, colMap]
    have hcap_jb : (s (h2Core hb jb)).length < b * b - 1 + h * b + 1 := by
      rw [hs jb, hjb_eq, List.length_append, hbot_len jb, List.length_map]
      omega
    have hm1 := move_of_append hjab hs_ja hcap_jb
    set s1 := Function.update (Function.update s (h2Core hb ja) (coreBot ja ++ ((P t1 ia).dropLast).map colMap))
      (h2Core hb jb) (s (h2Core hb jb) ++ [colMap (P t1 ia).getLast!])
    have hs1_core : ∀ j : Fin (b * b),
        s1 (h2Core hb j) = coreBot j ++ (P (t1 + 1) ⟨j.val, by omega⟩).map colMap := by
      intro j
      rw [hupd]
      by_cases hjb' : j = jb
      · subst hjb'
        simp only [s1, Function.update_self, hjb_eq, hs jb, List.map_append, List.map_singleton, List.append_assoc, colMap]
      · by_cases hja' : j = ja
        · subst hja'
          have hne_c : h2Core (h := h) hb ja ≠ h2Core hb jb := hjab
          simp only [s1, Function.update_of_ne hne_c, Function.update_self, hja_eq, Function.update_of_ne hab]
        · have hne_b : h2Core (h := h) hb j ≠ h2Core hb jb := fun heq => hjb' (h2Core_inj hb heq)
          have hne_a : h2Core (h := h) hb j ≠ h2Core hb ja := fun heq => hja' (h2Core_inj hb heq)
          have hne_ib : (⟨j.val, by omega⟩ : Fin (b * b - 1 + 1)) ≠ ib := fun heq => hjb' (by ext; have := congrArg Fin.val heq; exact this)
          have hne_ia : (⟨j.val, by omega⟩ : Fin (b * b - 1 + 1)) ≠ ia := fun heq => hja' (by ext; have := congrArg Fin.val heq; exact this)
          simp only [s1, Function.update_of_ne hne_b, Function.update_of_ne hne_a,
            Function.update_of_ne hne_ib, Function.update_of_ne hne_ia, hs j, colMap]
    have hs1_aux : ∀ i : Fin (h * b), s1 (h2Aux hb i) = s (h2Aux hb i) := by
      intro i
      simp [s1, (h2Core_ne_aux hb jb i).symm, (h2Core_ne_aux hb ja i).symm]
    have ht_eq : t1 + 1 + k = t1 + (k + 1) := by omega
    obtain ⟨s2, hr2, hs2_core, hs2_aux⟩ := ih (t1 + 1) (by omega) s1 hs1_core
    refine ⟨s2, ?_, ?_, fun i => (hs2_aux i).trans (hs1_aux i)⟩
    · have htot := reachLe_trans (reachLe_single hm1) hr2
      refine reachLe_mono ?_ htot; omega
    · intro j; rw [← ht_eq]; exact hs2_core j

-- Combinatorial helper: given a partition grp : Fin (h*b) -> Fin h with each fiber of size b,
-- and a subset nextSrcs of size <= b, find topAssign : Fin (h*b) -> Fin b which is bijective on
-- every fiber of grp AND injective on nextSrcs!
lemma exists_batch_assign {b h : ℕ} (hb : 1 ≤ b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (grp : Fin (h * b) → Fin h)
    (hfib : ∀ r : Fin h, (Finset.univ.filter (fun i : Fin (h * b) => grp i = r)).card = b)
    (nextSrcs : Finset (Fin (h * b))) (hnext_card : nextSrcs.card ≤ b) :
    ∃ topAssign : Fin (h * b) → Fin b,
      (∀ r : Fin h, Function.Bijective (fun i : {i : Fin (h * b) // grp i = r} => topAssign i.val)) ∧
      (∀ q : Fin b, (Finset.univ.filter (fun i : Fin (h * b) => topAssign i = q)).card = h) ∧
      (∀ i1 ∈ nextSrcs, ∀ i2 ∈ nextSrcs, topAssign i1 = topAssign i2 → i1 = i2) := by
  -- Assign nextSrcs distinct values in Fin b using nextSrcs.equivFin!
  let eNext := nextSrcs.equivFin
  let fNext : Fin (h * b) → Fin b := fun i =>
    if hi : i ∈ nextSrcs then ⟨(eNext ⟨i, hi⟩).val, lt_of_lt_of_le (eNext ⟨i, hi⟩).isLt hnext_card⟩
    else ⟨0, hb⟩
  have hfNext_inj : ∀ i1 ∈ nextSrcs, ∀ i2 ∈ nextSrcs, fNext i1 = fNext i2 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    simp only [fNext, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    have : eNext ⟨i1, h1⟩ = eNext ⟨i2, h2⟩ := Fin.ext heq
    exact congrArg Subtype.val (eNext.injective this)
  -- On each fiber F r = {i | grp i = r}, extend fNext on (F r ∩ nextSrcs) to a bijection F r ≃ Fin b!
  have hex_fib : ∀ r : Fin h,
      ∃ e : {i : Fin (h * b) // grp i = r} ≃ Fin b,
        ∀ x : {i : Fin (h * b) // grp i = r}, x.val ∈ nextSrcs → e x = fNext x.val := by
    intro r
    let Fr : Finset (Fin (h * b)) := Finset.univ.filter (fun i => grp i = r)
    let A : Finset (Fin (h * b)) := Fr ∩ nextSrcs
    let B : Finset (Fin b) := A.image fNext
    have hcard_AB : A.card = B.card := by
      symm
      apply Finset.card_image_of_injOn
      intro i1 h1 i2 h2 heq
      exact hfNext_inj i1 (Finset.mem_inter.mp h1).2 i2 (Finset.mem_inter.mp h2).2 heq
    let remDom : Finset (Fin (h * b)) := Fr \ A
    let remCod : Finset (Fin b) := Finset.univ \ B
    have hcard_rem : remDom.card = remCod.card := by
      have h1 : remDom.card = Fr.card - A.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]
      have h2 : remCod.card = (Finset.univ : Finset (Fin b)).card - B.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B)]
      rw [h1, h2, hfib r, Finset.card_univ, Fintype.card_fin, hcard_AB]
    let eRem : {i // i ∈ remDom} ≃ {q // q ∈ remCod} := Fintype.equivOfCardEq (by simp [hcard_rem])
    let fwd : {i : Fin (h * b) // grp i = r} → Fin b := fun x =>
      if hx : x.val ∈ nextSrcs then fNext x.val
      else (eRem ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩,
        fun hA => hx (Finset.mem_inter.mp hA).2⟩⟩).val
    have hfwd_inj : Function.Injective fwd := by
      intro x1 x2 heq
      dsimp [fwd] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (hfNext_inj x1.val h1 x2.val h2 heq)
      · exfalso
        have hmemB : fNext x1.val ∈ B := Finset.mem_image.mpr ⟨x1.val,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x1.2⟩, h1⟩, rfl⟩
        let y2 := eRem ⟨x2.val, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x2.2⟩,
            fun hA => h2 (Finset.mem_inter.mp hA).2⟩⟩
        exact (Finset.mem_sdiff.mp y2.2).2 (heq ▸ hmemB)
      · exfalso
        have hmemB : fNext x2.val ∈ B := Finset.mem_image.mpr ⟨x2.val,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x2.2⟩, h2⟩, rfl⟩
        let y1 := eRem ⟨x1.val, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x1.2⟩,
            fun hA => h1 (Finset.mem_inter.mp hA).2⟩⟩
        exact (Finset.mem_sdiff.mp y1.2).2 (heq.symm ▸ hmemB)
      · have hsub := congrArg Subtype.val (eRem.injective (Subtype.ext heq)); exact Subtype.ext hsub
    have hcard_dom : Fintype.card {i : Fin (h * b) // grp i = r} = Fintype.card (Fin b) := by
      rw [Fintype.card_subtype, Fintype.card_fin]
      exact hfib r
    refine ⟨Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard_dom⟩), ?_⟩
    intro x hx
    simp [fwd, hx]
  choose fibEquiv hfibEquiv using hex_fib
  let topAssign : Fin (h * b) → Fin b := fun i => fibEquiv (grp i) ⟨i, rfl⟩
  refine ⟨topAssign, ?_, ?_, ?_⟩
  · intro r
    have hcongr : (fun i : {i : Fin (h * b) // grp i = r} => topAssign i.val) = (fun i => fibEquiv r i) := by
      funext ⟨i, hi⟩; subst hi; rfl
    rw [hcongr]; exact (fibEquiv r).bijective
  · intro q
    -- Each fiber r has exactly 1 element with topAssign i = q, so total card = h!
    have hpart : (Finset.univ.filter (fun i : Fin (h * b) => topAssign i = q)).card =
        Finset.univ.sum (fun r : Fin h =>
          ((Finset.univ.filter (fun i : Fin (h * b) => topAssign i = q)).filter (fun i => grp i = r)).card) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := grp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro r _; simp
    rw [hpart]
    have heach : ∀ r : Fin h,
        ((Finset.univ.filter (fun i : Fin (h * b) => topAssign i = q)).filter (fun i => grp i = r)).card = 1 := by
      intro r
      let i0 : {i : Fin (h * b) // grp i = r} := (fibEquiv r).symm q
      have hset : ((Finset.univ.filter (fun i : Fin (h * b) => topAssign i = q)).filter (fun i => grp i = r)) = {i0.val} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨htop, hgr⟩
          have h1 : fibEquiv r ⟨i, hgr⟩ = q := by
            dsimp [topAssign] at htop
            have hcast : fibEquiv (grp i) ⟨i, rfl⟩ = fibEquiv r ⟨i, hgr⟩ := by cases hgr; rfl
            rw [← hcast]; exact htop
          have : (⟨i, hgr⟩ : {i : Fin (h * b) // grp i = r}) = i0 := by
            apply (fibEquiv r).injective; rw [h1, Equiv.apply_symm_apply]
          exact congrArg Subtype.val this
        · rintro rfl
          refine ⟨?_, i0.2⟩
          dsimp [topAssign]
          have hcast : ∀ (r1 r2 : Fin h) (hr : r1 = r2) (x : {i : Fin (h * b) // grp i = r1}), fibEquiv r2 ⟨x.val, x.2.trans hr⟩ = fibEquiv r1 x := by rintro r1 _ rfl x; rfl
          have hcast0 : fibEquiv (grp i0.val) ⟨i0.val, rfl⟩ = fibEquiv r i0 := (hcast (grp i0.val) r i0.2 ⟨i0.val, rfl⟩).symm
          rw [hcast0]; exact Equiv.apply_symm_apply (fibEquiv r) q
      rw [hset, Finset.card_singleton]
    simp [heach]
  · intro i1 h1 i2 h2 heq
    have h1' : topAssign i1 = fNext i1 := hfibEquiv (grp i1) ⟨i1, rfl⟩ h1
    have h2' : topAssign i2 = fNext i2 := hfibEquiv (grp i2) ⟨i2, rfl⟩ h2
    exact hfNext_inj i1 h1 i2 h2 (h1'.symm.trans (heq.trans h2'))

-- Helper: Section V batch exchange for batch p > 0!
lemma batch_exchange_main {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (evColor : Fin b → Fin b → Fin (b * b - 1 + h * b + 1))
    (hev_perm : ∀ p : Fin b, ((List.finRange b).map (evColor p)).Perm (highGroupSeq (h := h) (by omega) highBatch p))
    (p : Fin b) (hp_pos : 0 < p.val)
    (H : Fin (b * b - 1 + h * b + 1))
    (hH_core : H.val < b * b)
    (s : Config (b * b - 1 + h * b))
    (hH_empty : s H = [])
    (hfull : ∀ idx, idx ≠ H → (s idx).length = b * b - 1 + h * b + 1)
    (lowGrp : Fin (h * b) → Fin h)
    (hlowGrp_fib : ∀ r : Fin h, (Finset.univ.filter (fun i : Fin (h * b) => lowGrp i = r)).card = b)
    (haux_top : ∀ i : Fin (h * b), (s (h2Aux (by omega) i)).drop (b * b - 1 + h * b + 1 - b) =
      (lowGroup (by omega) (lowGrp i)).reverse)
    (hSp_in_last : ∀ r : Fin h, lowGrp ((auxPairEquiv (by omega) hh2).symm (p, r)) = ⟨h - 1, by omega⟩)
    (hSp_bot_mid : ∀ r : Fin h,
      let i := (auxPairEquiv (by omega) hh2).symm (p, r)
      (s (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b) =
        (if r.val < h - 1 then expBot (by omega) r else specBot (by omega) hh2) ++
          expMid (by omega) highBatch p)
    (nextSrcs : Finset (Fin (h * b))) (hnext_card : nextSrcs.card ≤ b) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let u := h - 1
    let Sp : Fin h → Fin d := fun r => (auxPairEquiv (by omega) hh2).symm (p, r)
    let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup (h := h) (by omega) r).flatMap (fun c => List.replicate b c)
    ∃ (s6 : Config z) (newTopAssign : Fin d → Fin b),
      ReachLe z (b * b + h * b + (h - 2) * (2 * b * b) + b * b + u * b + D) s s6 ∧
      (∀ r : Fin h, Function.Bijective (fun i : {i : Fin d // lowGrp i = r} => newTopAssign i.val)) ∧
      (∀ q : Fin b, (Finset.univ.filter (fun i : Fin d => newTopAssign i = q)).card = h) ∧
      (∀ i1 ∈ nextSrcs, ∀ i2 ∈ nextSrcs, newTopAssign i1 = newTopAssign i2 → i1 = i2) ∧
      s6 H = [] ∧
      (∀ idx, idx ≠ H → (s6 idx).length = D) ∧
      (∀ j : Fin (b * b), h2Core (h := h) (by omega) j ≠ H → s6 (h2Core (by omega) j) = s (h2Core (by omega) j)) ∧
      ((s6 (h2Aux (by omega) (Sp ⟨u, by omega⟩))).take (u * b) = specBot (by omega) hh2) ∧
      (∀ r : Fin h, r.val < h - 2 → (s6 (h2Aux (by omega) (Sp r))).take (D - b) = expBot (by omega) r ++ lowMid r) ∧
      (∀ i : Fin d, lowGrp i = ⟨h - 1, by omega⟩ → (∀ r : Fin h, i ≠ Sp r) → s6 (h2Aux (by omega) i) = s (h2Aux (by omega) i)) ∧
      (∀ i : Fin d, lowGrp i ≠ ⟨h - 1, by omega⟩ →
        s6 (h2Aux (by omega) i) = (s (h2Aux (by omega) i)).take (D - b) ++ List.replicate b (evColor p (newTopAssign i))) := by
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
  have hD_sub : D - b = u * b + b * b := by omega
  have hcard_p : (highGroupSeq (h := h) hb1 highBatch p).length = b := by
    rw [← (hev_perm p).length_eq]; simp
  -- Step 0: Choose newTopAssign via exists_batch_assign on partition lowGrp!
  obtain ⟨newTopAssign, hfib_bij, hnew_card, hnew_inj⟩ :=
    exists_batch_assign hb1 (by omega) (by omega) lowGrp hlowGrp_fib nextSrcs hnext_card
  -- Order low groups: ord(0) = h-2, ord(j) = j - 1 for 1 <= j <= h-2, ord(h-1) = h-1!
  let ordR : Fin h → Fin h := fun j =>
    if j.val = 0 then ⟨h - 2, by omega⟩
    else if j.val < h - 1 then ⟨j.val - 1, by omega⟩
    else ⟨h - 1, by omega⟩
  -- Note: for j < h - 2 (so j + 1 < h - 1 and j + 1 != 0), ordR (j + 1) = j!
  let Sp : Fin h → Fin d := fun r => (auxPairEquiv hb1 hh2).symm (p, r)
  have hSp_inj : Function.Injective Sp := by
    intro r1 r2 heq
    have := congrArg (fun x => (auxPairEquiv hb1 hh2 x).2) heq
    simpa [Sp] using this
  -- For each r : Fin h, let Glist r be the Nodup list of b aux indices in fiber lowGrp = r!
  let Glist (r : Fin h) : List (Fin d) := (Finset.univ.filter (fun i : Fin d => lowGrp i = r)).toList
  have hGlist_len : ∀ r : Fin h, (Glist r).length = b := by
    intro r; dsimp only [Glist, d]; rw [Finset.length_toList]; exact hlowGrp_fib r
  have hGlist_nod : ∀ r : Fin h, (Glist r).Nodup := fun r => Finset.nodup_toList _
  have hGlist_mem : ∀ r : Fin h, ∀ i, i ∈ Glist r ↔ lowGrp i = r := by
    intro r i; simp [Glist]
  let Dlist (j : Fin h) : List (Fin d) := Glist (ordR j)
  have hDlist_len : ∀ j : Fin h, (Dlist j).length = b := fun j => hGlist_len (ordR j)
  have hDlist_nod : ∀ j : Fin h, (Dlist j).Nodup := fun j => hGlist_nod (ordR j)
  have hH_ne_aux : ∀ i : Fin d, h2Aux hb1 i ≠ H := by
    intro i heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  -- Helper: order Dlist j to match popping expMid p top-to-bottom (reversed highGroupSeq p)!
  -- For each color c in highGroupSeq p, find unique q : Fin b with evColor p q = c,
  -- and unique i in Dlist j with newTopAssign i = q!
  have hpop_order : ∀ j : Fin h,
      ∃ ordD : List (Fin d),
        ordD.Perm (Dlist j) ∧
        (expMid hb1 highBatch p) =
          (ordD.map (fun i => (h2Aux hb1 i, List.replicate b (evColor p (newTopAssign i))))).reverse.flatMap
            (fun q => q.2.reverse) := by
    intro j
    -- Since evColor p is a bijection Fin b -> highGroupSeq p (by hev_perm p) and newTopAssign is a bijection Dlist j -> Fin b,
    -- there is a bijection highGroupSeq p -> Dlist j matching evColor p (newTopAssign i) = c!
    let r := ordR j
    have hbij_r := hfib_bij r
    let e_r : {i : Fin d // lowGrp i = r} ≃ Fin b := Equiv.ofBijective _ hbij_r
    -- Map c in highGroupSeq p to q : Fin b via (List.finRange b).map (evColor p) ~ highGroupSeq p
    have hev_inj : Function.Injective (evColor p) := by
      -- highGroupSeq p is Nodup (sublist of finRange mapped by injective h2HighCol)
      have hnod_hg : (highGroupSeq (h := h) hb1 highBatch p).Nodup :=
        ((List.nodup_finRange _).filter _).map (h2HighCol_inj hb1)
      have hnod_ev : ((List.finRange b).map (evColor p)).Nodup := ((hev_perm p).nodup_iff).mpr hnod_hg
      intro q1 q2 heq
      have hget : ((List.finRange b).map (evColor p))[q1.val]'(by rw [List.length_map, List.length_finRange]; exact q1.isLt) =
          ((List.finRange b).map (evColor p))[q2.val]'(by rw [List.length_map, List.length_finRange]; exact q2.isLt) := by simpa using heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnod_ev).mp hget)
    have hmem_ev : ∀ c ∈ highGroupSeq hb1 highBatch p, ∃ q : Fin b, evColor p q = c := by
      intro c hc
      have hm := (hev_perm p).symm.subset hc
      obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
      exact ⟨q, hq⟩
    let colToIdx (c : Fin (z + 1)) : Fin d :=
      if hc : c ∈ highGroupSeq hb1 highBatch p then (e_r.symm (Classical.choose (hmem_ev c hc))).val
      else ⟨0, Nat.mul_pos (by omega) hb1⟩
    let ordD := (highGroupSeq hb1 highBatch p).reverse.map colToIdx
    refine ⟨ordD, ?_, ?_⟩
    · have hnod_hg : (highGroupSeq (h := h) hb1 highBatch p).Nodup :=
        ((List.nodup_finRange _).filter _).map (h2HighCol_inj (h := h) hb1)
      have hnod_ord : ordD.Nodup := by
        apply List.Nodup.map_on _ (List.nodup_reverse.mpr hnod_hg)
        intro c1 hc1 c2 hc2 heq
        have hc1' : c1 ∈ highGroupSeq hb1 highBatch p := List.mem_reverse.mp hc1
        have hc2' : c2 ∈ highGroupSeq hb1 highBatch p := List.mem_reverse.mp hc2
        simp only [colToIdx, hc1', hc2', ↓reduceDIte] at heq
        have heq_sub : e_r.symm (Classical.choose (hmem_ev c1 hc1')) = e_r.symm (Classical.choose (hmem_ev c2 hc2')) :=
          Subtype.ext heq
        have hq_eq := e_r.symm.injective heq_sub
        rw [← Classical.choose_spec (hmem_ev c1 hc1'), ← Classical.choose_spec (hmem_ev c2 hc2'), hq_eq]
      apply (List.perm_ext_iff_of_nodup hnod_ord (hDlist_nod j)).mpr
      intro i
      rw [hGlist_mem r i]
      constructor
      · intro hi
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
        have hc' : c ∈ highGroupSeq hb1 highBatch p := List.mem_reverse.mp hc
        simp only [colToIdx, hc', ↓reduceDIte]
        exact (e_r.symm _).2
      · intro hir
        let q := newTopAssign i
        have hc_mem : evColor p q ∈ highGroupSeq hb1 highBatch p :=
          (hev_perm p).subset (List.mem_map_of_mem (List.mem_finRange q))
        refine List.mem_map.mpr ⟨evColor p q, List.mem_reverse.mpr hc_mem, ?_⟩
        simp only [colToIdx, hc_mem, ↓reduceDIte]
        have hch : Classical.choose (hmem_ev (evColor p q) hc_mem) = q :=
          hev_inj (Classical.choose_spec (hmem_ev (evColor p q) hc_mem))
        rw [hch]
        have heq_q : e_r ⟨i, hir⟩ = q := rfl
        rw [← heq_q, Equiv.symm_apply_apply]
    · simp only [ordD, List.map_map, Function.comp_def, List.map_reverse, List.reverse_reverse,
        List.flatMap_map, List.reverse_replicate, expMid]
      apply List.flatMap_congr
      intro c hc
      simp only [colToIdx, hc, ↓reduceDIte]
      have hnta : newTopAssign (e_r.symm (Classical.choose (hmem_ev c hc))).val = Classical.choose (hmem_ev c hc) :=
        Equiv.apply_symm_apply e_r _
      rw [hnta, Classical.choose_spec (hmem_ev c hc)]
  choose Dpop hDpop_perm hDpop_mid using hpop_order
  -- Step 1: interleave_pop Dlist 0 (b stacks of low group h-2) into H (b*b moves)!
  let D0_aux := (Dlist ⟨0, by omega⟩).map (h2Aux hb1)
  have hD0_nod : D0_aux.Nodup := (hDlist_nod ⟨0, by omega⟩).map (h2Aux_inj hb1)
  have hD0_neH : H ∉ D0_aux := by
    intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact hH_ne_aux i hi
  have hD0_bot : ∀ x ∈ D0_aux, ∃ B, s x = B ++ (lowGroup hb1 ⟨h - 2, by omega⟩).reverse := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hlg : lowGrp i = ⟨h - 2, by omega⟩ := by
      have := (hGlist_mem (ordR ⟨0, by omega⟩) i).mp hi
      simpa [ordR] using this
    refine ⟨(s (h2Aux hb1 i)).take (D - b), ?_⟩
    rw [← hlg, ← haux_top i, List.take_append_drop]
  obtain ⟨s1, hr1, hs1_H, hs1_D0, hs1_other⟩ :=
    interleave_pop (dst := H) hD0_nod hD0_neH (lowGroup hb1 ⟨h - 2, by omega⟩) s hD0_bot
      (by rw [hH_empty, List.length_nil, zero_add]; simp [D0_aux, hDlist_len, lowGroup_length]; omega)
  -- Step 2: pop top-b of Sp (h stacks, all in G(h-1), disjoint from Dlist 0!) into H (h * b moves)!
  let Sp_srcs : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (List.finRange h).map (fun r => (h2Aux hb1 (Sp r), (lowGroup hb1 ⟨h - 1, by omega⟩).reverse))
  have hSp_srcs_fst : Sp_srcs.map Prod.fst = (List.finRange h).map (fun r => h2Aux hb1 (Sp r)) := by
    simp [Sp_srcs, Function.comp_def]
  have hSp_srcs_nod : (Sp_srcs.map Prod.fst).Nodup := by
    rw [hSp_srcs_fst]
    exact (List.nodup_finRange h).map (fun a b' hab => hSp_inj (h2Aux_inj hb1 hab))
  have hSp_srcs_neH : H ∉ Sp_srcs.map Prod.fst := by
    rw [hSp_srcs_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact hH_ne_aux (Sp r) hr
  have hSp_not_D0 : ∀ r : Fin h, h2Aux hb1 (Sp r) ∉ D0_aux := by
    intro r hm
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    have heqi := h2Aux_inj hb1 heq
    have h1 : lowGrp i = ⟨h - 2, by omega⟩ := by simpa [ordR] using (hGlist_mem (ordR ⟨0, by omega⟩) i).mp hi
    have h2 : lowGrp (Sp r) = ⟨h - 1, by omega⟩ := hSp_in_last r
    rw [heqi] at h1; have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
  have hSp_srcs_sum : (Sp_srcs.map (fun q => q.2.length)).sum = h * b := by
    simp only [Sp_srcs, List.map_map, Function.comp_def, List.length_reverse, lowGroup_length,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
  obtain ⟨s2, hr2, hs2_H, hs2_Sp, hs2_other⟩ :=
    pop_slices_to_one (dst := H) Sp_srcs s1 hSp_srcs_nod hSp_srcs_neH
      (fun q hq => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
        rw [hs1_other _ (hH_ne_aux (Sp r)) (hSp_not_D0 r)]
        refine ⟨(s (h2Aux hb1 (Sp r))).take (D - b), ?_⟩
        rw [← hSp_in_last r, ← haux_top (Sp r), List.take_append_drop])
      (by rw [hs1_H, hH_empty, List.nil_append, hSp_srcs_sum, List.length_flatMap]
          have : (lowGroup (h := h) hb1 ⟨h - 2, by omega⟩).map (fun c => (List.replicate D0_aux.length c).length) =
              (lowGroup (h := h) hb1 ⟨h - 2, by omega⟩).map (fun _ => b) := by
            apply List.map_congr_left; intro _ _; simp [D0_aux, hDlist_len]
          rw [this]; simp [lowGroup_length]; omega)
  -- Step 3: Loop j = 0 .. h - 2 (h - 1 iterations)!
  -- Invariant after j iterations (0 <= j <= h - 1):
  --   - For j' < j: Dlist j' stacks are FULL with new top [evColor p (newTopAssign i)]*b!
  --   - For j' = j (if j < h - 1): Dlist j stacks have EMPTY top-b (length D - b)!
  --   - For j < j' < h - 1: Dlist j' stacks are UNTOUCHED from s!
  --   - For r < j - 1 (if j >= 1): Sp r holds expBot r ++ (lowGroup r).flatMap (replicate b) (len D - b)!
  --   - If j >= 1: Sp (j - 1) holds ONLY expBot (j - 1) (len u * b) if j = h - 1, else already got mid!
  --   Even cleaner: do ONE iteration j (0 <= j <= h - 2):
  --     3a: push Sp j's expMid p into Dpop j (b^2 moves)!
  --     3b (if j < h - 2): interleave_pop Dlist (j + 1) (which is low group j!) into Sp j (b^2 moves)!
  --   So after j iterations (0 <= j <= h - 2):
  --     - Dlist 0 .. Dlist (j - 1) FULL with new tops
  --     - Dlist j EMPTY top-b (len D - b)
  --     - Dlist (j + 1) .. Dlist (h - 2) UNTOUCHED from s
  --     - Sp 0 .. Sp (j - 1) hold expBot r ++ lowMid r (len D - b)
  --     - Sp j .. Sp (h - 1) hold origBot ++ expMid p (len D - b)
  --     - Everything else untouched from s2!
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  have hlowMid_len : ∀ r : Fin h, (lowMid r).length = b * b := by
    intro r; unfold lowMid; rw [List.length_flatMap]
    have : (lowGroup hb1 r).map (fun c => (List.replicate b c).length) = (lowGroup hb1 r).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => List.length_replicate)
    rw [this]; simp [lowGroup_length]
  let LoopInv (j : ℕ) (st : Config z) : Prop :=
    st H = s2 H ∧
    (∀ c : Fin (b * b), h2Core hb1 c ≠ H → st (h2Core hb1 c) = s (h2Core hb1 c)) ∧
    (∀ r : Fin h, r.val < j →
      st (h2Aux hb1 (Sp r)) = expBot hb1 r ++ lowMid r) ∧
    (∀ r : Fin h, j ≤ r.val →
      st (h2Aux hb1 (Sp r)) = (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ expMid hb1 highBatch p) ∧
    (∀ (k : Fin h), k.val < j → ∀ i ∈ Dlist k,
      st (h2Aux hb1 i) = (s (h2Aux hb1 i)).take (D - b) ++ List.replicate b (evColor p (newTopAssign i))) ∧
    (∀ (k : Fin h), k.val = j → ∀ i ∈ Dlist k,
      st (h2Aux hb1 i) = (s (h2Aux hb1 i)).take (D - b)) ∧
    (∀ (k : Fin h), j < k.val → k.val < u → ∀ i ∈ Dlist k,
      st (h2Aux hb1 i) = s (h2Aux hb1 i)) ∧
    (∀ i ∈ Dlist ⟨u, by omega⟩, (∀ r : Fin h, i ≠ Sp r) → st (h2Aux hb1 i) = s (h2Aux hb1 i))
  -- Verify LoopInv 0 s2!
  have hordR_inj : Function.Injective ordR := by
    intro a c heq
    have hv := congrArg Fin.val heq
    have ha := a.isLt; have hc := c.isLt
    simp only [ordR, apply_ite Fin.val] at hv
    split_ifs at hv <;> (ext; omega)
  have hDlist_disj : ∀ (k1 k2 : Fin h), k1 ≠ k2 → ∀ i ∈ Dlist k1, i ∉ Dlist k2 := by
    intro k1 k2 hne i hi1 hi2
    have h1 := (hGlist_mem (ordR k1) i).mp hi1
    have h2 := (hGlist_mem (ordR k2) i).mp hi2
    exact hne (hordR_inj (h1.symm.trans h2))
  have hloop0 : LoopInv 0 s2 := by
    refine ⟨rfl, ?_, fun r hr => by omega, ?_, fun k hk => by omega, ?_, ?_, ?_⟩
    · intro c hc
      have hc_not_Sp : h2Core (h := h) hb1 c ∉ Sp_srcs.map Prod.fst := by
        rw [hSp_srcs_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 c (Sp r) hr.symm
      have hc_not_D0 : h2Core (h := h) hb1 c ∉ D0_aux := by
        intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 c i hi.symm
      rw [hs2_other _ hc hc_not_Sp, hs1_other _ hc hc_not_D0]
    · intro r _
      have hq_mem : (h2Aux hb1 (Sp r), (lowGroup hb1 ⟨h - 1, by omega⟩).reverse) ∈ Sp_srcs :=
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
      rw [hs2_Sp _ hq_mem, hs1_other _ (hH_ne_aux (Sp r)) (hSp_not_D0 r),
        hfull _ (hH_ne_aux (Sp r)), List.length_reverse, lowGroup_length]
      exact hSp_bot_mid r
    · intro k hk i hi
      have hk0 : k = ⟨0, by omega⟩ := by ext; exact hk
      rw [hk0] at hi
      have hi_not_Sp : h2Aux (h := h) hb1 i ∉ Sp_srcs.map Prod.fst := by
        rw [hSp_srcs_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
        exact hSp_not_D0 r (hr.symm ▸ List.mem_map_of_mem hi)
      rw [hs2_other _ (hH_ne_aux i) hi_not_Sp, hs1_D0 _ (List.mem_map_of_mem hi),
        hfull _ (hH_ne_aux i), lowGroup_length]
    · intro k hk1 hk2 i hi
      have hne0 : k ≠ ⟨0, by omega⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
      have hneLast : k ≠ ⟨u, by omega⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
      have hi_not_D0 : h2Aux (h := h) hb1 i ∉ D0_aux := by
        intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        exact hDlist_disj k ⟨0, by omega⟩ hne0 i hi (h2Aux_inj hb1 heq ▸ hi')
      have hi_not_Sp : h2Aux (h := h) hb1 i ∉ Sp_srcs.map Prod.fst := by
        rw [hSp_srcs_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
        have heqi := h2Aux_inj hb1 hr
        have h1 : lowGrp i = ordR k := (hGlist_mem (ordR k) i).mp hi
        have h2 : lowGrp (Sp r) = ⟨h - 1, by omega⟩ := hSp_in_last r
        rw [← heqi, h2] at h1
        have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
        exact hneLast (hordR_inj (h1.symm.trans hlast.symm))
      rw [hs2_other _ (hH_ne_aux i) hi_not_Sp, hs1_other _ (hH_ne_aux i) hi_not_D0]
    · intro i hi hne_Sp
      have hi_not_D0 : h2Aux (h := h) hb1 i ∉ D0_aux := by
        intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        exact hDlist_disj ⟨u, by omega⟩ ⟨0, by omega⟩ (fun h0 => by have := congrArg Fin.val h0; dsimp [u] at this; omega)
          i hi (h2Aux_inj hb1 heq ▸ hi')
      have hi_not_Sp : h2Aux (h := h) hb1 i ∉ Sp_srcs.map Prod.fst := by
        rw [hSp_srcs_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
        exact hne_Sp r (h2Aux_inj hb1 hr).symm
      rw [hs2_other _ (hH_ne_aux i) hi_not_Sp, hs1_other _ (hH_ne_aux i) hi_not_D0]
  -- Loop step: j -> j + 1 for j < h - 2 (cost 2 * b * b moves)!
  have hloop_step : ∀ j (hj : j < h - 2) (st : Config z),
      LoopInv j st →
      ∃ st', ReachLe z (2 * b * b) st st' ∧ LoopInv (j + 1) st' := by
    intro j hj st hinv
    obtain ⟨hH_eq, hcore_eq, hSp_lt, hSp_ge, hD_lt, hD_eq', hD_gt, hD_last⟩ := hinv
    let jf : Fin h := ⟨j, by omega⟩
    let j1f : Fin h := ⟨j + 1, by omega⟩
    -- 3a: push Sp jf's expMid p into Dpop jf (b^2 moves)!
    let dstsA : List (Fin (z + 1) × List (Fin (z + 1))) :=
      (Dpop jf).map (fun i => (h2Aux hb1 i, List.replicate b (evColor p (newTopAssign i))))
    have hdstsA_fst : dstsA.map Prod.fst = (Dpop jf).map (h2Aux hb1) := by simp [dstsA, Function.comp_def]
    have hdstsA_nod : (dstsA.map Prod.fst).Nodup := by
      rw [hdstsA_fst]
      exact ((hDpop_perm jf).nodup_iff.mpr (hDlist_nod jf)).map (h2Aux_inj hb1)
    have hSp_jf_not_D : Sp jf ∉ Dlist jf := by
      intro hm
      have h1 : lowGrp (Sp jf) = ordR jf := (hGlist_mem (ordR jf) _).mp hm
      have h2 : lowGrp (Sp jf) = ⟨h - 1, by omega⟩ := hSp_in_last jf
      have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
      have := congrArg Fin.val (hordR_inj (h1.symm.trans (h2.trans hlast.symm)))
      dsimp [jf, u] at this; omega
    have hdstsA_ne_src : h2Aux (h := h) hb1 (Sp jf) ∉ dstsA.map Prod.fst := by
      rw [hdstsA_fst]; intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
      exact hSp_jf_not_D (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi)
    have hdstsA_sum : (dstsA.map (fun q => q.2.length)).sum = b * b := by
      simp only [dstsA, List.map_map, Function.comp_def, List.length_replicate,
        List.map_const', List.sum_replicate, smul_eq_mul, (hDpop_perm jf).length_eq, hDlist_len]
    have hst_Spj : st (h2Aux hb1 (Sp jf)) = expBot hb1 jf ++ dstsA.reverse.flatMap (fun q => q.2.reverse) := by
      have hjlt : jf.val < u := by dsimp [jf, u]; omega
      rw [hSp_ge jf le_rfl]; simp only [hjlt, ↓reduceIte]
      rw [hDpop_mid jf]
    have hcapA : ∀ q ∈ dstsA, (st q.1).length + q.2.length ≤ D := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      rw [hD_eq' jf rfl i ((hDpop_perm jf).subset hi), List.length_take, hfull _ (hH_ne_aux i), List.length_replicate]
      omega
    obtain ⟨st1, hrA, hst1_Sp, hst1_D, hst1_other⟩ :=
      push_slices_from_one dstsA st (expBot hb1 jf) hdstsA_nod hdstsA_ne_src hst_Spj hcapA
    -- 3b: interleave_pop Dlist j1f (which has ordR j1f = jf!) into Sp jf (b^2 moves)!
    have hord_j1 : ordR j1f = jf := by
      ext; dsimp only [ordR, j1f, jf]
      rw [if_neg (by omega), if_pos (by omega)]; dsimp
    let srcsB := (Dlist j1f).map (h2Aux hb1)
    have hsrcsB_nod : srcsB.Nodup := (hDlist_nod j1f).map (h2Aux_inj hb1)
    have hSp_not_B : h2Aux (h := h) hb1 (Sp jf) ∉ srcsB := by
      intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
      have h1 : lowGrp (Sp jf) = jf := by have hi_eq : i = Sp jf := h2Aux_inj hb1 heq; rw [hi_eq] at hi; have hm := (hGlist_mem _ _).mp hi; rw [hord_j1] at hm; exact hm
      have h2 : lowGrp (Sp jf) = ⟨h - 1, by omega⟩ := hSp_in_last jf
      have := congrArg Fin.val (h1.symm.trans h2); dsimp [jf] at this; omega
    have hB_disj_A : ∀ x ∈ srcsB, x ∉ dstsA.map Prod.fst := by
      intro x hx hm
      obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hx
      rw [hdstsA_fst] at hm
      obtain ⟨i2, hi2, heq⟩ := List.mem_map.mp hm
      exact hDlist_disj j1f jf (fun h0 => by have := congrArg Fin.val h0; dsimp [j1f, jf] at this; omega)
        i1 hi1 (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi2)
    have hB_bot : ∀ x ∈ srcsB, ∃ B, st1 x = B ++ (lowGroup hb1 jf).reverse := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun h => hSp_not_B (h ▸ hx)
      rw [hst1_other _ hne_Sp (hB_disj_A _ hx), hD_gt j1f (by dsimp [j1f]; omega) (by dsimp [j1f, u]; omega) i hi]
      have hlg : lowGrp i = jf := by rw [← hord_j1]; exact (hGlist_mem _ i).mp hi
      refine ⟨(s (h2Aux hb1 i)).take (D - b), ?_⟩
      rw [← hlg, ← haux_top i, List.take_append_drop]
    obtain ⟨st2, hrB, hst2_Sp, hst2_B, hst2_other⟩ :=
      interleave_pop (dst := h2Aux hb1 (Sp jf)) hsrcsB_nod hSp_not_B (lowGroup hb1 jf) st1 hB_bot
        (by rw [hst1_Sp, expBot_length]; simp [srcsB, hDlist_len, lowGroup_length, List.map_const', List.sum_replicate, smul_eq_mul]; omega)
    refine ⟨st2, ?_, ?_⟩
    · have htot := reachLe_trans hrA hrB
      refine reachLe_mono ?_ htot
      rw [hdstsA_sum]; simp [srcsB, hDlist_len, lowGroup_length]; ring_nf; omega
    · -- Verify LoopInv (j + 1) st2!
      have hst2_unch : ∀ x, x ≠ h2Aux hb1 (Sp jf) → x ∉ dstsA.map Prod.fst → x ∉ srcsB → st2 x = st x := by
        intro x h1 h2 h3; rw [hst2_other x h1 h3, hst1_other x h1 h2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst2_unch H (hH_ne_aux _).symm
          (by rw [hdstsA_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact hH_ne_aux i hi)
          (by intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact hH_ne_aux i hi), hH_eq]
      · intro c hc
        rw [hst2_unch (h2Core hb1 c) (h2Core_ne_aux hb1 c _)
          (by rw [hdstsA_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 c i hi.symm)
          (by intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 c i hi.symm), hcore_eq c hc]
      · intro r hr
        by_cases hrj : r.val < j
        · have hne_Sp : h2Aux (h := h) hb1 (Sp r) ≠ h2Aux hb1 (Sp jf) := fun heq => by
            have := congrArg Fin.val (hSp_inj (h2Aux_inj hb1 heq)); dsimp [jf] at this; omega
          have hnot_A : h2Aux (h := h) hb1 (Sp r) ∉ dstsA.map Prod.fst := by
            rw [hdstsA_fst]; intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
            have h1 : lowGrp (Sp r) = ordR jf := (hGlist_mem _ _).mp (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi)
            have h2 := hSp_in_last r
            have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
            have := congrArg Fin.val (hordR_inj (h1.symm.trans (h2.trans hlast.symm))); dsimp [jf, u] at this; omega
          have hnot_B : h2Aux (h := h) hb1 (Sp r) ∉ srcsB := by
            intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
            have h1 : lowGrp (Sp r) = jf := by rw [← hord_j1]; exact (hGlist_mem _ _).mp (h2Aux_inj hb1 heq ▸ hi)
            have h2 := hSp_in_last r; have := congrArg Fin.val (h1.symm.trans h2); dsimp [jf] at this; omega
          rw [hst2_unch _ hne_Sp hnot_A hnot_B, hSp_lt r hrj]
        · have hreq : r = jf := by ext; dsimp [jf]; omega
          subst hreq
          rw [hst2_Sp, hst1_Sp]
          have hlen_B : srcsB.length = b := by simp [srcsB, hDlist_len]
          rw [hlen_B]
      · intro r hr
        have hne_Sp : h2Aux (h := h) hb1 (Sp r) ≠ h2Aux hb1 (Sp jf) := fun heq => by
          have := congrArg Fin.val (hSp_inj (h2Aux_inj hb1 heq)); dsimp [jf] at this; omega
        have hnot_A : h2Aux (h := h) hb1 (Sp r) ∉ dstsA.map Prod.fst := by
          rw [hdstsA_fst]; intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
          have h1 : lowGrp (Sp r) = ordR jf := (hGlist_mem _ _).mp (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi)
          have h2 := hSp_in_last r
          have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
          have := congrArg Fin.val (hordR_inj (h1.symm.trans (h2.trans hlast.symm))); dsimp [jf, u] at this; omega
        have hnot_B : h2Aux (h := h) hb1 (Sp r) ∉ srcsB := by
          intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
          have h1 : lowGrp (Sp r) = jf := by rw [← hord_j1]; exact (hGlist_mem _ _).mp (h2Aux_inj hb1 heq ▸ hi)
          have h2 := hSp_in_last r; have := congrArg Fin.val (h1.symm.trans h2); dsimp [jf] at this; omega
        rw [hst2_unch _ hne_Sp hnot_A hnot_B, hSp_ge r (by omega)]
      · intro k hk i hi
        by_cases hkj : k.val < j
        · have hne_k : k ≠ jf := fun h0 => by have := congrArg Fin.val h0; dsimp [jf] at this; omega
          have hne_k1 : k ≠ j1f := fun h0 => by have := congrArg Fin.val h0; dsimp [j1f] at this; omega
          have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun heq => by
            have h1 : lowGrp i = ordR k := (hGlist_mem _ i).mp hi
            have h2 := hSp_in_last jf
            rw [h2Aux_inj hb1 heq, h2] at h1
            have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
            have := congrArg Fin.val (hordR_inj (h1.symm.trans hlast.symm)); dsimp [u] at this; omega
          have hnot_A : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
            rw [hdstsA_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
            exact hDlist_disj k jf hne_k i hi (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi')
          have hnot_B : h2Aux (h := h) hb1 i ∉ srcsB := by
            intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
            exact hDlist_disj k j1f hne_k1 i hi (h2Aux_inj hb1 heq ▸ hi')
          rw [hst2_unch _ hne_Sp hnot_A hnot_B, hD_lt k hkj i hi]
        · have hkeq : k = jf := by ext; dsimp [jf]; omega
          subst hkeq
          have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun heq => hSp_jf_not_D (h2Aux_inj hb1 heq ▸ hi)
          have hnot_B : h2Aux (h := h) hb1 i ∉ srcsB := by
            intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
            exact hDlist_disj jf j1f (fun h0 => by have := congrArg Fin.val h0; dsimp [jf, j1f] at this; omega)
              i hi (h2Aux_inj hb1 heq ▸ hi')
          rw [hst2_other _ hne_Sp hnot_B]
          have hq_mem : (h2Aux hb1 i, List.replicate b (evColor p (newTopAssign i))) ∈ dstsA :=
            List.mem_map.mpr ⟨i, (hDpop_perm jf).symm.subset hi, rfl⟩
          rw [hst1_D _ hq_mem, hD_eq' jf rfl i hi]
      · intro k hk i hi
        have hkeq : k = j1f := by ext; dsimp [j1f]; exact hk
        subst hkeq
        have hi_B : h2Aux (h := h) hb1 i ∈ srcsB := List.mem_map_of_mem hi
        have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun heq => hSp_not_B (heq ▸ hi_B)
        rw [hst2_B _ hi_B, hst1_other _ hne_Sp (hB_disj_A _ hi_B),
          hD_gt j1f (by dsimp [j1f]; omega) (by dsimp [j1f, u]; omega) i hi,
          hfull _ (hH_ne_aux i), lowGroup_length]
      · intro k hk1 hk2 i hi
        have hne_k : k ≠ jf := fun h0 => by have := congrArg Fin.val h0; dsimp [jf] at this; omega
        have hne_k1 : k ≠ j1f := fun h0 => by have := congrArg Fin.val h0; dsimp [j1f] at this; omega
        have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun heq => by
          have h1 : lowGrp i = ordR k := (hGlist_mem _ i).mp hi
          have h2 := hSp_in_last jf
          rw [h2Aux_inj hb1 heq, h2] at h1
          have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
          have := congrArg Fin.val (hordR_inj (h1.symm.trans hlast.symm)); dsimp [u] at this; omega
        have hnot_A : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
          rw [hdstsA_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hDlist_disj k jf hne_k i hi (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi')
        have hnot_B : h2Aux (h := h) hb1 i ∉ srcsB := by
          intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hDlist_disj k j1f hne_k1 i hi (h2Aux_inj hb1 heq ▸ hi')
        rw [hst2_unch _ hne_Sp hnot_A hnot_B, hD_gt k (by omega) hk2 i hi]
      · intro i hi hne_all
        have hne_Sp : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jf) := fun heq => hne_all jf (h2Aux_inj hb1 heq)
        have hnot_A : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
          rw [hdstsA_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hDlist_disj ⟨u, by omega⟩ jf (fun h0 => by have := congrArg Fin.val h0; dsimp [u, jf] at this; omega)
            i hi (h2Aux_inj hb1 heq ▸ (hDpop_perm jf).subset hi')
        have hnot_B : h2Aux (h := h) hb1 i ∉ srcsB := by
          intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hDlist_disj ⟨u, by omega⟩ j1f (fun h0 => by have := congrArg Fin.val h0; dsimp [u, j1f] at this; omega)
            i hi (h2Aux_inj hb1 heq ▸ hi')
        rw [hst2_unch _ hne_Sp hnot_A hnot_B, hD_last i hi hne_all]
  -- Run loop for j = 0 .. h - 2 (total h - 2 steps -> cost (h - 2) * 2 * b * b)!
  have hloop_run : ∀ j (hj : j ≤ h - 2), ∃ st, ReachLe z (j * (2 * b * b)) s2 st ∧ LoopInv j st := by
    intro j
    induction j with
    | zero => intro _; exact ⟨s2, by simpa using reachLe_refl s2, hloop0⟩
    | succ m ih =>
      intro hm
      obtain ⟨st, hr, hinv⟩ := ih (by omega)
      obtain ⟨st', hr', hinv'⟩ := hloop_step m (by omega) st hinv
      refine ⟨st', reachLe_mono ?_ (reachLe_trans hr hr'), hinv'⟩
      ring_nf; omega
  obtain ⟨s3, hr3, hinv3⟩ := hloop_run (h - 2) le_rfl
  obtain ⟨hs3_H, hs3_core, hs3_Sp_lt, hs3_Sp_ge, hs3_D_lt, hs3_D_eq, _, hs3_D_last⟩ := hinv3
  -- Step 3 final iteration j = h - 2 (3a ONLY: push Sp (h - 2)'s expMid p into Dpop (h - 2), cost b * b)!
  let jLast : Fin h := ⟨h - 2, by omega⟩
  let dstsLast : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (Dpop jLast).map (fun i => (h2Aux hb1 i, List.replicate b (evColor p (newTopAssign i))))
  have hdstsLast_fst : dstsLast.map Prod.fst = (Dpop jLast).map (h2Aux hb1) := by simp [dstsLast, Function.comp_def]
  have hdstsLast_nod : (dstsLast.map Prod.fst).Nodup := by
    rw [hdstsLast_fst]; exact ((hDpop_perm jLast).nodup_iff.mpr (hDlist_nod jLast)).map (h2Aux_inj hb1)
  have hSpLast_not_D : Sp jLast ∉ Dlist jLast := by
    intro hm
    have h1 : lowGrp (Sp jLast) = ordR jLast := (hGlist_mem _ _).mp hm
    have h2 := hSp_in_last jLast
    have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
    have := congrArg Fin.val (hordR_inj (h1.symm.trans (h2.trans hlast.symm))); dsimp [jLast, u] at this; omega
  have hdstsLast_ne : h2Aux (h := h) hb1 (Sp jLast) ∉ dstsLast.map Prod.fst := by
    rw [hdstsLast_fst]; intro hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    exact hSpLast_not_D (h2Aux_inj hb1 heq ▸ (hDpop_perm jLast).subset hi)
  have hdstsLast_sum : (dstsLast.map (fun q => q.2.length)).sum = b * b := by
    simp only [dstsLast, List.map_map, Function.comp_def, List.length_replicate,
      List.map_const', List.sum_replicate, smul_eq_mul, (hDpop_perm jLast).length_eq, hDlist_len]
  have hs3_SpLast : s3 (h2Aux hb1 (Sp jLast)) = expBot hb1 jLast ++ dstsLast.reverse.flatMap (fun q => q.2.reverse) := by
    have hjlt : jLast.val < u := by dsimp [jLast, u]; omega
    rw [hs3_Sp_ge jLast le_rfl]; simp only [hjlt, ↓reduceIte]; rw [hDpop_mid jLast]
  have hcapLast : ∀ q ∈ dstsLast, (s3 q.1).length + q.2.length ≤ D := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rw [hs3_D_eq jLast rfl i ((hDpop_perm jLast).subset hi), List.length_take, hfull _ (hH_ne_aux i), List.length_replicate]
    omega
  obtain ⟨s4, hr4, hs4_SpLast, hs4_DLast, hs4_other⟩ :=
    push_slices_from_one dstsLast s3 (expBot hb1 jLast) hdstsLast_nod hdstsLast_ne hs3_SpLast hcapLast
  -- Step 5: Evacuate Sp jLast's bot (u * b balls) into the u open top-b slots of otherSp = Sp[0..h-3] ++ [Sp(h-1)]!
  let otherR : List (Fin h) := (List.finRange h).filter (fun r => r != jLast)
  have hotherR_nod : otherR.Nodup := (List.nodup_finRange h).filter _
  have hotherR_len : otherR.length = u := by
    have hcard_o : otherR.length = (Finset.univ.erase jLast).card := by
      rw [← List.toFinset_card_of_nodup hotherR_nod]
      congr 1; ext r; simp [otherR]
    rw [hcard_o, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let botLens := otherR.map (fun _ => b)
  have hbotLens_sum : botLens.sum = (expBot hb1 jLast).length := by
    simp [botLens, hotherR_len, expBot_length, List.map_const', List.sum_replicate, smul_eq_mul, u]
  let botSlices := sliceList botLens (expBot hb1 jLast)
  have hbotSlices_len : botSlices.length = otherR.length := by simp [botSlices, sliceList_length, botLens]
  let evacDsts : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (otherR.zip botSlices.reverse).map (fun q => (h2Aux hb1 (Sp q.1), q.2.reverse))
  have hevac_fst : evacDsts.map Prod.fst = otherR.map (fun r => h2Aux hb1 (Sp r)) := by
    simp only [evacDsts, List.map_map, Function.comp_def]
    have h1 : (otherR.zip botSlices.reverse).map Prod.fst = otherR := List.map_fst_zip (by simp [hbotSlices_len])
    have : ((otherR.zip botSlices.reverse).map (fun q => h2Aux hb1 (Sp q.1))) =
        ((otherR.zip botSlices.reverse).map Prod.fst).map (fun r => h2Aux hb1 (Sp r)) := by simp [List.map_map, Function.comp_def]
    rw [this, h1]
  have hevac_nod : (evacDsts.map Prod.fst).Nodup := by
    rw [hevac_fst]; exact hotherR_nod.map (fun a b' hab => hSp_inj (h2Aux_inj hb1 hab))
  have hevac_ne_src : h2Aux (h := h) hb1 (Sp jLast) ∉ evacDsts.map Prod.fst := by
    rw [hevac_fst]; intro hm; obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
    have hreq := hSp_inj (h2Aux_inj hb1 heq)
    have hne : r ≠ jLast := by simpa [otherR] using (List.mem_filter.mp hr).2
    exact hne hreq
  have hevac_sum : (evacDsts.map (fun q => q.2.length)).sum = u * b := by
    have h1 : evacDsts.map (fun q => q.2.length) = botLens := by
      apply List.ext_getElem (by simp [evacDsts, hbotSlices_len, botLens])
      intro k hk1 hk2
      simp only [evacDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : botSlices.length - 1 - k < botLens.length := by simp [botLens, hbotSlices_len] at hk1 ⊢; omega
      have hbl := sliceList_getElem_length botLens (expBot hb1 jLast) hbotLens_sum (botSlices.length - 1 - k) hk_e
      change botSlices[botSlices.length - 1 - k].length = botLens[botSlices.length - 1 - k] at hbl
      rw [hbl]; simp [botLens]
    rw [h1, hbotLens_sum, expBot_length]
  have hs4_SpLast_eq : s4 (h2Aux hb1 (Sp jLast)) = [] ++ evacDsts.reverse.flatMap (fun q => q.2.reverse) := by
    rw [hs4_SpLast, List.nil_append]
    have hmap : evacDsts.reverse.map (fun q => q.2.reverse) = botSlices := by
      apply List.ext_getElem (by simp [evacDsts, hbotSlices_len])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_reverse, evacDsts, List.getElem_zip, List.reverse_reverse]
      have : botSlices.length - 1 - (min otherR.length botSlices.length - 1 - k) = k := by omega
      simp [this]
    rw [list_flatMap_eq_flatten_map, hmap]
    exact (sliceList_flatten botLens (expBot hb1 jLast) hbotLens_sum).symm
  have hSp_not_DLast : ∀ r : Fin h, h2Aux hb1 (Sp r) ∉ dstsLast.map Prod.fst := by
    intro r hm; rw [hdstsLast_fst] at hm; obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    have h1 : lowGrp (Sp r) = ordR jLast := (hGlist_mem _ _).mp (h2Aux_inj hb1 heq ▸ (hDpop_perm jLast).subset hi)
    have h2 := hSp_in_last r
    have hlast : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
    have := congrArg Fin.val (hordR_inj (h1.symm.trans (h2.trans hlast.symm))); dsimp [jLast, u] at this; omega
  have hcapEvac : ∀ q ∈ evacDsts, (s4 q.1).length + q.2.length ≤ D := by
    intro q hq
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hk_o : k < otherR.length := by simp [evacDsts, hbotSlices_len] at hk; omega
    let r := otherR[k]'hk_o
    have hq1 : q.1 = h2Aux hb1 (Sp r) := by rw [← hqk]; simp [evacDsts, r]
    have hq2_len : q.2.length = b := by
      rw [← hqk]; simp only [evacDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : botSlices.length - 1 - k < botLens.length := by simp [botLens, hbotSlices_len]; omega
      have hbl := sliceList_getElem_length botLens (expBot hb1 jLast) hbotLens_sum (botSlices.length - 1 - k) hk_e
      change botSlices[botSlices.length - 1 - k].length = botLens[botSlices.length - 1 - k] at hbl
      rw [hbl]; simp [botLens]
    have hr_ne : r ≠ jLast := by simpa [otherR] using (List.mem_filter.mp (List.getElem_mem hk_o)).2
    have hne_Sp : h2Aux (h := h) hb1 (Sp r) ≠ h2Aux hb1 (Sp jLast) := fun heq => hr_ne (hSp_inj (h2Aux_inj hb1 heq))
    rw [hq1, hq2_len, hs4_other _ hne_Sp (hSp_not_DLast r)]
    by_cases hrlt : r.val < h - 2
    · rw [hs3_Sp_lt r hrlt, List.length_append, expBot_length, hlowMid_len]; omega
    · rw [hs3_Sp_ge r (by omega), List.length_append, expMid_length hb1 highBatch p hcard_p]
      split_ifs <;> simp [expBot_length, specBot_length] <;> omega
  obtain ⟨s5, hr5, hs5_SpLast, hs5_evac, hs5_other⟩ :=
    push_slices_from_one evacDsts s4 [] hevac_nod hevac_ne_src hs4_SpLast_eq hcapEvac
  -- Move ALL D balls of H into Sp jLast -> H is EMPTY again!
  have hs5_H : s5 H = [] ++ s2 H := by
    have hH_not_DLast : H ∉ dstsLast.map Prod.fst := by
      rw [hdstsLast_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact hH_ne_aux i hi
    have hH_not_evac : H ∉ evacDsts.map Prod.fst := by
      rw [hevac_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact hH_ne_aux (Sp r) hr
    rw [List.nil_append, hs5_other H (hH_ne_aux _).symm hH_not_evac,
      hs4_other H (hH_ne_aux _).symm hH_not_DLast, hs3_H]
  have hs2_H_len : (s2 H).length = D := by
    rw [hs2_H, hs1_H, hH_empty, List.nil_append, List.length_append, List.length_flatMap, List.length_flatMap]
    have h1 : (lowGroup (h := h) hb1 ⟨h - 2, by omega⟩).map (fun c => (List.replicate D0_aux.length c).length) =
        (lowGroup (h := h) hb1 ⟨h - 2, by omega⟩).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => by simp [D0_aux, hDlist_len])
    have h2 : (Sp_srcs.map (fun q => q.2.reverse.length)).sum = h * b := by
      have : Sp_srcs.map (fun q => q.2.reverse.length) = Sp_srcs.map (fun q => q.2.length) :=
        List.map_congr_left (fun _ _ => List.length_reverse)
      rw [this, hSp_srcs_sum]
    rw [h1, h2]; simp [lowGroup_length]; omega
  have hr6 := bulk_move (hH_ne_aux (Sp jLast)).symm [] (s2 H) hs5_H (by rw [hs5_SpLast, List.length_nil, zero_add, hs2_H_len])
  set s6 := Function.update (Function.update s5 H []) (h2Aux hb1 (Sp jLast)) (s5 (h2Aux hb1 (Sp jLast)) ++ (s2 H).reverse)

  -- Export the 10 clean properties of s6!
  have hs6_H : s6 H = [] := by simp [s6, (hH_ne_aux _).symm]
  have hs6_full : ∀ idx, idx ≠ H → (s6 idx).length = D := by
    intro idx hne
    by_cases hSpL : idx = h2Aux hb1 (Sp jLast)
    · rw [hSpL]; simp [s6, hs5_SpLast, hs2_H_len]
    · simp only [s6, Function.update_of_ne hSpL, Function.update_of_ne hne]
      by_cases hme : idx ∈ evacDsts.map Prod.fst
      · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hme
        have hk_e : k < evacDsts.length := by simpa using hk
        have hq1 : (evacDsts[k]'hk_e).1 = idx := by simpa using hgk
        have hk_o : k < otherR.length := by simp [evacDsts, hbotSlices_len] at hk_e; omega
        have hr_ne : otherR[k]'hk_o ≠ jLast := by simpa [otherR] using (List.mem_filter.mp (List.getElem_mem hk_o)).2
        have hq2_len : (evacDsts[k]'hk_e).2.length = b := by
          simp only [evacDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
          have hk_b : botSlices.length - 1 - k < botLens.length := by simp [botLens, hbotSlices_len]; omega
          have hbl := sliceList_getElem_length botLens (expBot hb1 jLast) hbotLens_sum (botSlices.length - 1 - k) hk_b
          change botSlices[botSlices.length - 1 - k].length = botLens[botSlices.length - 1 - k] at hbl
          rw [hbl]; simp [botLens]
        have hres := hs5_evac (evacDsts[k]'hk_e) (List.getElem_mem hk_e)
        rw [hq1] at hres; rw [hres, List.length_append, hq2_len]
        have hidx_Sp : idx = h2Aux hb1 (Sp (otherR[k]'hk_o)) := by rw [← hq1]; simp [evacDsts]
        rw [hidx_Sp, hs4_other _ (hidx_Sp ▸ hSpL) (hSp_not_DLast _)]
        by_cases hrlt : (otherR[k]'hk_o).val < h - 2
        · rw [hs3_Sp_lt _ hrlt, List.length_append, expBot_length, hlowMid_len]; omega
        · rw [hs3_Sp_ge _ (by omega), List.length_append, expMid_length hb1 highBatch p hcard_p]
          split_ifs <;> simp [expBot_length, specBot_length] <;> omega
      · rw [hs5_other idx hSpL hme]
        by_cases hmd : idx ∈ dstsLast.map Prod.fst
        · obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmd
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
          dsimp at hq1; subst hq1
          rw [hs4_DLast _ (List.mem_map_of_mem hi), hs3_D_eq jLast rfl i ((hDpop_perm jLast).subset hi),
            List.length_append, List.length_take, hfull _ (hH_ne_aux i), List.length_replicate]; omega
        · rw [hs4_other idx hSpL hmd]
          by_cases hlt : idx.val < b * b
          · have heq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
            rw [← heq, hs3_core ⟨idx.val, hlt⟩ (heq.symm ▸ hne), heq]; exact hfull idx hne
          · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
            have heq : h2Aux (h := h) hb1 ii = idx := by ext; dsimp [h2Aux, ii]; omega
            rw [← heq]
            have hord_bij : Function.Bijective ordR :=
              (Fintype.bijective_iff_injective_and_card ordR).mpr ⟨hordR_inj, rfl⟩
            obtain ⟨k, hk⟩ := hord_bij.2 (lowGrp ii)
            have hmem_k : ii ∈ Dlist k := (hGlist_mem _ ii).mpr hk.symm
            by_cases hk_lt : k.val < h - 2
            · rw [hs3_D_lt k hk_lt ii hmem_k, List.length_append, List.length_take, hfull _ (hH_ne_aux ii), List.length_replicate]; omega
            · by_cases hk_eq : k = jLast
              · subst hk_eq
                exact absurd (by rw [hdstsLast_fst, ← heq]; exact List.mem_map_of_mem ((hDpop_perm jLast).symm.subset hmem_k)) hmd
              · have hku : k = ⟨u, by omega⟩ := by
                  have hne_l : k.val ≠ h - 2 := fun h0 => hk_eq (by ext; exact h0)
                  ext; dsimp [u]; omega
                rw [hku] at hmem_k
                have hne_all : ∀ r : Fin h, ii ≠ Sp r := by
                  intro r hr; rw [hr] at heq
                  by_cases hrj : r = jLast
                  · subst hrj; exact hSpL heq.symm
                  · exact hme (by rw [hevac_fst, ← heq]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange r, by simp [hrj]⟩))
                rw [hs3_D_last ii hmem_k hne_all]; exact hfull _ (hH_ne_aux ii)
  have hr_to_s6 : ReachLe z (b * b + h * b + (h - 2) * (2 * b * b) + b * b + u * b + D) s s6 := by
    have h12 := reachLe_trans hr1 hr2
    have h123 := reachLe_trans h12 hr3
    have h1234 := reachLe_trans h123 hr4
    have h12345 := reachLe_trans h1234 hr5
    have h123456 := reachLe_trans h12345 hr6
    refine reachLe_mono ?_ h123456
    have hD0_len : D0_aux.length = b := by simp [D0_aux, hDlist_len]
    rw [hD0_len, lowGroup_length, hSp_srcs_sum, hdstsLast_sum, hevac_sum, hs2_H_len]
  have hord_bij : Function.Bijective ordR :=
    (Fintype.bijective_iff_injective_and_card ordR).mpr ⟨hordR_inj, rfl⟩
  have hlast_ord : ordR ⟨u, by omega⟩ = ⟨h - 1, by omega⟩ := by
    ext; dsimp only [ordR, u]; rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨s6, newTopAssign, hr_to_s6, hfib_bij, hnew_card, hnew_inj, hs6_H, hs6_full, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hne1 : h2Core (h := h) hb1 j ≠ h2Aux hb1 (Sp jLast) := h2Core_ne_aux hb1 j _
    have hnot_evac : h2Core (h := h) hb1 j ∉ evacDsts.map Prod.fst := by
      rw [hevac_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j (Sp r) hr.symm
    have hnot_DLast : h2Core (h := h) hb1 j ∉ dstsLast.map Prod.fst := by
      rw [hdstsLast_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hi.symm
    simp only [s6, Function.update_of_ne hne1, Function.update_of_ne hj]
    rw [hs5_other _ hne1 hnot_evac, hs4_other _ hne1 hnot_DLast, hs3_core j hj]
  · have hne_L : h2Aux (h := h) hb1 (Sp ⟨u, by omega⟩) ≠ h2Aux hb1 (Sp jLast) := fun h => by
      have := congrArg Fin.val (hSp_inj (h2Aux_inj hb1 h)); dsimp [u, jLast] at this; omega
    have hru_mem : (⟨u, by omega⟩ : Fin h) ∈ otherR := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [jLast, u]; omega⟩
    obtain ⟨k, hk_o, hrk⟩ := List.getElem_of_mem hru_mem
    have hk_e : k < evacDsts.length := by simp [evacDsts, hbotSlices_len]; exact hk_o
    have hq1 : (evacDsts[k]'hk_e).1 = h2Aux hb1 (Sp ⟨u, by omega⟩) := by simp [evacDsts, hrk]
    have hs6_u : s6 (h2Aux hb1 (Sp ⟨u, by omega⟩)) =
        specBot hb1 hh2 ++ expMid hb1 highBatch p ++ (evacDsts[k]'hk_e).2 := by
      simp only [s6, Function.update_of_ne hne_L, Function.update_of_ne (hH_ne_aux _)]
      have hres := hs5_evac (evacDsts[k]'hk_e) (List.getElem_mem hk_e)
      rw [hq1] at hres; rw [hres, hs4_other _ hne_L (hSp_not_DLast ⟨u, by omega⟩),
        hs3_Sp_ge ⟨u, by omega⟩ (by dsimp [u]; omega)]
      simp [u]
    rw [hs6_u, List.append_assoc, List.take_append_of_le_length (le_of_eq (specBot_length hb1 hh2).symm)]
    have hsp_len : (specBot hb1 hh2).length = u * b := specBot_length hb1 hh2
    rw [← hsp_len, List.take_length]
  · intro r hrlt
    have hne_L : h2Aux (h := h) hb1 (Sp r) ≠ h2Aux hb1 (Sp jLast) := fun h => by
      have := congrArg Fin.val (hSp_inj (h2Aux_inj hb1 h)); dsimp [jLast] at this; omega
    have hr_mem : r ∈ otherR := List.mem_filter.mpr ⟨List.mem_finRange r, by simp [jLast]; intro h0; rw [h0] at hrlt; dsimp [jLast] at hrlt; omega⟩
    obtain ⟨k, hk_o, hrk⟩ := List.getElem_of_mem hr_mem
    have hk_e : k < evacDsts.length := by simp [evacDsts, hbotSlices_len]; exact hk_o
    have hq1 : (evacDsts[k]'hk_e).1 = h2Aux hb1 (Sp r) := by simp [evacDsts, hrk]
    change (s6 (h2Aux hb1 (Sp r))).take (D - b) = expBot hb1 r ++ lowMid r
    simp only [s6, Function.update_of_ne hne_L, Function.update_of_ne (hH_ne_aux _)]
    have hres := hs5_evac (evacDsts[k]'hk_e) (List.getElem_mem hk_e)
    rw [hq1] at hres; rw [hres, hs4_other _ hne_L (hSp_not_DLast r), hs3_Sp_lt r hrlt]
    have hlen_bm : (expBot hb1 r ++ lowMid r).length = D - b := by rw [List.length_append, expBot_length, hlowMid_len]; omega
    rw [← hlen_bm, List.take_left]
  · intro i hlg hne_all
    have hi_Du : i ∈ Dlist ⟨u, by omega⟩ := (hGlist_mem _ i).mpr (by rw [hlast_ord]; exact hlg)
    have hne_L : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jLast) := fun h => hne_all jLast (h2Aux_inj hb1 h)
    have hnot_evac : h2Aux (h := h) hb1 i ∉ evacDsts.map Prod.fst := by
      rw [hevac_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact hne_all r (h2Aux_inj hb1 hr).symm
    have hnot_DLast : h2Aux (h := h) hb1 i ∉ dstsLast.map Prod.fst := by
      rw [hdstsLast_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
      exact hDlist_disj ⟨u, by omega⟩ jLast (fun h0 => by have := congrArg Fin.val h0; dsimp [u, jLast] at this; omega)
        i hi_Du (h2Aux_inj hb1 heq ▸ (hDpop_perm jLast).subset hi')
    simp only [s6, Function.update_of_ne hne_L, Function.update_of_ne (hH_ne_aux i)]
    rw [hs5_other _ hne_L hnot_evac, hs4_other _ hne_L hnot_DLast, hs3_D_last i hi_Du hne_all]
  · intro i hlg_ne
    obtain ⟨k, hk⟩ := hord_bij.2 (lowGrp i)
    have hk_mem : i ∈ Dlist k := (hGlist_mem _ i).mpr hk.symm
    have hk_ne_u : k ≠ ⟨u, by omega⟩ := fun h0 => hlg_ne (by rw [← hk, h0, hlast_ord])
    have hk_lt : k.val < u := by have : k.val ≠ u := fun h0 => hk_ne_u (by ext; exact h0); omega
    have hne_all : ∀ r : Fin h, i ≠ Sp r := fun r hr => hlg_ne (by rw [hr]; exact hSp_in_last r)
    have hne_L : h2Aux (h := h) hb1 i ≠ h2Aux hb1 (Sp jLast) := fun h => hne_all jLast (h2Aux_inj hb1 h)
    have hnot_evac : h2Aux (h := h) hb1 i ∉ evacDsts.map Prod.fst := by
      rw [hevac_fst]; intro hm; obtain ⟨r, _, hr⟩ := List.mem_map.mp hm; exact hne_all r (h2Aux_inj hb1 hr).symm
    simp only [s6, Function.update_of_ne hne_L, Function.update_of_ne (hH_ne_aux i)]
    rw [hs5_other _ hne_L hnot_evac]
    by_cases hk_j : k = jLast
    · subst hk_j
      have hres := hs4_DLast (h2Aux hb1 i, List.replicate b (evColor p (newTopAssign i)))
        (List.mem_map_of_mem ((hDpop_perm jLast).symm.subset hk_mem))
      rw [hres, hs3_D_eq jLast rfl i hk_mem]
    · have hnot_DLast : h2Aux (h := h) hb1 i ∉ dstsLast.map Prod.fst := by
        rw [hdstsLast_fst]; intro hm; obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm
        exact hDlist_disj k jLast hk_j i hk_mem (h2Aux_inj hb1 heq' ▸ (hDpop_perm jLast).subset hi')
      rw [hs4_other _ hne_L hnot_DLast]
      have hk_lt2 : k.val < h - 2 := by have : k.val ≠ h - 2 := fun h0 => hk_j (by ext; exact h0); omega
      exact hs3_D_lt k hk_lt2 i hk_mem

-- Helper: Section V batch exchange for batch p > 0!
lemma batch_exchange {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (evColor : Fin b → Fin b → Fin (b * b - 1 + h * b + 1))
    (hev_perm : ∀ p : Fin b, ((List.finRange b).map (evColor p)).Perm (highGroupSeq (h := h) (by omega) highBatch p))
    (p : Fin b) (hp_pos : 0 < p.val)
    (H : Fin (b * b - 1 + h * b + 1))
    (hH_core : H.val < b * b)
    (s : Config (b * b - 1 + h * b))
    (hH_empty : s H = [])
    (hfull : ∀ idx, idx ≠ H → (s idx).length = b * b - 1 + h * b + 1)
    (lowGrp : Fin (h * b) → Fin h)
    (hlowGrp_fib : ∀ r : Fin h, (Finset.univ.filter (fun i : Fin (h * b) => lowGrp i = r)).card = b)
    (haux_top : ∀ i : Fin (h * b), (s (h2Aux (by omega) i)).drop (b * b - 1 + h * b + 1 - b) =
      (lowGroup (by omega) (lowGrp i)).reverse)
    (hSp_in_last : ∀ r : Fin h, lowGrp ((auxPairEquiv (by omega) hh2).symm (p, r)) = ⟨h - 1, by omega⟩)
    (hSp_bot_mid : ∀ r : Fin h,
      let i := (auxPairEquiv (by omega) hh2).symm (p, r)
      (s (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b) =
        (if r.val < h - 1 then expBot (by omega) r else specBot (by omega) hh2) ++
          expMid (by omega) highBatch p)
    (nextSrcs : Finset (Fin (h * b))) (hnext_card : nextSrcs.card ≤ b) :
    ∃ (s' : Config (b * b - 1 + h * b)) (newTopAssign : Fin (h * b) → Fin b),
      ReachLe (b * b - 1 + h * b)
        ((2 * h - 3) * b * b + 4000 * b * b * bitLen (b * b - 1 + h * b + 1)) s s' ∧
      s' H = [] ∧
      (∀ idx, idx ≠ H → (s' idx).length = b * b - 1 + h * b + 1) ∧
      (∀ j : Fin (b * b), h2Core (by omega) j ≠ H → s' (h2Core (by omega) j) = s (h2Core (by omega) j)) ∧
      (∀ i : Fin (h * b), (auxPairEquiv (by omega) hh2 i).1 ≠ p →
        (s' (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b) =
        (s (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b)) ∧
      (∀ r : Fin h,
        let i := (auxPairEquiv (by omega) hh2).symm (p, r)
        (s' (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b) =
          (if r.val < h - 1 then expBot (by omega) r else specBot (by omega) hh2) ++
            (lowGroup (by omega) r).flatMap (fun c => List.replicate b c)) ∧
      (∀ i : Fin (h * b), (s' (h2Aux (by omega) i)).drop (b * b - 1 + h * b + 1 - b) =
        List.replicate b (evColor p (newTopAssign i))) ∧
      (∀ q : Fin b, (Finset.univ.filter (fun i : Fin (h * b) => newTopAssign i = q)).card = h) ∧
      (∀ i1 ∈ nextSrcs, ∀ i2 ∈ nextSrcs, newTopAssign i1 = newTopAssign i2 → i1 = i2) := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hhb' : (h - 1) * b + b = h * b := by dsimp [u] at hhb_split; omega
  have hD_sub : D - b = u * b + b * b := by omega
  have hH_ne_aux : ∀ i : Fin d, h2Aux (h := h) hb1 i ≠ H := by
    intro i heq; have := congrArg Fin.val heq; dsimp [h2Aux] at this; omega
  let Sp : Fin h → Fin d := fun r => (auxPairEquiv hb1 hh2).symm (p, r)
  have hSp_inj : Function.Injective Sp := fun r1 r2 heq =>
    (Prod.mk.inj ((auxPairEquiv hb1 hh2).symm.injective heq)).2
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup (h := h) hb1 r).flatMap (fun c => List.replicate b c)
  have hlowMid_len : ∀ r : Fin h, (lowMid r).length = b * b := by
    intro r; unfold lowMid; rw [List.length_flatMap]
    have : (lowGroup (h := h) hb1 r).map (fun c => (List.replicate b c).length) = (lowGroup (h := h) hb1 r).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => List.length_replicate)
    rw [this]; simp [lowGroup_length]
  let jLast : Fin h := ⟨h - 2, by omega⟩
  obtain ⟨s6, newTopAssign, hr_to_s6, hnew_bij, hnew_card, hnew_inj, hs6_H, hs6_full,
      hs6_core, hs6_Sp_u, hs6_Sp_lt, hs6_last_nonSp, hs6_nonlast⟩ :=
    batch_exchange_main hb hh2 hhb highBatch evColor hev_perm p hp_pos H hH_core s hH_empty hfull
      lowGrp hlowGrp_fib haux_top hSp_in_last hSp_bot_mid nextSrcs hnext_card
  let sTgt : Config z := fun idx =>
    if idx = H then []
    else if hlt : idx.val < b * b then s idx
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      if (auxPairEquiv hb1 hh2 i).1 = p then
        let r := (auxPairEquiv hb1 hh2 i).2
        (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r ++
          List.replicate b (evColor p (newTopAssign i))
      else
        (s (h2Aux hb1 i)).take (D - b) ++ List.replicate b (evColor p (newTopAssign i))
  have hsTgt_H : sTgt H = [] := by simp [sTgt]
  have hsTgt_full : ∀ idx, idx ≠ H → (sTgt idx).length = D := by
    intro idx hne
    dsimp [sTgt]; simp only [hne, ↓reduceIte]
    split_ifs with hlt hp
    · exact hfull idx hne
    · simp only [List.length_append, expBot_length, hlowMid_len, List.length_replicate]; omega
    · simp only [List.length_append, specBot_length, hlowMid_len, List.length_replicate]; omega
    · rw [List.length_append, List.length_take, hfull _ (hH_ne_aux _), List.length_replicate]; omega
  have hs6_glob : Finset.univ.sum (fun idx => Multiset.ofList (s6 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (sTgt idx)) := by
    rw [reachLe_preserves_multiset hr_to_s6]
    have hsplit_univ : ∀ (f : Fin (z + 1) → Multiset (Fin (z + 1))),
        Finset.univ.sum f =
          Finset.univ.sum (fun j : Fin (b * b) => f (h2Core hb1 j)) +
          Finset.univ.sum (fun i : Fin d => f (h2Aux hb1 i)) := by
      intro f
      have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb1)) (Finset.univ.image (h2Aux (h := h) hb1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
        exact h2Core_ne_aux hb1 j i hi.symm
      have hunion : Finset.univ.image (h2Core (h := h) hb1) ∪ Finset.univ.image (h2Aux (h := h) hb1) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x.val < b * b
        · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
        · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ c _ h => h2Core_inj hb1 h),
        Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
    rw [hsplit_univ, hsplit_univ]
    have hcore_ms : Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (s (h2Core hb1 j))) =
        Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sTgt (h2Core hb1 j))) := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : h2Core (h := h) hb1 j = H
      · rw [hj, hH_empty, hsTgt_H]
      · have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
        dsimp only [sTgt]; rw [if_neg hj, dif_pos hjlt]
    rw [hcore_ms]; congr 1
    have haux_split : ∀ (cfg : Config z),
        Finset.univ.sum (fun i : Fin d => Multiset.ofList (cfg (h2Aux hb1 i))) =
          Finset.univ.sum (fun i : Fin d => Multiset.ofList ((cfg (h2Aux hb1 i)).take (D - b))) +
          Finset.univ.sum (fun i : Fin d => Multiset.ofList ((cfg (h2Aux hb1 i)).drop (D - b))) := by
      intro cfg
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      exact (congrArg Multiset.ofList (List.take_append_drop (D - b) (cfg (h2Aux hb1 i))).symm).trans (Multiset.coe_add _ _)
    rw [haux_split s, haux_split sTgt]
    have hrep_ms : ∀ (L : List (Fin (z + 1))) (m : ℕ),
        Multiset.ofList (L.flatMap (fun c => List.replicate m c)) = m • Multiset.ofList L := by
      intro L m; induction L with
      | nil => simp
      | cons a tl ihtl =>
        rw [List.flatMap_cons]
        have h1 : Multiset.ofList (List.replicate m a ++ tl.flatMap (fun c => List.replicate m c)) =
            Multiset.ofList (List.replicate m a) + Multiset.ofList (tl.flatMap (fun c => List.replicate m c)) := Multiset.coe_add _ _
        have h2 : Multiset.ofList (a :: tl) = ({a} : Multiset (Fin (z + 1))) + Multiset.ofList tl := rfl
        rw [h1, ihtl, h2, smul_add]
        congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
    have hs_top_sum : Finset.univ.sum (fun i : Fin d => Multiset.ofList ((s (h2Aux hb1 i)).drop (D - b))) =
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (lowMid r)) := by
      have hrev : ∀ i : Fin d, Multiset.ofList ((s (h2Aux hb1 i)).drop (D - b)) = Multiset.ofList (lowGroup (h := h) hb1 (lowGrp i)) := by
        intro i; rw [haux_top i]; exact Multiset.coe_reverse _
      simp_rw [hrev]
      rw [← Finset.sum_fiberwise_of_maps_to (g := lowGrp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, hlowGrp_fib r]
      unfold lowMid; rw [hrep_ms]
    have hsTgt_aux_val : ∀ i : Fin d, sTgt (h2Aux hb1 i) =
        (if (auxPairEquiv hb1 hh2 i).1 = p then
          let r := (auxPairEquiv hb1 hh2 i).2
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r
        else (s (h2Aux hb1 i)).take (D - b)) ++ List.replicate b (evColor p (newTopAssign i)) := by
      intro i
      have hne : h2Aux (h := h) hb1 i ≠ H := hH_ne_aux i
      have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
      dsimp [sTgt]
      simp only [hne, ↓reduceIte, hnot_lt, ↓reduceDIte, hi_eq]
      split_ifs <;> simp [List.append_assoc]
    have hsTgt_take_len : ∀ i : Fin d,
        (if (auxPairEquiv hb1 hh2 i).1 = p then
          let r := (auxPairEquiv hb1 hh2 i).2
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r
        else (s (h2Aux hb1 i)).take (D - b)).length = D - b := by
      intro i; by_cases hp1 : (auxPairEquiv hb1 hh2 i).1 = p
      · simp only [hp1, ↓reduceIte]
        by_cases hr1 : (auxPairEquiv hb1 hh2 i).2.val < u
        · simp only [hr1, ↓reduceIte, List.length_append, expBot_length, hlowMid_len]; omega
        · simp only [hr1, ↓reduceIte, List.length_append, specBot_length, hlowMid_len]; omega
      · simp only [hp1, ↓reduceIte, List.length_take, hfull _ (hH_ne_aux i)]; omega
    have hsTgt_top_sum : Finset.univ.sum (fun i : Fin d => Multiset.ofList ((sTgt (h2Aux hb1 i)).drop (D - b))) =
        h • Multiset.ofList (expMid (h := h) hb1 highBatch p) := by
      have hdrop : ∀ i : Fin d, (sTgt (h2Aux hb1 i)).drop (D - b) = List.replicate b (evColor p (newTopAssign i)) := by
        intro i; rw [hsTgt_aux_val i, List.drop_append, hsTgt_take_len i, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (le_of_eq (hsTgt_take_len i)), List.nil_append]
      simp_rw [hdrop]
      rw [← Finset.sum_fiberwise_of_maps_to (g := newTopAssign) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have h1 : Finset.univ.sum (fun q : Fin b =>
          (Finset.univ.filter (fun i : Fin d => newTopAssign i = q)).sum (fun i => Multiset.ofList (List.replicate b (evColor p (newTopAssign i))))) =
          h • Finset.univ.sum (fun q : Fin b => Multiset.ofList (List.replicate b (evColor p q))) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
          Finset.sum_const, hnew_card q]
      rw [h1]; congr 1
      rw [expMid, hrep_ms, ← Multiset.coe_eq_coe.mpr (hev_perm p)]
      have hsing : ∀ (L : List (Fin b)),
          (L.map (fun q => Multiset.ofList (List.replicate b (evColor p q)))).sum =
          b • Multiset.ofList (L.map (evColor p)) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.sum_cons, ihtl]
          rw [show Multiset.ofList (evColor p a :: tl.map (evColor p)) = ({evColor p a} : Multiset (Fin (z + 1))) + Multiset.ofList (tl.map (evColor p)) from rfl, smul_add]
          congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
      rw [← list_finRange_map_sum, hsing]
    let SpSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = p)
    rw [hs_top_sum, hsTgt_top_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = p),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = p)]
    have hnonSp_eq : (Finset.univ.filter (fun i : Fin d => ¬ (auxPairEquiv hb1 hh2 i).1 = p)).sum
        (fun i => Multiset.ofList ((s (h2Aux hb1 i)).take (D - b))) =
        (Finset.univ.filter (fun i : Fin d => ¬ (auxPairEquiv hb1 hh2 i).1 = p)).sum
        (fun i => Multiset.ofList ((sTgt (h2Aux hb1 i)).take (D - b))) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne : (auxPairEquiv hb1 hh2 i).1 ≠ p := (Finset.mem_filter.mp hi).2
      rw [hsTgt_aux_val i, List.take_left' (hsTgt_take_len i)]; simp [hne]
    rw [hnonSp_eq]
    have hSp_s : SpSet.sum (fun i => Multiset.ofList ((s (h2Aux hb1 i)).take (D - b))) =
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2)) +
        h • Multiset.ofList (expMid (h := h) hb1 highBatch p) := by
      have hsum_r : SpSet.sum (fun i => Multiset.ofList ((s (h2Aux hb1 i)).take (D - b))) =
          Finset.univ.sum (fun r : Fin h => Multiset.ofList ((s (h2Aux hb1 (Sp r))).take (D - b))) := by
        refine Finset.sum_nbij' (fun i => (auxPairEquiv hb1 hh2 i).2) Sp ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r _; simp [SpSet, Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2]; exact Equiv.symm_apply_apply _ i
        · intro r _; simp [Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2, Equiv.symm_apply_apply]
      rw [hsum_r]
      have hSp_ms : ∀ r : Fin h, Multiset.ofList ((s (h2Aux hb1 (Sp r))).take (D - b)) =
          Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2) + Multiset.ofList (expMid (h := h) hb1 highBatch p) := by
        intro r; rw [hSp_bot_mid r]; exact Multiset.coe_add _ _
      simp_rw [hSp_ms, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hSp_tgt : SpSet.sum (fun i => Multiset.ofList ((sTgt (h2Aux hb1 i)).take (D - b))) =
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2)) +
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (lowMid r)) := by
      have hsum_r : SpSet.sum (fun i => Multiset.ofList ((sTgt (h2Aux hb1 i)).take (D - b))) =
          Finset.univ.sum (fun r : Fin h => Multiset.ofList ((sTgt (h2Aux hb1 (Sp r))).take (D - b))) := by
        refine Finset.sum_nbij' (fun i => (auxPairEquiv hb1 hh2 i).2) Sp ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r _; simp [SpSet, Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2]; exact Equiv.symm_apply_apply _ i
        · intro r _; simp [Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2, Equiv.symm_apply_apply]
      rw [hsum_r]
      have hSp_ms : ∀ r : Fin h, Multiset.ofList ((sTgt (h2Aux hb1 (Sp r))).take (D - b)) =
          Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2) + Multiset.ofList (lowMid r) := by
        intro r
        have hval : (sTgt (h2Aux hb1 (Sp r))).take (D - b) = (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r := by
          rw [hsTgt_aux_val (Sp r), List.take_left' (hsTgt_take_len (Sp r))]; simp [Sp]
        rw [hval]; exact Multiset.coe_add _ _
      simp_rw [hSp_ms, Finset.sum_add_distrib]
    change SpSet.sum _ + _ + _ = SpSet.sum _ + _ + _
    rw [hSp_s, hSp_tgt]; abel
  let len6 : Fin (z + 1) → ℕ := fun idx =>
    if idx = h2Aux hb1 (Sp jLast) then D
    else if idx = h2Aux hb1 (Sp ⟨u, by omega⟩) then b * b + b
    else if ∃ i : Fin d, lowGrp i = ⟨h - 1, by omega⟩ ∧ idx = h2Aux hb1 i then b
    else 0
  have hlen6_le : ∀ idx, len6 idx ≤ D := by intro idx; dsimp [len6]; split_ifs <;> omega
  have hbot6 : ∀ idx, idx ≠ H → (s6 idx).take (D - len6 idx) = (sTgt idx).take (D - len6 idx) := by
    intro idx hne
    by_cases h1 : idx = h2Aux hb1 (Sp jLast)
    · simp [len6, h1]
    · by_cases h2 : idx = h2Aux hb1 (Sp ⟨u, by omega⟩)
      · dsimp only [len6]; rw [if_neg h1, if_pos h2]
        have hsub : D - (b * b + b) = u * b := by omega
        rw [h2, hsub, hs6_Sp_u]
        have hnot_lt : ¬ ((h2Aux hb1 (Sp ⟨u, by omega⟩)).val < b * b) := by dsimp [h2Aux]; omega
        have hi_eq : (⟨(h2Aux hb1 (Sp ⟨u, by omega⟩)).val - b * b, by omega⟩ : Fin d) = Sp ⟨u, by omega⟩ := by ext; dsimp [h2Aux]; omega
        have hsTgt_u : sTgt (h2Aux hb1 (Sp ⟨u, by omega⟩)) =
            specBot hb1 hh2 ++ (lowMid ⟨u, by omega⟩ ++ List.replicate b (evColor p (newTopAssign (Sp ⟨u, by omega⟩)))) := by
          dsimp [sTgt]; simp only [hH_ne_aux _, ↓reduceIte, hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply, lt_irrefl, List.append_assoc]
        rw [hsTgt_u]
        have hsp_len : (specBot hb1 hh2).length = u * b := specBot_length hb1 hh2
        rw [← hsp_len, List.take_left]
      · by_cases h3 : ∃ i : Fin d, lowGrp i = ⟨h - 1, by omega⟩ ∧ idx = h2Aux hb1 i
        · dsimp only [len6]; rw [if_neg h1, if_neg h2, if_pos h3]
          obtain ⟨i, hlg, rfl⟩ := h3
          have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
          have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
          by_cases hp1 : (auxPairEquiv hb1 hh2 i).1 = p
          · let r := (auxPairEquiv hb1 hh2 i).2
            have hi_Sp : i = Sp r := by dsimp [Sp, r]; rw [← hp1]; exact (Equiv.symm_apply_apply _ i).symm
            have hr_ne_L : r ≠ jLast := fun heq => h1 (by rw [← heq]; exact congrArg (h2Aux hb1) hi_Sp)
            have hr_ne_u : r ≠ ⟨u, by omega⟩ := fun heq => h2 (by rw [← heq]; exact congrArg (h2Aux hb1) hi_Sp)
            have hr_lt : r.val < h - 2 := by
              have h1' : r.val ≠ h - 2 := fun h0 => hr_ne_L (by ext; exact h0)
              have h2' : r.val ≠ u := fun h0 => hr_ne_u (by ext; exact h0)
              omega
            rw [hi_Sp, hs6_Sp_lt r hr_lt]
            have hnot_lt' : ¬ ((h2Aux hb1 (Sp r)).val < b * b) := by dsimp [h2Aux]; omega
            have hi_eq' : (⟨(h2Aux hb1 (Sp r)).val - b * b, by omega⟩ : Fin d) = Sp r := by ext; dsimp [h2Aux]; omega
            have hsTgt_r : sTgt (h2Aux hb1 (Sp r)) = (expBot hb1 r ++ lowMid r) ++ List.replicate b (evColor p (newTopAssign (Sp r))) := by
              dsimp [sTgt]; simp only [hH_ne_aux _, ↓reduceIte, hnot_lt', ↓reduceDIte, hi_eq', Sp, Equiv.apply_symm_apply, show r.val < u by omega, ↓reduceIte]
            have hlen_bm : (expBot hb1 r ++ lowMid r).length = D - b := by rw [List.length_append, expBot_length, hlowMid_len]; omega
            rw [hsTgt_r, ← hlen_bm, List.take_left]
          · have hne_all : ∀ r : Fin h, i ≠ Sp r := fun r hr => hp1 (by rw [hr]; simp [Sp])
            rw [hs6_last_nonSp i hlg hne_all]
            have hsTgt_i : sTgt (h2Aux hb1 i) = (s (h2Aux hb1 i)).take (D - b) ++ List.replicate b (evColor p (newTopAssign i)) := by
              dsimp only [sTgt]; rw [if_neg (hH_ne_aux i), dif_neg hnot_lt, hi_eq, if_neg hp1]
            have hlen_tk : ((s (h2Aux hb1 i)).take (D - b)).length = D - b := by rw [List.length_take, hfull _ (hH_ne_aux i)]; omega
            rw [hsTgt_i, List.take_left' hlen_tk]
        · dsimp only [len6]; rw [if_neg h1, if_neg h2, if_neg h3, Nat.sub_zero]
          have hs6_eq : s6 idx = sTgt idx := by
            by_cases hlt : idx.val < b * b
            · have heq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
              rw [← heq, hs6_core ⟨idx.val, hlt⟩ (heq.symm ▸ hne), heq]
              dsimp only [sTgt]; rw [if_neg hne, dif_pos hlt]
            · let i : Fin d := ⟨idx.val - b * b, by omega⟩
              have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
              have hlg_ne : lowGrp i ≠ ⟨h - 1, by omega⟩ := fun hlg => h3 ⟨i, hlg, heq.symm⟩
              have hp1 : (auxPairEquiv hb1 hh2 i).1 ≠ p := fun hp0 =>
                hlg_ne (by
                  have hi_Sp : i = Sp (auxPairEquiv hb1 hh2 i).2 := by dsimp [Sp]; rw [← hp0]; exact (Equiv.symm_apply_apply _ i).symm
                  rw [hi_Sp]; exact hSp_in_last _)
              rw [← heq, hs6_nonlast i hlg_ne]
              have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
              have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
              dsimp only [sTgt]; rw [if_neg (hH_ne_aux i), dif_neg hnot_lt, hi_eq, if_neg hp1]
          rw [hs6_eq]
  have hV6 : (Finset.univ.erase H).sum len6 ≤ 4 * b * b := by
    let lastFin := Finset.univ.filter (fun i : Fin d => lowGrp i = ⟨h - 1, by omega⟩)
    let S_last := lastFin.image (h2Aux (h := h) hb1)
    have hcard_S : S_last.card = b := by
      rw [Finset.card_image_of_injective _ (h2Aux_inj hb1)]; exact hlowGrp_fib ⟨h - 1, by omega⟩
    have hpt : ∀ idx, len6 idx ≤
        (if idx = h2Aux hb1 (Sp jLast) then D else 0) +
        (if idx = h2Aux hb1 (Sp ⟨u, by omega⟩) then b * b + b else 0) +
        (if idx ∈ S_last then b else 0) := by
      intro idx; dsimp only [len6]
      by_cases h1 : idx = h2Aux hb1 (Sp jLast)
      · rw [if_pos h1, if_pos h1]; omega
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : idx = h2Aux hb1 (Sp ⟨u, by omega⟩)
        · rw [if_pos h2, if_pos h2]; omega
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : ∃ i : Fin d, lowGrp i = ⟨h - 1, by omega⟩ ∧ idx = h2Aux hb1 i
          · rw [if_pos h3]
            obtain ⟨i, hlg, rfl⟩ := h3
            have hm : h2Aux (h := h) hb1 i ∈ S_last := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlg⟩, rfl⟩
            rw [if_pos hm]; omega
          · rw [if_neg h3]; omega
    calc (Finset.univ.erase H).sum len6
        ≤ Finset.univ.sum len6 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Finset.univ.sum (fun idx =>
            (if idx = h2Aux hb1 (Sp jLast) then D else 0) +
            (if idx = h2Aux hb1 (Sp ⟨u, by omega⟩) then b * b + b else 0) +
            (if idx ∈ S_last then b else 0)) := Finset.sum_le_sum (fun idx _ => hpt idx)
      _ = D + (b * b + b) + S_last.card * b := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      _ = D + (b * b + b) + b * b := by rw [hcard_S]
      _ ≤ 4 * b * b := by
            have h1 : (h + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
            have h2 : (h + 1) * b = h * b + b := by ring
            linarith only [hD_eq, h1, h2]
  have hroom6 : 5 * (4 * b * b / D + 1) + 3 ≤ z := by
    have hdiv : 4 * b * b / D ≤ 4 :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have h28 : 29 ≤ b * b := by nlinarith only [hb]
    omega
  have hr6_clean := top_slice_perm_of_global hs6_H hsTgt_H hs6_full hsTgt_full hs6_glob
    len6 hlen6_le hbot6 (4 * b * b) hV6 hroom6
  refine ⟨sTgt, newTopAssign, ?_, hsTgt_H, hsTgt_full, ?_, ?_, ?_, ?_, hnew_card, hnew_inj⟩
  · have htot := reachLe_trans hr_to_s6 hr6_clean
    refine reachLe_mono ?_ htot
    have hdiv : 4 * b * b / D ≤ 4 :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have h5D : D ≤ 2 * b * b := by
      have : h * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      have : 2 * b * b = b * b + b * b := by ring
      omega
    have hbl1 : 1 ≤ bitLen D := by unfold bitLen; omega
    have hmain : (h - 2) * (2 * b * b) + b * b = (2 * h - 3) * b * b := by
      have hh2' : (h - 2) + 2 = h := by omega
      have h2h3 : (2 * h - 3) + 3 = 2 * h := by omega
      nlinarith only [hh2', h2h3]
    have hts : 300 * (4 * b * b / D + 1) * D * bitLen D ≤ 3000 * b * b * bitLen D := by
      have h1 : 300 * (4 * b * b / D + 1) * D ≤ 3000 * b * b := by
        have h5 : 4 * b * b / D + 1 ≤ 5 := by omega
        calc 300 * (4 * b * b / D + 1) * D
            = 300 * ((4 * b * b / D + 1) * D) := Nat.mul_assoc _ _ _
          _ ≤ 300 * (5 * (2 * b * b)) := Nat.mul_le_mul_left 300 (Nat.mul_le_mul h5 h5D)
          _ = 3000 * b * b := by ring
      exact Nat.mul_le_mul_right (bitLen D) h1
    have hextra : b * b + h * b + u * b + D ≤ 1000 * b * b * bitLen D := by
      have h1 : h * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      have h2 : u * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      have h3 : b * b + h * b + u * b + D ≤ 5 * (b * b) := by omega
      have h4 : 5 * (b * b) ≤ 1000 * b * b * bitLen D := by
        calc 5 * (b * b)
            ≤ 1000 * (b * b) := Nat.mul_le_mul_right (b * b) (by decide)
          _ = 1000 * b * b * 1 := by ring
          _ ≤ 1000 * b * b * bitLen D := Nat.mul_le_mul_left (1000 * b * b) hbl1
      exact le_trans h3 h4
    have h4k : 3000 * b * b * bitLen D + 1000 * b * b * bitLen D = 4000 * b * b * bitLen D := by ring
    change b * b + h * b + (h - 2) * (2 * b * b) + b * b + u * b + D +
        300 * (4 * b * b / D + 1) * D * bitLen D ≤ (2 * h - 3) * b * b + 4000 * b * b * bitLen D
    linarith only [hmain, hts, hextra, h4k]
  · intro j hj
    have hjlt : (h2Core (h := h) hb1 j).val < b * b := j.isLt
    dsimp only [sTgt]; rw [if_neg hj, dif_pos hjlt]
  · intro i hi
    have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
    have hsTgt_i : sTgt (h2Aux hb1 i) = (s (h2Aux hb1 i)).take (D - b) ++ List.replicate b (evColor p (newTopAssign i)) := by
      dsimp [sTgt]; simp only [hH_ne_aux i, ↓reduceIte, hnot_lt, ↓reduceDIte, hi_eq, hi, ↓reduceIte]
    have hlen_tk : ((s (h2Aux hb1 i)).take (D - b)).length = D - b := by rw [List.length_take, hfull _ (hH_ne_aux i)]; omega
    rw [hsTgt_i, List.take_left' hlen_tk]
  · intro r
    dsimp only
    have hnot_lt : ¬ ((h2Aux hb1 (Sp r)).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 (Sp r)).val - b * b, by omega⟩ : Fin d) = Sp r := by ext; dsimp [h2Aux]; omega
    have hsTgt_r : sTgt (h2Aux hb1 (Sp r)) =
        ((if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r) ++ List.replicate b (evColor p (newTopAssign (Sp r))) := by
      dsimp [sTgt]; simp only [hH_ne_aux _, ↓reduceIte, hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply, ↓reduceIte]
    have hlen_bm : ((if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r).length = D - b := by
      rw [List.length_append, hlowMid_len]; split_ifs <;> simp [expBot_length, specBot_length] <;> omega
    rw [hsTgt_r]; conv_lhs => rw [← hlen_bm, List.take_left]
  · intro i
    have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
    dsimp [sTgt]; simp only [hH_ne_aux i, ↓reduceIte, hnot_lt, ↓reduceDIte, hi_eq]
    by_cases hp1 : (auxPairEquiv hb1 hh2 i).1 = p
    · simp only [hp1, ↓reduceIte]
      by_cases hr : (auxPairEquiv hb1 hh2 i).2.val < u
      · simp only [hr, ↓reduceIte]
        have hlen : (expBot hb1 (auxPairEquiv hb1 hh2 i).2 ++ lowMid (auxPairEquiv hb1 hh2 i).2).length = D - b := by
          rw [List.length_append, expBot_length, hlowMid_len]; omega
        rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
      · simp only [hr, ↓reduceIte]
        have hlen : (specBot hb1 hh2 ++ lowMid (auxPairEquiv hb1 hh2 i).2).length = D - b := by
          rw [List.length_append, specBot_length, hlowMid_len]; omega
        rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
    · simp only [hp1, ↓reduceIte]
      have hlen : ((s (h2Aux hb1 i)).take (D - b)).length = D - b := by rw [List.length_take, hfull _ (hH_ne_aux i)]; omega
      rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]

-- ============================================================================
-- Section 6b: Batch 0 setup and full event simulation (phase45_simulate)
-- ============================================================================

-- Helper: sort Fin m by an injective key τ : Fin m → ℕ into an Equiv Fin m ≃ Fin m!
lemma exists_sorted_equiv {m : ℕ} (τ : Fin m → ℕ) (hinj : Function.Injective τ) :
    ∃ ev : Fin m ≃ Fin m, ∀ k1 k2 : Fin m, k1 < k2 → τ (ev k1) < τ (ev k2) := by
  let sorted : List (Fin m) := (List.finRange m).mergeSort (fun a c => decide (τ a ≤ τ c))
  have hperm : sorted.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hlen : sorted.length = m := by rw [hperm.length_eq, List.length_finRange]
  have hnod : sorted.Nodup := (hperm.nodup_iff).mpr (List.nodup_finRange m)
  have hpw : sorted.Pairwise (fun a c => τ a ≤ τ c) := by
    have h1 := List.pairwise_mergeSort (le := fun a c : Fin m => decide (τ a ≤ τ c))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by simp; exact le_total (τ a) (τ b))
      (List.finRange m)
    exact List.Pairwise.imp (fun {a c} h => by simpa using h) h1
  let fwd : Fin m → Fin m := fun k => sorted[k.val]'(by rw [hlen]; exact k.isLt)
  have hfwd_inj : Function.Injective fwd := by
    intro k1 k2 heq
    have hval := (List.Nodup.getElem_inj_iff hnod).mp heq
    exact Fin.ext hval
  let ev : Fin m ≃ Fin m := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, rfl⟩)
  refine ⟨ev, ?_⟩
  intro k1 k2 hlt
  have hle : τ (ev k1) ≤ τ (ev k2) := by
    have := List.pairwise_iff_getElem.mp hpw k1.val k2.val (by rw [hlen]; exact k1.isLt) (by rw [hlen]; exact k2.isLt) hlt
    exact this
  have hne : τ (ev k1) ≠ τ (ev k2) := fun heq => (ne_of_lt hlt) (ev.injective (hinj heq))
  omega

-- Helper: Batch 0 setup + Event (0,0) (split out from phase45_simulate for fast checking)!
lemma phase45_batch0_setup {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (highBatch : Fin (b * b) → Fin b)
    (hcard : ∀ p : Fin b, (highGroupSeq (h := h) (by omega) highBatch p).length = b)
    (evColor : Fin b → Fin b → Fin (b * b - 1 + h * b + 1))
    (hev_perm : ∀ p : Fin b, ((List.finRange b).map (evColor p)).Perm (highGroupSeq (h := h) (by omega) highBatch p)) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let u := h - 1
    let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv (by omega) hh2).symm (p, r)
    ∃ (sEv0 : Config z) (topAssign0 : Fin d → Fin b),
      ReachLe z (300 * (b * b * b / D + 1) * D * bitLen D + d) (sec3Config (by omega) hh2 highBatch) sEv0 ∧
      sEv0 (h2Core (by omega) ⟨0, Nat.mul_pos (by omega) (by omega)⟩) = List.replicate d (evColor ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ j : Fin (b * b), j ≠ ⟨0, Nat.mul_pos (by omega) (by omega)⟩ → sEv0 (h2Core (by omega) j) = List.finRange D) ∧
      (∀ q' : Fin b, (Finset.univ.filter (fun i : Fin d => topAssign0 i = q')).card = h) ∧
      (∀ r1 r2 : Fin h, topAssign0 (Sp ⟨1, by omega⟩ r1) = topAssign0 (Sp ⟨1, by omega⟩ r2) → r1 = r2) ∧
      (∀ i : Fin d, topAssign0 i = ⟨0, by omega⟩ → (sEv0 (h2Aux (by omega) i)).length = D - b) ∧
      (∀ i : Fin d, topAssign0 i ≠ ⟨0, by omega⟩ → (sEv0 (h2Aux (by omega) i)).length = D) ∧
      (∀ i : Fin d, 0 < (topAssign0 i).val →
        (sEv0 (h2Aux (by omega) i)).drop (D - b) = List.replicate b (evColor ⟨0, by omega⟩ (topAssign0 i))) ∧
      (∀ p' : Fin b, 0 < p'.val → ∀ r : Fin h,
        (sEv0 (h2Aux (by omega) (Sp p' r))).take (D - b) =
          (if r.val < u then expBot (by omega) r else specBot (by omega) hh2) ++ expMid (by omega) highBatch p') ∧
      (∀ r : Fin u, (sEv0 (h2Aux (by omega) (Sp ⟨0, by omega⟩ ⟨r.val, by omega⟩))).take (u * b) =
        expBot (by omega) ⟨r.val, by omega⟩) := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hy1 : y + 1 = b * b := by dsimp [y]; omega
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb' : (h - 1) * b + b = h * b := by
    have hh1 : h = (h - 1) + 1 := by omega
    conv_rhs => rw [hh1]; ring
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  -- ==========================================================================
  -- Step 4.1: Batch 0 setup via ONE top_slice_perm_of_global!
  -- ==========================================================================
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let next1Srcs : Finset (Fin d) := Finset.univ.image (Sp ⟨1, by omega⟩)
  have hnext1_card : next1Srcs.card ≤ b :=
    Finset.card_image_le.trans (by simp; omega)
  -- Partition Fin d into h groups of b via (auxPairEquiv i).2 (just to call exists_batch_assign!)
  have hfib_r : ∀ r : Fin h, (Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).2 = r)).card = b := by
    intro r
    have himg : (Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).2 = r)) =
        Finset.univ.image (fun p : Fin b => Sp p r) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr; refine ⟨(auxPairEquiv hb1 hh2 i).1, ?_⟩
        dsimp [Sp]; rw [← hr]; exact Equiv.symm_apply_apply _ i
      · rintro ⟨p, rfl⟩; simp [Sp]
    rw [himg, Finset.card_image_of_injective _ (fun p1 p2 heq => by
      have := congrArg (fun x => (auxPairEquiv hb1 hh2 x).1) heq; simpa [Sp] using this)]
    simp
  obtain ⟨topAssign0, _, htop0_card, htop0_inj⟩ :=
    exists_batch_assign hb1 (by omega) (by omega) (fun i => (auxPairEquiv hb1 hh2 i).2) hfib_r next1Srcs hnext1_card
  let stashMid : List (Fin (z + 1)) := (List.finRange b).flatMap (fun _ => expTop hb1 hh2)
  have hstash_len : stashMid.length = b * b := by
    unfold stashMid; rw [List.length_flatMap]
    have : (List.finRange b).map (fun _ => (expTop hb1 hh2).length) = (List.finRange b).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => lowGroup_length hb1 _)
    rw [this]; simp
  let sB0 : Config z := fun idx =>
    if hlt : idx.val < b * b then
      if idx.val = 0 then [] else List.finRange D
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      let topB := List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 i))
      if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then
        let r := (auxPairEquiv hb1 hh2 i).2
        (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ stashMid ++ topB
      else
        (sec3Aux hb1 hh2 highBatch i).take (D - b) ++ topB
  -- Transition sec3Config -> sB0 via top_slice_perm_of_global (volume <= 2*h*b^2 <= b^3)!
  have hs3_e : sec3Config hb1 hh2 highBatch 0 = [] := by
    have : (0 : Fin (z + 1)) = h2Core hb1 ⟨0, hb2⟩ := by ext; rfl
    rw [this]; exact sec3Config_core0 hb1 hh2 highBatch
  have hsB0_e : sB0 0 = [] := by simp [sB0, show 0 < b * b by omega]
  have hs3_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sec3Config hb1 hh2 highBatch idx).length = D := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · have hj0 : (⟨idx.val, hlt⟩ : Fin (b * b)).val ≠ 0 := fun h0 => hne (by ext; dsimp at h0; exact h0)
      have heq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
      rw [← heq, sec3Config_core hb1 hh2 highBatch _ hj0, List.length_finRange]
    · let ii : Fin d := ⟨idx.val - b * b, by omega⟩
      have heq : h2Aux (h := h) hb1 ii = idx := by ext; dsimp [h2Aux, ii]; omega
      rw [← heq, sec3Config_aux]; unfold sec3Aux
      simp only [List.length_append, expMid_length hb1 highBatch _ (hcard _), expTop, lowGroup_length]
      split_ifs <;> simp [expBot_length, specBot_length] <;> omega
  have hsB0_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sB0 idx).length = D := by
    intro idx hne
    dsimp [sB0]
    split_ifs with hlt h0 hp0 hr0
    · exfalso; exact hne (by ext; exact h0)
    · simp
    · simp only [List.length_append, expBot_length, hstash_len, List.length_replicate]; omega
    · simp only [List.length_append, specBot_length, hstash_len, List.length_replicate]; omega
    · rw [List.length_append, List.length_take, List.length_replicate]
      have hlen_a : (sec3Aux hb1 hh2 highBatch ⟨idx.val - b * b, by omega⟩).length = D := by
        rw [← sec3Config_aux hb1 hh2 highBatch]
        exact hs3_full (h2Aux hb1 ⟨idx.val - b * b, by omega⟩) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
      rw [hlen_a]; omega
  -- Global multiset of sec3Config = global multiset of sB0!
  have hsB0_glob : Finset.univ.sum (fun idx => Multiset.ofList (sec3Config hb1 hh2 highBatch idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (sB0 idx)) := by
    have hsplit_univ : ∀ (f : Fin (z + 1) → Multiset (Fin (z + 1))),
        Finset.univ.sum f =
          Finset.univ.sum (fun j : Fin (b * b) => f (h2Core hb1 j)) +
          Finset.univ.sum (fun i : Fin d => f (h2Aux hb1 i)) := by
      intro f
      have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb1)) (Finset.univ.image (h2Aux (h := h) hb1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
        exact h2Core_ne_aux hb1 j i hi.symm
      have hunion : Finset.univ.image (h2Core (h := h) hb1) ∪ Finset.univ.image (h2Aux (h := h) hb1) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x.val < b * b
        · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
        · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ c _ h => h2Core_inj hb1 h),
        Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
    rw [hsplit_univ, hsplit_univ]
    have hcore_eq : Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sec3Config hb1 hh2 highBatch (h2Core hb1 j))) =
        Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (sB0 (h2Core hb1 j))) := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hb2⟩ := by ext; exact hj
        subst hj0; rw [sec3Config_core0]; dsimp only [sB0, h2Core]; rw [dif_pos (show 0 < b * b by omega), if_pos rfl]
      · rw [sec3Config_core hb1 hh2 highBatch j hj]; dsimp only [sB0, h2Core]; rw [dif_pos j.isLt, if_neg hj]
    rw [hcore_eq]; congr 1
    -- Aux: split each aux i into take (D - b) + drop (D - b)
    have haux_sp : ∀ (cfg : Config z),
        Finset.univ.sum (fun i : Fin d => Multiset.ofList (cfg (h2Aux hb1 i))) =
          Finset.univ.sum (fun i : Fin d => Multiset.ofList ((cfg (h2Aux hb1 i)).take (D - b))) +
          Finset.univ.sum (fun i : Fin d => Multiset.ofList ((cfg (h2Aux hb1 i)).drop (D - b))) := by
      intro cfg; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; exact (congrArg Multiset.ofList (List.take_append_drop (D - b) (cfg (h2Aux hb1 i))).symm).trans (Multiset.coe_add _ _)
    rw [haux_sp, haux_sp]
    -- Show: sec3Config aux tops sum = d • expTop = h • stashMid,
    --       sB0 aux tops sum = h • expMid 0,
    --       and take (D - b) differ ONLY on Sp 0 r (expMid 0 -> stashMid)!
    have hs3_aux_take : ∀ i : Fin d, (sec3Aux hb1 hh2 highBatch i).take (D - b) =
        (if i.val < u * b then expBot hb1 ⟨rOf b h i.val, rOf_lt hh2 i.val⟩ else specBot hb1 hh2) ++
          expMid hb1 highBatch ⟨pOf b h i.val, pOf_lt hb1 i.val⟩ := by
      intro i; unfold sec3Aux
      have hlen_bm : ((if i.val < u * b then expBot hb1 ⟨rOf b h i.val, rOf_lt hh2 i.val⟩ else specBot hb1 hh2) ++
          expMid hb1 highBatch ⟨pOf b h i.val, pOf_lt hb1 i.val⟩).length = D - b := by
        rw [List.length_append, expMid_length hb1 highBatch _ (hcard _)]
        split_ifs <;> simp [expBot_length, specBot_length] <;> omega
      exact List.take_left' hlen_bm
    have hs3_aux_drop : ∀ i : Fin d, (sec3Aux hb1 hh2 highBatch i).drop (D - b) = expTop hb1 hh2 := by
      intro i; unfold sec3Aux
      have hlen_bm : ((if i.val < u * b then expBot hb1 ⟨rOf b h i.val, rOf_lt hh2 i.val⟩ else specBot hb1 hh2) ++
          expMid hb1 highBatch ⟨pOf b h i.val, pOf_lt hb1 i.val⟩).length = D - b := by
        rw [List.length_append, expMid_length hb1 highBatch _ (hcard _)]
        split_ifs <;> simp [expBot_length, specBot_length] <;> omega
      rw [List.drop_append, hlen_bm, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen_bm), List.nil_append]
    have hs3_top : Finset.univ.sum (fun i : Fin d => Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 i)).drop (D - b))) =
        h • Multiset.ofList stashMid := by
      simp_rw [sec3Config_aux, hs3_aux_drop, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hst : Multiset.ofList stashMid = b • Multiset.ofList (expTop hb1 hh2) := by
        unfold stashMid; rw [multiset_flatMap_eq_sum, list_finRange_map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hst, smul_smul]
    have hsB0_aux_val : ∀ i : Fin d, sB0 (h2Aux hb1 i) =
        (if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then
          let r := (auxPairEquiv hb1 hh2 i).2
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ stashMid
        else (sec3Aux hb1 hh2 highBatch i).take (D - b)) ++ List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 i)) := by
      intro i
      have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
      dsimp [sB0]; simp only [hnot_lt, ↓reduceDIte, hi_eq]
      split_ifs <;> simp [List.append_assoc]
    have hsB0_bm_len : ∀ i : Fin d,
        ((if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then
          let r := (auxPairEquiv hb1 hh2 i).2
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ stashMid
        else (sec3Aux hb1 hh2 highBatch i).take (D - b))).length = D - b := by
      intro i
      by_cases hp0 : (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩
      · simp only [hp0, ↓reduceIte]
        by_cases hr0 : (auxPairEquiv hb1 hh2 i).2.val < u
        · simp only [hr0, ↓reduceIte, List.length_append, expBot_length, hstash_len]; omega
        · simp only [hr0, ↓reduceIte, List.length_append, specBot_length, hstash_len]; omega
      · simp only [hp0, ↓reduceIte, List.length_take]
        have : (sec3Aux hb1 hh2 highBatch i).length = D := by
          rw [← sec3Config_aux hb1 hh2 highBatch]
          exact hs3_full (h2Aux hb1 i) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
        rw [this]; omega
    have hsB0_top : Finset.univ.sum (fun i : Fin d => Multiset.ofList ((sB0 (h2Aux hb1 i)).drop (D - b))) =
        h • Multiset.ofList (expMid hb1 highBatch ⟨0, hb1⟩) := by
      have hdrop : ∀ i : Fin d, (sB0 (h2Aux hb1 i)).drop (D - b) = List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 i)) := by
        intro i; rw [hsB0_aux_val i, List.drop_append, hsB0_bm_len i, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (le_of_eq (hsB0_bm_len i)), List.nil_append]
      simp_rw [hdrop]
      rw [← Finset.sum_fiberwise_of_maps_to (g := topAssign0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have h1 : Finset.univ.sum (fun q : Fin b =>
          (Finset.univ.filter (fun i : Fin d => topAssign0 i = q)).sum
            (fun i => Multiset.ofList (List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 i))))) =
          h • Finset.univ.sum (fun q : Fin b => Multiset.ofList (List.replicate b (evColor ⟨0, hb1⟩ q))) := by
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, htop0_card q]
      rw [h1]; congr 1
      have hrep_ms : ∀ (L : List (Fin (z + 1))) (m : ℕ),
          Multiset.ofList (L.flatMap (fun c => List.replicate m c)) = m • Multiset.ofList L := by
        intro L m; induction L with
        | nil => simp
        | cons a tl ihtl =>
          rw [List.flatMap_cons]
          have h1 : Multiset.ofList (List.replicate m a ++ tl.flatMap (fun c => List.replicate m c)) =
              Multiset.ofList (List.replicate m a) + Multiset.ofList (tl.flatMap (fun c => List.replicate m c)) := Multiset.coe_add _ _
          have h2 : Multiset.ofList (a :: tl) = ({a} : Multiset (Fin (z + 1))) + Multiset.ofList tl := rfl
          rw [h1, ihtl, h2, smul_add]
          congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
      rw [expMid, hrep_ms, ← Multiset.coe_eq_coe.mpr (hev_perm ⟨0, hb1⟩)]
      have hsing : ∀ (L : List (Fin b)),
          (L.map (fun q => Multiset.ofList (List.replicate b (evColor ⟨0, hb1⟩ q)))).sum =
          b • Multiset.ofList (L.map (evColor ⟨0, hb1⟩)) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.sum_cons, ihtl]
          rw [show Multiset.ofList (evColor ⟨0, hb1⟩ a :: tl.map (evColor ⟨0, hb1⟩)) = ({evColor ⟨0, hb1⟩ a} : Multiset (Fin (z + 1))) + Multiset.ofList (tl.map (evColor ⟨0, hb1⟩)) from rfl, smul_add]
          congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
      rw [← list_finRange_map_sum, hsing]
    rw [hs3_top, hsB0_top]
    let Sp0Set := Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩)]
    have hnonSp0 : (Finset.univ.filter (fun i : Fin d => ¬ (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩)).sum
        (fun i => Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 i)).take (D - b))) =
        (Finset.univ.filter (fun i : Fin d => ¬ (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩)).sum
        (fun i => Multiset.ofList ((sB0 (h2Aux hb1 i)).take (D - b))) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      rw [sec3Config_aux, hsB0_aux_val i, List.take_left' (hsB0_bm_len i)]; simp [hne]
    rw [hnonSp0]
    have hSp0_s3 : Sp0Set.sum (fun i => Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 i)).take (D - b))) =
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2)) +
        h • Multiset.ofList (expMid hb1 highBatch ⟨0, hb1⟩) := by
      have hbij : Sp0Set.sum (fun i => Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 i)).take (D - b))) =
          Finset.univ.sum (fun r : Fin h => Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b))) := by
        refine Finset.sum_nbij' (fun i => (auxPairEquiv hb1 hh2 i).2) (Sp ⟨0, hb1⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r _; simp [Sp0Set, Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2]; exact Equiv.symm_apply_apply _ i
        · intro r _; simp [Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2, Equiv.symm_apply_apply]
      rw [hbij]
      have hval : ∀ r : Fin h, (sec3Config hb1 hh2 highBatch (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b) =
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ expMid hb1 highBatch ⟨0, hb1⟩ := by
        intro r; rw [sec3Config_aux, hs3_aux_take]
        have hp_eq : (⟨pOf b h (Sp ⟨0, hb1⟩ r).val, pOf_lt hb1 _⟩ : Fin b) = ⟨0, hb1⟩ := by
          have := congrArg Prod.fst (Equiv.apply_symm_apply (auxPairEquiv hb1 hh2) (⟨0, hb1⟩, r))
          exact this
        have hr_eq : (⟨rOf b h (Sp ⟨0, hb1⟩ r).val, rOf_lt hh2 _⟩ : Fin h) = r := by
          have := congrArg Prod.snd (Equiv.apply_symm_apply (auxPairEquiv hb1 hh2) (⟨0, hb1⟩, r))
          exact this
        have hiff : (Sp ⟨0, hb1⟩ r).val < u * b ↔ r.val < u := by
          have hr_v : rOf b h (Sp ⟨0, hb1⟩ r).val = r.val := congrArg Fin.val hr_eq
          rw [← hr_v]; dsimp only [rOf]; split_ifs with hlt
          · exact ⟨fun _ => Nat.mod_lt _ (by omega), fun _ => hlt⟩
          · exact ⟨fun h1 => absurd h1 hlt, fun h1 => by omega⟩
        simp [hp_eq, hr_eq, hiff]
      have hval_ms : ∀ r : Fin h, Multiset.ofList ((sec3Config hb1 hh2 highBatch (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b)) =
          Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2) + Multiset.ofList (expMid hb1 highBatch ⟨0, hb1⟩) := by
        intro r; rw [hval r]; exact Multiset.coe_add _ _
      simp_rw [hval_ms, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hSp0_sB0 : Sp0Set.sum (fun i => Multiset.ofList ((sB0 (h2Aux hb1 i)).take (D - b))) =
        Finset.univ.sum (fun r : Fin h => Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2)) +
        h • Multiset.ofList stashMid := by
      have hbij : Sp0Set.sum (fun i => Multiset.ofList ((sB0 (h2Aux hb1 i)).take (D - b))) =
          Finset.univ.sum (fun r : Fin h => Multiset.ofList ((sB0 (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b))) := by
        refine Finset.sum_nbij' (fun i => (auxPairEquiv hb1 hh2 i).2) (Sp ⟨0, hb1⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r _; simp [Sp0Set, Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2]; exact Equiv.symm_apply_apply _ i
        · intro r _; simp [Sp]
        · intro i hi; dsimp [Sp]; rw [← (Finset.mem_filter.mp hi).2, Equiv.symm_apply_apply]
      rw [hbij]
      have hval : ∀ r : Fin h, (sB0 (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b) =
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ stashMid := by
        intro r
        rw [hsB0_aux_val (Sp ⟨0, hb1⟩ r), List.take_left' (hsB0_bm_len _)]; simp [Sp]
      have hval_ms : ∀ r : Fin h, Multiset.ofList ((sB0 (h2Aux hb1 (Sp ⟨0, hb1⟩ r))).take (D - b)) =
          Multiset.ofList (if r.val < u then expBot hb1 r else specBot hb1 hh2) + Multiset.ofList stashMid := by
        intro r; rw [hval r]; exact Multiset.coe_add _ _
      simp_rw [hval_ms, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change Sp0Set.sum _ + _ + _ = Sp0Set.sum _ + _ + _
    rw [hSp0_s3, hSp0_sB0]; abel
  -- Call top_slice_perm_of_global for Batch 0 setup!
  let lenB0 : Fin (z + 1) → ℕ := fun idx =>
    if hlt : idx.val < b * b then 0
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then b * b + b else b
  have hlenB0_le : ∀ idx, lenB0 idx ≤ D := by intro idx; dsimp [lenB0]; split_ifs <;> omega
  have hbotB0 : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
      (sec3Config hb1 hh2 highBatch idx).take (D - lenB0 idx) = (sB0 idx).take (D - lenB0 idx) := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · simp only [lenB0, hlt, ↓reduceDIte, Nat.sub_zero]
      have hj0 : idx.val ≠ 0 := fun h0 => hne (by ext; exact h0)
      have heq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
      rw [← heq, sec3Config_core hb1 hh2 highBatch _ hj0]; dsimp only [sB0, h2Core]; rw [dif_pos hlt, if_neg hj0]
    · let i : Fin d := ⟨idx.val - b * b, by omega⟩
      have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
      rw [← heq]
      dsimp [lenB0]
      have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
      simp only [hnot_lt, ↓reduceDIte, hi_eq]
      by_cases hp0 : (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩
      · simp only [hp0, ↓reduceIte]
        have hsub : D - (b * b + b) = u * b := by omega
        rw [hsub, sec3Config_aux]
        have hr_eq : (⟨rOf b h i.val, rOf_lt hh2 i.val⟩ : Fin h) = (auxPairEquiv hb1 hh2 i).2 := rfl
        have hiff : i.val < (h - 1) * b ↔ (auxPairEquiv hb1 hh2 i).2.val < u := by
          rw [← hr_eq]; dsimp only [rOf]; split_ifs with hl
          · exact ⟨fun _ => Nat.mod_lt _ (by omega), fun _ => hl⟩
          · exact ⟨fun h1 => absurd h1 hl, fun h1 => by omega⟩
        unfold sec3Aux; dsimp only [sB0]; rw [dif_neg hnot_lt, hi_eq, if_pos hp0]
        simp only [hr_eq, hiff, List.append_assoc]
        by_cases hr : (auxPairEquiv hb1 hh2 i).2.val < u
        · rw [if_pos hr, List.take_left' (expBot_length hb1 _), List.take_left' (expBot_length hb1 _)]
        · rw [if_neg hr, List.take_left' (specBot_length hb1 hh2), List.take_left' (specBot_length hb1 hh2)]
      · simp only [hp0, ↓reduceIte, sec3Config_aux]
        dsimp [sB0]; simp only [hnot_lt, ↓reduceDIte, hi_eq, hp0, ↓reduceIte]
        have hlen_tk : ((sec3Aux hb1 hh2 highBatch i).take (D - b)).length = D - b := by
          rw [List.length_take]
          have : (sec3Aux hb1 hh2 highBatch i).length = D := by
            rw [← sec3Config_aux hb1 hh2 highBatch]
            exact hs3_full (h2Aux hb1 i) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
          rw [this]; omega
        rw [List.take_left' hlen_tk]
  have hVB0 : (Finset.univ.erase (0 : Fin (z + 1))).sum lenB0 ≤ b * b * b := by
    let auxImg := Finset.univ.image (h2Aux (h := h) hb1)
    have hsum_eq : (Finset.univ.erase (0 : Fin (z + 1))).sum lenB0 = auxImg.sum lenB0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (z + 1))) (fun idx => ¬ idx.val < b * b)]
      have h0 : ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ ¬ idx.val < b * b)).sum lenB0 = 0 :=
        Finset.sum_eq_zero (fun x hx => by
          have h1 : x.val < b * b := by simpa using (Finset.mem_filter.mp hx).2
          simp [lenB0, h1])
      rw [h0, add_zero]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, auxImg, Finset.mem_image]
      constructor
      · rintro ⟨_, hge⟩; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
      · rintro ⟨i, rfl⟩; refine ⟨by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega, by dsimp [h2Aux]; omega⟩
    rw [hsum_eq, Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
    have hpt : ∀ i : Fin d, lenB0 (h2Aux hb1 i) =
        (if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then b * b else 0) + b := by
      intro i
      have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
      dsimp [lenB0]; simp only [hnot_lt, ↓reduceDIte, hi_eq]; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsp0_card : (Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩)).card = h := by
      have himg : Finset.univ.filter (fun i : Fin d => (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩) =
          Finset.univ.image (Sp ⟨0, hb1⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h1; refine ⟨(auxPairEquiv hb1 hh2 i).2, ?_⟩; dsimp [Sp]; rw [← h1]; exact Equiv.symm_apply_apply _ i
        · rintro ⟨r, rfl⟩; simp [Sp]
      rw [himg, Finset.card_image_of_injective _ (fun r1 r2 heq => by
        have := congrArg (fun x => (auxPairEquiv hb1 hh2 x).2) heq; simpa [Sp] using this)]
      simp
    have h1 : Finset.univ.sum (fun i : Fin d => if (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩ then b * b else 0) = h * (b * b) := by
      rw [← Finset.sum_filter, Finset.sum_const, hsp0_card, smul_eq_mul]
    rw [h1]
    have h2 : h * (b * b) + d * b = 2 * h * (b * b) := by dsimp [d]; ring
    rw [h2]
    have : 2 * h ≤ b := by omega
    calc 2 * h * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right (b * b) this
      _ = b * b * b := by ring
  have hroomB0 : 5 * (b * b * b / D + 1) + 3 ≤ z := by
    have hdiv : b * b * b / D ≤ b :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have h5b : 5 * b + 9 ≤ b * b := by nlinarith only [hb]
    have : 5 * b + 8 ≤ b * b - 1 := by omega
    omega
  have hr_B0 : ReachLe z (300 * (b * b * b / D + 1) * D * bitLen D) (sec3Config hb1 hh2 highBatch) sB0 :=
    top_slice_perm_of_global hs3_e hsB0_e hs3_full hsB0_full hsB0_glob lenB0 hlenB0_le hbotB0 (b * b * b) hVB0 hroomB0
  -- ==========================================================================
  -- Step 4.2: Event (0, 0): fill core 0 with its h holders (d moves)!
  -- ==========================================================================
  let holders0 : List (Fin d) := (Finset.univ.filter (fun i : Fin d => topAssign0 i = ⟨0, hb1⟩)).toList
  have hhold0_nod : holders0.Nodup := Finset.nodup_toList _
  have hhold0_len : holders0.length = h := by dsimp only [holders0, d]; rw [Finset.length_toList]; exact htop0_card ⟨0, hb1⟩
  let srcs0 : List (Fin (z + 1) × List (Fin (z + 1))) :=
    holders0.map (fun i => (h2Aux hb1 i, List.replicate b (evColor ⟨0, hb1⟩ ⟨0, hb1⟩)))
  have hsrcs0_fst : srcs0.map Prod.fst = holders0.map (h2Aux hb1) := by simp [srcs0, Function.comp_def]
  have hsrcs0_sum : (srcs0.map (fun q => q.2.length)).sum = d := by
    simp only [srcs0, List.map_map, Function.comp_def, List.length_replicate,
      List.map_const', List.sum_replicate, smul_eq_mul, hhold0_len]; rfl
  obtain ⟨sEv0, hr_ev0, hsEv0_0, hsEv0_h, hsEv0_other⟩ :=
    pop_slices_to_one (dst := (0 : Fin (z + 1))) srcs0 sB0
      (by rw [hsrcs0_fst]; exact hhold0_nod.map (h2Aux_inj hb1))
      (by rw [hsrcs0_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; have := congrArg Fin.val hi; dsimp [h2Aux] at this; omega)
      (fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hta : topAssign0 i = ⟨0, hb1⟩ := by simpa [holders0] using hi
        have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
        have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
        refine ⟨(sB0 (h2Aux hb1 i)).take (D - b), ?_⟩
        dsimp [sB0]; simp only [hnot_lt, ↓reduceDIte, hi_eq, hta]
        split_ifs with hp0 hr0
        · have hlen : (expBot hb1 (auxPairEquiv hb1 hh2 i).2 ++ stashMid).length = D - b := by
            rw [List.length_append, expBot_length, hstash_len]; omega
          rw [List.take_left' hlen]
        · have hlen : (specBot hb1 hh2 ++ stashMid).length = D - b := by
            rw [List.length_append, specBot_length, hstash_len]; omega
          rw [List.take_left' hlen]
        · have hlen : ((sec3Aux hb1 hh2 highBatch i).take (D - b)).length = D - b := by
            rw [List.length_take]
            have : (sec3Aux hb1 hh2 highBatch i).length = D := by
              rw [← sec3Config_aux hb1 hh2 highBatch]
              exact hs3_full (h2Aux hb1 i) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
            rw [this]; omega
          rw [List.take_left' hlen])
      (by rw [hsB0_e, List.length_nil, zero_add, hsrcs0_sum]; omega)
  refine ⟨sEv0, topAssign0, ?_, ?_, ?_, htop0_card, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htot := reachLe_trans hr_B0 hr_ev0
    refine reachLe_mono ?_ htot
    rw [hsrcs0_sum]
  · have hcore0_z : h2Core (h := h) hb1 ⟨0, hb2⟩ = 0 := by ext; rfl
    rw [hcore0_z, hsEv0_0, hsB0_e, List.nil_append]
    have hfm : srcs0.flatMap (fun p => p.2.reverse) = List.replicate d (evColor ⟨0, hb1⟩ ⟨0, hb1⟩) := by
      have haux : ∀ L : List (Fin d),
          (L.map (fun i => (h2Aux hb1 i, List.replicate b (evColor ⟨0, hb1⟩ ⟨0, hb1⟩)))).flatMap (fun p => p.2.reverse) =
          List.replicate (L.length * b) (evColor ⟨0, hb1⟩ ⟨0, hb1⟩) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.flatMap_cons, List.reverse_replicate, ihtl, List.length_cons]
          rw [← List.replicate_add, show b + tl.length * b = (tl.length + 1) * b by ring]
      simpa [srcs0, hhold0_len, d] using haux holders0
    exact hfm
  · intro j hj0
    have hjv : j.val ≠ 0 := fun h0 => hj0 (by ext; exact h0)
    have hj_ne0 : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hjv (by have := congrArg Fin.val h0; simpa [h2Core] using this)
    have hj_not_s0 : h2Core (h := h) hb1 j ∉ srcs0.map Prod.fst := by
      rw [hsrcs0_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hi.symm
    rw [hsEv0_other _ hj_ne0 hj_not_s0]
    dsimp only [sB0, h2Core]; rw [dif_pos j.isLt, if_neg hjv]
  · intro r1 r2 heq
    have h1 := htop0_inj _ (Finset.mem_image_of_mem _ (Finset.mem_univ r1)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r2)) heq
    have := congrArg (fun x => (auxPairEquiv hb1 hh2 x).2) h1; simpa [Sp] using this
  · intro i hi
    have hmem : i ∈ holders0 := by simpa [holders0] using hi
    have hq_mem : (h2Aux hb1 i, List.replicate b (evColor ⟨0, hb1⟩ ⟨0, hb1⟩)) ∈ srcs0 := List.mem_map_of_mem hmem
    rw [hsEv0_h _ hq_mem, List.length_take, hsB0_full _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega), List.length_replicate]; omega
  · intro i hi
    have hnot : h2Aux (h := h) hb1 i ∉ srcs0.map Prod.fst := by
      rw [hsrcs0_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
      rw [h2Aux_inj hb1 heq] at hi'; exact hi (by simpa [holders0] using hi')
    rw [hsEv0_other _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega) hnot]
    exact hsB0_full _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
  · intro i hi
    change (sEv0 (h2Aux hb1 i)).drop (D - b) = List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 i))
    have hne0 : topAssign0 i ≠ ⟨0, hb1⟩ := fun h0 => by rw [h0] at hi; simp at hi
    have hnot : h2Aux (h := h) hb1 i ∉ srcs0.map Prod.fst := by
      rw [hsrcs0_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
      rw [h2Aux_inj hb1 heq] at hi'; exact hne0 (by simpa [holders0] using hi')
    rw [hsEv0_other _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega) hnot]
    have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
    dsimp only [sB0]; rw [dif_neg hnot_lt, hi_eq]
    by_cases hp0 : (auxPairEquiv hb1 hh2 i).1 = ⟨0, hb1⟩
    · rw [if_pos hp0]
      by_cases hr0 : (auxPairEquiv hb1 hh2 i).2.val < u
      · rw [if_pos hr0]
        have hlen : (expBot hb1 (auxPairEquiv hb1 hh2 i).2 ++ stashMid).length = D - b := by rw [List.length_append, expBot_length, hstash_len]; omega
        rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
      · rw [if_neg hr0]
        have hlen : (specBot hb1 hh2 ++ stashMid).length = D - b := by rw [List.length_append, specBot_length, hstash_len]; omega
        rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
    · rw [if_neg hp0]
      have hlen : ((sec3Aux hb1 hh2 highBatch i).take (D - b)).length = D - b := by
        rw [List.length_take]; have := hs3_full (h2Aux hb1 i) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
        rw [sec3Config_aux] at this; rw [this]; omega
      rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
  · intro p' hp' r
    have hp'_ne0 : p' ≠ ⟨0, hb1⟩ := fun h0 => by rw [h0] at hp'; simp at hp'
    have hsEv0_take : (sEv0 (h2Aux hb1 (Sp p' r))).take (D - b) = (sB0 (h2Aux hb1 (Sp p' r))).take (D - b) := by
      by_cases hmh : Sp p' r ∈ holders0
      · have hq := hsEv0_h (h2Aux hb1 (Sp p' r), List.replicate b (evColor ⟨0, hb1⟩ ⟨0, hb1⟩)) (List.mem_map_of_mem hmh)
        rw [hq, hsB0_full _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega), List.length_replicate, List.take_take, min_self]
      · have hnot : h2Aux (h := h) hb1 (Sp p' r) ∉ srcs0.map Prod.fst := by
          rw [hsrcs0_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hmh (h2Aux_inj hb1 heq ▸ hi')
        rw [hsEv0_other _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega) hnot]
    rw [hsEv0_take]
    have hnot_lt : ¬ ((h2Aux hb1 (Sp p' r)).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 (Sp p' r)).val - b * b, by omega⟩ : Fin d) = Sp p' r := by ext; dsimp [h2Aux]; omega
    have hsb0_eq : sB0 (h2Aux hb1 (Sp p' r)) = (sec3Aux hb1 hh2 highBatch (Sp p' r)).take (D - b) ++ List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 (Sp p' r))) := by
      dsimp only [sB0]; rw [dif_neg hnot_lt]; simp only [hi_eq, Sp, Equiv.apply_symm_apply, hp'_ne0, ↓reduceIte]
    have hlen_tk : ((sec3Aux hb1 hh2 highBatch (Sp p' r)).take (D - b)).length = D - b := by
      rw [List.length_take]; have := hs3_full (h2Aux hb1 (Sp p' r)) (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
      rw [sec3Config_aux] at this; rw [this]; omega
    rw [hsb0_eq, List.take_left' hlen_tk]
    have hp_eq : (⟨pOf b h (Sp p' r).val, pOf_lt hb1 _⟩ : Fin b) = p' := congrArg Prod.fst (Equiv.apply_symm_apply (auxPairEquiv hb1 hh2) (p', r))
    have hr_eq : (⟨rOf b h (Sp p' r).val, rOf_lt hh2 _⟩ : Fin h) = r := congrArg Prod.snd (Equiv.apply_symm_apply (auxPairEquiv hb1 hh2) (p', r))
    have hiff : (Sp p' r).val < (h - 1) * b ↔ r.val < u := by
      have hrv : rOf b h (Sp p' r).val = r.val := congrArg Fin.val hr_eq
      rw [← hrv]; dsimp only [rOf]; split_ifs with hl
      · exact ⟨fun _ => Nat.mod_lt _ (by omega), fun _ => hl⟩
      · exact ⟨fun h1 => absurd h1 hl, fun h1 => by omega⟩
    unfold sec3Aux
    have hlen_bm : ((if (Sp p' r).val < (h - 1) * b then expBot hb1 ⟨rOf b h (Sp p' r).val, rOf_lt hh2 _⟩ else specBot hb1 hh2) ++
        expMid hb1 highBatch ⟨pOf b h (Sp p' r).val, pOf_lt hb1 _⟩).length = D - b := by
      rw [List.length_append, expMid_length hb1 highBatch _ (hcard _)]; split_ifs <;> simp [expBot_length, specBot_length] <;> omega
    rw [List.take_left' hlen_bm]
    simp only [hp_eq, hr_eq, hiff]; rfl
  · intro r
    have hsEv0_take : (sEv0 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) =
        (sB0 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) := by
      by_cases hmh : Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩ ∈ holders0
      · have hq := hsEv0_h (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩), List.replicate b (evColor ⟨0, hb1⟩ ⟨0, hb1⟩)) (List.mem_map_of_mem hmh)
        rw [hq, hsB0_full _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega), List.length_replicate, List.take_take, Nat.min_eq_left (by omega)]
      · have hnot : h2Aux (h := h) hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩) ∉ srcs0.map Prod.fst := by
          rw [hsrcs0_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          exact hmh (h2Aux_inj hb1 heq ▸ hi')
        rw [hsEv0_other _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega) hnot]
    rw [hsEv0_take]
    have hnot_lt : ¬ ((h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩)).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩)).val - b * b, by omega⟩ : Fin d) = Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩ := by ext; dsimp [h2Aux]; omega
    have hsb0_eq : sB0 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩)) =
        expBot hb1 ⟨r.val, by omega⟩ ++ (stashMid ++ List.replicate b (evColor ⟨0, hb1⟩ (topAssign0 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩)))) := by
      dsimp only [sB0]; rw [dif_neg hnot_lt, hi_eq]; dsimp only [Sp]; rw [Equiv.apply_symm_apply, if_pos rfl, if_pos r.isLt, List.append_assoc]
    rw [hsb0_eq, List.take_left' (expBot_length hb1 _)]

-- Invariant after completing event e_idx (0 <= e_idx < b * b) in Section 4/5 simulation!
def P45EvInv {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h)
    (P : ℕ → Config (b * b - 1))
    (σ' : Equiv.Perm (Fin (b * b)))
    (τ : Fin (b * b) → ℕ)
    (ev : Fin (b * b) ≃ Fin (b * b))
    (highBatch : Fin (b * b) → Fin b)
    (evColor : Fin b → Fin b → Fin (b * b - 1 + h * b + 1))
    (e_idx : ℕ) (he : e_idx < b * b)
    (s : Config (b * b - 1 + h * b))
    (topAssign : Fin (h * b) → Fin b)
    (lowGrp : Fin (h * b) → Fin h) : Prop :=
  let hb1 : 1 ≤ b := by omega
  let d := h * b
  let D := b * b - 1 + d + 1
  let u := h - 1
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let lowMid (r : Fin h) : List (Fin (b * b - 1 + d + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  let p : Fin b := ⟨e_idx / b, (Nat.div_lt_iff_lt_mul hb1).mpr he⟩
  let q : Fin b := ⟨e_idx % b, Nat.mod_lt _ hb1⟩
  let t := τ (ev ⟨e_idx, he⟩)
  (∀ j : Fin (b * b),
    s (h2Core hb1 j) =
      (if (ev.symm j).val ≤ e_idx then List.replicate d (h2HighCol hb1 (σ' j)) else lowListH2 hb1) ++
        (P t ⟨j.val, by have := Nat.mul_pos hb1 hb1; omega⟩).map (fun c => h2HighCol hb1 ⟨c.val, by have := Nat.mul_pos hb1 hb1; omega⟩)) ∧
  (∀ q' : Fin b, (Finset.univ.filter (fun i : Fin d => topAssign i = q')).card = h) ∧
  (∀ (hp : p.val + 1 < b), ∀ r1 r2 : Fin h,
    topAssign (Sp ⟨p.val + 1, hp⟩ r1) = topAssign (Sp ⟨p.val + 1, hp⟩ r2) → r1 = r2) ∧
  (∀ i : Fin d, topAssign i = q → (s (h2Aux hb1 i)).length = D - b) ∧
  (∀ i : Fin d, topAssign i ≠ q → (s (h2Aux hb1 i)).length = D) ∧
  (∀ i : Fin d, (topAssign i).val < q.val →
    (s (h2Aux hb1 i)).drop (D - b) = (lowGroup hb1 (lowGrp i)).reverse) ∧
  (∀ i : Fin d, q.val < (topAssign i).val →
    (s (h2Aux hb1 i)).drop (D - b) = List.replicate b (evColor p (topAssign i))) ∧
  (∀ r : Fin h, (Finset.univ.filter (fun i : Fin d => (topAssign i).val < q.val ∧ lowGrp i = r)).card = q.val) ∧
  (∀ (hp : p.val + 1 < b), ∀ r : Fin h,
    (topAssign (Sp ⟨p.val + 1, hp⟩ r)).val < q.val →
    lowGrp (Sp ⟨p.val + 1, hp⟩ r) = ⟨u, by omega⟩) ∧
  (∀ p' : Fin b, p.val < p'.val → ∀ r : Fin h,
    (s (h2Aux hb1 (Sp p' r))).take (D - b) =
      (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ expMid hb1 highBatch p') ∧
  (∀ p' : Fin b, 0 < p'.val → p'.val ≤ p.val → ∀ r : Fin h,
    (s (h2Aux hb1 (Sp p' r))).take (D - b) =
      (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r) ∧
  (∀ r : Fin u, (s (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) = expBot hb1 ⟨r.val, by omega⟩)

-- Helper: single event step e_idx -> e_idx + 1 (split out from phase45_simulate for fast checking)!
lemma phase45_event_step {b h L : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    {P : ℕ → Config (b * b - 1)}
    (hP0 : P 0 = init (b * b - 1))
    (hpath : IsPath (b * b - 1) L P)
    (σ' : Equiv.Perm (Fin (b * b)))
    (τ : Fin (b * b) → ℕ)
    (hτ_spec : ∀ j : Fin (b * b), τ j ≤ L ∧ P (τ j) ⟨j.val, by have := Nat.mul_pos (show 1 ≤ b by omega) (show 1 ≤ b by omega); omega⟩ = [])
    (ev : Fin (b * b) ≃ Fin (b * b))
    (hev_strict : ∀ k1 k2 : Fin (b * b), k1 < k2 → τ (ev k1) < τ (ev k2))
    (highBatch : Fin (b * b) → Fin b)
    (evColor : Fin b → Fin b → Fin (b * b - 1 + h * b + 1))
    (hev_perm : ∀ p : Fin b, ((List.finRange b).map (evColor p)).Perm (highGroupSeq (h := h) (by omega) highBatch p))
    (hev_col : ∀ p q : Fin b, evColor p q = h2HighCol (by omega) (σ' (ev ⟨p.val * b + q.val, by
      have hp : p.val + 1 ≤ b := p.isLt
      have := Nat.mul_le_mul_right b hp
      have : (p.val + 1) * b = p.val * b + b := by ring
      omega⟩)))
    (e_idx : ℕ) (he1 : e_idx + 1 < b * b)
    (s : Config (b * b - 1 + h * b))
    (topAssign : Fin (h * b) → Fin b) (lowGrp : Fin (h * b) → Fin h)
    (hinv : P45EvInv hb hh2 P σ' τ ev highBatch evColor e_idx (by omega) s topAssign lowGrp) :
    ∃ s' topAssign' lowGrp',
      ReachLe (b * b - 1 + h * b) ((τ (ev ⟨e_idx + 1, he1⟩) - τ (ev ⟨e_idx, by omega⟩)) + 2 * (h * b) +
        (if (e_idx + 1) % b = 0 then (2 * h - 3) * b * b + 4000 * b * b * bitLen (b * b - 1 + h * b + 1) else 0)) s s' ∧
      P45EvInv hb hh2 P σ' τ ev highBatch evColor (e_idx + 1) he1 s' topAssign' lowGrp' := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hy1 : y + 1 = b * b := by dsimp [y]; omega
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  let castToY : Fin (b * b) ≃ Fin (y + 1) := finCongr hy1.symm
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  have he0 : e_idx < b * b := by omega
  obtain ⟨hcore, htop_card, htop_inj, hopen_len, hfull_len, hlow_top, hhigh_top, hlow_cnt, hlow_spec,
    hSp_gt, hSp_le, hSp0_bot⟩ := hinv
  let p_prev : Fin b := ⟨e_idx / b, (Nat.div_lt_iff_lt_mul hb1).mpr he0⟩
  let q_prev : Fin b := ⟨e_idx % b, Nat.mod_lt _ hb1⟩
  let p_cur : Fin b := ⟨(e_idx + 1) / b, (Nat.div_lt_iff_lt_mul hb1).mpr he1⟩
  let q_cur : Fin b := ⟨(e_idx + 1) % b, Nat.mod_lt _ hb1⟩
  let t_prev := τ (ev ⟨e_idx, he0⟩)
  let t_cur := τ (ev ⟨e_idx + 1, he1⟩)
  have ht_lt : t_prev < t_cur := hev_strict ⟨e_idx, he0⟩ ⟨e_idx + 1, he1⟩ (by simp)
  -- 1. Simulate P from t_prev to t_cur via sim_core_steps!
  let coreBotPrev : Fin (b * b) → List (Fin (z + 1)) := fun j =>
    if (ev.symm j).val ≤ e_idx then List.replicate d (h2HighCol hb1 (σ' j)) else lowListH2 hb1
  have hbot_len : ∀ j, (coreBotPrev j).length = d := by
    intro j; dsimp [coreBotPrev]; split_ifs <;> simp [lowListH2_length, d]
  obtain ⟨s1, hr_sim, hs1_core, hs1_aux⟩ :=
    sim_core_steps hb1 hpath coreBotPrev hbot_len t_prev t_cur ht_lt.le (hτ_spec _).1 s hcore
  -- 2. Step A: core (ev (e_idx + 1)) now holds ONLY lowListH2! Push its h groups into openHoles (d moves)!
  let j_cur : Fin (b * b) := ev ⟨e_idx + 1, he1⟩
  have hs1_jcur : s1 (h2Core hb1 j_cur) = lowListH2 hb1 := by
    rw [hs1_core j_cur]
    have hsymm : (ev.symm j_cur).val = e_idx + 1 := by dsimp [j_cur]; rw [Equiv.symm_apply_apply]
    have hnot_le : ¬ ((ev.symm j_cur).val ≤ e_idx) := by omega
    have hemp_cur : P t_cur ⟨j_cur.val, by omega⟩ = [] := (hτ_spec j_cur).2
    simp [coreBotPrev, hnot_le, hemp_cur]
  let openSet := Finset.univ.filter (fun i : Fin d => topAssign i = q_prev)
  have hopen_card : openSet.card = h := htop_card q_prev
  -- Pick ordering of openSet putting the unique element in S(p_prev + 1, *) (if any!) at index 0 (receives lowGroup (h - 1))!
  have hex_ord : ∃ (ordH : List (Fin d)),
      ordH.Nodup ∧ ordH.length = h ∧ (∀ i, i ∈ ordH ↔ topAssign i = q_prev) ∧
      (∀ (hp : p_prev.val + 1 < b), ∀ r : Fin h, Sp ⟨p_prev.val + 1, hp⟩ r ∈ ordH →
        ordH.head? = some (Sp ⟨p_prev.val + 1, hp⟩ r)) := by
    by_cases hex_sp : ∃ (hp1 : p_prev.val + 1 < b) (r : Fin h), Sp ⟨p_prev.val + 1, hp1⟩ r ∈ openSet
    · obtain ⟨hp1, r0, hr0⟩ := hex_sp
      let i0 := Sp ⟨p_prev.val + 1, hp1⟩ r0
      let restL := (openSet.erase i0).toList
      refine ⟨i0 :: restL, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]; exact ⟨by simp [restL], Finset.nodup_toList _⟩
      · rw [List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hr0, hopen_card]; omega
      · intro i; simp only [List.mem_cons, restL, Finset.mem_toList, Finset.mem_erase, openSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨_, hi⟩)
          · exact (Finset.mem_filter.mp hr0).2
          · exact hi
        · intro hi
          by_cases hii0 : i = i0
          · left; exact hii0
          · right; exact ⟨hii0, hi⟩
      · intro hp1' r hr_mem
        have hr_open : Sp ⟨p_prev.val + 1, hp1'⟩ r ∈ openSet := by
          simp only [List.mem_cons, restL, Finset.mem_toList, Finset.mem_erase] at hr_mem
          rcases hr_mem with h1 | ⟨_, h2⟩
          · rw [h1]; exact hr0
          · exact h2
        have hta1 : topAssign (Sp ⟨p_prev.val + 1, hp1⟩ r) = q_prev := (Finset.mem_filter.mp hr_open).2
        have hta2 : topAssign (Sp ⟨p_prev.val + 1, hp1⟩ r0) = q_prev := (Finset.mem_filter.mp hr0).2
        have hr_eq : r = r0 := htop_inj hp1 r r0 (hta1.trans hta2.symm)
        simp [i0, hr_eq]
    · push_neg at hex_sp
      refine ⟨openSet.toList, Finset.nodup_toList _, by simp [Finset.length_toList, hopen_card],
        fun i => by simp [openSet], ?_⟩
      intro hp1 r hr_mem
      exfalso; exact hex_sp hp1 r (by simpa using hr_mem)
  obtain ⟨ordH, hordH_nod, hordH_len, hordH_mem, hordH_head⟩ := hex_ord
  have hordH_spec : ∀ (hp : p_prev.val + 1 < b), ∀ r : Fin h, Sp ⟨p_prev.val + 1, hp⟩ r ∈ ordH →
      ordH[0]'(by rw [hordH_len]; omega) = Sp ⟨p_prev.val + 1, hp⟩ r := by
    intro hp r hr_mem
    have hhd := hordH_head hp r hr_mem
    have hge : ordH[0]? = some (Sp ⟨p_prev.val + 1, hp⟩ r) := by rw [← List.head?_eq_getElem?]; exact hhd
    rw [List.getElem?_eq_getElem (by rw [hordH_len]; omega)] at hge
    exact Option.some.inj hge
  -- Build dstsA pairing ordH[k] with (lowGroup (h - 1 - k)).reverse!
  let dstsA : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (List.finRange h).map (fun k =>
      (h2Aux hb1 (ordH[k.val]'(by rw [hordH_len]; exact k.isLt)),
       (lowGroup hb1 ⟨h - 1 - k.val, by omega⟩).reverse))
  have hdstsA_fst : dstsA.map Prod.fst = ordH.map (h2Aux hb1) := by
    apply List.ext_getElem (by simp [dstsA, hordH_len])
    intro k hk1 hk2; simp [dstsA]
  have hdstsA_nod : (dstsA.map Prod.fst).Nodup := by rw [hdstsA_fst]; exact hordH_nod.map (h2Aux_inj hb1)
  have hdstsA_ne : h2Core (h := h) hb1 j_cur ∉ dstsA.map Prod.fst := by
    rw [hdstsA_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j_cur i hi.symm
  have hdstsA_sum : (dstsA.map (fun q => q.2.length)).sum = d := by
    simp only [dstsA, List.map_map, Function.comp_def, List.length_reverse, lowGroup_length,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]; rfl
  have hs1_jcur_eq : s1 (h2Core hb1 j_cur) = [] ++ dstsA.reverse.flatMap (fun q => q.2.reverse) := by
    rw [hs1_jcur, List.nil_append, lowListH2_eq_flatMap hb1]
    have hmap : dstsA.reverse.map (fun q => q.2.reverse) = (List.finRange h).map (lowGroup hb1) := by
      apply List.ext_getElem (by simp [dstsA])
      intro k hk1 hk2
      have hk_lt : k < h := by simpa using hk2
      simp only [List.getElem_map, List.getElem_reverse, dstsA, List.length_map, List.length_finRange,
        List.getElem_finRange, List.reverse_reverse]
      congr 1; ext; dsimp; omega
    rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map, hmap]
  have hcapA : ∀ q ∈ dstsA, (s1 q.1).length + q.2.length ≤ D := by
    intro q hq; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    rw [hs1_aux, hopen_len _ ((hordH_mem _).mp (List.getElem_mem _)), List.length_reverse, lowGroup_length]; omega
  obtain ⟨s2, hr_A, hs2_jcur, hs2_open, hs2_other⟩ :=
    push_slices_from_one dstsA s1 [] hdstsA_nod hdstsA_ne hs1_jcur_eq hcapA
  -- Updated lowGrp2: on ordH[k] assign ⟨h - 1 - k, _⟩, elsewhere keep lowGrp!
  let lowGrp2 : Fin d → Fin h := fun i =>
    if hm : i ∈ ordH then ⟨h - 1 - ordH.idxOf i, by have := List.idxOf_lt_length_of_mem hm; omega⟩
    else lowGrp i
  -- Verify s2 is FULL on all non-j_cur stacks, and s2 (h2Core j_cur) = []!
  have hs2_full : ∀ idx, idx ≠ h2Core hb1 j_cur → (s2 idx).length = D := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · let j : Fin (b * b) := ⟨idx.val, hlt⟩
      have heq : h2Core (h := h) hb1 j = idx := by ext; rfl
      have hj_not : idx ∉ dstsA.map Prod.fst := by
        rw [hdstsA_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i (heq.trans hi.symm)
      rw [hs2_other idx hne hj_not, ← heq, hs1_core j, List.length_append, hbot_len j, List.length_map]
      have hinv_t := path_invariants hP0 hpath t_cur (hτ_spec j_cur).1
      have hfull_y := empty_implies_others_full hinv_t.1 hinv_t.2 (hτ_spec j_cur).2
      have hne_y : castToY j ≠ castToY j_cur := fun h0 => hne (by rw [← heq, castToY.injective h0])
      have hlen_p : (P t_cur ⟨j.val, by omega⟩).length = y + 1 := hfull_y (castToY j) hne_y
      rw [hlen_p]; omega
    · let i : Fin d := ⟨idx.val - b * b, by omega⟩
      have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
      rw [← heq]
      by_cases hm : i ∈ ordH
      · obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hm
        have hq_mem : (h2Aux hb1 i, (lowGroup hb1 ⟨h - 1 - k, by omega⟩).reverse) ∈ dstsA :=
          List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, by simp [hik]⟩
        rw [hs2_open _ hq_mem, List.length_append, hs1_aux i, hopen_len i ((hordH_mem i).mp hm),
          List.length_reverse, lowGroup_length]; omega
      · have hnot : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
          rw [hdstsA_fst]; intro hm2; obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm2; exact hm (h2Aux_inj hb1 heq' ▸ hi')
        rw [hs2_other _ (by rw [heq]; exact hne) hnot, hs1_aux i, hfull_len i (fun h0 => hm ((hordH_mem i).mpr h0))]
  -- Helper: s2 aux tops on ordH and outside ordH!
  have hs2_aux_take : ∀ i : Fin d, (s2 (h2Aux hb1 i)).take (D - b) = (s (h2Aux hb1 i)).take (D - b) := by
    intro i
    by_cases hm : i ∈ ordH
    · obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hm
      have hq_mem : (h2Aux hb1 i, (lowGroup hb1 ⟨h - 1 - k, by omega⟩).reverse) ∈ dstsA :=
        List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, by simp [hik]⟩
      rw [hs2_open _ hq_mem, hs1_aux i]
      have hlen := hopen_len i ((hordH_mem i).mp hm)
      rw [List.take_left' hlen, ← hlen, List.take_length]
    · have hnot : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
        rw [hdstsA_fst]; intro hm2; obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm2; exact hm (h2Aux_inj hb1 heq' ▸ hi')
      rw [hs2_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot, hs1_aux i]
  have hs2_low_top : ∀ i : Fin d, (topAssign i).val ≤ q_prev.val →
      (s2 (h2Aux hb1 i)).drop (D - b) = (lowGroup hb1 (lowGrp2 i)).reverse := by
    intro i hle
    by_cases heq : topAssign i = q_prev
    · have hm : i ∈ ordH := (hordH_mem i).mpr heq
      let k := ordH.idxOf i
      have hk : k < ordH.length := List.idxOf_lt_length_of_mem hm
      have hik : ordH[k]'hk = i := List.getElem_idxOf hk
      have hq_mem : (h2Aux hb1 i, (lowGroup hb1 ⟨h - 1 - k, by omega⟩).reverse) ∈ dstsA :=
        List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, by simp [hik]⟩
      rw [hs2_open _ hq_mem, hs1_aux i]
      have hlen := hopen_len i heq
      rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append]
      simp [lowGrp2, hm, k]
    · have hlt : (topAssign i).val < q_prev.val := by
        have : (topAssign i).val ≠ q_prev.val := fun h0 => heq (by ext; exact h0)
        omega
      have hm : i ∉ ordH := fun h => heq ((hordH_mem i).mp h)
      have hnot : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
        rw [hdstsA_fst]; intro hm2; obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm2; exact hm (h2Aux_inj hb1 heq' ▸ hi')
      rw [hs2_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot, hs1_aux i, hlow_top i hlt]
      simp [lowGrp2, hm]
  have hs2_low_cnt : ∀ r : Fin h,
      (Finset.univ.filter (fun i : Fin d => (topAssign i).val ≤ q_prev.val ∧ lowGrp2 i = r)).card = q_prev.val + 1 := by
    intro r
    have hsplit : Finset.univ.filter (fun i : Fin d => (topAssign i).val ≤ q_prev.val ∧ lowGrp2 i = r) =
        Finset.univ.filter (fun i : Fin d => (topAssign i).val < q_prev.val ∧ lowGrp i = r) ∪
        {ordH[h - 1 - r.val]'(by rw [hordH_len]; omega)} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hlg⟩
        by_cases heq : topAssign i = q_prev
        · right
          have hm : i ∈ ordH := (hordH_mem i).mpr heq
          simp only [lowGrp2, hm, ↓reduceDIte] at hlg
          have hidx : ordH.idxOf i = h - 1 - r.val := by
            have hlt_i : ordH.idxOf i < h := by rw [← hordH_len]; exact List.idxOf_lt_length_of_mem hm
            have := congrArg Fin.val hlg; dsimp at this; omega
          have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
          simpa [hidx] using this.symm
        · left
          have hlt : (topAssign i).val < q_prev.val := by
            have : (topAssign i).val ≠ q_prev.val := fun h0 => heq (by ext; exact h0); omega
          have hm : i ∉ ordH := fun h => heq ((hordH_mem i).mp h)
          simp only [lowGrp2, hm, ↓reduceDIte] at hlg
          exact ⟨hlt, hlg⟩
      · rintro (⟨hlt, hlg⟩ | rfl)
        · have hm : i ∉ ordH := fun h => by rw [(hordH_mem i).mp h] at hlt; omega
          exact ⟨hlt.le, by simp [lowGrp2, hm, hlg]⟩
        · have hm : ordH[h - 1 - r.val]'(by rw [hordH_len]; omega) ∈ ordH := List.getElem_mem _
          refine ⟨by rw [(hordH_mem _).mp hm], ?_⟩
          simp only [lowGrp2, hm, ↓reduceDIte, List.Nodup.idxOf_getElem hordH_nod (h - 1 - r.val) (by omega)]
          ext; dsimp; omega
    have hnot_in : ordH[h - 1 - r.val]'(by rw [hordH_len]; omega) ∉
        Finset.univ.filter (fun i : Fin d => (topAssign i).val < q_prev.val ∧ lowGrp i = r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hlt _; rw [(hordH_mem _).mp (List.getElem_mem _)] at hlt; omega
    rw [hsplit, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnot_in, hlow_cnt r]
  -- 3. Branch on whether (e_idx + 1) % b = 0 (new batch -> run batch_exchange!) or > 0 (same batch!)
  have hmid_exchange : ∃ (s3 : Config z) (topAssign' : Fin d → Fin b) (lowGrp' : Fin d → Fin h),
      ReachLe z (if (e_idx + 1) % b = 0 then (2 * h - 3) * b * b + 4000 * b * b * bitLen D else 0) s2 s3 ∧
      s3 (h2Core hb1 j_cur) = [] ∧
      (∀ j : Fin (b * b), j ≠ j_cur →
        s3 (h2Core hb1 j) = coreBotPrev j ++ (P t_cur ⟨j.val, by omega⟩).map (fun c => h2HighCol hb1 ⟨c.val, by omega⟩)) ∧
      (∀ i : Fin d, (s3 (h2Aux hb1 i)).length = D) ∧
      (∀ q' : Fin b, (Finset.univ.filter (fun i : Fin d => topAssign' i = q')).card = h) ∧
      (∀ (hp : p_cur.val + 1 < b), ∀ r1 r2 : Fin h,
        topAssign' (Sp ⟨p_cur.val + 1, hp⟩ r1) = topAssign' (Sp ⟨p_cur.val + 1, hp⟩ r2) → r1 = r2) ∧
      (∀ i : Fin d, (topAssign' i).val < q_cur.val →
        (s3 (h2Aux hb1 i)).drop (D - b) = (lowGroup hb1 (lowGrp' i)).reverse) ∧
      (∀ i : Fin d, q_cur.val ≤ (topAssign' i).val →
        (s3 (h2Aux hb1 i)).drop (D - b) = List.replicate b (evColor p_cur (topAssign' i))) ∧
      (∀ r : Fin h, (Finset.univ.filter (fun i : Fin d => (topAssign' i).val < q_cur.val ∧ lowGrp' i = r)).card = q_cur.val) ∧
      (∀ (hp : p_cur.val + 1 < b), ∀ r : Fin h,
        (topAssign' (Sp ⟨p_cur.val + 1, hp⟩ r)).val < q_cur.val →
        lowGrp' (Sp ⟨p_cur.val + 1, hp⟩ r) = ⟨u, by omega⟩) ∧
      (∀ p' : Fin b, p_cur.val < p'.val → ∀ r : Fin h,
        (s3 (h2Aux hb1 (Sp p' r))).take (D - b) =
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ expMid hb1 highBatch p') ∧
      (∀ p' : Fin b, 0 < p'.val → p'.val ≤ p_cur.val → ∀ r : Fin h,
        (s3 (h2Aux hb1 (Sp p' r))).take (D - b) =
          (if r.val < u then expBot hb1 r else specBot hb1 hh2) ++ lowMid r) ∧
      (∀ r : Fin u, (s3 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) = expBot hb1 ⟨r.val, by omega⟩) := by
    have hs2_core_other : ∀ j : Fin (b * b), j ≠ j_cur →
        s2 (h2Core hb1 j) = coreBotPrev j ++ (P t_cur ⟨j.val, by omega⟩).map (fun c => h2HighCol hb1 ⟨c.val, by omega⟩) := by
      intro j hj
      have hne : h2Core (h := h) hb1 j ≠ h2Core hb1 j_cur := fun h => hj (h2Core_inj hb1 h)
      have hnot : h2Core (h := h) hb1 j ∉ dstsA.map Prod.fst := by
        rw [hdstsA_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hi.symm
      rw [hs2_other _ hne hnot, hs1_core j]
    by_cases hmod0 : (e_idx + 1) % b = 0
    · -- NEW BATCH! p_cur = p_prev + 1 > 0, q_prev = b - 1, q_cur = 0!
      have hqprev_eq : q_prev.val = b - 1 := by
        dsimp [q_prev]
        have hm1 : e_idx % b < b := Nat.mod_lt _ hb1
        have hmod1 : (e_idx % b + 1) % b = 0 := by
          rw [← Nat.mod_eq_of_lt (show 1 < b by omega), ← Nat.add_mod]; exact hmod0
        by_cases hlt : e_idx % b + 1 < b
        · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
        · omega
      have hpcur_eq : p_cur.val = p_prev.val + 1 := by
        dsimp [p_cur, p_prev]
        have h1 := Nat.div_add_mod e_idx b
        have h2 := Nat.div_add_mod (e_idx + 1) b
        have hm0 : (e_idx + 1) % b = 0 := hmod0
        have hme' : e_idx % b + 1 = b := by dsimp only [q_prev] at hqprev_eq; omega
        nlinarith only [h1, h2, hm0, hme', hb1]
      have hqcur_eq : q_cur.val = 0 := hmod0
      have hpcur_pos : 0 < p_cur.val := by omega
      have hlow_fib : ∀ r : Fin h, (Finset.univ.filter (fun i : Fin d => lowGrp2 i = r)).card = b := by
        intro r
        have hsub : Finset.univ.filter (fun i : Fin d => (topAssign i).val ≤ q_prev.val ∧ lowGrp2 i = r) =
            Finset.univ.filter (fun i : Fin d => lowGrp2 i = r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hle : (topAssign i).val ≤ q_prev.val := by have := (topAssign i).isLt; omega
          exact ⟨fun h => h.2, fun h => ⟨hle, h⟩⟩
        rw [← hsub, hs2_low_cnt r, hqprev_eq]; omega
      have hSp_last : ∀ r : Fin h, lowGrp2 (Sp p_cur r) = ⟨h - 1, by omega⟩ := by
        intro r
        have hp_eq : (⟨p_prev.val + 1, by omega⟩ : Fin b) = p_cur := by ext; exact hpcur_eq.symm
        by_cases hta : topAssign (Sp p_cur r) = q_prev
        · have hm : Sp p_cur r ∈ ordH := (hordH_mem _).mpr hta
          have h0 := hordH_spec (by omega) r (hp_eq.symm ▸ hm)
          have hidx0 : ordH.idxOf (Sp p_cur r) = 0 := by
            rw [← hp_eq, ← h0]
            exact List.Nodup.idxOf_getElem hordH_nod 0 (by rw [hordH_len]; omega)
          simp [lowGrp2, hm, hidx0]
        · have hlt : (topAssign (Sp p_cur r)).val < q_prev.val := by
            have : (topAssign (Sp p_cur r)).val ≠ q_prev.val := fun h0 => hta (by ext; exact h0)
            have := (topAssign (Sp p_cur r)).isLt; omega
          have hm : Sp p_cur r ∉ ordH := fun h => hta ((hordH_mem _).mp h)
          simp only [lowGrp2, hm, ↓reduceDIte]
          exact hp_eq ▸ hlow_spec (by omega) r (hp_eq.symm ▸ hlt)
      let nextSrcs : Finset (Fin d) :=
        if hp1 : p_cur.val + 1 < b then Finset.univ.image (Sp ⟨p_cur.val + 1, hp1⟩) else ∅
      have hnext_card : nextSrcs.card ≤ b := by
        dsimp [nextSrcs]; split_ifs
        · exact Finset.card_image_le.trans (by simp; omega)
        · simp
      obtain ⟨s3, newTA, hr_ex, hs3_H, hs3_full, hs3_core, hs3_other_aux, hs3_Sp_new, hs3_tops, hnew_card, hnew_inj⟩ :=
        batch_exchange hb hh2 hhb highBatch evColor hev_perm p_cur hpcur_pos (h2Core hb1 j_cur) j_cur.isLt
          s2 hs2_jcur hs2_full lowGrp2 hlow_fib
          (fun i => hs2_low_top i (by have := (topAssign i).isLt; omega))
          hSp_last
          (fun r => by dsimp only; rw [hs2_aux_take (Sp p_cur r)]; exact hSp_gt p_cur (by omega) r)
          nextSrcs hnext_card
      refine ⟨s3, newTA, fun _ => ⟨0, by omega⟩, by rw [if_pos hmod0]; exact hr_ex, hs3_H, ?_, ?_, hnew_card, ?_,
        fun i hi => by omega, ?_, fun r => by simp [hqcur_eq], fun _ _ hr => by omega, ?_, ?_, ?_⟩
      · intro j hj; rw [hs3_core j (fun h => hj (h2Core_inj hb1 h))]; exact hs2_core_other j hj
      · intro i; exact hs3_full _ (h2Core_ne_aux hb1 j_cur i).symm
      · intro hp1 r1 r2 heq
        have h1 := hnew_inj _ (by dsimp [nextSrcs]; simp only [hp1, ↓reduceDIte]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r1))
          _ (by dsimp [nextSrcs]; simp only [hp1, ↓reduceDIte]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r2)) heq
        have := congrArg (fun x => (auxPairEquiv hb1 hh2 x).2) h1; simpa [Sp] using this
      · intro i _; exact hs3_tops i
      · intro p' hp' r
        have hne : (auxPairEquiv hb1 hh2 (Sp p' r)).1 ≠ p_cur := by simp [Sp]; intro h0; rw [h0] at hp'; omega
        rw [hs3_other_aux _ hne, hs2_aux_take]; exact hSp_gt p' (by omega) r
      · intro p' hp1 hp2 r
        by_cases hpeq : p' = p_cur
        · subst hpeq; exact hs3_Sp_new r
        · have hne : (auxPairEquiv hb1 hh2 (Sp p' r)).1 ≠ p_cur := by simp [Sp, hpeq]
          have hle_prev : p'.val ≤ p_prev.val := by have : p'.val ≠ p_cur.val := fun h0 => hpeq (by ext; exact h0); omega
          rw [hs3_other_aux _ hne, hs2_aux_take]; exact hSp_le p' hp1 hle_prev r
      · intro r
        have hne : (auxPairEquiv hb1 hh2 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩)).1 ≠ p_cur := by
          simp [Sp]; intro h0; have := congrArg Fin.val h0; dsimp at this; omega
        have htk := hs3_other_aux _ hne
        rw [hs2_aux_take] at htk
        have h1 : (s3 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) =
            ((s3 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (D - b)).take (u * b) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, htk, List.take_take, Nat.min_eq_left (by omega)]
        exact hSp0_bot r
    · -- SAME BATCH! p_cur = p_prev, q_cur = q_prev + 1! Zero moves!
      have hp_eq : p_cur = p_prev := by
        ext; dsimp [p_cur, p_prev]
        have h1 := Nat.div_add_mod e_idx b
        have h2 := Nat.div_add_mod (e_idx + 1) b
        have hm1 : e_idx % b < b := Nat.mod_lt _ hb1
        have hm2 : (e_idx + 1) % b < b := Nat.mod_lt _ hb1
        have hm_succ : (e_idx + 1) % b = e_idx % b + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]
          by_cases hlt : e_idx % b + 1 < b
          · exact Nat.mod_eq_of_lt hlt
          · exfalso
            have heq_b : e_idx % b + 1 = b := by omega
            have hmod1 : (e_idx + 1) % b = (e_idx % b + 1) % b := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b by omega)]
            rw [heq_b, Nat.mod_self] at hmod1
            exact hmod0 hmod1
        nlinarith only [h1, h2, hm_succ, hb1]
      have hq_succ : q_cur.val = q_prev.val + 1 := by
        dsimp [q_cur, q_prev]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]
        by_cases hlt : e_idx % b + 1 < b
        · exact Nat.mod_eq_of_lt hlt
        · exfalso
          have heq_b : e_idx % b + 1 = b := by have := Nat.mod_lt e_idx hb1; omega
          have hmod1 : (e_idx + 1) % b = (e_idx % b + 1) % b := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b by omega)]
          rw [heq_b, Nat.mod_self] at hmod1
          exact hmod0 hmod1
      refine ⟨s2, topAssign, lowGrp2, by simp [hmod0, reachLe_refl], hs2_jcur, hs2_core_other,
        fun i => hs2_full _ (h2Core_ne_aux hb1 j_cur i).symm, htop_card,
        hp_eq ▸ htop_inj,
        fun i hi => hs2_low_top i (by omega),
        ?_, fun r => by rw [hq_succ]; simpa only [Nat.lt_succ_iff] using hs2_low_cnt r, ?_, ?_, ?_, ?_⟩
      · intro i hge
        have hgt : q_prev.val < (topAssign i).val := by omega
        have hnot : h2Aux (h := h) hb1 i ∉ dstsA.map Prod.fst := by
          rw [hdstsA_fst]; intro hm; obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm
          have := (hordH_mem i').mp hi'; rw [h2Aux_inj hb1 heq'] at this; rw [this] at hgt; omega
        rw [hs2_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot, hs1_aux i, hp_eq]
        exact hhigh_top i hgt
      · intro hp1 r hlt
        have hpv : p_cur.val = p_prev.val := congrArg Fin.val hp_eq
        have hp1' : p_prev.val + 1 < b := by omega
        have hfin : (⟨p_cur.val + 1, hp1⟩ : Fin b) = ⟨p_prev.val + 1, hp1'⟩ := by ext; dsimp; omega
        rw [hfin] at hlt ⊢
        by_cases heq : topAssign (Sp ⟨p_prev.val + 1, hp1'⟩ r) = q_prev
        · have hm : Sp ⟨p_prev.val + 1, hp1'⟩ r ∈ ordH := (hordH_mem _).mpr heq
          have h0 := hordH_spec hp1' r hm
          have hidx0 : ordH.idxOf (Sp ⟨p_prev.val + 1, hp1'⟩ r) = 0 := by
            rw [← h0]; exact List.Nodup.idxOf_getElem hordH_nod 0 (by rw [hordH_len]; omega)
          simp [lowGrp2, hm, hidx0, u]
        · have hlt' : (topAssign (Sp ⟨p_prev.val + 1, hp1'⟩ r)).val < q_prev.val := by
            have : (topAssign (Sp ⟨p_prev.val + 1, hp1'⟩ r)).val ≠ q_prev.val := fun h0 => heq (by ext; exact h0)
            omega
          have hm : Sp ⟨p_prev.val + 1, hp1'⟩ r ∉ ordH := fun h => heq ((hordH_mem _).mp h)
          simp only [lowGrp2, hm, ↓reduceDIte]
          exact hlow_spec hp1' r hlt'
      · intro p' hp' r
        have hpv : p_cur.val = p_prev.val := congrArg Fin.val hp_eq
        rw [hs2_aux_take]; exact hSp_gt p' (by omega) r
      · intro p' hp1 hp2 r
        have hpv : p_cur.val = p_prev.val := congrArg Fin.val hp_eq
        rw [hs2_aux_take]; exact hSp_le p' hp1 (by omega) r
      · intro r
        have h1 : (s2 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) =
            ((s2 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (D - b)).take (u * b) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, hs2_aux_take, List.take_take, Nat.min_eq_left (by omega)]; exact hSp0_bot r
  obtain ⟨s3, topAssign', lowGrp', hr_ex, hs3_jcur, hs3_core, hs3_aux_full, hta'_card, hta'_inj,
    hs3_low_top, hs3_high_top, hs3_low_cnt, hs3_low_spec, hs3_Sp_gt, hs3_Sp_le, hs3_Sp0_bot⟩ := hmid_exchange
  -- 4. Step B: pop h holders of (p_cur, q_cur) from aux into empty core j_cur (d moves)!
  let holdersB : List (Fin d) := (Finset.univ.filter (fun i : Fin d => topAssign' i = q_cur)).toList
  have hholdB_nod : holdersB.Nodup := Finset.nodup_toList _
  have hholdB_len : holdersB.length = h := by simp [holdersB, Finset.length_toList, hta'_card]
  let srcsB : List (Fin (z + 1) × List (Fin (z + 1))) :=
    holdersB.map (fun i => (h2Aux hb1 i, List.replicate b (evColor p_cur q_cur)))
  have hsrcsB_fst : srcsB.map Prod.fst = holdersB.map (h2Aux hb1) := by simp [srcsB, Function.comp_def]
  have hsrcsB_sum : (srcsB.map (fun q => q.2.length)).sum = d := by
    simp only [srcsB, List.map_map, Function.comp_def, List.length_replicate,
      List.map_const', List.sum_replicate, smul_eq_mul, hholdB_len]; rfl
  obtain ⟨s4, hr_B, hs4_jcur, hs4_h, hs4_other⟩ :=
    pop_slices_to_one (dst := h2Core hb1 j_cur) srcsB s3
      (by rw [hsrcsB_fst]; exact hholdB_nod.map (h2Aux_inj hb1))
      (by rw [hsrcsB_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j_cur i hi.symm)
      (fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hta : topAssign' i = q_cur := by simpa [holdersB] using hi
        refine ⟨(s3 (h2Aux hb1 i)).take (D - b), ?_⟩
        have hd := hs3_high_top i (by rw [hta])
        rw [hta] at hd
        rw [← hd, List.take_append_drop])
      (by rw [hs3_jcur, List.length_nil, zero_add, hsrcsB_sum]; omega)
  -- Verify EvInv (e_idx + 1) s4 topAssign' lowGrp'!
  refine ⟨s4, topAssign', lowGrp', ?_, ?_⟩
  · have htot := reachLe_trans (reachLe_trans (reachLe_trans hr_sim hr_A) hr_ex) hr_B
    refine reachLe_mono ?_ htot
    rw [hdstsA_sum, hsrcsB_sum]
    change (t_cur - t_prev) + d + (if (e_idx + 1) % b = 0 then (2 * h - 3) * b * b + 4000 * b * b * bitLen D else 0) + d ≤
      (t_cur - t_prev) + 2 * d + (if (e_idx + 1) % b = 0 then (2 * h - 3) * b * b + 4000 * b * b * bitLen D else 0)
    omega
  · refine ⟨?_, hta'_card, hta'_inj, ?_, ?_, ?_, ?_, hs3_low_cnt, hs3_low_spec, ?_, ?_, ?_⟩
    · intro j
      by_cases hjj : j = j_cur
      · subst hjj
        have hsymm : (ev.symm j_cur).val = e_idx + 1 := by dsimp [j_cur]; rw [Equiv.symm_apply_apply]
        have hemp_cur : P (τ (ev ⟨e_idx + 1, he1⟩)) ⟨j_cur.val, by omega⟩ = [] := (hτ_spec j_cur).2
        simp only [hsymm, le_refl, ↓reduceIte, hemp_cur, List.map_nil, List.append_nil]
        rw [hs4_jcur, hs3_jcur, List.nil_append]
        have hfm : srcsB.flatMap (fun p => p.2.reverse) = List.replicate d (evColor p_cur q_cur) := by
          have haux : ∀ L : List (Fin d),
              (L.map (fun i => (h2Aux hb1 i, List.replicate b (evColor p_cur q_cur)))).flatMap (fun p => p.2.reverse) =
              List.replicate (L.length * b) (evColor p_cur q_cur) := by
            intro L; induction L with
            | nil => simp
            | cons a tl ihtl =>
              simp only [List.map_cons, List.flatMap_cons, List.reverse_replicate, ihtl, List.length_cons]
              rw [← List.replicate_add, show b + tl.length * b = (tl.length + 1) * b by ring]
          simpa [srcsB, hholdB_len, d] using haux holdersB
        rw [hfm]
        have hcol_eq : evColor p_cur q_cur = h2HighCol hb1 (σ' j_cur) := by
          rw [hev_col p_cur q_cur]; dsimp only [j_cur]
          have hfin : (⟨p_cur.val * b + q_cur.val, by
            have hp : p_cur.val + 1 ≤ b := p_cur.isLt
            have := Nat.mul_le_mul_right b hp
            have : (p_cur.val + 1) * b = p_cur.val * b + b := by ring
            omega⟩ : Fin (b * b)) = ⟨e_idx + 1, he1⟩ := by
            ext; dsimp only [p_cur, q_cur]
            have := Nat.div_add_mod (e_idx + 1) b
            rw [mul_comm] at this; exact this
          rw [hfin]
        rw [hcol_eq]
      · have hne : h2Core (h := h) hb1 j ≠ h2Core hb1 j_cur := fun h => hjj (h2Core_inj hb1 h)
        have hnot : h2Core (h := h) hb1 j ∉ srcsB.map Prod.fst := by
          rw [hsrcsB_fst]; intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hi.symm
        rw [hs4_other _ hne hnot, hs3_core j hjj]
        have hne_idx : (ev.symm j).val ≠ e_idx + 1 := fun h0 => hjj (by
          have : ev.symm j = ⟨e_idx + 1, he1⟩ := by ext; exact h0
          rw [← Equiv.apply_symm_apply ev j, this])
        have hiff : (ev.symm j).val ≤ e_idx ↔ (ev.symm j).val ≤ e_idx + 1 := by omega
        dsimp only [coreBotPrev]; simp only [hiff]; rfl
    · intro i hi
      have hm : i ∈ holdersB := by simpa [holdersB] using hi
      rw [hs4_h _ (List.mem_map_of_mem hm), List.length_take, hs3_aux_full i, List.length_replicate]; omega
    · intro i hi
      have hnot : h2Aux (h := h) hb1 i ∉ srcsB.map Prod.fst := by
        rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        exact hi (by rw [← h2Aux_inj hb1 heq]; simpa [holdersB] using hi')
      rw [hs4_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot, hs3_aux_full i]
    · intro i hlt
      have hne : topAssign' i ≠ q_cur := fun h0 => by rw [h0] at hlt; omega
      have hnot : h2Aux (h := h) hb1 i ∉ srcsB.map Prod.fst := by
        rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        exact hne (by rw [← h2Aux_inj hb1 heq]; simpa [holdersB] using hi')
      rw [hs4_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot]
      exact hs3_low_top i hlt
    · intro i hgt
      have hne : topAssign' i ≠ q_cur := fun h0 => by rw [h0] at hgt; omega
      have hnot : h2Aux (h := h) hb1 i ∉ srcsB.map Prod.fst := by
        rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        exact hne (by rw [← h2Aux_inj hb1 heq]; simpa [holdersB] using hi')
      rw [hs4_other _ (h2Core_ne_aux hb1 j_cur i).symm hnot]
      exact hs3_high_top i hgt.le
    · intro p' hp' r
      by_cases hmh : Sp p' r ∈ holdersB
      · rw [hs4_h _ (List.mem_map_of_mem hmh), hs3_aux_full, List.length_replicate, List.take_take, min_self]
        exact hs3_Sp_gt p' hp' r
      · have hnot : h2Aux (h := h) hb1 (Sp p' r) ∉ srcsB.map Prod.fst := by
          rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm; exact hmh (h2Aux_inj hb1 heq ▸ hi')
        rw [hs4_other _ (h2Core_ne_aux hb1 j_cur _).symm hnot]
        exact hs3_Sp_gt p' hp' r
    · intro p' hp1 hp2 r
      by_cases hmh : Sp p' r ∈ holdersB
      · rw [hs4_h _ (List.mem_map_of_mem hmh), hs3_aux_full, List.length_replicate, List.take_take, min_self]
        exact hs3_Sp_le p' hp1 hp2 r
      · have hnot : h2Aux (h := h) hb1 (Sp p' r) ∉ srcsB.map Prod.fst := by
          rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm; exact hmh (h2Aux_inj hb1 heq ▸ hi')
        rw [hs4_other _ (h2Core_ne_aux hb1 j_cur _).symm hnot]
        exact hs3_Sp_le p' hp1 hp2 r
    · intro r
      by_cases hmh : Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩ ∈ holdersB
      · have hle_ub : u * b ≤ D - b := by omega
        change (s4 (h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩))).take (u * b) = expBot hb1 ⟨r.val, by omega⟩
        rw [hs4_h _ (List.mem_map_of_mem hmh), hs3_aux_full, List.length_replicate, List.take_take, Nat.min_eq_left hle_ub]
        exact hs3_Sp0_bot r
      · have hnot : h2Aux (h := h) hb1 (Sp ⟨0, hb1⟩ ⟨r.val, by omega⟩) ∉ srcsB.map Prod.fst := by
          rw [hsrcsB_fst]; intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm; exact hmh (h2Aux_inj hb1 heq ▸ hi')
        rw [hs4_other _ (h2Core_ne_aux hb1 j_cur _).symm hnot]
        exact hs3_Sp0_bot r
-- Complete Sections IV & V: from sec3Config to post-simulation config s45!
lemma phase45_simulate {b h L : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    {P : ℕ → Config (b * b - 1)} {σ : Equiv.Perm (Fin (b * b - 1 + 1))}
    (hP0 : P 0 = init (b * b - 1))
    (hPL : ∀ j, P L j = List.replicate (b * b - 1) (σ j))
    (hpath : IsPath (b * b - 1) L P)
    (hemp : ∀ j : Fin (b * b - 1 + 1), ∃ t ≤ L, P t j = []) :
    ∃ (ev : Fin (b * b) ≃ Fin (b * b)),
      ev ⟨0, Nat.mul_pos (by omega) (by omega)⟩ = ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ∧
      let highBatch : Fin (b * b) → Fin b := fun c =>
        ⟨(ev.symm ⟨(σ.symm ⟨c.val, by have := Nat.mul_pos (show 1 ≤ b by omega) (show 1 ≤ b by omega); omega⟩).val,
          by have := Nat.mul_pos (show 1 ≤ b by omega) (show 1 ≤ b by omega); omega⟩).val / b,
          (Nat.div_lt_iff_lt_mul (show 1 ≤ b by omega)).mpr (ev.symm _).isLt⟩
      ∃ (s45 : Config (b * b - 1 + h * b)) (openHoles : List (Fin (h * b))),
        ReachLe (b * b - 1 + h * b)
          (L + 2 * (h * b) * (b * b - 1) + (b - 1) * (2 * h - 3) * b * b +
            6000 * b * b * b * bitLen (b * b - 1 + h * b + 1))
          (sec3Config (by omega) hh2 highBatch) s45 ∧
        (∀ j : Fin (b * b), s45 (h2Core (by omega) j) =
          List.replicate (b * b - 1 + h * b) (h2HighCol (by omega)
            ⟨(σ ⟨j.val, by have := Nat.mul_pos (show 1 ≤ b by omega) (show 1 ≤ b by omega); omega⟩).val,
              by have := Nat.mul_pos (show 1 ≤ b by omega) (show 1 ≤ b by omega); omega⟩)) ∧
        openHoles.Nodup ∧ openHoles.length = h ∧
        (∀ i ∈ openHoles, (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1 - b) ∧
        (∀ i : Fin (h * b), i ∉ openHoles → (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1) ∧
        (∀ p : Fin b, 0 < p.val → ∀ r : Fin (h - 1),
          (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
            (b * b - 1 + h * b + 1 - b) =
            expBot (by omega) ⟨r.val, by omega⟩ ++
              (lowGroup (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c)) ∧
        (∀ r : Fin (h - 1),
          (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (⟨0, by omega⟩, ⟨r.val, by omega⟩)))).take
            ((h - 1) * b) = expBot (by omega) ⟨r.val, by omega⟩) := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hy1 : y + 1 = b * b := by dsimp [y]; omega
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb' : (h - 1) * b + b = h * b := by
    have hh1 : h = (h - 1) + 1 := by omega
    conv_rhs => rw [hh1]
    ring
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  -- Cast between Fin (y + 1) and Fin (b * b)
  let castToY : Fin (b * b) ≃ Fin (y + 1) := finCongr hy1.symm
  let σ' : Equiv.Perm (Fin (b * b)) := castToY.trans (σ.trans castToY.symm)
  -- Define first-empty times τ : Fin (b * b) → ℕ
  let τ : Fin (b * b) → ℕ := fun j => Nat.find (hemp (castToY j))
  have hτ_spec : ∀ j : Fin (b * b), τ j ≤ L ∧ P (τ j) (castToY j) = [] :=
    fun j => Nat.find_spec (hemp (castToY j))
  have hτ_min : ∀ j : Fin (b * b), ∀ t < τ j, P t (castToY j) ≠ [] := by
    intro j t ht h0
    exact Nat.find_min (hemp (castToY j)) ht ⟨le_trans ht.le (hτ_spec j).1, h0⟩
  have hτ_zero : τ ⟨0, hb2⟩ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    refine ⟨Nat.zero_le L, ?_⟩
    rw [hP0]
    have h0 : castToY ⟨0, hb2⟩ = 0 := by ext; rfl
    simp [init, h0]
  have hτ_inj : Function.Injective τ := by
    intro j1 j2 heq
    by_contra hne
    have hinv := path_invariants hP0 hpath (τ j1) (hτ_spec j1).1
    have hfull1 := empty_implies_others_full hinv.1 hinv.2 (hτ_spec j1).2
    have hne_y : castToY j2 ≠ castToY j1 := fun h => hne (castToY.injective h).symm
    have hlen := hfull1 (castToY j2) hne_y
    have hemp2 : P (τ j1) (castToY j2) = [] := heq ▸ (hτ_spec j2).2
    rw [hemp2, List.length_nil] at hlen; omega
  obtain ⟨ev, hev_strict⟩ := exists_sorted_equiv τ hτ_inj
  have hev0 : ev ⟨0, hb2⟩ = ⟨0, hb2⟩ := by
    by_contra hne
    let k0 := ev.symm ⟨0, hb2⟩
    have hk0_pos : (⟨0, hb2⟩ : Fin (b * b)) < k0 := by
      apply Fin.lt_def.mpr
      have hk0_ne : k0 ≠ ⟨0, hb2⟩ := fun h => hne (by have h1 : ev k0 = ⟨0, hb2⟩ := Equiv.apply_symm_apply ev ⟨0, hb2⟩; rwa [h] at h1)
      have hk0_v : k0.val ≠ 0 := fun h0 => hk0_ne (by ext; exact h0)
      dsimp; omega
    have hlt := hev_strict ⟨0, hb2⟩ k0 hk0_pos
    rw [Equiv.apply_symm_apply, hτ_zero] at hlt
    omega
  -- Define highBatch and evColor!
  let highBatch : Fin (b * b) → Fin b := fun c =>
    ⟨(ev.symm (σ'.symm c)).val / b, (Nat.div_lt_iff_lt_mul hb1).mpr (ev.symm (σ'.symm c)).isLt⟩
  have hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb1 highBatch p).length = b :=
    highGroupSeq_length_of_bij hb1 ev σ'
  let evColor : Fin b → Fin b → Fin (z + 1) := fun p q =>
    h2HighCol hb1 (σ' (ev ⟨p.val * b + q.val, by
      have hp : p.val + 1 ≤ b := p.isLt
      have := Nat.mul_le_mul_right b hp
      have : (p.val + 1) * b = p.val * b + b := by ring
      omega⟩))
  have hev_perm : ∀ p : Fin b, ((List.finRange b).map (evColor p)).Perm (highGroupSeq hb1 highBatch p) := by
    intro p
    have hnod1 : ((List.finRange b).map (evColor p)).Nodup := by
      apply List.Nodup.map _ (List.nodup_finRange b)
      intro q1 q2 heq
      have h1 := ev.injective (σ'.injective (h2HighCol_inj hb1 heq))
      have hv := congrArg Fin.val h1; dsimp at hv
      ext; omega
    have hnod2 : (highGroupSeq (h := h) hb1 highBatch p).Nodup :=
      ((List.nodup_finRange _).filter _).map (h2HighCol_inj (h := h) hb1)
    apply (List.perm_ext_iff_of_nodup hnod1 hnod2).mpr
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, highGroupSeq, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨σ' (ev ⟨p.val * b + q.val, by
        have hp : p.val + 1 ≤ b := p.isLt
        have := Nat.mul_le_mul_right b hp
        have : (p.val + 1) * b = p.val * b + b := by ring
        omega⟩), ?_, rfl⟩
      dsimp [highBatch]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      ext; dsimp; rw [mul_comm, Nat.mul_add_div hb1, Nat.div_eq_of_lt q.isLt, add_zero]
    · rintro ⟨c, hbc, rfl⟩
      let idx := ev.symm (σ'.symm c)
      let q : Fin b := ⟨idx.val % b, Nat.mod_lt _ hb1⟩
      refine ⟨q, ?_⟩
      dsimp [evColor]
      have hdiv : idx.val / b = p.val := congrArg Fin.val hbc
      have hidx_eq : (⟨p.val * b + q.val, by
        have hp : p.val + 1 ≤ b := p.isLt
        have := Nat.mul_le_mul_right b hp
        have : (p.val + 1) * b = p.val * b + b := by ring
        omega⟩ : Fin (b * b)) = idx := by
        ext; dsimp [q]; rw [← hdiv]; have := Nat.div_add_mod idx.val b; rw [mul_comm] at this; linarith only [this]
      rw [hidx_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- Simplify highBatch match in the return type
  have hhb_match : highBatch = (fun c =>
      ⟨(ev.symm ⟨(σ.symm ⟨c.val, by omega⟩).val, by omega⟩).val / b,
        (Nat.div_lt_iff_lt_mul hb1).mpr (ev.symm _).isLt⟩) := by
    funext c; rfl
  refine ⟨ev, hev0, ?_⟩
  rw [← hhb_match]
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  obtain ⟨sEv0, topAssign0, hr_b0ev0, hsEv0_core0, hsEv0_core_pos, htop0_card, htop0_Sp1_inj,
      hsEv0_open_len, hsEv0_full_len, hsEv0_high_top, hsEv0_Sp_gt, hsEv0_Sp0_bot⟩ :=
    phase45_batch0_setup hb hh2 hhb highBatch hcard evColor hev_perm
  have hEvInv0 : P45EvInv hb hh2 P σ' τ ev highBatch evColor 0 hb2 sEv0 topAssign0 (fun _ => ⟨0, by omega⟩) := by
    dsimp only [P45EvInv]
    simp only [Nat.zero_div, Nat.zero_mod]
    refine ⟨?_, htop0_card, fun _ => htop0_Sp1_inj, hsEv0_open_len, hsEv0_full_len,
      fun i hi => by simp at hi, hsEv0_high_top, fun r => by simp,
      fun _ _ hr => by simp at hr, hsEv0_Sp_gt, fun p' hp1 hp2 => by simp at hp2; omega, hsEv0_Sp0_bot⟩
    intro j
    have ht0 : τ (ev ⟨0, hb2⟩) = 0 := by rw [hev0]; exact hτ_zero
    rw [ht0, hP0]
    by_cases hj0 : j = ⟨0, hb2⟩
    · subst hj0
      have hev_s : ev.symm ⟨0, hb2⟩ = ⟨0, hb2⟩ := by rw [← hev0, Equiv.symm_apply_apply]; exact hev0.symm
      have hc0 : (⟨0, by omega⟩ : Fin (y + 1)) = 0 := by ext; rfl
      simp only [hev_s, le_refl, ↓reduceIte, hc0, init, List.map_nil, List.append_nil]
      rw [hsEv0_core0]; dsimp only [evColor]
      have h0fin : (⟨(⟨0, hb1⟩ : Fin b).val * b + (⟨0, hb1⟩ : Fin b).val, by
        have hp : (⟨0, hb1⟩ : Fin b).val + 1 ≤ b := (⟨0, hb1⟩ : Fin b).isLt
        have := Nat.mul_le_mul_right b hp
        have : ((⟨0, hb1⟩ : Fin b).val + 1) * b = (⟨0, hb1⟩ : Fin b).val * b + b := by ring
        omega⟩ : Fin (b * b)) = ⟨0, hb2⟩ := by ext; simp
      rw [h0fin, hev0]
    · have hev_pos : ¬ ((ev.symm j).val ≤ 0) := by
        intro hle
        have h0 : ev.symm j = ⟨0, hb2⟩ := by ext; dsimp; omega
        exact hj0 (by rw [← Equiv.apply_symm_apply ev j, h0, hev0])
      have hjv : j.val ≠ 0 := fun h0 => hj0 (by ext; exact h0)
      have hcy_ne0 : (⟨j.val, by omega⟩ : Fin (y + 1)) ≠ 0 := fun h0 => hjv (congrArg Fin.val h0)
      simp only [hev_pos, ↓reduceIte, init, hcy_ne0]
      rw [hsEv0_core_pos j hj0]
      have hfr_eq : (List.finRange (y + 1)).map (fun c => h2HighCol (h := h) hb1 ⟨c.val, by omega⟩) =
          (List.finRange (b * b)).map (h2HighCol (h := h) hb1) := by
        apply List.ext_getElem (by simp [hy1])
        intro k hk1 hk2; simp [h2HighCol]
      rw [hfr_eq, finRange_eq_low_append_high_h2 hb1]
  -- Induct over e_idx = 0 .. b * b - 1!
  have hev_loop : ∀ (m : ℕ) (hm : m < b * b),
      ∃ s topAssign lowGrp,
        ReachLe z (τ (ev ⟨m, hm⟩) + 2 * d * m + (m / b) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D)) sEv0 s ∧
        P45EvInv hb hh2 P σ' τ ev highBatch evColor m hm s topAssign lowGrp := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : τ (ev ⟨0, hm⟩) = 0 := by rw [hev0]; exact hτ_zero
      exact ⟨sEv0, topAssign0, fun _ => ⟨0, by omega⟩, by simp [h0, reachLe_refl], hEvInv0⟩
    | succ m' ih =>
      intro hm
      obtain ⟨s, ta, lg, hr, hinv⟩ := ih (by omega)
      obtain ⟨s', ta', lg', hr_st, hinv'⟩ :=
        phase45_event_step hb hh2 hhb hP0 hpath σ' τ hτ_spec ev hev_strict highBatch evColor hev_perm (fun _ _ => rfl) m' hm s ta lg hinv
      refine ⟨s', ta', lg', ?_, hinv'⟩
      have htot := reachLe_trans hr hr_st
      refine reachLe_mono ?_ htot
      have ht_le : τ (ev ⟨m', by omega⟩) ≤ τ (ev ⟨m' + 1, hm⟩) :=
        (hev_strict ⟨m', by omega⟩ ⟨m' + 1, hm⟩ (by simp)).le
      have hdiv_step : (m' + 1) / b = m' / b + if (m' + 1) % b = 0 then 1 else 0 := by
        have h1 := Nat.div_add_mod m' b
        have h2 := Nat.div_add_mod (m' + 1) b
        have hm1 : m' % b < b := Nat.mod_lt _ hb1
        have hm2 : (m' + 1) % b < b := Nat.mod_lt _ hb1
        split_ifs with h0
        · rw [h0, add_zero] at h2
          have hme : m' % b = b - 1 := by
            have hmod1 : (m' % b + 1) % b = 0 := by
              rw [← Nat.mod_eq_of_lt (show 1 < b by omega), ← Nat.add_mod]; exact h0
            by_cases hlt : m' % b + 1 < b
            · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
            · omega
          have hme' : m' % b + 1 = b := by omega
          nlinarith only [h1, h2, hme', hb1]
        · have hms : (m' + 1) % b = m' % b + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]
            by_cases hl : m' % b + 1 < b
            · exact Nat.mod_eq_of_lt hl
            · exfalso
              have hm0 : m' % b + 1 = b := by omega
              have hmod1 : (m' + 1) % b = (m' % b + 1) % b := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < b by omega)]
              rw [hm0, Nat.mod_self] at hmod1; exact h0 hmod1
          nlinarith only [h1, h2, hms, hb1]
      change τ (ev ⟨m', by omega⟩) + 2 * d * m' + (m' / b) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D) +
          ((τ (ev ⟨m' + 1, hm⟩) - τ (ev ⟨m', by omega⟩)) + 2 * d +
            (if (m' + 1) % b = 0 then (2 * h - 3) * b * b + 4000 * b * b * bitLen D else 0)) ≤
        τ (ev ⟨m' + 1, hm⟩) + 2 * d * (m' + 1) + ((m' + 1) / b) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D)
      rw [hdiv_step]
      have hτ_add : τ (ev ⟨m', by omega⟩) + (τ (ev ⟨m' + 1, hm⟩) - τ (ev ⟨m', by omega⟩)) = τ (ev ⟨m' + 1, hm⟩) := by omega
      have h2d : 2 * d * m' + 2 * d = 2 * d * (m' + 1) := by ring
      split_ifs
      · have hmul : (m' / b + 1) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D) =
            (m' / b) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D) + ((2 * h - 3) * b * b + 4000 * b * b * bitLen D) := by ring
        linarith only [hτ_add, h2d, hmul]
      · simp only [add_zero]; linarith only [hτ_add, h2d]
  obtain ⟨sLastEv, taEnd, lgEnd, hr_evloop, hinvEnd⟩ := hev_loop y (by dsimp [y]; omega)
  obtain ⟨hcoreEnd, htaEnd_card, _, hopenEnd, hfullEnd, _, _, _, _, _, hSpEnd_le, hSp0End⟩ := hinvEnd
  -- 5. Final core simulation segment from τ (ev y) to L!
  have hall_swapped : ∀ j : Fin (b * b), (ev.symm j).val ≤ y := by intro j; have := (ev.symm j).isLt; omega
  let coreBotEnd : Fin (b * b) → List (Fin (z + 1)) := fun j => List.replicate d (h2HighCol hb1 (σ' j))
  have hcoreEnd' : ∀ j : Fin (b * b),
      sLastEv (h2Core hb1 j) = coreBotEnd j ++ (P (τ (ev ⟨y, by omega⟩)) ⟨j.val, by omega⟩).map (fun c => h2HighCol hb1 ⟨c.val, by omega⟩) := by
    intro j; simpa [coreBotEnd, hall_swapped j] using hcoreEnd j
  obtain ⟨s45, hr_tail, hs45_core, hs45_aux⟩ :=
    sim_core_steps hb1 hpath coreBotEnd (fun _ => List.length_replicate)
      (τ (ev ⟨y, by omega⟩)) L (hτ_spec _).1 le_rfl sLastEv hcoreEnd'
  -- Assemble final result!
  let openHoles := (Finset.univ.filter (fun i : Fin d => taEnd i = ⟨y % b, Nat.mod_lt _ hb1⟩)).toList
  have hy_div : y / b = b - 1 := by
    have : y = (b - 1) * b + (b - 1) := by
      have : b * b = (b - 1) * b + b := by
        have h1 : (b - 1) + 1 = b := by omega
        calc b * b = ((b - 1) + 1) * b := by rw [h1]
          _ = (b - 1) * b + b := by ring
      dsimp [y]; omega
    rw [this, mul_comm (b - 1) b, Nat.mul_add_div hb1, Nat.div_eq_of_lt (by omega : b - 1 < b), add_zero]
  refine ⟨s45, openHoles, ?_, ?_, Finset.nodup_toList _, by dsimp only [openHoles]; rw [Finset.length_toList, htaEnd_card], ?_, ?_, ?_, ?_⟩
  · have htot := reachLe_trans (reachLe_trans hr_b0ev0 hr_evloop) hr_tail
    refine reachLe_mono ?_ htot
    rw [hy_div]
    have htau_le : τ (ev ⟨y, by omega⟩) ≤ L := (hτ_spec _).1
    have hdiv_b : b * b * b / D ≤ b :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have hD_le : D ≤ 2 * b * b := by
      have h1 : h * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      have h2 : 2 * b * b = b * b + b * b := by ring
      omega
    have hbl_pos : 1 ≤ bitLen D := by unfold bitLen; omega
    have hB0_bd : 300 * (b * b * b / D + 1) * D * bitLen D ≤ 1200 * b * b * b * bitLen D := by
      have : b * b * b / D + 1 ≤ 2 * b := by omega
      calc 300 * (b * b * b / D + 1) * D * bitLen D
          ≤ 300 * (2 * b) * (2 * b * b) * bitLen D := by gcongr
        _ = 1200 * b * b * b * bitLen D := by ring
    have hd_bd : d ≤ 100 * b * b * b * bitLen D := by
      have : d ≤ b * b * b := by
        have h1 : h ≤ b := by omega
        have h2 : d ≤ b * b := Nat.mul_le_mul_right b h1
        nlinarith only [h2, hb]
      calc d ≤ b * b * b := this
        _ ≤ 100 * b * b * b * 1 := by linarith
        _ ≤ 100 * b * b * b * bitLen D := Nat.mul_le_mul_left _ hbl_pos
    have hex_bd : (b - 1) * (4000 * b * b * bitLen D) ≤ 4000 * b * b * b * bitLen D := by
      have : b - 1 ≤ b := Nat.sub_le b 1
      calc (b - 1) * (4000 * b * b * bitLen D)
          ≤ b * (4000 * b * b * bitLen D) := Nat.mul_le_mul_right _ this
        _ = 4000 * b * b * b * bitLen D := by ring
    have hmul_ex : (b - 1) * ((2 * h - 3) * b * b + 4000 * b * b * bitLen D) =
        (b - 1) * (2 * h - 3) * b * b + (b - 1) * (4000 * b * b * bitLen D) := by ring
    rw [hmul_ex]
    have htau_add : τ (ev ⟨y, by omega⟩) + (L - τ (ev ⟨y, by omega⟩)) = L := by omega
    have hsum_bd : 1200 * b * b * b * bitLen D + 100 * b * b * b * bitLen D + 4000 * b * b * b * bitLen D ≤ 6000 * b * b * b * bitLen D := by linarith
    change 300 * (b * b * b / D + 1) * D * bitLen D + d +
        (τ (ev ⟨y, by omega⟩) + 2 * d * y + ((b - 1) * (2 * h - 3) * b * b + (b - 1) * (4000 * b * b * bitLen D))) +
        (L - τ (ev ⟨y, by omega⟩)) ≤
      L + 2 * d * y + (b - 1) * (2 * h - 3) * b * b + 6000 * b * b * b * bitLen D
    linarith only [htau_add, hB0_bd, hd_bd, hex_bd, hsum_bd]
  · intro j
    rw [hs45_core j, hPL ⟨j.val, by omega⟩, List.map_replicate]
    have hsig : h2HighCol (h := h) hb1 (σ' j) = h2HighCol (h := h) hb1 ⟨(σ ⟨j.val, by omega⟩).val, by omega⟩ := rfl
    rw [← hsig]
    dsimp [coreBotEnd]
    rw [← List.replicate_add]
    congr 1; dsimp [z, y, d]; omega
  · intro i hi; rw [hs45_aux i]; exact hopenEnd i (by simpa [openHoles] using hi)
  · intro i hi; rw [hs45_aux i]; exact hfullEnd i (by intro h0; exact hi (by simpa [openHoles] using h0))
  · intro p hp r
    rw [hs45_aux]
    have hle : p.val ≤ y / b := by rw [hy_div]; omega
    have hres := hSpEnd_le p hp hle ⟨r.val, by omega⟩
    simpa [r.isLt] using hres
  · intro r; rw [hs45_aux]; exact hSp0End r

-- ============================================================================
-- Section 7: Section VI (Final Cleanup & Low-Color Merge) and Proof of H2
-- ============================================================================

-- Helper: global multiset of init z has exact count z for every color c : Fin (z + 1)!
lemma init_global_multiset (z : ℕ) :
    Finset.univ.sum (fun idx : Fin (z + 1) => Multiset.ofList (init z idx)) =
    z • Multiset.ofList (List.finRange (z + 1)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (z + 1)))]
  simp only [init, ↓reduceIte, Multiset.coe_nil, zero_add]
  have hcongr : (Finset.univ.erase (0 : Fin (z + 1))).sum (fun idx =>
      Multiset.ofList (if idx = 0 then [] else List.finRange (z + 1))) =
      (Finset.univ.erase (0 : Fin (z + 1))).sum (fun _ => Multiset.ofList (List.finRange (z + 1))) :=
    Finset.sum_congr rfl (fun idx hidx => by simp [Finset.ne_of_mem_erase hidx])
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

-- Helper: global multiset of a full+empty config where every non-empty stack i holds
-- List.replicate z (π i) ++ [π e] equals init_global_multiset z (for any perm π)!
lemma goal_plus_top_multiset {z : ℕ} (e : Fin (z + 1)) (π : Equiv.Perm (Fin (z + 1))) :
    Finset.univ.sum (fun idx : Fin (z + 1) =>
      Multiset.ofList (if idx = e then [] else List.replicate z (π idx) ++ [π e])) =
    z • Multiset.ofList (List.finRange (z + 1)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp only [↓reduceIte, Multiset.coe_nil, zero_add]
  have hcongr : (Finset.univ.erase e).sum (fun idx =>
      Multiset.ofList (if idx = e then [] else List.replicate z (π idx) ++ [π e])) =
      (Finset.univ.erase e).sum (fun idx =>
        Multiset.ofList (List.replicate z (π idx)) + ({π e} : Multiset (Fin (z + 1)))) :=
    Finset.sum_congr rfl (fun idx hidx => by
      simp only [Finset.ne_of_mem_erase hidx, ↓reduceIte]; exact (Multiset.coe_add _ _).symm)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hrep : ∀ c : Fin (z + 1), Multiset.ofList (List.replicate z c) = z • ({c} : Multiset (Fin (z + 1))) := by
    intro c; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
  simp_rw [hrep]
  have hcomb : (Finset.univ.erase e).sum (fun idx => z • ({π idx} : Multiset (Fin (z + 1)))) +
      z • ({π e} : Multiset (Fin (z + 1))) =
      Finset.univ.sum (fun idx => z • ({π idx} : Multiset (Fin (z + 1)))) := by
    conv_lhs => rw [add_comm]
    exact Finset.add_sum_erase Finset.univ (fun idx => z • ({π idx} : Multiset (Fin (z + 1)))) (Finset.mem_univ e)
  rw [hcomb, ← Finset.smul_sum]
  congr 1
  rw [Equiv.sum_comp π (fun c => ({c} : Multiset (Fin (z + 1))))]
  have hsing : ∀ L : List (Fin (z + 1)), Multiset.ofList L = (L.map (fun c => ({c} : Multiset (Fin (z + 1))))).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ihtl => simp [← ihtl]
  rw [hsing, list_finRange_map_sum]

lemma reachLe_preserves_invariants {x k : ℕ} {s t : Config x}
    (hr : ReachLe x k s t)
    (hlen : ∀ i, (s i).length ≤ x + 1)
    (hsum : ∑ i : Fin (x + 1), (s i).length = x * (x + 1)) :
    (∀ i, (t i).length ≤ x + 1) ∧ ∑ i : Fin (x + 1), (t i).length = x * (x + 1) := by
  obtain ⟨m, _, hrm⟩ := hr
  obtain ⟨P, hP0, hPm, hpath⟩ := reachIn_to_path hrm
  have hall : ∀ r ≤ m, (∀ i, (P r i).length ≤ x + 1) ∧ ∑ i : Fin (x + 1), (P r i).length = x * (x + 1) := by
    intro r; induction r with
    | zero => intro _; rw [hP0]; exact ⟨hlen, hsum⟩
    | succ r' ih =>
      intro hr'
      obtain ⟨hl, hs⟩ := ih (by omega)
      exact move_preserves_invariants (hpath r' (by omega)) hl hs
  rw [← hPm]; exact hall m le_rfl

-- Helper: from ANY sF with sF 0 = [] and sF idx = replicate z (π idx) ++ [π 0], reach Goal z in z moves!
lemma phase6_finish_step {z : ℕ} (π : Equiv.Perm (Fin (z + 1))) (sF : Config z)
    (hsF0 : sF 0 = [])
    (hsF_ne : ∀ idx, idx ≠ (0 : Fin (z + 1)) → sF idx = List.replicate z (π idx) ++ [π 0]) :
    ∃ t, ReachLe z z sF t ∧ Goal z t := by
  let nonZero : List (Fin (z + 1)) := (Finset.univ.erase (0 : Fin (z + 1))).toList
  have hnz_nod : nonZero.Nodup := Finset.nodup_toList _
  have hnz_len : nonZero.length = z := by
    simp [nonZero, Finset.length_toList, Finset.card_erase_of_mem]
  have hnz_mem : ∀ idx, idx ∈ nonZero ↔ idx ≠ 0 := fun idx => by simp [nonZero]
  let srcsF : List (Fin (z + 1) × List (Fin (z + 1))) := nonZero.map (fun idx => (idx, [π 0]))
  have hsrcsF_fst : srcsF.map Prod.fst = nonZero := by simp [srcsF, Function.comp_def]
  have hsrcsF_sum : (srcsF.map (fun q => q.2.length)).sum = z := by
    simp [srcsF, Function.comp_def, hnz_len]
  obtain ⟨t, hrF, ht0, ht_nz, _⟩ :=
    pop_slices_to_one (dst := (0 : Fin (z + 1))) srcsF sF
      (hsrcsF_fst.symm ▸ hnz_nod) (hsrcsF_fst.symm ▸ fun hm => (hnz_mem 0).mp hm rfl)
      (fun q hq => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hq
        exact ⟨List.replicate z (π idx), hsF_ne idx ((hnz_mem idx).mp hidx)⟩)
      (by rw [hsF0, List.length_nil, zero_add, hsrcsF_sum]; omega)
  refine ⟨t, reachLe_mono (le_of_eq hsrcsF_sum) hrF, π, ?_⟩
  intro idx
  by_cases h0 : idx = 0
  · subst h0
    rw [ht0, hsF0, List.nil_append]
    have haux : ∀ L : List (Fin (z + 1)),
        (L.map (fun i => (i, [π 0]))).flatMap (fun q => q.2.reverse) = List.replicate L.length (π 0) := by
      intro L; induction L with
      | nil => simp
      | cons a tl ihtl => simp [ihtl, List.replicate_succ]
    simpa [srcsF, hnz_len] using haux nonZero
  · have hq_mem : (idx, [π 0]) ∈ srcsF := List.mem_map.mpr ⟨idx, (hnz_mem idx).mpr h0, rfl⟩
    rw [ht_nz _ hq_mem, hsF_ne idx h0, List.length_append, List.length_replicate, List.length_singleton]
    have hsub : z + 1 - 1 = z := by omega
    rw [hsub, List.take_append_of_le_length (by simp), List.take_replicate, min_self]

-- Step 6.1: Empty core 0 (= 0) into core 1..y (1 each) and openHoles (b each)! (z moves)
lemma phase6_step1 {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (σ' : Equiv.Perm (Fin (b * b)))
    (s45 : Config (b * b - 1 + h * b))
    (openHoles : List (Fin (h * b)))
    (hs45_glob : Finset.univ.sum (fun idx => Multiset.ofList (s45 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (init (b * b - 1 + h * b) idx)))
    (hs45_core : ∀ j : Fin (b * b),
      s45 (h2Core (by omega) j) = List.replicate (b * b - 1 + h * b) (h2HighCol (by omega) (σ' j)))
    (hopen_nod : openHoles.Nodup) (hopen_len : openHoles.length = h)
    (hopen_sz : ∀ i ∈ openHoles, (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1 - b)
    (hfull_sz : ∀ i : Fin (h * b), i ∉ openHoles → (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let colStar : Fin (z + 1) := h2HighCol (by omega) (σ' ⟨0, Nat.mul_pos (by omega) (by omega)⟩)
    ∃ s61 : Config z,
      ReachLe z z s45 s61 ∧
      s61 0 = [] ∧
      (∀ idx, idx ≠ (0 : Fin (z + 1)) → (s61 idx).length = D) ∧
      (∀ j : Fin (b * b), j.val ≠ 0 →
        s61 (h2Core (by omega) j) = List.replicate z (h2HighCol (by omega) (σ' j)) ++ [colStar]) ∧
      (∀ i : Fin d, (s61 (h2Aux (by omega) i)).take (D - b) = (s45 (h2Aux (by omega) i)).take (D - b)) ∧
      Finset.univ.sum (fun idx => Multiset.ofList (s61 idx)) = z • Multiset.ofList (List.finRange (z + 1)) := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  let colStar : Fin (z + 1) := h2HighCol hb1 (σ' ⟨0, hb2⟩)
  -- ==========================================================================
  -- Step 6.1: Empty core 0 (= 0) into core 1..y (1 each) and openHoles (b each)! (z moves)
  -- ==========================================================================
  let corePos : List (Fin (b * b)) := (List.finRange (b * b)).drop 1
  have hcorePos_nod : corePos.Nodup := List.Pairwise.drop (List.nodup_finRange (b * b))
  have hcorePos_len : corePos.length = y := by simp [corePos, y]
  have hcorePos_mem : ∀ j : Fin (b * b), j ∈ corePos ↔ j.val ≠ 0 := by
    intro j
    constructor
    · intro hj
      obtain ⟨k, hk, hjk⟩ := List.getElem_of_mem hj
      simp only [corePos, List.getElem_drop, List.getElem_finRange] at hjk
      rw [← hjk]; simp
    · intro hj
      have hk : j.val - 1 < corePos.length := by rw [hcorePos_len]; dsimp [y]; omega
      have hget : corePos[j.val - 1]'hk = j := by
        simp only [corePos, List.getElem_drop, List.getElem_finRange]; ext; dsimp; omega
      rw [← hget]; exact List.getElem_mem hk
  let dsts61 : List (Fin (z + 1) × List (Fin (z + 1))) :=
    corePos.map (fun j => (h2Core hb1 j, [colStar])) ++
    openHoles.map (fun i => (h2Aux hb1 i, List.replicate b colStar))
  have hdsts61_fst : dsts61.map Prod.fst = corePos.map (h2Core hb1) ++ openHoles.map (h2Aux hb1) := by
    simp [dsts61, List.map_append, List.map_map, Function.comp_def]
  have hdsts61_nod : (dsts61.map Prod.fst).Nodup := by
    rw [hdsts61_fst, List.nodup_append]
    refine ⟨hcorePos_nod.map (h2Core_inj hb1), hopen_nod.map (h2Aux_inj hb1), ?_⟩
    intro x hx1 y' hy2
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy2
    exact h2Core_ne_aux hb1 j i
  have hdsts61_ne0 : (0 : Fin (z + 1)) ∉ dsts61.map Prod.fst := by
    rw [hdsts61_fst, List.mem_append]; rintro (hm | hm)
    · obtain ⟨j, hj, h0⟩ := List.mem_map.mp hm
      exact (hcorePos_mem j).mp hj (congrArg Fin.val h0)
    · obtain ⟨i, _, h0⟩ := List.mem_map.mp hm
      have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
  have hdsts61_sum : (dsts61.map (fun q => q.2.length)).sum = z := by
    simp only [dsts61, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.length_singleton, List.length_replicate, List.map_const', List.sum_replicate,
      smul_eq_mul, hcorePos_len, hopen_len, mul_one]; rfl
  have hs45_0_eq : s45 0 = [] ++ dsts61.reverse.flatMap (fun q => q.2.reverse) := by
    have h0 : (0 : Fin (z + 1)) = h2Core hb1 ⟨0, hb2⟩ := by ext; rfl
    rw [h0, hs45_core ⟨0, hb2⟩, List.nil_append]
    have hrep_flat : ∀ (L : List (Fin (z + 1) × List (Fin (z + 1)))),
        (∀ q ∈ L, q.2 = List.replicate q.2.length colStar) →
        L.flatMap (fun q => q.2.reverse) = List.replicate (L.map (fun q => q.2.length)).sum colStar := by
      intro L hL; induction L with
      | nil => simp
      | cons a tl ihtl =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
        have ha := hL a List.mem_cons_self
        rw [ihtl (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
        conv_lhs => rw [ha]
        rw [List.reverse_replicate, ← List.replicate_add]
    rw [hrep_flat dsts61.reverse (fun q hq => by
      have hq' := List.mem_reverse.mp hq
      simp only [dsts61, List.mem_append, List.mem_map] at hq'
      rcases hq' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)]
    rw [List.map_reverse, List.sum_reverse, hdsts61_sum]
  have hcap61 : ∀ q ∈ dsts61, (s45 q.1).length + q.2.length ≤ D := by
    intro q hq
    simp only [dsts61, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨j, _, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [hs45_core j, List.length_replicate, List.length_singleton]
    · rw [hopen_sz i hi, List.length_replicate]; omega
  obtain ⟨s61, hr61, hs61_0, hs61_dst, hs61_other⟩ :=
    push_slices_from_one dsts61 s45 [] hdsts61_nod hdsts61_ne0 hs45_0_eq hcap61
  have hs61_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (s61 idx).length = D := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · let j : Fin (b * b) := ⟨idx.val, hlt⟩
      have heq : h2Core (h := h) hb1 j = idx := by ext; rfl
      have hj0 : j.val ≠ 0 := fun h0 => hne (by rw [← heq]; ext; exact h0)
      have hq_mem : (h2Core hb1 j, [colStar]) ∈ dsts61 :=
        List.mem_append_left _ (List.mem_map.mpr ⟨j, (hcorePos_mem j).mpr hj0, rfl⟩)
      rw [← heq, hs61_dst _ hq_mem, hs45_core j, List.length_append, List.length_replicate, List.length_singleton]
    · let i : Fin d := ⟨idx.val - b * b, by omega⟩
      have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
      rw [← heq]
      by_cases hi : i ∈ openHoles
      · have hq_mem : (h2Aux hb1 i, List.replicate b colStar) ∈ dsts61 :=
          List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hs61_dst _ hq_mem, List.length_append, hopen_sz i hi, List.length_replicate]; omega
      · have hnot : h2Aux (h := h) hb1 i ∉ dsts61.map Prod.fst := by
          rw [hdsts61_fst, List.mem_append]; rintro (hm | hm)
          · obtain ⟨j, _, hj⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hj
          · obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm; exact hi (h2Aux_inj hb1 heq' ▸ hi')
        rw [hs61_other _ (by rw [heq]; exact hne) hnot, hfull_sz i hi]
  have hs61_core : ∀ j : Fin (b * b), j.val ≠ 0 →
      s61 (h2Core hb1 j) = List.replicate z (h2HighCol hb1 (σ' j)) ++ [colStar] := by
    intro j hj
    have hq_mem : (h2Core hb1 j, [colStar]) ∈ dsts61 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j, (hcorePos_mem j).mpr hj, rfl⟩)
    rw [hs61_dst _ hq_mem, hs45_core j]
  have hs61_aux_take : ∀ i : Fin d, (s61 (h2Aux hb1 i)).take (D - b) = (s45 (h2Aux hb1 i)).take (D - b) := by
    intro i
    by_cases hi : i ∈ openHoles
    · have hq_mem : (h2Aux hb1 i, List.replicate b colStar) ∈ dsts61 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      rw [hs61_dst _ hq_mem]
      have hlen := hopen_sz i hi
      rw [List.take_left' hlen, ← hlen, List.take_length]
    · have hnot : h2Aux (h := h) hb1 i ∉ dsts61.map Prod.fst := by
        rw [hdsts61_fst, List.mem_append]; rintro (hm | hm)
        · obtain ⟨j, _, hj⟩ := List.mem_map.mp hm; exact h2Core_ne_aux hb1 j i hj
        · obtain ⟨i', hi', heq'⟩ := List.mem_map.mp hm; exact hi (h2Aux_inj hb1 heq' ▸ hi')
      rw [hs61_other _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega) hnot]
  have hs61_glob : Finset.univ.sum (fun idx => Multiset.ofList (s61 idx)) =
      z • Multiset.ofList (List.finRange (z + 1)) := by
    rw [reachLe_preserves_multiset hr61, hs45_glob, init_global_multiset]
  exact ⟨s61, reachLe_mono (le_of_eq hdsts61_sum) hr61, hs61_0, hs61_full, hs61_core, hs61_aux_take, hs61_glob⟩

-- Step 6.2: For u >= 2 (h >= 3), fill S(0, 0..u-1)'s mids via ONE top_slice_perm_of_global!
lemma phase6_step2 {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) (hu2 : 2 ≤ h - 1)
    (σ' : Equiv.Perm (Fin (b * b)))
    (s45 s61 : Config (b * b - 1 + h * b))
    (hs61_0 : s61 0 = [])
    (hs61_full : ∀ idx, idx ≠ (0 : Fin (b * b - 1 + h * b + 1)) → (s61 idx).length = b * b - 1 + h * b + 1)
    (hs61_core : ∀ j : Fin (b * b), j.val ≠ 0 →
      s61 (h2Core (by omega) j) = List.replicate (b * b - 1 + h * b) (h2HighCol (by omega) (σ' j)) ++
        [h2HighCol (by omega) (σ' ⟨0, Nat.mul_pos (by omega) (by omega)⟩)])
    (hs61_aux_take : ∀ i : Fin (h * b), (s61 (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b) =
      (s45 (h2Aux (by omega) i)).take (b * b - 1 + h * b + 1 - b))
    (hs61_glob : Finset.univ.sum (fun idx => Multiset.ofList (s61 idx)) =
      (b * b - 1 + h * b) • Multiset.ofList (List.finRange (b * b - 1 + h * b + 1)))
    (hreg_mid : ∀ p : Fin b, 0 < p.val → ∀ r : Fin (h - 1),
      (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c))
    (hb0_bot : ∀ r : Fin (h - 1),
      (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (⟨0, by omega⟩, ⟨r.val, by omega⟩)))).take
        ((h - 1) * b) = expBot (by omega) ⟨r.val, by omega⟩) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let u := h - 1
    let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv (by omega) hh2).symm (p, r)
    let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup (h := h) (by omega) r).flatMap (fun c => List.replicate b c)
    ∃ s62 : Config z,
      ReachLe z (300 * (3 * b * b * b / D + 1) * D * bitLen D) s61 s62 ∧
      s62 0 = [] ∧
      (∀ idx, idx ≠ (0 : Fin (z + 1)) → (s62 idx).length = D) ∧
      (∀ j : Fin (b * b), s62 (h2Core (by omega) j) = s61 (h2Core (by omega) j)) ∧
      (∀ (p : Fin b) (r : Fin u),
        (s62 (h2Aux (by omega) (Sp p ⟨r.val, by omega⟩))).take (D - b) =
          expBot (by omega) ⟨r.val, by omega⟩ ++ lowMid ⟨r.val, by omega⟩) := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  have hlowMid_len : ∀ r : Fin h, (lowMid r).length = b * b := by
    intro r; unfold lowMid; rw [List.length_flatMap]
    have : (lowGroup hb1 r).map (fun c => (List.replicate b c).length) = (lowGroup hb1 r).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => List.length_replicate)
    rw [this]; simp [lowGroup_length]
  let colStar : Fin (z + 1) := h2HighCol hb1 (σ' ⟨0, hb2⟩)
  have hsplit_univ : ∀ (f : Fin (z + 1) → Multiset (Fin (z + 1))),
      Finset.univ.sum f =
        Finset.univ.sum (fun j : Fin (b * b) => f (h2Core hb1 j)) +
        Finset.univ.sum (fun i : Fin d => f (h2Aux hb1 i)) := by
    intro f
    have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb1)) (Finset.univ.image (h2Aux (h := h) hb1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
      exact h2Core_ne_aux hb1 j i hi.symm
    have hunion : Finset.univ.image (h2Core (h := h) hb1) ∪ Finset.univ.image (h2Aux (h := h) hb1) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases hx : x.val < b * b
      · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
      · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ c _ h => h2Core_inj hb1 h),
      Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
  -- ------------------------------------------------------------------------
  -- Step 6.2: Fill S(0, 0..u-1)'s mids via ONE top_slice_perm_of_global!
  -- ------------------------------------------------------------------------
  let coreMS : Multiset (Fin (z + 1)) :=
    (Finset.univ.erase ⟨0, hb2⟩).sum (fun j : Fin (b * b) => Multiset.ofList (s61 (h2Core hb1 j)))
  let regBM_MS : Multiset (Fin (z + 1)) :=
    Finset.univ.sum (fun pr : Fin b × Fin u =>
      Multiset.ofList (expBot hb1 ⟨pr.2.val, by omega⟩ ++ lowMid ⟨pr.2.val, by omega⟩))
  have hsub62_le : coreMS + regBM_MS ≤ z • Multiset.ofList (List.finRange (z + 1)) := by
    rw [Multiset.le_iff_count]
    intro c
    have hfr_cnt : Multiset.count c (z • Multiset.ofList (List.finRange (z + 1))) = z := by
      rw [Multiset.count_nsmul, Multiset.coe_count, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange c), mul_one]
    rw [hfr_cnt, Multiset.count_add]
    have hcore_cnt : Multiset.count c coreMS ≤ if c.val < d then 0 else z := by
      have hsum_c : Multiset.count c coreMS =
          (Finset.univ.erase ⟨0, hb2⟩).sum (fun j : Fin (b * b) =>
            (if h2HighCol hb1 (σ' j) = c then z else 0) + (if colStar = c then 1 else 0)) := by
        dsimp [coreMS]; rw [Multiset.count_sum']
        apply Finset.sum_congr rfl; intro j hj
        have hj0 : j.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (by ext; dsimp; exact h0)
        rw [hs61_core j hj0, ← Multiset.coe_add, Multiset.count_add, Multiset.coe_count, Multiset.coe_count,
          List.count_replicate, List.count_singleton]
        dsimp only [colStar]; by_cases h1 : h2HighCol hb1 (σ' j) = c <;> by_cases h2 : h2HighCol hb1 (σ' ⟨0, hb2⟩) = c <;> simp [h1, h2, beq_iff_eq, z, y, d]
      rw [hsum_c]
      by_cases hlow : c.val < d
      · simp only [hlow, ↓reduceIte]
        apply le_of_eq; apply Finset.sum_eq_zero; intro j _
        have h1 : h2HighCol hb1 (σ' j) ≠ c := fun h => by have := congrArg Fin.val h; dsimp [h2HighCol] at this; omega
        have h2 : colStar ≠ c := fun h => by have := congrArg Fin.val h; dsimp [colStar, h2HighCol] at this; omega
        simp [h1, h2]
      · simp only [hlow, ↓reduceIte]
        rw [Finset.sum_add_distrib]
        by_cases hcs : colStar = c
        · have hzero1 : (Finset.univ.erase ⟨0, hb2⟩).sum (fun j : Fin (b * b) => if h2HighCol hb1 (σ' j) = c then z else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            have hne : h2HighCol hb1 (σ' j) ≠ c := by
              rw [← hcs]; intro heq; exact Finset.ne_of_mem_erase hj (σ'.injective (h2HighCol_inj hb1 heq))
            simp [hne]
          rw [hzero1, zero_add]
          simp only [hcs, ↓reduceIte, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        · have hzero2 : (Finset.univ.erase ⟨0, hb2⟩).sum (fun _ : Fin (b * b) => if colStar = c then 1 else 0) = 0 := by
            simp [hcs]
          rw [hzero2, add_zero]
          let j0 : Fin (b * b) := σ'.symm ⟨c.val - d, by omega⟩
          have hle1 : (Finset.univ.erase ⟨0, hb2⟩).sum (fun j : Fin (b * b) => if h2HighCol hb1 (σ' j) = c then z else 0) ≤
              Finset.univ.sum (fun j : Fin (b * b) => if j = j0 then z else 0) := by
            calc (Finset.univ.erase ⟨0, hb2⟩).sum (fun j : Fin (b * b) => if h2HighCol hb1 (σ' j) = c then z else 0)
                ≤ Finset.univ.sum (fun j : Fin (b * b) => if h2HighCol hb1 (σ' j) = c then z else 0) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              _ = Finset.univ.sum (fun j : Fin (b * b) => if j = j0 then z else 0) := by
                  apply Finset.sum_congr rfl; intro j _
                  have hiff : h2HighCol hb1 (σ' j) = c ↔ j = j0 := by
                    constructor
                    · intro h1; apply σ'.injective; rw [Equiv.apply_symm_apply]
                      ext; have := congrArg Fin.val h1; dsimp [h2HighCol] at this; dsimp; omega
                    · intro h1; subst h1; dsimp [j0]; rw [Equiv.apply_symm_apply]
                      ext; dsimp [h2HighCol]; omega
                  simp [hiff]
          rw [Finset.sum_ite_eq'] at hle1; simpa using hle1
    have hreg_cnt : Multiset.count c regBM_MS ≤ if c.val < d then D - b else 0 := by
      have hcount_one : ∀ r : Fin u,
          Multiset.count c (Multiset.ofList (expBot hb1 ⟨r.val, by omega⟩ ++ lowMid ⟨r.val, by omega⟩)) =
          if c.val < u * b ∧ c.val / b = r.val then u + b else 0 := by
        intro r
        have hrep_cnt : ∀ (L : List (Fin (z + 1))) (m : ℕ),
            Multiset.count c (Multiset.ofList (L.flatMap (fun x => List.replicate m x))) = m * L.count c := by
          intro L m; induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add, Multiset.coe_count,
              List.count_replicate, List.count_cons, ihtl]
            by_cases hac : a = c
            · subst hac; simp; ring
            · simp [hac, Ne.symm hac]
        rw [← Multiset.coe_add, Multiset.count_add]
        unfold expBot lowMid
        rw [hrep_cnt, hrep_cnt]
        have hr_lt_h : r.val < h := by have := r.isLt; dsimp [u] at this; omega
        have hlg_cnt : (lowGroup hb1 ⟨r.val, hr_lt_h⟩).count c = if c.val < u * b ∧ c.val / b = r.val then 1 else 0 := by
          have hnod_lg : (lowGroup hb1 ⟨r.val, hr_lt_h⟩).Nodup := by
            unfold lowGroup; apply List.Nodup.map _ (List.nodup_finRange b)
            intro t1 t2 heq; have := congrArg Fin.val (h2LowCol_inj hb1 heq); dsimp at this; ext; omega
          by_cases hcond : c.val < u * b ∧ c.val / b = r.val
          · simp only [hcond, ↓reduceIte]
            apply List.count_eq_one_of_mem hnod_lg
            unfold lowGroup; refine List.mem_map.mpr ⟨⟨c.val % b, Nat.mod_lt _ hb1⟩, List.mem_finRange _, ?_⟩
            ext; dsimp [h2LowCol]; rw [← hcond.2]; have := Nat.div_add_mod c.val b; linarith
          · simp only [hcond, ↓reduceIte]
            apply List.count_eq_zero.mpr
            intro hm; unfold lowGroup at hm; obtain ⟨t, _, htc⟩ := List.mem_map.mp hm
            apply hcond; rw [← htc]; dsimp [h2LowCol]
            refine ⟨by
              have hr1 : r.val + 1 ≤ u := r.isLt
              have h1 := Nat.mul_le_mul_right b hr1
              have h2 : (r.val + 1) * b = r.val * b + b := by ring
              omega,
              by rw [mul_comm _ b, Nat.mul_add_div hb1, Nat.div_eq_of_lt t.isLt, add_zero]⟩
        rw [hlg_cnt]; split_ifs <;> simp; ring
      dsimp [regBM_MS]
      rw [Multiset.count_sum', Fintype.sum_prod_type]
      simp_rw [hcount_one]
      by_cases hlt_ub : c.val < u * b
      · have hlt_d : c.val < d := by omega
        simp only [hlt_d, ↓reduceIte]
        have hinner : Finset.univ.sum (fun r : Fin u => if c.val < u * b ∧ c.val / b = r.val then u + b else 0) = u + b := by
          let r0 : Fin u := ⟨c.val / b, (Nat.div_lt_iff_lt_mul hb1).mpr hlt_ub⟩
          have hcongr : Finset.univ.sum (fun r : Fin u => if c.val < u * b ∧ c.val / b = r.val then u + b else 0) =
              Finset.univ.sum (fun r : Fin u => if r = r0 then u + b else 0) := by
            apply Finset.sum_congr rfl; intro r _
            have hiff : (c.val < u * b ∧ c.val / b = r.val) ↔ r = r0 := by
              simp only [hlt_ub, true_and, r0, Fin.ext_iff]; exact eq_comm
            simp [hiff]
          rw [hcongr, Finset.sum_ite_eq']; simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have : b * (u + b) = D - b := by nlinarith only [hD_sub]
        omega
      · have hzero : Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun r : Fin u =>
            if c.val < u * b ∧ c.val / b = r.val then u + b else 0)) = 0 := by
          simp [hlt_ub]
        rw [hzero]; omega
    split_ifs at hcore_cnt hreg_cnt <;> omega
  let rem62 : Multiset (Fin (z + 1)) := z • Multiset.ofList (List.finRange (z + 1)) - (coreMS + regBM_MS)
  have hrem62_eq : coreMS + regBM_MS + rem62 = z • Multiset.ofList (List.finRange (z + 1)) :=
    add_comm rem62 _ ▸ Multiset.sub_add_cancel hsub62_le
  -- Slice rem62.toList into: b special stacks (len D each) ++ u*b regular aux tops (len b each)!
  let specList : List (Fin d) := (List.finRange b).map (fun p => Sp p ⟨u, by omega⟩)
  let regList : List (Fin d) := ((List.finRange b).flatMap (fun p => (List.finRange u).map (fun r => Sp p ⟨r.val, by omega⟩)))
  have hspecList_len : specList.length = b := by simp [specList]
  have hregList_len : regList.length = b * u := by
    unfold regList; rw [List.length_flatMap]; simp
  have hrem62_card : rem62.card = b * D + (b * u) * b := by
    have htot := congrArg Multiset.card hrem62_eq
    simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.coe_card, List.length_finRange, smul_eq_mul] at htot
    have hcard_core : coreMS.card = y * D := by
      dsimp [coreMS]; rw [Multiset.card_sum]
      have : (Finset.univ.erase (⟨0, hb2⟩ : Fin (b * b))).sum (fun j : Fin (b * b) => (Multiset.ofList (s61 (h2Core hb1 j))).card) =
          (Finset.univ.erase (⟨0, hb2⟩ : Fin (b * b))).sum (fun _ => D) := by
        apply Finset.sum_congr rfl; intro j hj
        have hj0 : j.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (by ext; dsimp; exact h0)
        rw [Multiset.coe_card, hs61_core j hj0]; simp [D, z, y, d]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcard_reg : regBM_MS.card = (b * u) * (D - b) := by
      dsimp [regBM_MS]; rw [Multiset.card_sum]
      have : Finset.univ.sum (fun pr : Fin b × Fin u =>
          (Multiset.ofList (expBot hb1 ⟨pr.2.val, by omega⟩ ++ lowMid ⟨pr.2.val, by omega⟩)).card) =
          Finset.univ.sum (fun _ : Fin b × Fin u => D - b) := by
        apply Finset.sum_congr rfl; intro pr _
        rw [Multiset.coe_card, List.length_append, expBot_length, hlowMid_len]; dsimp [u] at hD_sub; omega
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    change coreMS.card + regBM_MS.card + rem62.card = z * D at htot
    rw [hcard_core, hcard_reg] at htot
    have h1 : y * D + (b * u) * (D - b) + (b * D + (b * u) * b) = z * D := by
      have hdu : (b * u) * (D - b) + (b * u) * b = (b * u) * D := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hzy : y + b * u + b = z := by dsimp [z, d]; nlinarith only [hhb_split]
      nlinarith only [hdu, hzy]
    omega
  let lens62 := specList.map (fun _ => D) ++ regList.map (fun _ => b)
  have hlen62_sum : lens62.sum = rem62.toList.length := by
    simp [lens62, hspecList_len, hregList_len, hrem62_card]
  let slices62 := sliceList lens62 rem62.toList
  have hsl62_len : slices62.length = b + b * u := by
    simp [slices62, sliceList_length, lens62, hspecList_len, hregList_len]
  -- Define s62 : Config z!
  let s62 : Config z := fun idx =>
    if hlt : idx.val < b * b then s61 idx
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      let p := (auxPairEquiv hb1 hh2 i).1
      let r := (auxPairEquiv hb1 hh2 i).2
      if hr : r.val < u then
        expBot hb1 r ++ lowMid r ++ slices62[b + p.val * u + r.val]'(by
          rw [hsl62_len]; have hp1 : p.val + 1 ≤ b := p.isLt; have := Nat.mul_le_mul_right u hp1
          have : (p.val + 1) * u = p.val * u + u := by ring
          omega)
      else
        slices62[p.val]'(by rw [hsl62_len]; omega)
  have hs62_0 : s62 0 = [] := by simp [s62, show 0 < b * b by omega, hs61_0]
  have hsl62_get_spec : ∀ p : Fin b, (slices62[p.val]'(by rw [hsl62_len]; omega)).length = D := by
    intro p
    have hi : p.val < lens62.length := by simp [lens62, hspecList_len, hregList_len]; omega
    rw [sliceList_getElem_length lens62 rem62.toList hlen62_sum p.val hi]
    dsimp [lens62]; rw [List.getElem_append_left (by simp [hspecList_len])]; simp
  have hsl62_get_reg : ∀ (p : Fin b) (r : Fin u),
      (slices62[b + p.val * u + r.val]'(by
        rw [hsl62_len]; have hp1 : p.val + 1 ≤ b := p.isLt; have := Nat.mul_le_mul_right u hp1
        have : (p.val + 1) * u = p.val * u + u := by ring
        omega)).length = b := by
    intro p r
    have hidx_lt : b + p.val * u + r.val < lens62.length := by
      simp only [lens62, List.length_append, List.length_map, hspecList_len, hregList_len]
      have hp1 : p.val + 1 ≤ b := p.isLt; have := Nat.mul_le_mul_right u hp1
      have : (p.val + 1) * u = p.val * u + u := by ring
      omega
    rw [sliceList_getElem_length lens62 rem62.toList hlen62_sum _ hidx_lt]
    dsimp [lens62]; rw [List.getElem_append_right (by simp [hspecList_len]; omega)]; simp
  have hs62_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (s62 idx).length = D := by
    intro idx hne; dsimp [s62]; split_ifs with hlt hr
    · exact hs61_full idx hne
    · simp only [List.length_append, expBot_length, hlowMid_len, hsl62_get_reg _ ⟨_, hr⟩]; dsimp [u] at hhb_split; omega
    · exact hsl62_get_spec _
  have hs62_glob : Finset.univ.sum (fun idx => Multiset.ofList (s61 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (s62 idx)) := by
    rw [hs61_glob, ← hrem62_eq, hsplit_univ]
    have hcore_eq : Finset.univ.sum (fun j : Fin (b * b) => Multiset.ofList (s62 (h2Core hb1 j))) = coreMS := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hb2⟩ : Fin (b * b)))]
      have h0 : s62 (h2Core hb1 ⟨0, hb2⟩) = [] := by
        have : h2Core (h := h) hb1 ⟨0, hb2⟩ = 0 := by ext; rfl
        rw [this]; exact hs62_0
      rw [h0, Multiset.coe_nil, zero_add]
      apply Finset.sum_congr rfl; intro j _; simp [s62, h2Core, j.isLt]
    rw [hcore_eq, add_assoc coreMS regBM_MS rem62]; congr 1
    -- Aux sum of s62 = regBM_MS + rem62!
    rw [← Equiv.sum_comp (auxPairEquiv hb1 hh2).symm]
    rw [Fintype.sum_prod_type_right]
    -- Split r : Fin h into r = ⟨u⟩ (spec) and r < u (reg)!
    let rSpec : Fin h := ⟨u, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rSpec)]
    -- Spec term: ∑_{p : Fin b} slices62[p]
    have hspec_sum : Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p rSpec)))) =
        Finset.univ.sum (fun p : Fin b => Multiset.ofList (slices62[p.val]'(by rw [hsl62_len]; omega))) := by
      apply Finset.sum_congr rfl; intro p _
      have hnot_lt : ¬ ((h2Aux hb1 (Sp p rSpec)).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 (Sp p rSpec)).val - b * b, by omega⟩ : Fin d) = Sp p rSpec := by ext; dsimp [h2Aux]; omega
      dsimp [s62]; simp only [hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply, rSpec, lt_irrefl]
    -- Reg terms: ∑_{r < u} ∑_{p < b} (expBot r ++ lowMid r ++ slices62[b + p*u + r]) = regBM_MS + ∑_{p, r} slices62[b + p*u + r]
    have hreg_sum : (Finset.univ.erase rSpec).sum (fun r : Fin h =>
          Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p r))))) =
        regBM_MS + Finset.univ.sum (fun pr : Fin b × Fin u =>
          Multiset.ofList (slices62[b + pr.1.val * u + pr.2.val]'(by
            rw [hsl62_len]; have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
            have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
            omega))) := by
      have hnbij : (Finset.univ.erase rSpec).sum (fun r : Fin h =>
            Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p r))))) =
          Finset.univ.sum (fun r : Fin u =>
            Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p ⟨r.val, by omega⟩))))) := by
        refine Finset.sum_bij (fun r hr => (⟨r.val, by
          have hne := Finset.ne_of_mem_erase hr
          have : r.val ≠ u := fun h0 => hne (by ext; exact h0)
          omega⟩ : Fin u)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r1 _ r2 _ heq; exact Fin.ext (congrArg (@Fin.val u) heq)
        · intro r _; refine ⟨⟨r.val, by omega⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, rSpec, Fin.ext_iff]; omega
        · intro r _; rfl
      rw [hnbij, Finset.sum_comm, ← Fintype.sum_prod_type (f := fun pr : Fin b × Fin u => Multiset.ofList (s62 (h2Aux hb1 (Sp pr.1 ⟨pr.2.val, by omega⟩))))]
      have hpt : ∀ pr : Fin b × Fin u,
          Multiset.ofList (s62 (h2Aux hb1 (Sp pr.1 ⟨pr.2.val, by omega⟩))) =
            Multiset.ofList (expBot hb1 ⟨pr.2.val, by omega⟩ ++ lowMid ⟨pr.2.val, by omega⟩) +
            Multiset.ofList (slices62[b + pr.1.val * u + pr.2.val]'(by
              rw [hsl62_len]; have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
              have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
              omega)) := by
        intro pr
        have hnot_lt : ¬ ((h2Aux hb1 (Sp pr.1 ⟨pr.2.val, by omega⟩)).val < b * b) := by dsimp [h2Aux]; omega
        have hi_eq : (⟨(h2Aux hb1 (Sp pr.1 ⟨pr.2.val, by omega⟩)).val - b * b, by omega⟩ : Fin d) = Sp pr.1 ⟨pr.2.val, by omega⟩ := by
          ext; dsimp [h2Aux]; omega
        dsimp [s62]; simp only [hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply, pr.2.isLt, ↓reduceDIte, ← Multiset.coe_add]
      simp_rw [hpt, Finset.sum_add_distrib]; rfl
    -- Combine spec slices + reg slices = Multiset.ofList slices62.flatten = rem62!
    have hslices_tot :
        Finset.univ.sum (fun p : Fin b => Multiset.ofList (slices62[p.val]'(by rw [hsl62_len]; omega))) +
        Finset.univ.sum (fun pr : Fin b × Fin u =>
          Multiset.ofList (slices62[b + pr.1.val * u + pr.2.val]'(by
            rw [hsl62_len]; have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
            have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
            omega))) = rem62 := by
      have hfl_ms : Multiset.ofList slices62.flatten = rem62 := by
        rw [sliceList_flatten lens62 rem62.toList hlen62_sum, Multiset.coe_toList]
      rw [← hfl_ms]
      have hsum_all : Multiset.ofList slices62.flatten =
          Finset.univ.sum (fun k : Fin (b + b * u) => Multiset.ofList (slices62[k.val]'(by rw [hsl62_len]; exact k.isLt))) := by
        have hmap : slices62 = (List.finRange (b + b * u)).map (fun k => slices62[k.val]'(by rw [hsl62_len]; exact k.isLt)) := by
          apply List.ext_getElem (by simp [hsl62_len])
          intro k hk1 hk2; simp
        conv_lhs => rw [hmap, ← list_flatMap_eq_flatten_map, multiset_flatMap_eq_sum, list_finRange_map_sum]
      rw [hsum_all]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (b + b * u) => k.val < b)]
      congr 1
      · refine Finset.sum_bij (fun (p : Fin b) _ => (⟨p.val, by omega⟩ : Fin (b + b * u))) ?_ ?_ ?_ ?_
        · intro p _; simp
        · intro p1 _ p2 _ heq; exact Fin.ext (congrArg (@Fin.val (b + b * u)) heq)
        · intro k hk; have hlt : k.val < b := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro p _; rfl
      · refine Finset.sum_bij
          (fun (pr : Fin b × Fin u) _ => (⟨b + pr.1.val * u + pr.2.val, by
            have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
            have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
            omega⟩ : Fin (b + b * u))) ?_ ?_ ?_ ?_
        · intro pr _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro pr1 _ pr2 _ heq
          have hv : b + pr1.1.val * u + pr1.2.val = b + pr2.1.val * u + pr2.2.val := congrArg Fin.val heq
          have hq : pr1.1.val * u + pr1.2.val = pr2.1.val * u + pr2.2.val := by omega
          have h1 : pr1.1.val = pr2.1.val := by
            have hd1 := congrArg (fun x => x / u) hq
            rw [mul_comm pr1.1.val u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt pr1.2.isLt, add_zero,
                mul_comm pr2.1.val u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt pr2.2.isLt, add_zero] at hd1
            exact hd1
          have h2 : pr1.2.val = pr2.2.val := by
            have hm1 := congrArg (fun x => x % u) hq
            rw [mul_comm pr1.1.val u, Nat.mul_add_mod, Nat.mod_eq_of_lt pr1.2.isLt,
                mul_comm pr2.1.val u, Nat.mul_add_mod, Nat.mod_eq_of_lt pr2.2.isLt] at hm1
            exact hm1
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · intro k hk
          have hge : ¬ k.val < b := (Finset.mem_filter.mp hk).2
          have hdiv_lt : (k.val - b) / u < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          refine ⟨(⟨(k.val - b) / u, hdiv_lt⟩, ⟨(k.val - b) % u, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_⟩
          ext; dsimp
          have hdm := Nat.div_add_mod (k.val - b) u
          rw [mul_comm] at hdm; omega
        · intro pr _; rfl
    rw [hspec_sum, hreg_sum]
    symm
    calc Finset.univ.sum (fun p : Fin b => Multiset.ofList (slices62[p.val]'(by rw [hsl62_len]; omega))) +
          (regBM_MS + Finset.univ.sum (fun pr : Fin b × Fin u =>
            Multiset.ofList (slices62[b + pr.1.val * u + pr.2.val]'(by
              rw [hsl62_len]; have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
              have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
              omega))))
        = regBM_MS + (Finset.univ.sum (fun p : Fin b => Multiset.ofList (slices62[p.val]'(by rw [hsl62_len]; omega))) +
            Finset.univ.sum (fun pr : Fin b × Fin u =>
              Multiset.ofList (slices62[b + pr.1.val * u + pr.2.val]'(by
                rw [hsl62_len]; have hp1 : pr.1.val + 1 ≤ b := pr.1.isLt; have := Nat.mul_le_mul_right u hp1
                have : (pr.1.val + 1) * u = pr.1.val * u + u := by ring
                omega)))) := by abel
      _ = regBM_MS + rem62 := by rw [hslices_tot]
  -- Call top_slice_perm_of_global for Step 6.2 (s61 -> s62)!
  let len62 : Fin (z + 1) → ℕ := fun idx =>
    if hlt : idx.val < b * b then 0
    else
      let i : Fin d := ⟨idx.val - b * b, by omega⟩
      let p := (auxPairEquiv hb1 hh2 i).1
      let r := (auxPairEquiv hb1 hh2 i).2
      if r.val < u then (if p.val = 0 then b * b + b else b) else D
  have hbot62 : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
      (s61 idx).take (D - len62 idx) = (s62 idx).take (D - len62 idx) := by
    intro idx hne
    by_cases hlt : idx.val < b * b
    · simp [len62, s62, hlt]
    · let i : Fin d := ⟨idx.val - b * b, by omega⟩
      have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
      rw [← heq]
      have hnot_lt : ¬ ((h2Aux hb1 i).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 i).val - b * b, by omega⟩ : Fin d) = i := by ext; dsimp [h2Aux]; omega
      let p := (auxPairEquiv hb1 hh2 i).1
      let r := (auxPairEquiv hb1 hh2 i).2
      have hi_Sp : i = Sp p r := (Equiv.symm_apply_apply (auxPairEquiv hb1 hh2) i).symm
      have hlen62_i : len62 (h2Aux hb1 i) = if r.val < u then (if p.val = 0 then b * b + b else b) else D := by
        dsimp only [len62]; rw [dif_neg hnot_lt, hi_eq]
      rw [hlen62_i]
      by_cases hru : r.val < u
      · by_cases hp0 : p.val = 0
        · rw [if_pos hru, if_pos hp0]
          have hsub : D - (b * b + b) = u * b := by omega
          rw [hsub]
          have hp_eq : p = ⟨0, hb1⟩ := by ext; exact hp0
          have h1 : (s61 (h2Aux hb1 i)).take (u * b) = expBot hb1 r := by
            have htk : (s61 (h2Aux hb1 i)).take (u * b) = ((s61 (h2Aux hb1 i)).take (D - b)).take (u * b) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [htk, hs61_aux_take i, List.take_take, Nat.min_eq_left (by omega), hi_Sp, hp_eq]
            exact hb0_bot ⟨r.val, hru⟩
          rw [h1]
          dsimp only [r] at hru; simp only [s62, hnot_lt, hi_eq, hru, ↓reduceDIte, List.append_assoc]
          exact (List.take_left' (expBot_length hb1 r)).symm
        · rw [if_pos hru, if_neg hp0]
          have hlhs : (s61 (h2Aux hb1 i)).take (D - b) = expBot hb1 r ++ lowMid r := by
            rw [hs61_aux_take i, hi_Sp]; exact hreg_mid p (by omega) ⟨r.val, hru⟩
          rw [hlhs]
          dsimp only [r] at hru; simp only [s62, hnot_lt, hi_eq, hru, ↓reduceDIte]
          have hlen_bm : (expBot hb1 r ++ lowMid r).length = D - b := by
            rw [List.length_append, expBot_length, hlowMid_len]; dsimp [u] at hD_sub; omega
          exact (List.take_left' hlen_bm).symm
      · rw [if_neg hru, Nat.sub_self, List.take_zero, List.take_zero]
  have hV62 : (Finset.univ.erase (0 : Fin (z + 1))).sum len62 ≤ 3 * b * b * b := by
    let auxImg := Finset.univ.image (h2Aux (h := h) hb1)
    have hsum_eq : (Finset.univ.erase (0 : Fin (z + 1))).sum len62 = Finset.univ.sum (fun i : Fin d => len62 (h2Aux hb1 i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (z + 1))) (fun idx => ¬ idx.val < b * b)]
      have h0 : ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ ¬ idx.val < b * b)).sum len62 = 0 :=
        Finset.sum_eq_zero (fun x hx => by
          have h1 : x.val < b * b := by simpa using (Finset.mem_filter.mp hx).2
          simp [len62, h1])
      rw [h0, add_zero]
      have hset : (Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b) = auxImg := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, auxImg, Finset.mem_image]
        constructor
        · rintro ⟨_, hge⟩; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
        · rintro ⟨i, rfl⟩; refine ⟨by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega, by dsimp [h2Aux]; omega⟩
      rw [hset, Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
    rw [hsum_eq, ← Equiv.sum_comp (auxPairEquiv hb1 hh2).symm, Fintype.sum_prod_type]
    have hpt : ∀ (p : Fin b) (r : Fin h), len62 (h2Aux hb1 (Sp p r)) =
        if r.val < u then (if p.val = 0 then b * b + b else b) else D := by
      intro p r
      have hnot_lt : ¬ ((h2Aux hb1 (Sp p r)).val < b * b) := by dsimp [h2Aux]; omega
      have hi_eq : (⟨(h2Aux hb1 (Sp p r)).val - b * b, by omega⟩ : Fin d) = Sp p r := by ext; dsimp [h2Aux]; omega
      dsimp [len62]; simp only [hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply]
    rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => hpt p r))]
    have hle_sum : Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h =>
        if r.val < u then (if p.val = 0 then b * b + b else b) else D)) ≤
        u * (b * b) + d * b + b * D := by
      have hterm : ∀ (p : Fin b) (r : Fin h),
          (if r.val < u then (if p.val = 0 then b * b + b else b) else D) ≤
          (if p.val = 0 ∧ r.val < u then b * b else 0) + b + (if r.val = u then D else 0) := by
        intro p r; split_ifs <;> omega
      calc Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h =>
            if r.val < u then (if p.val = 0 then b * b + b else b) else D))
          ≤ Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h =>
            (if p.val = 0 ∧ r.val < u then b * b else 0) + b + (if r.val = u then D else 0))) :=
            Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun r _ => hterm p r))
        _ = Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h => if p.val = 0 ∧ r.val < u then b * b else 0)) +
            Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun _ : Fin h => b)) +
            Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0)) := by
              simp_rw [Finset.sum_add_distrib]
        _ ≤ u * (b * b) + d * b + b * D := by
            have h1 : Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h => if p.val = 0 ∧ r.val < u then b * b else 0)) ≤ u * (b * b) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hb1⟩ : Fin b))]
              have hz : (Finset.univ.erase (⟨0, hb1⟩ : Fin b)).sum (fun p => Finset.univ.sum (fun r : Fin h => if p.val = 0 ∧ r.val < u then b * b else 0)) = 0 :=
                Finset.sum_eq_zero (fun p hp => Finset.sum_eq_zero (fun r _ => by
                  have hne : p.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hp (by ext; exact h0)
                  simp [hne]))
              rw [hz, add_zero]
              calc Finset.univ.sum (fun r : Fin h => if (⟨0, hb1⟩ : Fin b).val = 0 ∧ r.val < u then b * b else 0)
                  = (Finset.univ.filter (fun r : Fin h => r.val < u)).card * (b * b) := by
                      simp only [true_and, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                _ ≤ u * (b * b) := by
                      apply Nat.mul_le_mul_right (b * b)
                      have : (Finset.univ.filter (fun r : Fin h => r.val < u)).card ≤ (Finset.univ.erase (⟨u, by omega⟩ : Fin h)).card := by
                        apply Finset.card_le_card; intro r hr
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; intro h0; rw [h0] at hr; dsimp at hr; omega
                      simpa [Finset.card_erase_of_mem] using this
            have h2 : Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun _ : Fin h => b)) = d * b := by
              simp [d]; ring
            have h3 : Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0)) = b * D := by
              have hin : Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0) = D := by
                have hcongr : Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0) =
                    Finset.univ.sum (fun r : Fin h => if r = ⟨u, by omega⟩ then D else 0) :=
                  Finset.sum_congr rfl (fun r _ => by simp [Fin.ext_iff])
                rw [hcongr, Finset.sum_ite_eq']; simp
              simp [hin]
            omega
    have hbd : u * (b * b) + d * b + b * D ≤ 3 * b * b * b := by
      have h1 : 4 * u ≤ b := by omega
      have h2 : 4 * d ≤ b * b := by have := Nat.mul_le_mul_right b hhb; dsimp [d]; linarith
      have h3 : 4 * D ≤ 5 * (b * b) := by omega
      nlinarith only [h1, h2, h3]
    exact hle_sum.trans hbd
  have hroom62 : 5 * (3 * b * b * b / D + 1) + 3 ≤ z := by
    have hdiv : 3 * b * b * b / D ≤ 3 * b :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have : 15 * b + 8 ≤ b * b - 1 := by
      have h9 : 15 * b + 9 ≤ b * b := by nlinarith only [hb]
      omega
    omega
  have hr62 := top_slice_perm_of_global hs61_0 hs62_0 hs61_full hs62_full hs62_glob
    len62 (fun idx => by dsimp [len62]; split_ifs <;> omega) hbot62 (3 * b * b * b) hV62 hroom62
  refine ⟨s62, hr62, hs62_0, hs62_full, ?_, ?_⟩
  · intro j; dsimp only [s62, h2Core]; rw [dif_pos j.isLt]
  · intro p r
    have hnot_lt : ¬ ((h2Aux hb1 (Sp p ⟨r.val, by omega⟩)).val < b * b) := by dsimp [h2Aux]; omega
    have hi_eq : (⟨(h2Aux hb1 (Sp p ⟨r.val, by omega⟩)).val - b * b, by omega⟩ : Fin d) = Sp p ⟨r.val, by omega⟩ := by
      ext; dsimp [h2Aux]; omega
    have hval : s62 (h2Aux hb1 (Sp p ⟨r.val, by omega⟩)) =
        (expBot hb1 ⟨r.val, by omega⟩ ++ lowMid ⟨r.val, by omega⟩) ++
        slices62[b + p.val * u + r.val]'(by
          rw [hsl62_len]; have hp1 : p.val + 1 ≤ b := p.isLt; have := Nat.mul_le_mul_right u hp1
          have : (p.val + 1) * u = p.val * u + u := by ring
          omega) := by
      have hrv : (⟨r.val, by omega⟩ : Fin h).val < u := r.isLt
      simp only [s62, hnot_lt, hi_eq, Sp, Equiv.apply_symm_apply, hrv, ↓reduceDIte]
    have hlen_bm : (expBot hb1 ⟨r.val, by omega⟩ ++ lowMid ⟨r.val, by omega⟩).length = D - b := by
      rw [List.length_append, expBot_length, hlowMid_len]; dsimp [u] at hD_sub; omega
    rw [hval, List.take_left' hlen_bm]

-- Shared mergeSeats definition for Steps 6.3-6.5!
noncomputable abbrev sec6MergeSeats {b h : ℕ} (hb1 : 1 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1) : List (Fin (b * b - 1 + h * b + 1)) :=
  ((List.finRange (b * b)).drop 1).map (h2Core (h := h) hb1) ++
  (List.finRange b).map (fun p => h2Aux (h := h) hb1 ((auxPairEquiv hb1 hh2).symm (p, ⟨h - 1, by omega⟩))) ++
  [h2Aux (h := h) hb1 ((auxPairEquiv hb1 hh2).symm (⟨0, hb1⟩, ⟨h - 1 - 1, by omega⟩))]

lemma sec6MergeSeats_take_bb {b h : ℕ} (hb1 : 1 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1) :
    (sec6MergeSeats hb1 hh2 hu2).take (b * b) =
      ((List.finRange (b * b)).drop 1).map (h2Core (h := h) hb1) ++
      [h2Aux (h := h) hb1 ((auxPairEquiv hb1 hh2).symm (⟨0, hb1⟩, ⟨h - 1, by omega⟩))] := by
  unfold sec6MergeSeats
  have h1 : (((List.finRange (b * b)).drop 1).map (h2Core (h := h) hb1)).length = b * b - 1 := by simp
  have hbb1 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
    show b * b - (b * b - 1) = 1 by omega, List.take_append_of_le_length (by simp; omega)]
  have hfr : (List.finRange b).take 1 = [⟨0, hb1⟩] := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk0 : k = 0 := by simp at hk1; omega
    subst hk0; simp
  rw [← List.map_take, hfr, List.map_singleton]

-- Step 6.3: Prefetch last regular group r = u - 1 into b^2 seats of length Lseat = b + u!
lemma phase6_step3 {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) (hu2 : 2 ≤ h - 1)
    (s62 : Config (b * b - 1 + h * b))
    (hs62_0 : s62 0 = [])
    (hs62_full : ∀ idx, idx ≠ (0 : Fin (b * b - 1 + h * b + 1)) → (s62 idx).length = b * b - 1 + h * b + 1)
    (hs62_reg_bm : ∀ (p : Fin b) (r : Fin (h - 1)),
      (s62 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (h := h) (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c)) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let u := h - 1
    let Lseat := b + u
    let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv (by omega) hh2).symm (p, r)
    let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup (h := h) (by omega) r).flatMap (fun c => List.replicate b c)
    let mergeSeats := sec6MergeSeats (by omega) hh2 hu2
    let firstSeats := mergeSeats.take (b * b)
    let initSeatsByCol (c : Fin b) : List (Fin (z + 1)) := (firstSeats.drop (c.val * b)).take b
    ∃ s63 : Config z,
      ReachLe z (300 * (3 * b * b * b / D + 1) * D * bitLen D) s62 s63 ∧
      s63 0 = [] ∧
      (∀ idx, idx ≠ (0 : Fin (z + 1)) → (s63 idx).length = D) ∧
      (∀ j : Fin (b * b), j.val ≠ 0 →
        (s63 (h2Core (by omega) j)).take (D - Lseat) = (s62 (h2Core (by omega) j)).take (D - Lseat)) ∧
      (∀ (p : Fin b) (r : Fin (u - 1)),
        (s63 (h2Aux (by omega) (Sp p ⟨r.val, by omega⟩))).take (D - b) =
          expBot (by omega) ⟨r.val, by omega⟩ ++ lowMid ⟨r.val, by omega⟩) ∧
      (∀ (c : Fin b), ∀ x ∈ initSeatsByCol c,
        s63 x = (s63 x).take (D - Lseat) ++ List.replicate Lseat (h2LowCol (by omega) ⟨(u - 1) * b + c.val, by
          have h1 : u ≤ h := by omega
          have := Nat.mul_le_mul_right b h1
          have : u * b = (u - 1) * b + b := by
            have hu1' : u = (u - 1) + 1 := by omega
            conv_lhs => rw [hu1']
            ring
          omega⟩)) := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let Lseat := b + u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  have hLseat_le : Lseat ≤ D := by dsimp [Lseat]; have : b ≤ b * b := Nat.le_mul_self b; omega
  have hbLseat : b * Lseat = D - b := by dsimp [Lseat]; nlinarith only [hD_sub]
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  have hSp_inj_pair : ∀ p1 r1 p2 r2, Sp p1 r1 = Sp p2 r2 → p1 = p2 ∧ r1 = r2 := fun p1 r1 p2 r2 heq =>
    Prod.mk.inj ((auxPairEquiv hb1 hh2).symm.injective heq)
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  let corePos : List (Fin (b * b)) := (List.finRange (b * b)).drop 1
  have hcorePos_nod : corePos.Nodup := List.Pairwise.drop (List.nodup_finRange (b * b))
  have hcorePos_len : corePos.length = y := by simp [corePos, y]
  have hcorePos_mem : ∀ j : Fin (b * b), j ∈ corePos ↔ j.val ≠ 0 := by
    intro j; constructor
    · intro hj; obtain ⟨k, hk, hjk⟩ := List.getElem_of_mem hj
      simp only [corePos, List.getElem_drop, List.getElem_finRange] at hjk
      have := congrArg Fin.val hjk; dsimp at this; omega
    · intro hj; have hk : j.val - 1 < corePos.length := by simp [corePos]; omega
      have hget : corePos[j.val - 1]'hk = j := by ext; simp [corePos]; omega
      rw [← hget]; exact List.getElem_mem hk
  -- ------------------------------------------------------------------------
  -- Step 6.3: Prefetch last regular group r = u - 1 into b^2 seats of length Lseat = b + u!
  -- ------------------------------------------------------------------------
  let mergeSeats : List (Fin (z + 1)) :=
    corePos.map (h2Core hb1) ++
    (List.finRange b).map (fun p => h2Aux hb1 (Sp p ⟨u, by omega⟩)) ++
    [h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨u - 1, by omega⟩)]
  have hms_len : mergeSeats.length = b * b + b := by
    simp [mergeSeats, hcorePos_len]; dsimp [y]; omega
  have hms_nod : mergeSeats.Nodup := by
    unfold mergeSeats
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hcorePos_nod.map (h2Core_inj hb1),
      (List.nodup_finRange b).map (fun p1 p2 heq => (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).1),
      fun x hx1 y' hy2 => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx1; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy2
        exact h2Core_ne_aux hb1 j _⟩,
      List.nodup_singleton _, fun x hx y' hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact h2Core_ne_aux hb1 j _
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
      intro heq; have h2' := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).2
      have := congrArg Fin.val h2'; dsimp at this; omega
  have hms_ne0 : (0 : Fin (z + 1)) ∉ mergeSeats := by
    unfold mergeSeats; simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro ((⟨j, hj, h0⟩ | ⟨p, _, h0⟩) | h0)
    · exact (hcorePos_mem j).mp hj (congrArg Fin.val h0)
    · have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
    · have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
  let firstSeats := mergeSeats.take (b * b)
  let initFreeSeats := mergeSeats.drop (b * b)
  have hfirst_len : firstSeats.length = b * b := by simp [firstSeats, hms_len]
  have hinitFree_len : initFreeSeats.length = b := by simp [initFreeSeats, hms_len]
  let initSeatsByCol (c : Fin b) : List (Fin (z + 1)) := (firstSeats.drop (c.val * b)).take b
  have hinitSBC_len : ∀ c : Fin b, (initSeatsByCol c).length = b := by
    intro c; simp only [initSeatsByCol, List.length_take, List.length_drop, hfirst_len]
    have hc1 : c.val + 1 ≤ b := c.isLt; have := Nat.mul_le_mul_right b hc1
    have : (c.val + 1) * b = c.val * b + b := by ring
    omega
  have hfirst_eq_flat : (List.finRange b).flatMap initSeatsByCol = firstSeats := by
    have haux : ∀ m (hm : m ≤ b), ((List.finRange b).take m).flatMap initSeatsByCol = firstSeats.take (m * b) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm
        have htk : (List.finRange b).take (m' + 1) = (List.finRange b).take m' ++ [⟨m', by omega⟩] := by
          apply List.ext_getElem (by simp; omega)
          intro i hi1 hi2
          by_cases hi : i < m'
          · simp [List.getElem_append_left, hi, show m' ≤ b by omega]
          · have hieq : i = m' := by simp at hi1; omega
            have hlen : ((List.finRange b).take m').length ≤ i := by simp; omega
            rw [List.getElem_take, List.getElem_append_right hlen]
            simp [hieq]
        rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
        have hsp : (m' + 1) * b = m' * b + b := by ring
        have hle1 : m' * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        have hle2 : m' * b + b ≤ b * b := by rw [← hsp]; exact Nat.mul_le_mul_right b hm
        rw [hsp]; unfold initSeatsByCol
        apply List.ext_getElem (by simp [hfirst_len, Nat.min_eq_left hle1, Nat.min_eq_left hle2]; omega)
        intro k hk1 hk2
        by_cases hk : k < m' * b
        · rw [List.getElem_append_left (by simp [hfirst_len, Nat.min_eq_left hle1]; exact hk)]; simp
        · rw [List.getElem_append_right (by simp [hfirst_len, Nat.min_eq_left hle1]; omega)]
          simp only [List.length_take, hfirst_len, Nat.min_eq_left hle1, List.getElem_take, List.getElem_drop]
          congr 1; omega
    have h := haux b le_rfl
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [hfirst_len])] at h
    exact h
  -- Disjointness: firstSeats is disjoint from lastReg = S(0..b-1, u-1)!
  let lastRegAux : List (Fin (z + 1)) := (List.finRange b).map (fun p => h2Aux hb1 (Sp p ⟨u - 1, by omega⟩))
  have hfirst_disj_lastReg : ∀ x ∈ firstSeats, x ∉ lastRegAux := by
    intro x hx hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
    -- If x ∈ firstSeats, x is in mergeSeats.take (b*b) = corePos ++ spec.take 1!
    have hsub_fs : firstSeats = corePos.map (h2Core (h := h) hb1) ++ [h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨u, by omega⟩)] :=
      sec6MergeSeats_take_bb hb1 hh2 hu2
    rw [hsub_fs, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | h2
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp h1; exact h2Core_ne_aux hb1 j _ hj
    · have := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 h2)).2
      have := congrArg Fin.val this; dsimp at this; omega
  -- Build s63: replace top Lseat of firstSeats (seatsByCol c gets [lowCol ((u-1)*b + c)]*Lseat),
  -- and fill lastRegAux (b full stacks) with the exact remaining multiset from (top Lseat of firstSeats + full lastRegAux)!
  let seatCol63 (c : Fin b) : Fin (z + 1) :=
    h2LowCol hb1 ⟨(u - 1) * b + c.val, by
      have h1 : u ≤ h := by omega
      have := Nat.mul_le_mul_right b h1
      have : u * b = (u - 1) * b + b := by
        have hu1' : u = (u - 1) + 1 := by omega
        conv_lhs => rw [hu1']
        ring
      omega⟩
  let pool63 : Multiset (Fin (z + 1)) :=
    Multiset.ofList (firstSeats.flatMap (fun x => (s62 x).drop (D - Lseat))) +
    Multiset.ofList (lastRegAux.flatMap s62)
  let want63 : Multiset (Fin (z + 1)) :=
    Finset.univ.sum (fun c : Fin b => b • Multiset.ofList (List.replicate Lseat (seatCol63 c)))
  have hwant63_le : want63 ≤ Multiset.ofList (lastRegAux.flatMap s62) := by
    -- For every p : Fin b, (s62 (h2Aux (Sp p (u-1)))).take (D - b) = expBot (u-1) ++ lowMid (u-1),
    -- whose multiset equals ∑_{c : Fin b} Multiset(List.replicate Lseat (seatCol63 c))!
    have heach_p : ∀ p : Fin b,
        Finset.univ.sum (fun c : Fin b => Multiset.ofList (List.replicate Lseat (seatCol63 c))) ≤
        Multiset.ofList (s62 (h2Aux hb1 (Sp p ⟨u - 1, by omega⟩))) := by
      intro p
      have hs62_p : s62 (h2Aux hb1 (Sp p ⟨u - 1, by omega⟩)) =
          expBot hb1 ⟨u - 1, by omega⟩ ++ lowMid ⟨u - 1, by omega⟩ ++
          (s62 (h2Aux hb1 (Sp p ⟨u - 1, by omega⟩))).drop (D - b) := by
        have hbm := hs62_reg_bm p ⟨u - 1, by omega⟩
        rw [← hbm, List.take_append_drop]
      rw [hs62_p, ← Multiset.coe_add, ← Multiset.coe_add]
      refine le_trans (le_of_eq ?_) (Multiset.le_add_right _ _)
      -- expBot (u-1) + lowMid (u-1) = ∑_{c : Fin b} replicate (b + u) (seatCol63 c)
      have hrep_ms : ∀ (L : List (Fin (z + 1))) (m : ℕ),
          Multiset.ofList (L.flatMap (fun x => List.replicate m x)) = m • Multiset.ofList L := by
        intro L m; induction L with
        | nil => simp
        | cons a tl ihtl =>
          rw [List.flatMap_cons]
          have h1 : Multiset.ofList (List.replicate m a ++ tl.flatMap (fun x => List.replicate m x)) =
              Multiset.ofList (List.replicate m a) + Multiset.ofList (tl.flatMap (fun x => List.replicate m x)) := (Multiset.coe_add _ _).symm
          have h2 : Multiset.ofList (a :: tl) = ({a} : Multiset (Fin (z + 1))) + Multiset.ofList tl := rfl
          rw [h1, ihtl, h2, smul_add]
          congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
      unfold expBot lowMid
      rw [hrep_ms, hrep_ms, ← add_smul, add_comm u b]
      have hlg_eq : lowGroup hb1 ⟨u - 1, by omega⟩ = (List.finRange b).map seatCol63 := rfl
      rw [hlg_eq]
      have hsing : ∀ (L : List (Fin b)),
          (L.map (fun c => Multiset.ofList (List.replicate Lseat (seatCol63 c)))).sum =
          Lseat • Multiset.ofList (L.map seatCol63) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.sum_cons, ihtl]
          rw [show Multiset.ofList (seatCol63 a :: tl.map seatCol63) = ({seatCol63 a} : Multiset (Fin (z + 1))) + Multiset.ofList (tl.map seatCol63) from rfl, smul_add]
          congr 1; ext x; simp [Multiset.coe_replicate, Multiset.count_replicate, Multiset.count_nsmul, Multiset.count_singleton, eq_comm]
      rw [← list_finRange_map_sum, hsing]
    have hsum_p : Finset.univ.sum (fun _ : Fin b =>
          Finset.univ.sum (fun c : Fin b => Multiset.ofList (List.replicate Lseat (seatCol63 c)))) ≤
        Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p ⟨u - 1, by omega⟩)))) :=
      Finset.sum_le_sum (fun p _ => heach_p p)
    have hlhs : Finset.univ.sum (fun _ : Fin b =>
          Finset.univ.sum (fun c : Fin b => Multiset.ofList (List.replicate Lseat (seatCol63 c)))) = want63 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
    have hrhs : Multiset.ofList (lastRegAux.flatMap s62) =
        Finset.univ.sum (fun p : Fin b => Multiset.ofList (s62 (h2Aux hb1 (Sp p ⟨u - 1, by omega⟩)))) := by
      unfold lastRegAux; rw [multiset_flatMap_eq_sum, List.map_map, Function.comp_def, list_finRange_map_sum]
    rw [hlhs] at hsum_p; rw [hrhs]; exact hsum_p
  let rem63 : Multiset (Fin (z + 1)) := pool63 - want63
  have hrem63_eq : want63 + rem63 = pool63 :=
    add_comm rem63 want63 ▸ Multiset.sub_add_cancel (hwant63_le.trans (Multiset.le_add_left _ _))
  have hrem63_card : rem63.card = b * D := by
    have htot := congrArg Multiset.card hrem63_eq
    simp only [Multiset.card_add] at htot
    have hcard_w : want63.card = b * b * Lseat := by
      dsimp [want63]; rw [Multiset.card_sum]
      simp [Multiset.card_nsmul, smul_eq_mul]; ring
    have hcard_p : pool63.card = b * b * Lseat + b * D := by
      dsimp only [pool63]; rw [Multiset.card_add]
      change (firstSeats.flatMap (fun x => (s62 x).drop (D - Lseat))).length + (lastRegAux.flatMap s62).length = _
      rw [List.length_flatMap, List.length_flatMap]
      have h1 : (firstSeats.map (fun x => ((s62 x).drop (D - Lseat)).length)).sum = b * b * Lseat := by
        have : firstSeats.map (fun x => ((s62 x).drop (D - Lseat)).length) = firstSeats.map (fun _ => Lseat) := by
          apply List.map_congr_left; intro x hx
          have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_take hx)
          rw [List.length_drop, hs62_full x hne0]; omega
        rw [this]; simp [hfirst_len]
      have h2 : (lastRegAux.map (fun x => (s62 x).length)).sum = b * D := by
        have : lastRegAux.map (fun x => (s62 x).length) = lastRegAux.map (fun _ => D) := by
          apply List.map_congr_left; intro x hx
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          exact hs62_full _ (by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega)
        rw [this]; simp [lastRegAux, Function.comp_def]
      rw [h1, h2]
    omega
  let lens63 := (List.finRange b).map (fun _ => D)
  have hlen63_sum : lens63.sum = rem63.toList.length := by simp [lens63, hrem63_card]
  let slices63 := sliceList lens63 rem63.toList
  have hsl63_len : slices63.length = b := by simp [slices63, sliceList_length, lens63]
  let s63 : Config z := fun idx =>
    if hm : idx ∈ firstSeats then
      let c : Fin b := ⟨firstSeats.idxOf idx / b, (Nat.div_lt_iff_lt_mul hb1).mpr (by rw [← hfirst_len]; exact List.idxOf_lt_length_of_mem hm)⟩
      (s62 idx).take (D - Lseat) ++ List.replicate Lseat (seatCol63 c)
    else if hm2 : idx ∈ lastRegAux then
      slices63[lastRegAux.idxOf idx]'(by rw [hsl63_len]; have := List.idxOf_lt_length_of_mem hm2; simp [lastRegAux] at this; exact this)
    else s62 idx
  have hs63_0 : s63 0 = [] := by
    have hnot1 : (0 : Fin (z + 1)) ∉ firstSeats := fun hm => hms_ne0 (List.mem_of_mem_take hm)
    have hnot2 : (0 : Fin (z + 1)) ∉ lastRegAux := by
      intro hm; obtain ⟨p, _, h0⟩ := List.mem_map.mp hm; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
    simp [s63, hnot1, hnot2, hs62_0]
  have hsl63_get : ∀ p : Fin b, (slices63[p.val]'(by rw [hsl63_len]; exact p.isLt)).length = D := by
    intro p
    have h := sliceList_getElem_length lens63 rem63.toList hlen63_sum p.val (by simp [lens63])
    change (slices63[p.val]'(by rw [hsl63_len]; exact p.isLt)).length = lens63[p.val]'(by simp [lens63]) at h
    rw [h]; simp [lens63]
  have hs63_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (s63 idx).length = D := by
    intro idx hne; dsimp [s63]; split_ifs with hm hm2
    · rw [List.length_append, List.length_take, hs62_full idx hne, List.length_replicate]; omega
    · exact hsl63_get ⟨lastRegAux.idxOf idx, by have := List.idxOf_lt_length_of_mem hm2; simp [lastRegAux] at this; exact this⟩
    · exact hs62_full idx hne
  -- Prove s62 -> s63 via top_slice_perm_of_global (volume <= b^2 * (b + u) + b * D <= 3 * b^3)!
  have hs63_glob : Finset.univ.sum (fun idx => Multiset.ofList (s62 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (s63 idx)) := by
    let S1 := firstSeats.toFinset
    let S2 := lastRegAux.toFinset
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hfirst_disj_lastReg x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hsp_cfg : ∀ (cfg : Config z),
        Finset.univ.sum (fun idx => Multiset.ofList (cfg idx)) =
          S1.sum (fun idx => Multiset.ofList (cfg idx)) +
          S2.sum (fun idx => Multiset.ofList (cfg idx)) +
          (Finset.univ \ (S1 ∪ S2)).sum (fun idx => Multiset.ofList (cfg idx)) := by
      intro cfg
      conv_lhs => rw [← Finset.sum_sdiff (Finset.subset_univ (S1 ∪ S2)), Finset.sum_union hdisj12, add_comm]
    rw [hsp_cfg s62, hsp_cfg s63]
    have hrest : (Finset.univ \ (S1 ∪ S2)).sum (fun idx => Multiset.ofList (s62 idx)) =
        (Finset.univ \ (S1 ∪ S2)).sum (fun idx => Multiset.ofList (s63 idx)) := by
      apply Finset.sum_congr rfl; intro idx hidx
      have hnot := (Finset.mem_sdiff.mp hidx).2
      simp only [Finset.mem_union, S1, S2, List.mem_toFinset, not_or] at hnot
      simp [s63, hnot.1, hnot.2]
    rw [hrest]; congr 1
    -- Split S1 into take (D - Lseat) + drop (D - Lseat)!
    have hS1_sp : ∀ (cfg : Config z),
        S1.sum (fun idx => Multiset.ofList (cfg idx)) =
          S1.sum (fun idx => Multiset.ofList ((cfg idx).take (D - Lseat))) +
          S1.sum (fun idx => Multiset.ofList ((cfg idx).drop (D - Lseat))) := by
      intro cfg; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      exact (congrArg Multiset.ofList (List.take_append_drop (D - Lseat) (cfg x)).symm).trans (Multiset.coe_add _ _).symm
    rw [hS1_sp s62, hS1_sp s63]
    have hS1_bot : S1.sum (fun idx => Multiset.ofList ((s62 idx).take (D - Lseat))) =
        S1.sum (fun idx => Multiset.ofList ((s63 idx).take (D - Lseat))) := by
      apply Finset.sum_congr rfl; intro x hx
      have hmx : x ∈ firstSeats := List.mem_toFinset.mp hx
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_take hmx)
      dsimp [s63]; simp only [hmx, ↓reduceDIte]
      have htk_len : ((s62 x).take (D - Lseat)).length = D - Lseat := by rw [List.length_take, hs62_full x hne0]; omega
      rw [List.take_left' htk_len]
    rw [hS1_bot]
    rw [add_assoc (S1.sum _) (S1.sum _) (S2.sum _), add_assoc (S1.sum _) (S1.sum _) (S2.sum _)]
    congr 1
    -- Now LHS = pool63, RHS = want63 + rem63!
    have hnod_fs : firstSeats.Nodup := hms_nod.take
    have hnod_lr : lastRegAux.Nodup :=
      (List.nodup_finRange b).map (fun p1 p2 heq => (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).1)
    have hlhs : S1.sum (fun idx => Multiset.ofList ((s62 idx).drop (D - Lseat))) +
        S2.sum (fun idx => Multiset.ofList (s62 idx)) = pool63 := by
      have h1 : S1.sum (fun idx => Multiset.ofList ((s62 idx).drop (D - Lseat))) =
          Multiset.ofList (firstSeats.flatMap (fun x => (s62 x).drop (D - Lseat))) := by
        rw [multiset_flatMap_eq_sum, ← Finset.sum_map_toList]
        have hperm : S1.toList.Perm firstSeats :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnod_fs).mpr (fun x => by simp [S1])
        exact (hperm.map _).sum_eq
      have h2 : S2.sum (fun idx => Multiset.ofList (s62 idx)) = Multiset.ofList (lastRegAux.flatMap s62) := by
        rw [multiset_flatMap_eq_sum, ← Finset.sum_map_toList]
        have hperm : S2.toList.Perm lastRegAux :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnod_lr).mpr (fun x => by simp [S2])
        exact (hperm.map _).sum_eq
      rw [h1, h2]
    have hrhs1 : S1.sum (fun idx => Multiset.ofList ((s63 idx).drop (D - Lseat))) = want63 := by
      have hdrop : ∀ (x : Fin (z + 1)) (hx : x ∈ S1), (s63 x).drop (D - Lseat) =
          List.replicate Lseat (seatCol63 ⟨firstSeats.idxOf x / b,
            (Nat.div_lt_iff_lt_mul hb1).mpr (by rw [← hfirst_len]; exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx))⟩) := by
        intro x hx
        have hmx : x ∈ firstSeats := List.mem_toFinset.mp hx
        have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_take hmx)
        dsimp [s63]; simp only [hmx, ↓reduceDIte]
        have htk_len : ((s62 x).take (D - Lseat)).length = D - Lseat := by rw [List.length_take, hs62_full x hne0]; omega
        rw [List.drop_append, htk_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (le_of_eq htk_len), List.nil_append]
      have hperm : S1.toList.Perm firstSeats :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnod_fs).mpr (fun x => by simp [S1])
      rw [← Finset.sum_map_toList, (hperm.map _).sum_eq]
      have hmap_fs : firstSeats.map (fun idx => Multiset.ofList ((s63 idx).drop (D - Lseat))) =
          (List.finRange (b * b)).map (fun k => Multiset.ofList (List.replicate Lseat
            (seatCol63 ⟨k.val / b, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩))) := by
        apply List.ext_getElem (by simp [hfirst_len])
        intro k hk1 hk2
        have hk : k < firstSeats.length := by simpa using hk1
        have hmem : firstSeats[k]'hk ∈ S1 := List.mem_toFinset.mpr (List.getElem_mem hk)
        simp only [List.getElem_map, List.getElem_finRange]
        rw [hdrop _ hmem]
        congr 2; apply congrArg seatCol63; apply Fin.ext
        dsimp only; rw [List.Nodup.idxOf_getElem hnod_fs k hk]; rfl
      rw [hmap_fs, list_finRange_map_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Fin (b * b) => (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩ : Fin b))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro c _
      have hcard_c : (Finset.univ.filter (fun k : Fin (b * b) => (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩ : Fin b) = c)).card = b := by
        have himg : (Finset.univ.filter (fun k : Fin (b * b) => (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩ : Fin b) = c)) =
            Finset.univ.image (fun t : Fin b => (⟨c.val * b + t.val, by
              have hc1 : c.val + 1 ≤ b := c.isLt; have := Nat.mul_le_mul_right b hc1
              have : (c.val + 1) * b = c.val * b + b := by ring
              omega⟩ : Fin (b * b))) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hdiv; refine ⟨⟨k.val % b, Nat.mod_lt _ hb1⟩, ?_⟩
            dsimp; rw [← hdiv]; have := Nat.div_add_mod k.val b; linarith
          · rintro ⟨t, ht⟩; rw [← ht, mul_comm c.val b, Nat.mul_add_div hb1, Nat.div_eq_of_lt t.isLt, add_zero]
        rw [himg, Finset.card_image_of_injective _ (fun t1 t2 heq => by
          have := congrArg Fin.val heq; dsimp at this; ext; omega)]
        simp
      rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, hcard_c]
    have hrhs2 : S2.sum (fun idx => Multiset.ofList (s63 idx)) = rem63 := by
      have hperm : S2.toList.Perm lastRegAux :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnod_lr).mpr (fun x => by simp [S2])
      rw [← Finset.sum_map_toList, (hperm.map _).sum_eq]
      have hmap_lr : lastRegAux.map (fun idx => Multiset.ofList (s63 idx)) =
          slices63.map Multiset.ofList := by
        apply List.ext_getElem (by simp [lastRegAux, hsl63_len])
        intro k hk1 hk2
        have hk : k < lastRegAux.length := by simpa using hk1
        have hmem : lastRegAux[k]'hk ∈ lastRegAux := List.getElem_mem hk
        have hnot1 : lastRegAux[k]'hk ∉ firstSeats := fun hm => hfirst_disj_lastReg _ hm hmem
        simp only [List.getElem_map, s63, hnot1, ↓reduceDIte, hmem, List.Nodup.idxOf_getElem hnod_lr k hk]
      rw [hmap_lr, ← multiset_flatMap_eq_sum]
      have hfl : slices63.flatMap id = slices63.flatten := List.flatten_eq_flatMap.symm
      rw [show slices63.flatMap (fun x => x) = slices63.flatten from hfl,
        sliceList_flatten lens63 rem63.toList hlen63_sum, Multiset.coe_toList]
    rw [hlhs, hrhs1, hrhs2, hrem63_eq]
  let len63 : Fin (z + 1) → ℕ := fun idx =>
    if idx ∈ firstSeats then Lseat else if idx ∈ lastRegAux then D else 0
  have hbot63 : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
      (s62 idx).take (D - len63 idx) = (s63 idx).take (D - len63 idx) := by
    intro idx hne
    by_cases h1 : idx ∈ firstSeats
    · simp only [len63, h1, ↓reduceIte, s63, ↓reduceDIte]
      have htk : ((s62 idx).take (D - Lseat)).length = D - Lseat := by rw [List.length_take, hs62_full idx hne]; omega
      rw [List.take_left' htk]
    · by_cases h2 : idx ∈ lastRegAux
      · simp [len63, h1, h2]
      · simp [len63, s63, h1, h2]
  have hV63 : (Finset.univ.erase (0 : Fin (z + 1))).sum len63 ≤ 3 * b * b * b := by
    have hpt : ∀ idx, len63 idx ≤ (if idx ∈ firstSeats then Lseat else 0) + (if idx ∈ lastRegAux then D else 0) := by
      intro idx; dsimp [len63]; split_ifs <;> omega
    calc (Finset.univ.erase (0 : Fin (z + 1))).sum len63
        ≤ Finset.univ.sum len63 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Finset.univ.sum (fun idx => (if idx ∈ firstSeats then Lseat else 0) + (if idx ∈ lastRegAux then D else 0)) :=
          Finset.sum_le_sum (fun idx _ => hpt idx)
      _ = (Finset.univ.filter (fun idx => idx ∈ firstSeats)).card * Lseat +
          (Finset.univ.filter (fun idx => idx ∈ lastRegAux)).card * D := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ (b * b) * Lseat + b * D := by
          have h1 : (Finset.univ.filter (fun idx => idx ∈ firstSeats)).card ≤ b * b := by
            have : Finset.univ.filter (fun idx => idx ∈ firstSeats) = firstSeats.toFinset := by ext x; simp
            rw [this, List.toFinset_card_of_nodup hms_nod.take, hfirst_len]
          have h2 : (Finset.univ.filter (fun idx => idx ∈ lastRegAux)).card ≤ b := by
            have : Finset.univ.filter (fun idx => idx ∈ lastRegAux) = lastRegAux.toFinset := by ext x; simp
            rw [this]; exact (List.toFinset_card_le _).trans (by simp [lastRegAux])
          have := Nat.mul_le_mul_right Lseat h1
          have := Nat.mul_le_mul_right D h2
          omega
      _ ≤ 3 * b * b * b := by
          have hL : 4 * Lseat ≤ 5 * b := by dsimp [Lseat]; omega
          have hD : 4 * D ≤ 5 * (b * b) := by
            have h1 : 4 * (h * b) ≤ b * b := by
              have := Nat.mul_le_mul_right b hhb
              linarith
            omega
          nlinarith only [hL, hD, hb]
  have hroom63 : 5 * (3 * b * b * b / D + 1) + 3 ≤ z := by
    have hdiv : 3 * b * b * b / D ≤ 3 * b :=
      Nat.div_le_of_le_mul (by
        have hbbD : b * b ≤ D := by omega
        nlinarith only [hbbD])
    have : 15 * b + 8 ≤ b * b - 1 := by
      have h9 : 15 * b + 9 ≤ b * b := by nlinarith only [hb]
      omega
    omega
  have hr63 := top_slice_perm_of_global hs62_0 hs63_0 hs62_full hs63_full hs63_glob
    len63 (fun idx => by dsimp [len63]; split_ifs <;> omega) hbot63 (3 * b * b * b) hV63 hroom63
  refine ⟨s63, hr63, hs63_0, hs63_full, ?_, ?_, ?_⟩
  · intro j hj0
    have hidx_fs : h2Core (h := h) hb1 j ∈ firstSeats := by
      have hsub_fs : firstSeats = corePos.map (h2Core (h := h) hb1) ++ [h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨u, by omega⟩)] :=
        sec6MergeSeats_take_bb hb1 hh2 hu2
      rw [hsub_fs]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨j, (hcorePos_mem j).mpr hj0, rfl⟩)
    dsimp only [s63]; rw [dif_pos hidx_fs]
    have hne : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj0 (by have := congrArg Fin.val h0; simpa [h2Core] using this)
    have htk : ((s62 (h2Core hb1 j)).take (D - Lseat)).length = D - Lseat := by rw [List.length_take, hs62_full _ hne]; omega
    exact List.take_left' htk
  · intro p r
    have hnot_fs : h2Aux (h := h) hb1 (Sp p ⟨r.val, by omega⟩) ∉ firstSeats := by
      intro hm
      have hsub_fs : firstSeats = corePos.map (h2Core (h := h) hb1) ++ [h2Aux hb1 (Sp ⟨0, hb1⟩ ⟨u, by omega⟩)] :=
        sec6MergeSeats_take_bb hb1 hh2 hu2
      rw [hsub_fs, List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | h2
      · obtain ⟨j, _, hj⟩ := List.mem_map.mp h1; exact h2Core_ne_aux hb1 j _ hj
      · have := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 h2)).2
        have := congrArg Fin.val this; dsimp at this; omega
    have hnot_lr : h2Aux (h := h) hb1 (Sp p ⟨r.val, by omega⟩) ∉ lastRegAux := by
      intro hm; obtain ⟨p', _, hp'⟩ := List.mem_map.mp hm
      have := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 hp')).2
      have := congrArg Fin.val this; dsimp at this; omega
    have hs63_eq : s63 (h2Aux hb1 (Sp p ⟨r.val, by omega⟩)) = s62 (h2Aux hb1 (Sp p ⟨r.val, by omega⟩)) := by
      dsimp only [s63]; rw [dif_neg hnot_fs, dif_neg hnot_lr]
    rw [hs63_eq]; exact hs62_reg_bm p ⟨r.val, by omega⟩
  · intro c x hx
    have hxm : x ∈ firstSeats := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    have hne : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_take hxm)
    have hidx_div : firstSeats.idxOf x / b = c.val := by
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
      have hj_b : j < b := by rw [hinitSBC_len c] at hj; exact hj
      have hcb_lt : c.val * b + j < firstSeats.length := by
        rw [hfirst_len]; have hc1 : c.val + 1 ≤ b := c.isLt; have := Nat.mul_le_mul_right b hc1
        have : (c.val + 1) * b = c.val * b + b := by ring
        omega
      have hget : firstSeats[c.val * b + j]'hcb_lt = x := by
        rw [← hxj]; simp only [initSeatsByCol, firstSeats, mergeSeats, sec6MergeSeats, corePos, Sp, u, List.getElem_take, List.getElem_drop]
      have hidx_eq : firstSeats.idxOf x = c.val * b + j := by
        rw [← hget]; exact List.Nodup.idxOf_getElem hms_nod.take (c.val * b + j) hcb_lt
      rw [hidx_eq, mul_comm c.val b, Nat.mul_add_div hb1, Nat.div_eq_of_lt hj_b, add_zero]
    have hs63_x : s63 x = (s62 x).take (D - Lseat) ++ List.replicate Lseat (seatCol63 c) := by
      dsimp only [s63]; rw [dif_pos hxm]
      congr 2; apply congrArg seatCol63; ext; exact hidx_div
    have htk : ((s62 x).take (D - Lseat)).length = D - Lseat := by rw [List.length_take, hs62_full x hne]; omega
    rw [hs63_x, List.take_left' htk]

-- Merge invariants and inner/outer step lemmas for Step 6.4!
def P6MergeInv {b h : ℕ} (hb1 : 1 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1)
    (s63 : Config (b * b - 1 + h * b))
    (r : ℕ) (st : Config (b * b - 1 + h * b))
    (SBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (FS : List (Fin (b * b - 1 + h * b + 1))) : Prop :=
  let D := b * b - 1 + h * b + 1
  let u := h - 1
  let Lseat := b + u
  let Sp : Fin b → Fin h → Fin (h * b) := fun p r' => (auxPairEquiv hb1 hh2).symm (p, r')
  (st 0).length = D - b ∧
  ((List.finRange b).flatMap SBC ++ FS).Perm (sec6MergeSeats hb1 hh2 hu2) ∧
  (∀ c : Fin b, (SBC c).length = b) ∧
  FS.length = b ∧
  (∀ x ∈ FS, st x = (s63 x).take (D - Lseat)) ∧
  (∀ c : Fin b, ∀ x ∈ SBC c,
    st x = (s63 x).take (D - Lseat) ++ List.replicate Lseat (h2LowCol hb1 ⟨((r + u - 1) % u) * b + c.val, by
      have hm : (r + u - 1) % u < u := Nat.mod_lt _ (by omega)
      have h1 : (r + u - 1) % u + 1 ≤ h := by omega
      have := Nat.mul_le_mul_right b h1
      have : ((r + u - 1) % u + 1) * b = ((r + u - 1) % u) * b + b := by ring
      omega⟩)) ∧
  (∀ r' : Fin (u - 1), r'.val < r → ∀ p : Fin b,
    (st (h2Aux hb1 (Sp p ⟨r'.val, by omega⟩))).length = D ∧
    (st (h2Aux hb1 (Sp p ⟨r'.val, by omega⟩))).take (D - b) =
      List.replicate (D - b) (h2LowCol hb1 ⟨((r'.val + u - 1) % u) * b + p.val, by
        have hm : (r'.val + u - 1) % u < u := Nat.mod_lt _ (by omega)
        have h1 : (r'.val + u - 1) % u + 1 ≤ h := by omega
        have := Nat.mul_le_mul_right b h1
        have : ((r'.val + u - 1) % u + 1) * b = ((r'.val + u - 1) % u) * b + b := by ring
        omega⟩)) ∧
  (∀ r' : Fin (u - 1), r ≤ r'.val → ∀ p : Fin b,
    st (h2Aux hb1 (Sp p ⟨r'.val, by omega⟩)) = s63 (h2Aux hb1 (Sp p ⟨r'.val, by omega⟩)))

def P6InnerInv {b h : ℕ} (hb1 : 1 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1)
    (s63 st : Config (b * b - 1 + h * b))
    (SBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (r : ℕ) (hr : r < h - 1 - 1)
    (p_cnt : ℕ) (cur : Config (b * b - 1 + h * b))
    (newSBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (curFS : List (Fin (b * b - 1 + h * b + 1))) : Prop :=
  let D := b * b - 1 + h * b + 1
  let u := h - 1
  let Lseat := b + u
  let Sp : Fin b → Fin h → Fin (h * b) := fun p r' => (auxPairEquiv hb1 hh2).symm (p, r')
  (cur 0).length = D - b ∧
  (((List.finRange b).flatMap newSBC ++ ((List.finRange b).drop p_cnt).flatMap SBC) ++ curFS).Perm (sec6MergeSeats hb1 hh2 hu2) ∧
  (∀ c : Fin b, (newSBC c).length = p_cnt) ∧
  curFS.length = b ∧
  (∀ x ∈ curFS, cur x = (s63 x).take (D - Lseat)) ∧
  (∀ c : Fin b, ∀ x ∈ newSBC c,
    cur x = (s63 x).take (D - Lseat) ++ List.replicate Lseat (h2LowCol hb1 ⟨r * b + c.val, by
      have h1 : r + 1 ≤ h := by omega
      have := Nat.mul_le_mul_right b h1
      have : (r + 1) * b = r * b + b := by ring
      omega⟩)) ∧
  (∀ p' : Fin b, p_cnt ≤ p'.val → ∀ x ∈ SBC p',
    cur x = (s63 x).take (D - Lseat) ++ List.replicate Lseat (h2LowCol hb1 ⟨((r + u - 1) % u) * b + p'.val, by
      have hm : (r + u - 1) % u < u := Nat.mod_lt _ (by omega)
      have h1 : (r + u - 1) % u + 1 ≤ h := by omega
      have := Nat.mul_le_mul_right b h1
      have : ((r + u - 1) % u + 1) * b = ((r + u - 1) % u) * b + b := by ring
      omega⟩)) ∧
  (∀ p' : Fin b, p'.val < p_cnt →
    (cur (h2Aux hb1 (Sp p' ⟨r, by omega⟩))).length = D ∧
    (cur (h2Aux hb1 (Sp p' ⟨r, by omega⟩))).take (D - b) =
      List.replicate (D - b) (h2LowCol hb1 ⟨((r + u - 1) % u) * b + p'.val, by
        have hm : (r + u - 1) % u < u := Nat.mod_lt _ (by omega)
        have h1 : (r + u - 1) % u + 1 ≤ h := by omega
        have := Nat.mul_le_mul_right b h1
        have : ((r + u - 1) % u + 1) * b = ((r + u - 1) % u) * b + b := by ring
        omega⟩)) ∧
  (∀ p' : Fin b, p_cnt ≤ p'.val →
    cur (h2Aux hb1 (Sp p' ⟨r, by omega⟩)) = s63 (h2Aux hb1 (Sp p' ⟨r, by omega⟩))) ∧
  (∀ r' : Fin (u - 1), r'.val ≠ r → ∀ p' : Fin b,
    cur (h2Aux hb1 (Sp p' ⟨r'.val, by omega⟩)) = st (h2Aux hb1 (Sp p' ⟨r'.val, by omega⟩)))

lemma phase6_merge_inner_step {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1)
    (s63 st : Config (b * b - 1 + h * b))
    (hs63_full : ∀ idx, idx ≠ (0 : Fin (b * b - 1 + h * b + 1)) → (s63 idx).length = b * b - 1 + h * b + 1)
    (hs63_reg_bm : ∀ (p : Fin b) (r : Fin (h - 1 - 1)),
      (s63 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (h := h) (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c))
    (hms_nod : (sec6MergeSeats (b := b) (by omega) hh2 hu2).Nodup)
    (hms_ne0 : (0 : Fin (b * b - 1 + h * b + 1)) ∉ sec6MergeSeats (by omega) hh2 hu2)
    (hreg_not_ms : ∀ (p : Fin b) (r' : Fin (h - 1 - 1)),
      h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r'.val, by omega⟩)) ∉ sec6MergeSeats (by omega) hh2 hu2)
    (SBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (hSBC_len : ∀ c : Fin b, (SBC c).length = b)
    (r : ℕ) (hr : r < h - 1 - 1) (m : ℕ) (hm : m + 1 ≤ b)
    (cur : Config (b * b - 1 + h * b))
    (newSBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (curFS : List (Fin (b * b - 1 + h * b + 1)))
    (hI : P6InnerInv (by omega) hh2 hu2 s63 st SBC r hr m cur newSBC curFS) :
    let D := b * b - 1 + h * b + 1
    ∃ c5 newSBC' curFS',
      ReachLe (b * b - 1 + h * b) (2 * (D - b) + 2 * b) cur c5 ∧
      P6InnerInv (by omega) hh2 hu2 s63 st SBC r hr (m + 1) c5 newSBC' curFS' := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let Lseat := b + u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  have hLseat_le : Lseat ≤ D := by
    dsimp [Lseat]; have h1 : b ≤ b * b := Nat.le_mul_self b
    have h2 : u ≤ h * b := by have := Nat.le_mul_of_pos_right h hb1; omega
    omega
  have hbLseat : b * Lseat = D - b := by dsimp [Lseat]; nlinarith only [hD_sub]
  let Sp : Fin b → Fin h → Fin d := fun p r' => (auxPairEquiv hb1 hh2).symm (p, r')
  have hSp_inj_pair : ∀ p1 r1 p2 r2, Sp p1 r1 = Sp p2 r2 → p1 = p2 ∧ r1 = r2 := fun p1 r1 p2 r2 heq =>
    Prod.mk.inj ((auxPairEquiv hb1 hh2).symm.injective heq)
  let lowMid (r' : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r').flatMap (fun c => List.replicate b c)
  let mergeSeats := sec6MergeSeats hb1 hh2 hu2
  obtain ⟨hc0, hIperm, hnew_len, hFS_len, hFS_val, hnew_val, hold_val, hdone_p, htodo_p, hother_r⟩ := hI
  let pm : Fin b := ⟨m, by omega⟩
  let ai : Fin (z + 1) := h2Aux hb1 (Sp pm ⟨r, by omega⟩)
  have hai_ne0 : ai ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [ai, h2Aux] at this; omega
  have hai_not_ms : ai ∉ mergeSeats := hreg_not_ms pm ⟨r, hr⟩
  have hIperm_nod : (((List.finRange b).flatMap newSBC ++ ((List.finRange b).drop m).flatMap SBC) ++ curFS).Nodup :=
    (hIperm.nodup_iff).mpr hms_nod
  have hFS_nod : curFS.Nodup := (List.nodup_append.mp hIperm_nod).2.1
  have hFS_ne_ai : ai ∉ curFS := fun hm => hai_not_ms (hIperm.subset (List.mem_append_right _ hm))
  -- Check cur ai = s63 ai = s62 ai = expBot r ++ lowMid r ++ topB!
  have hcur_ai : cur ai = expBot hb1 ⟨r, by omega⟩ ++ lowMid ⟨r, by omega⟩ ++ (s63 ai).drop (D - b) := by
    rw [htodo_p pm le_rfl]
    have hbm := hs63_reg_bm pm ⟨r, hr⟩
    rw [← hbm, List.take_append_drop]
  let topB := (s63 ai).drop (D - b)
  have htopB_len : topB.length = b := by rw [List.length_drop, hs63_full ai hai_ne0]; omega
  -- Substep 1: bulk_move topB (b balls) from ai -> 0 (b moves)!
  have hr_s1 := bulk_move hai_ne0 (expBot hb1 ⟨r, by omega⟩ ++ lowMid ⟨r, by omega⟩) topB hcur_ai
    (by rw [hc0, htopB_len]; omega)
  set c1 := Function.update (Function.update cur ai (expBot hb1 ⟨r, by omega⟩ ++ lowMid ⟨r, by omega⟩)) 0 (cur 0 ++ topB.reverse)
  -- Substep 2: push_slices_from_one lowMid r (b blocks of b) from ai -> curFS.reverse (b*b moves)!
  let dstsMid : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (List.finRange b).reverse.map (fun c =>
      (curFS[c.val]'(by rw [hFS_len]; exact c.isLt),
       List.replicate b (h2LowCol hb1 ⟨r * b + c.val, by
         have h1 : r + 1 ≤ h := by omega
         have := Nat.mul_le_mul_right b h1
         have : (r + 1) * b = r * b + b := by ring
         omega⟩)))
  have hdstsMid_fst : dstsMid.map Prod.fst = curFS.reverse := by
    apply List.ext_getElem (by simp [dstsMid, hFS_len])
    intro k hk1 hk2
    simp only [dstsMid, List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    congr 1; simp [hFS_len]
  have hdstsMid_sum : (dstsMid.map (fun q => q.2.length)).sum = b * b := by
    simp [dstsMid, Function.comp_def]
  have hc1_ai : c1 ai = expBot hb1 ⟨r, by omega⟩ ++ dstsMid.reverse.flatMap (fun q => q.2.reverse) := by
    simp only [c1, Function.update_of_ne hai_ne0, Function.update_self]
    congr 1
    simp only [dstsMid, List.map_reverse, List.reverse_reverse, List.flatMap_map, Function.comp_def,
      List.reverse_replicate, lowMid, lowGroup, List.flatMap_map]
  have hc1_FS : ∀ x ∈ curFS, c1 x = (s63 x).take (D - Lseat) := by
    intro x hx
    have hne_ai : x ≠ ai := fun h => hFS_ne_ai (h ▸ hx)
    have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ hIperm.subset (List.mem_append_right _ hx))
    simp only [c1, Function.update_of_ne hne0, Function.update_of_ne hne_ai]; exact hFS_val x hx
  obtain ⟨c2, hr_s2, hc2_ai, hc2_FS, hc2_other⟩ :=
    push_slices_from_one dstsMid c1 (expBot hb1 ⟨r, by omega⟩)
      (by rw [hdstsMid_fst]; exact List.nodup_reverse.mpr hFS_nod)
      (by rw [hdstsMid_fst, List.mem_reverse]; exact hFS_ne_ai)
      hc1_ai
      (fun q hq => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
        rw [hc1_FS _ (List.getElem_mem _), List.length_take, hs63_full _ (fun h0 => hms_ne0 (h0 ▸ hIperm.subset (List.mem_append_right _ (List.getElem_mem _)))),
          List.length_replicate]; dsimp [Lseat]; omega)
  -- Substep 3: push_slices_from_one expBot r (b blocks of u) from ai -> SAME curFS.reverse (u*b moves)!
  let dstsBot : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (List.finRange b).reverse.map (fun c =>
      (curFS[c.val]'(by rw [hFS_len]; exact c.isLt),
       List.replicate u (h2LowCol hb1 ⟨r * b + c.val, by
         have h1 : r + 1 ≤ h := by omega
         have := Nat.mul_le_mul_right b h1
         have : (r + 1) * b = r * b + b := by ring
         omega⟩)))
  have hdstsBot_fst : dstsBot.map Prod.fst = curFS.reverse := by
    apply List.ext_getElem (by simp [dstsBot, hFS_len])
    intro k hk1 hk2
    simp only [dstsBot, List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    congr 1; simp [hFS_len]
  have hdstsBot_sum : (dstsBot.map (fun q => q.2.length)).sum = u * b := by
    simp [dstsBot, Function.comp_def, mul_comm]
  have hc2_ai_eq : c2 ai = [] ++ dstsBot.reverse.flatMap (fun q => q.2.reverse) := by
    rw [hc2_ai, List.nil_append]
    simp only [dstsBot, List.map_reverse, List.reverse_reverse, List.flatMap_map, Function.comp_def,
      List.reverse_replicate, expBot, lowGroup, List.flatMap_map, u]
  have hcap_s3 : ∀ q ∈ dstsBot, (c2 q.1).length + q.2.length ≤ D := by
    intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    have hq_mid : (curFS[c.val]'(by rw [hFS_len]; exact c.isLt),
        List.replicate b (h2LowCol hb1 ⟨r * b + c.val, by
          have h1 : r + 1 ≤ h := by omega
          have := Nat.mul_le_mul_right b h1
          have : (r + 1) * b = r * b + b := by ring
          omega⟩)) ∈ dstsMid :=
      List.mem_map.mpr ⟨c, List.mem_reverse.mpr (List.mem_finRange c), rfl⟩
    rw [hc2_FS _ hq_mid, hc1_FS _ (List.getElem_mem _), List.length_append, List.length_take,
      hs63_full _ (fun h0 => hms_ne0 (h0 ▸ hIperm.subset (List.mem_append_right _ (List.getElem_mem _)))),
      List.length_replicate, List.length_replicate]
    dsimp [Lseat]; omega
  obtain ⟨c3, hr_s3, hc3_ai, hc3_FS, hc3_other⟩ :=
    push_slices_from_one dstsBot c2 []
      (by rw [hdstsBot_fst]; exact List.nodup_reverse.mpr hFS_nod)
      (by rw [hdstsBot_fst, List.mem_reverse]; exact hFS_ne_ai)
      hc2_ai_eq hcap_s3
  -- Substep 4: pop_slices_to_one (SBC pm) (b seats of length Lseat -> D - b balls) into empty ai!
  let prevCol : Fin (z + 1) := h2LowCol hb1 ⟨((r + u - 1) % u) * b + pm.val, by
    have hm' : (r + u - 1) % u < u := Nat.mod_lt _ (by omega)
    have h1 : (r + u - 1) % u + 1 ≤ h := by omega
    have := Nat.mul_le_mul_right b h1
    have : ((r + u - 1) % u + 1) * b = ((r + u - 1) % u) * b + b := by ring
    omega⟩
  let srcsTake : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (SBC pm).map (fun x => (x, List.replicate Lseat prevCol))
  have hsrcsTake_fst : srcsTake.map Prod.fst = SBC pm := by simp [srcsTake, Function.comp_def]
  have hpm_mem_drop : pm ∈ (List.finRange b).drop m := by
    have hk : 0 < ((List.finRange b).drop m).length := by simp; omega
    have hget : ((List.finRange b).drop m)[0]'hk = pm := by simp [pm]
    rw [← hget]; exact List.getElem_mem hk
  have hSBC_pm_nod : (SBC pm).Nodup := by
    have hnod_d : (((List.finRange b).drop m).flatMap SBC).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hIperm_nod).1).2.1
    have haux : ∀ L : List (Fin b), (L.flatMap SBC).Nodup → ∀ q ∈ L, (SBC q).Nodup := by
      intro L; induction L with
      | nil => intro _ q hq; simp at hq
      | cons a tl ihtl =>
        intro hn q hq; rw [List.flatMap_cons, List.nodup_append] at hn
        rcases List.mem_cons.mp hq with rfl | hqtl
        · exact hn.1
        · exact ihtl hn.2.1 q hqtl
    exact haux ((List.finRange b).drop m) hnod_d pm hpm_mem_drop
  have hSBC_pm_ne_ai : ai ∉ SBC pm := fun hm' =>
    hai_not_ms (hIperm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩))))
  have hSBC_pm_disj_FS : ∀ x ∈ SBC pm, x ∉ curFS := fun x hx hfs =>
    (List.nodup_append.mp hIperm_nod).2.2 x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hx⟩)) x hfs rfl
  have hSBC_pm_len : (SBC pm).length = b := hSBC_len pm
  have hsrcsTake_sum : (srcsTake.map (fun q => q.2.length)).sum = D - b := by
    simp only [srcsTake, List.map_map, Function.comp_def, List.length_replicate,
      List.map_const', List.sum_replicate, smul_eq_mul, hSBC_pm_len, hbLseat]
  have hc3_unch_nonFS : ∀ x, x ≠ ai → x ≠ 0 → x ∉ curFS → c3 x = cur x := by
    intro x hx1 hx2 hx3
    rw [hc3_other x hx1 (by rw [hdstsBot_fst, List.mem_reverse]; exact hx3),
      hc2_other x hx1 (by rw [hdstsMid_fst, List.mem_reverse]; exact hx3)]
    simp [c1, hx2, hx1]
  obtain ⟨c4, hr_s4, hc4_ai, hc4_take, hc4_other⟩ :=
    pop_slices_to_one (dst := ai) srcsTake c3
      (hsrcsTake_fst.symm ▸ hSBC_pm_nod) (hsrcsTake_fst.symm ▸ hSBC_pm_ne_ai)
      (fun q hq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have hx_ms : x ∈ mergeSeats := hIperm.subset (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hx⟩)))
        rw [hc3_unch_nonFS x (fun h => hSBC_pm_ne_ai (h ▸ hx)) (fun h0 => hms_ne0 (h0 ▸ hx_ms)) (hSBC_pm_disj_FS x hx)]
        exact ⟨(s63 x).take (D - Lseat), hold_val pm le_rfl x hx⟩)
      (by rw [hc3_ai, List.length_nil, zero_add, hsrcsTake_sum]; omega)
  -- Substep 5: bulk_move topB.reverse (b balls) from 0 back onto ai (b moves)!
  have h0_not_FS : (0 : Fin (z + 1)) ∉ curFS := fun hm' => hms_ne0 (hIperm.subset (List.mem_append_right _ hm'))
  have h0_not_SBC : (0 : Fin (z + 1)) ∉ SBC pm := fun hm' =>
    hms_ne0 (hIperm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩))))
  have hc4_0 : c4 0 = cur 0 ++ topB.reverse := by
    rw [hc4_other 0 hai_ne0.symm (hsrcsTake_fst.symm ▸ h0_not_SBC),
      hc3_other 0 hai_ne0.symm (by rw [hdstsBot_fst, List.mem_reverse]; exact h0_not_FS),
      hc2_other 0 hai_ne0.symm (by rw [hdstsMid_fst, List.mem_reverse]; exact h0_not_FS)]
    simp [c1]
  have hc4_ai_val : c4 ai = List.replicate (D - b) prevCol := by
    rw [hc4_ai, hc3_ai, List.nil_append]
    have haux : ∀ L : List (Fin (z + 1)),
        (L.map (fun x => (x, List.replicate Lseat prevCol))).flatMap (fun q => q.2.reverse) =
        List.replicate (L.length * Lseat) prevCol := by
      intro L; induction L with
      | nil => simp
      | cons a tl ihtl =>
        simp only [List.map_cons, List.flatMap_cons, List.reverse_replicate, ihtl, List.length_cons]
        rw [← List.replicate_add, show Lseat + tl.length * Lseat = (tl.length + 1) * Lseat by ring]
    simpa [srcsTake, hSBC_pm_len, hbLseat] using haux (SBC pm)
  have hr_s5 := bulk_move hai_ne0.symm (cur 0) topB.reverse hc4_0
    (by rw [hc4_ai_val, List.length_replicate, List.length_reverse, htopB_len]; omega)
  set c5 := Function.update (Function.update c4 0 (cur 0)) ai (c4 ai ++ topB.reverse.reverse)
  -- Update newSBC' c = newSBC c ++ [curFS[c]] and curFS' = SBC pm!
  let newSBC' : Fin b → List (Fin (z + 1)) := fun c => newSBC c ++ [curFS[c.val]'(by rw [hFS_len]; exact c.isLt)]
  refine ⟨c5, newSBC', SBC pm, ?_, ?_⟩
  · have htot := reachLe_trans (reachLe_trans (reachLe_trans (reachLe_trans hr_s1 hr_s2) hr_s3) hr_s4) hr_s5
    refine reachLe_mono ?_ htot
    rw [htopB_len, hdstsMid_sum, hdstsBot_sum, hsrcsTake_sum, List.length_reverse, htopB_len]
    have h1 : b * b + u * b = D - b := by omega
    omega
  · -- Verify InnerInv (m + 1) c5 newSBC' (SBC pm)!
    have hc5_unch : ∀ x, x ≠ ai → x ≠ 0 → x ∉ curFS → x ∉ SBC pm → c5 x = cur x := by
      intro x h1 h2 h3 h4
      simp only [c5, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hc4_other x h1 (hsrcsTake_fst.symm ▸ h4)]
      exact hc3_unch_nonFS x h1 h2 h3
    refine ⟨by simp [c5, hai_ne0.symm, hc0], ?_, fun c => by simp [newSBC', hnew_len c], hSBC_pm_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Perm: newSBC' ++ drop (m+1) SBC ++ SBC pm ~ newSBC ++ drop m SBC ++ curFS ~ mergeSeats!
      have hnew_perm : ((List.finRange b).flatMap newSBC').Perm ((List.finRange b).flatMap newSBC ++ curFS) := by
        have hmap_fs : (List.finRange b).map (fun c => curFS[c.val]'(by rw [hFS_len]; exact c.isLt)) = curFS := by
          apply List.ext_getElem (by simp [hFS_len]); intro k hk1 hk2; simp
        rw [← hmap_fs]
        have haux : ∀ (L : List (Fin b)),
            (L.flatMap (fun c => newSBC c ++ [curFS[c.val]'(by rw [hFS_len]; exact c.isLt)])).Perm
            (L.flatMap newSBC ++ L.map (fun c => curFS[c.val]'(by rw [hFS_len]; exact c.isLt))) := by
          intro L; induction L with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.flatMap_cons, List.map_cons, List.append_assoc]
            refine List.Perm.append_left (newSBC a) ?_
            exact (List.Perm.append_left _ ihtl).trans (by simpa using List.perm_middle.symm)
        exact haux (List.finRange b)
      have hdrop_split : (List.finRange b).drop m = pm :: (List.finRange b).drop (m + 1) := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2; cases k with
        | zero => simp [pm]
        | succ k' => simp; omega
      refine ((hnew_perm.append_right _).append_right _).trans ?_
      have hmid : (((List.finRange b).flatMap newSBC ++ curFS) ++
          ((List.finRange b).drop (m + 1)).flatMap SBC ++ SBC pm).Perm
          ((List.finRange b).flatMap newSBC ++ (SBC pm ++ ((List.finRange b).drop (m + 1)).flatMap SBC) ++ curFS) := by
        simp only [List.append_assoc]; apply List.Perm.append_left
        exact List.perm_append_comm.trans ((List.Perm.append_right curFS List.perm_append_comm).trans (List.Perm.of_eq (List.append_assoc _ _ _)))
      refine hmid.trans ?_
      rw [← List.flatMap_cons, ← hdrop_split]
      exact hIperm
    · intro x hx
      have hx_ms : x ∈ mergeSeats := hIperm.subset (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hx⟩)))
      have hne_ai : x ≠ ai := fun h => hSBC_pm_ne_ai (h ▸ hx)
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ hx_ms)
      simp only [c5, Function.update_of_ne hne_ai, Function.update_of_ne hne0]
      rw [hc4_take _ (List.mem_map_of_mem hx), hc3_unch_nonFS x hne_ai hne0 (hSBC_pm_disj_FS x hx),
        hold_val pm le_rfl x hx, List.length_append, List.length_take, hs63_full x hne0, List.length_replicate]
      have hsub : min (D - Lseat) D + Lseat - Lseat = D - Lseat := by omega
      rw [hsub, List.take_append_of_le_length (by rw [List.length_take, hs63_full x hne0]; omega), List.take_take, min_self]
    · intro c x hx
      simp only [newSBC', List.mem_append, List.mem_singleton] at hx
      rcases hx with hx_old | rfl
      · have hx_ms : x ∈ mergeSeats := hIperm.subset (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hx_old⟩)))
        have hne_ai : x ≠ ai := fun h => hai_not_ms (h ▸ hx_ms)
        have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ hx_ms)
        have hnot_FS : x ∉ curFS := fun hm' =>
          (List.nodup_append.mp hIperm_nod).2.2 x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hx_old⟩)) x hm' rfl
        have hnot_SBC : x ∉ SBC pm := fun hm' =>
          (List.nodup_append.mp (List.nodup_append.mp hIperm_nod).1).2.2 x
            (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hx_old⟩) x
            (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩) rfl
        rw [hc5_unch x hne_ai hne0 hnot_FS hnot_SBC, hnew_val c x hx_old]
      · have hx_fs : curFS[c.val]'(by rw [hFS_len]; exact c.isLt) ∈ curFS := List.getElem_mem _
        have hx_ms : curFS[c.val]'(by rw [hFS_len]; exact c.isLt) ∈ mergeSeats := hIperm.subset (List.mem_append_right _ hx_fs)
        have hne_ai : curFS[c.val]'(by rw [hFS_len]; exact c.isLt) ≠ ai := fun h => hFS_ne_ai (h ▸ hx_fs)
        have hne0 : curFS[c.val]'(by rw [hFS_len]; exact c.isLt) ≠ 0 := fun h0 => hms_ne0 (h0 ▸ hx_ms)
        have hnot_SBC : curFS[c.val]'(by rw [hFS_len]; exact c.isLt) ∉ SBC pm := fun hm' => hSBC_pm_disj_FS _ hm' hx_fs
        simp only [c5, Function.update_of_ne hne_ai, Function.update_of_ne hne0]
        rw [hc4_other _ hne_ai (hsrcsTake_fst.symm ▸ hnot_SBC)]
        have hq_bot : (curFS[c.val]'(by rw [hFS_len]; exact c.isLt),
            List.replicate u (h2LowCol hb1 ⟨r * b + c.val, by
              have h1 : r + 1 ≤ h := by omega
              have := Nat.mul_le_mul_right b h1
              have : (r + 1) * b = r * b + b := by ring
              omega⟩)) ∈ dstsBot :=
          List.mem_map.mpr ⟨c, List.mem_reverse.mpr (List.mem_finRange c), rfl⟩
        have hq_mid : (curFS[c.val]'(by rw [hFS_len]; exact c.isLt),
            List.replicate b (h2LowCol hb1 ⟨r * b + c.val, by
              have h1 : r + 1 ≤ h := by omega
              have := Nat.mul_le_mul_right b h1
              have : (r + 1) * b = r * b + b := by ring
              omega⟩)) ∈ dstsMid :=
          List.mem_map.mpr ⟨c, List.mem_reverse.mpr (List.mem_finRange c), rfl⟩
        rw [hc3_FS _ hq_bot, hc2_FS _ hq_mid, hc1_FS _ hx_fs, List.append_assoc, ← List.replicate_add]
    · intro p' hp' x hx
      have hne_pm : p' ≠ pm := fun h => by rw [h] at hp'; dsimp [pm] at hp'; omega
      have hp'_drop : p' ∈ (List.finRange b).drop m := by
        have hk : p'.val - m < ((List.finRange b).drop m).length := by simp; omega
        have hget : ((List.finRange b).drop m)[p'.val - m]'hk = p' := by apply Fin.ext; simp; omega
        rw [← hget]; exact List.getElem_mem hk
      have hx_ms : x ∈ mergeSeats := hIperm.subset (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨p', hp'_drop, hx⟩)))
      have hne_ai : x ≠ ai := fun h => hai_not_ms (h ▸ hx_ms)
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ hx_ms)
      have hnot_FS : x ∉ curFS := fun hm' =>
        (List.nodup_append.mp hIperm_nod).2.2 x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p', hp'_drop, hx⟩)) x hm' rfl
      have hnot_SBC : x ∉ SBC pm := by
        intro hm'
        have hnod_d : (((List.finRange b).drop m).flatMap SBC).Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp hIperm_nod).1).2.1
        have hdisj : ∀ (L : List (Fin b)), L.Nodup → (L.flatMap SBC).Nodup →
            ∀ a ∈ L, ∀ c ∈ L, a ≠ c → ∀ y ∈ SBC a, y ∉ SBC c := by
          intro L; induction L with
          | nil => intro _ _ a ha; simp at ha
          | cons hd tl ihtl =>
            intro hLn hfn a ha c hc hac y hya hyc
            rw [List.nodup_cons] at hLn; rw [List.flatMap_cons, List.nodup_append] at hfn
            rcases List.mem_cons.mp ha with rfl | hatl
            · rcases List.mem_cons.mp hc with rfl | hctl
              · exact hac rfl
              · exact hfn.2.2 y hya y (List.mem_flatMap.mpr ⟨c, hctl, hyc⟩) rfl
            · rcases List.mem_cons.mp hc with rfl | hctl
              · exact hfn.2.2 y hyc y (List.mem_flatMap.mpr ⟨a, hatl, hya⟩) rfl
              · exact ihtl hLn.2 hfn.2.1 a hatl c hctl hac y hya hyc
        exact hdisj ((List.finRange b).drop m) (List.Pairwise.drop (List.nodup_finRange b)) hnod_d
          p' hp'_drop pm hpm_mem_drop hne_pm x hx hm'
      rw [hc5_unch x hne_ai hne0 hnot_FS hnot_SBC, hold_val p' (by omega) x hx]
    · intro p' hp'
      by_cases hlt : p'.val < m
      · have hne_ai : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ≠ ai := fun heq => by
          have := congrArg Fin.val (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).1; dsimp [pm] at this; omega
        have hne0 : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
        have hnot_ms := hreg_not_ms p' ⟨r, hr⟩
        have hnot_FS : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ∉ curFS := fun hm' => hnot_ms (hIperm.subset (List.mem_append_right _ hm'))
        have hnot_SBC : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ∉ SBC pm := fun hm' =>
          hnot_ms (hIperm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩))))
        rw [hc5_unch _ hne_ai hne0 hnot_FS hnot_SBC]
        exact hdone_p p' hlt
      · have hpeq : p' = pm := by ext; dsimp [pm]; omega
        subst hpeq
        have hc5_ai : c5 ai = List.replicate (D - b) prevCol ++ topB := by
          simp [c5, hc4_ai_val]
        rw [show h2Aux hb1 (Sp pm ⟨r, by omega⟩) = ai from rfl, hc5_ai]
        refine ⟨by rw [List.length_append, List.length_replicate, htopB_len]; dsimp only [D, z, y, d]; omega, ?_⟩
        change (List.replicate (D - b) prevCol ++ topB).take (D - b) = List.replicate (D - b) prevCol
        rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self]
    · intro p' hp'
      have hne_ai : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ≠ ai := fun heq => by
        have := congrArg Fin.val (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).1; dsimp [pm] at this; omega
      have hne0 : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      have hnot_ms := hreg_not_ms p' ⟨r, hr⟩
      have hnot_FS : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ∉ curFS := fun hm' => hnot_ms (hIperm.subset (List.mem_append_right _ hm'))
      have hnot_SBC : h2Aux (h := h) hb1 (Sp p' ⟨r, by omega⟩) ∉ SBC pm := fun hm' =>
        hnot_ms (hIperm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩))))
      rw [hc5_unch _ hne_ai hne0 hnot_FS hnot_SBC, htodo_p p' (by omega)]
    · intro r' hr'_ne p'
      have hne_ai : h2Aux (h := h) hb1 (Sp p' ⟨r'.val, by omega⟩) ≠ ai := fun heq => by
        have := congrArg Fin.val (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).2; dsimp at this; omega
      have hne0 : h2Aux (h := h) hb1 (Sp p' ⟨r'.val, by omega⟩) ≠ 0 := by intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      have hnot_ms := hreg_not_ms p' r'
      have hnot_FS : h2Aux (h := h) hb1 (Sp p' ⟨r'.val, by omega⟩) ∉ curFS := fun hm' => hnot_ms (hIperm.subset (List.mem_append_right _ hm'))
      have hnot_SBC : h2Aux (h := h) hb1 (Sp p' ⟨r'.val, by omega⟩) ∉ SBC pm := fun hm' =>
        hnot_ms (hIperm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pm, hpm_mem_drop, hm'⟩))))
      rw [hc5_unch _ hne_ai hne0 hnot_FS hnot_SBC, hother_r r' hr'_ne p']

lemma phase6_merge_group {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hu2 : 2 ≤ h - 1)
    (s63 : Config (b * b - 1 + h * b))
    (hs63_full : ∀ idx, idx ≠ (0 : Fin (b * b - 1 + h * b + 1)) → (s63 idx).length = b * b - 1 + h * b + 1)
    (hs63_reg_bm : ∀ (p : Fin b) (r : Fin (h - 1 - 1)),
      (s63 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (h := h) (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c))
    (hms_nod : (sec6MergeSeats (b := b) (by omega) hh2 hu2).Nodup)
    (hms_ne0 : (0 : Fin (b * b - 1 + h * b + 1)) ∉ sec6MergeSeats (by omega) hh2 hu2)
    (hreg_not_ms : ∀ (p : Fin b) (r' : Fin (h - 1 - 1)),
      h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r'.val, by omega⟩)) ∉ sec6MergeSeats (by omega) hh2 hu2)
    (r : ℕ) (hr : r < h - 1 - 1) (st : Config (b * b - 1 + h * b))
    (SBC : Fin b → List (Fin (b * b - 1 + h * b + 1)))
    (FS : List (Fin (b * b - 1 + h * b + 1)))
    (hinv : P6MergeInv (by omega) hh2 hu2 s63 r st SBC FS) :
    let D := b * b - 1 + h * b + 1
    ∃ st' SBC' FS',
      ReachLe (b * b - 1 + h * b) (b * (2 * (D - b) + 2 * b)) st st' ∧
      P6MergeInv (by omega) hh2 hu2 s63 (r + 1) st' SBC' FS' := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  let D := b * b - 1 + h * b + 1
  let u := h - 1
  have hinner_run : ∀ p_cnt (_ : p_cnt ≤ b),
      ∃ cur newSBC curFS,
        ReachLe (b * b - 1 + h * b) (p_cnt * (2 * (D - b) + 2 * b)) st cur ∧
        P6InnerInv hb1 hh2 hu2 s63 st SBC r hr p_cnt cur newSBC curFS := by
    intro p_cnt
    induction p_cnt with
    | zero =>
      intro _
      obtain ⟨h0, hperm, hSBC_len, hFS_len, hFS_val, hSBC_val, _, hge_r⟩ := hinv
      refine ⟨st, fun _ => [], FS, by simpa using reachLe_refl st, h0, ?_, fun _ => rfl, hFS_len,
        hFS_val, fun _ _ hx => by simp at hx, fun p' _ => hSBC_val p', fun _ hp' => by omega,
        fun p' _ => hge_r ⟨r, hr⟩ le_rfl p', fun _ _ _ => rfl⟩
      have hnil : (List.finRange b).flatMap (fun _ => ([] : List (Fin (b * b - 1 + h * b + 1)))) = [] := by simp
      rw [hnil, List.nil_append, List.drop_zero]; exact hperm
    | succ m ih =>
      intro hm
      obtain ⟨cur, newSBC, curFS, hr_prev, hI⟩ := ih (by omega)
      obtain ⟨c5, newSBC', curFS', hr_step, hI'⟩ :=
        phase6_merge_inner_step hb hh2 hu2 s63 st hs63_full hs63_reg_bm hms_nod hms_ne0 hreg_not_ms
          SBC hinv.2.2.1 r hr m hm cur newSBC curFS hI
      refine ⟨c5, newSBC', curFS', reachLe_mono ?_ (reachLe_trans hr_prev hr_step), hI'⟩
      have h1 : (m + 1) * (2 * (D - b) + 2 * b) = m * (2 * (D - b) + 2 * b) + (2 * (D - b) + 2 * b) := by ring
      omega
  obtain ⟨st', SBC', FS', hr_in, hI_end⟩ := hinner_run b le_rfl
  obtain ⟨h0', hperm', hSBC'_len, hFS'_len, hFS'_val, hSBC'_val, _, hdone_r, _, hother_r⟩ := hI_end
  refine ⟨st', SBC', FS', hr_in, h0', ?_, hSBC'_len, hFS'_len, hFS'_val, ?_, ?_, ?_⟩
  · have hdb : ((List.finRange b).drop b).flatMap SBC = [] := by rw [List.drop_of_length_le (by simp)]; rfl
    rw [hdb, List.append_nil] at hperm'; exact hperm'
  · intro c x hx
    have hmod : (r + 1 + (h - 1) - 1) % (h - 1) = r := by
      have : r + 1 + (h - 1) - 1 = (h - 1) + r := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa only [hmod] using hSBC'_val c x hx
  · intro r' hr' p'
    by_cases hlt : r'.val < r
    · rw [hother_r r' (by omega) p']; exact hinv.2.2.2.2.2.2.1 r' hlt p'
    · have hreq : r'.val = r := by omega
      have hcast : (⟨r'.val, by omega⟩ : Fin h) = ⟨r, by omega⟩ := by ext; exact hreq
      rw [hcast]
      simpa [hreq] using hdone_r p' p'.isLt
  · intro r' hr' p'
    rw [hother_r r' (by omega) p']; exact hinv.2.2.2.2.2.2.2 r' (by omega) p'

-- Step 6.4: Merge loop for r = 0 .. u - 2 (s63 -> sMret)!
lemma phase6_step4 {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) (hu2 : 2 ≤ h - 1)
    (s63 : Config (b * b - 1 + h * b))
    (hs63_0 : s63 0 = [])
    (hs63_full : ∀ idx, idx ≠ (0 : Fin (b * b - 1 + h * b + 1)) → (s63 idx).length = b * b - 1 + h * b + 1)
    (hs63_reg_bm : ∀ (p : Fin b) (r : Fin (h - 1 - 1)),
      (s63 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (h := h) (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c))
    (hs63_seat : ∀ (c : Fin b), ∀ x ∈ (((sec6MergeSeats (by omega) hh2 hu2).take (b * b)).drop (c.val * b)).take b,
      s63 x = (s63 x).take (b * b - 1 + h * b + 1 - (b + (h - 1))) ++
        List.replicate (b + (h - 1)) (h2LowCol (by omega) ⟨(h - 1 - 1) * b + c.val, by
          have h1 : h - 1 ≤ h := by omega
          have := Nat.mul_le_mul_right b h1
          have : (h - 1) * b = (h - 1 - 1) * b + b := by
            have hu1' : h - 1 = (h - 1 - 1) + 1 := by omega
            conv_lhs => rw [hu1']
            ring
          omega⟩)) :
    let y := b * b - 1
    let d := h * b
    let z := y + d
    let D := z + 1
    let u := h - 1
    let Lseat := b + u
    let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv (by omega) hh2).symm (p, r)
    ∃ sMret : Config z,
      ReachLe z ((D - b) + (u - 1) * (b * (2 * (D - b) + 2 * b)) + (D - b)) s63 sMret ∧
      sMret 0 = [] ∧
      (∀ j : Fin (b * b), j.val ≠ 0 →
        (sMret (h2Core (by omega) j)).take (D - Lseat) = (s63 (h2Core (by omega) j)).take (D - Lseat)) ∧
      (∀ (r : Fin (u - 1)) (p : Fin b),
        (sMret (h2Aux (by omega) (Sp p ⟨r.val, by omega⟩))).take (D - b) =
          List.replicate (D - b) (h2LowCol (by omega) ⟨((r.val + u - 1) % u) * b + p.val, by
            have hm' : (r.val + u - 1) % u < u := Nat.mod_lt _ (by omega)
            have h1 : (r.val + u - 1) % u + 1 ≤ h := by omega
            have := Nat.mul_le_mul_right b h1
            have : ((r.val + u - 1) % u + 1) * b = ((r.val + u - 1) % u) * b + b := by ring
            omega⟩)) := by
  classical
  dsimp only
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  let Lseat := b + u
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  have hLseat_le : Lseat ≤ D := by dsimp [Lseat]; have : b ≤ b * b := Nat.le_mul_self b; omega
  have hbLseat : b * Lseat = D - b := by dsimp [Lseat]; nlinarith only [hD_sub]
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  have hSp_inj_pair : ∀ p1 r1 p2 r2, Sp p1 r1 = Sp p2 r2 → p1 = p2 ∧ r1 = r2 := fun p1 r1 p2 r2 heq =>
    Prod.mk.inj ((auxPairEquiv hb1 hh2).symm.injective heq)
  let lowMid (r : Fin h) : List (Fin (z + 1)) := (lowGroup hb1 r).flatMap (fun c => List.replicate b c)
  have hlowMid_len : ∀ r : Fin h, (lowMid r).length = b * b := by
    intro r; unfold lowMid; rw [List.length_flatMap]
    have : (lowGroup hb1 r).map (fun c => (List.replicate b c).length) = (lowGroup hb1 r).map (fun _ => b) :=
      List.map_congr_left (fun _ _ => List.length_replicate)
    rw [this]; simp [lowGroup_length]
  let corePos : List (Fin (b * b)) := (List.finRange (b * b)).drop 1
  have hcorePos_nod : corePos.Nodup := List.Pairwise.drop (List.nodup_finRange (b * b))
  have hcorePos_len : corePos.length = y := by simp [corePos, y]
  have hcorePos_mem : ∀ j : Fin (b * b), j ∈ corePos ↔ j.val ≠ 0 := by
    intro j; constructor
    · intro hj; obtain ⟨k, hk, hjk⟩ := List.getElem_of_mem hj
      simp only [corePos, List.getElem_drop, List.getElem_finRange] at hjk
      have := congrArg Fin.val hjk; dsimp at this; omega
    · intro hj; have hk : j.val - 1 < corePos.length := by simp [corePos]; omega
      have hget : corePos[j.val - 1]'hk = j := by ext; simp [corePos]; omega
      rw [← hget]; exact List.getElem_mem hk
  let mergeSeats : List (Fin (z + 1)) := sec6MergeSeats hb1 hh2 hu2
  have hms_len : mergeSeats.length = b * b + b := by
    simp [mergeSeats, sec6MergeSeats]; omega
  have hms_nod : mergeSeats.Nodup := by
    unfold mergeSeats sec6MergeSeats
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hcorePos_nod.map (h2Core_inj hb1),
      (List.nodup_finRange b).map (fun p1 p2 heq => (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).1),
      fun x hx1 y' hy2 => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx1; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy2
        exact h2Core_ne_aux hb1 j _⟩,
      List.nodup_singleton _, fun x hx y' hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact h2Core_ne_aux hb1 j _
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
      intro heq; have h2' := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).2
      have := congrArg Fin.val h2'; dsimp at this; omega
  have hms_ne0 : (0 : Fin (z + 1)) ∉ mergeSeats := by
    unfold mergeSeats sec6MergeSeats; simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro ((⟨j, hj, h0⟩ | ⟨p, _, h0⟩) | h0)
    · exact (hcorePos_mem j).mp hj (congrArg Fin.val h0)
    · have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
    · have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
  let firstSeats := mergeSeats.take (b * b)
  let initFreeSeats := mergeSeats.drop (b * b)
  have hfirst_len : firstSeats.length = b * b := by simp [firstSeats, hms_len]
  have hinitFree_len : initFreeSeats.length = b := by simp [initFreeSeats, hms_len]
  let initSeatsByCol (c : Fin b) : List (Fin (z + 1)) := (firstSeats.drop (c.val * b)).take b
  have hinitSBC_len : ∀ c : Fin b, (initSeatsByCol c).length = b := by
    intro c; simp only [initSeatsByCol, List.length_take, List.length_drop, hfirst_len]
    have hc1 : c.val + 1 ≤ b := c.isLt; have := Nat.mul_le_mul_right b hc1
    have : (c.val + 1) * b = c.val * b + b := by ring
    omega
  have hfirst_eq_flat : (List.finRange b).flatMap initSeatsByCol = firstSeats := by
    have haux : ∀ m (hm : m ≤ b), ((List.finRange b).take m).flatMap initSeatsByCol = firstSeats.take (m * b) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm
        have htk : (List.finRange b).take (m' + 1) = (List.finRange b).take m' ++ [⟨m', by omega⟩] := by
          apply List.ext_getElem (by simp; omega)
          intro i hi1 hi2
          by_cases hi : i < m'
          · simp [List.getElem_append_left, hi, show m' ≤ b by omega]
          · have hieq : i = m' := by simp at hi1; omega
            have hlen : ((List.finRange b).take m').length ≤ i := by simp; omega
            rw [List.getElem_take, List.getElem_append_right hlen]
            simp [hieq]
        rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
        have hsp : (m' + 1) * b = m' * b + b := by ring
        have hle1 : m' * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        have hle2 : m' * b + b ≤ b * b := by rw [← hsp]; exact Nat.mul_le_mul_right b hm
        rw [hsp]; unfold initSeatsByCol
        apply List.ext_getElem (by simp [hfirst_len, Nat.min_eq_left hle1, Nat.min_eq_left hle2]; omega)
        intro k hk1 hk2
        by_cases hk : k < m' * b
        · rw [List.getElem_append_left (by simp [hfirst_len, Nat.min_eq_left hle1]; exact hk)]; simp
        · rw [List.getElem_append_right (by simp [hfirst_len, Nat.min_eq_left hle1]; omega)]
          simp only [List.length_take, hfirst_len, Nat.min_eq_left hle1, List.getElem_take, List.getElem_drop]
          congr 1; omega
    have h := haux b le_rfl
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [hfirst_len])] at h
    exact h
  -- ------------------------------------------------------------------------
  -- Step 6.4: Merge loop for r = 0 .. u - 2!
  -- ------------------------------------------------------------------------
  -- First move initFreeSeats top Lseat into 0 (b * Lseat = D - b moves)!
  let freeSrcs64 : List (Fin (z + 1) × List (Fin (z + 1))) :=
    initFreeSeats.map (fun x => (x, (s63 x).drop (D - Lseat)))
  have hfs64_fst : freeSrcs64.map Prod.fst = initFreeSeats := by simp [freeSrcs64, Function.comp_def]
  have hfs64_sum : (freeSrcs64.map (fun q => q.2.length)).sum = D - b := by
    simp only [freeSrcs64, List.map_map, Function.comp_def]
    have : initFreeSeats.map (fun x => ((s63 x).drop (D - Lseat)).length) = initFreeSeats.map (fun _ => Lseat) := by
      apply List.map_congr_left; intro x hx
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_drop hx)
      rw [List.length_drop, hs63_full x hne0]; omega
    rw [this]; simp [hinitFree_len, hbLseat]
  obtain ⟨sM0, hrM0, hsM0_0, hsM0_free, hsM0_other⟩ :=
    pop_slices_to_one (dst := (0 : Fin (z + 1))) freeSrcs64 s63
      (hfs64_fst.symm ▸ List.Pairwise.drop hms_nod)
      (hfs64_fst.symm ▸ fun hm => hms_ne0 (List.mem_of_mem_drop hm))
      (fun q hq => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq; exact ⟨(s63 x).take (D - Lseat), (List.take_append_drop _ _).symm⟩)
      (by rw [hs63_0, List.length_nil, zero_add, hfs64_sum]; omega)
  -- Helper: any aux stack S(p, r') with r' < u - 1 is NOT in mergeSeats!
  have hreg_not_ms : ∀ (p : Fin b) (r' : Fin (u - 1)), h2Aux hb1 (Sp p ⟨r'.val, by omega⟩) ∉ mergeSeats := by
    intro p r' hm
    unfold mergeSeats at hm; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
    rcases hm with (⟨j, _, hj⟩ | ⟨p', _, hp'⟩) | heq
    · exact h2Core_ne_aux hb1 j _ hj
    · have := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 hp')).2
      have := congrArg Fin.val this; dsimp at this; omega
    · have := (hSp_inj_pair _ _ _ _ (h2Aux_inj hb1 heq)).2
      have := congrArg Fin.val this; dsimp at this; omega
  -- Base case MergeInv 0!
  have hM0_inv : P6MergeInv hb1 hh2 hu2 s63 0 sM0 initSeatsByCol initFreeSeats := by
    refine ⟨?_, ?_, hinitSBC_len, hinitFree_len, ?_, ?_, fun _ hr => by omega, ?_⟩
    · rw [hsM0_0, hs63_0, List.nil_append, List.length_flatMap]
      have : (freeSrcs64.map (fun q => q.2.reverse.length)).sum = (freeSrcs64.map (fun q => q.2.length)).sum := by
        congr 1; apply List.map_congr_left; intro q _; simp
      rw [this, hfs64_sum]
    · rw [hfirst_eq_flat, List.take_append_drop]
    · intro x hx
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_drop hx)
      have hq := hsM0_free (x, (s63 x).drop (D - Lseat)) (List.mem_map_of_mem hx)
      rw [hq, List.length_drop, hs63_full x hne0]
      have hsub : D - (D - (D - Lseat)) = D - Lseat := by omega
      rw [hsub]
    · intro c x hx
      have hmx_first : x ∈ firstSeats := by rw [← hfirst_eq_flat]; exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hx⟩
      have hne0 : x ≠ 0 := fun h0 => hms_ne0 (h0 ▸ List.mem_of_mem_take hmx_first)
      have hnot_free : x ∉ initFreeSeats := by
        have hnod := hms_nod
        rw [← List.take_append_drop (b * b) mergeSeats, List.nodup_append] at hnod
        intro hm; exact hnod.2.2 x hmx_first x hm rfl
      rw [hsM0_other x hne0 (hfs64_fst.symm ▸ hnot_free)]
      have hmod0 : (0 + (h - 1) - 1) % (h - 1) = h - 1 - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [hmod0] using hs63_seat c x hx
    · intro r' _ p
      have hne0 : h2Aux (h := h) hb1 (Sp p ⟨r'.val, by omega⟩) ≠ 0 := by
        intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
      have hnot_free : h2Aux (h := h) hb1 (Sp p ⟨r'.val, by omega⟩) ∉ initFreeSeats := fun hm =>
        hreg_not_ms p r' (List.mem_of_mem_drop hm)
      rw [hsM0_other _ hne0 (hfs64_fst.symm ▸ hnot_free)]
  -- Run merge loop for r = 0 .. u - 1 (total (u - 1) * b * (2*(D - b) + 2*b) moves)!
  have hmerge_all : ∀ r (_ : r ≤ u - 1),
      ∃ st SBC FS,
        ReachLe z (r * (b * (2 * (D - b) + 2 * b))) sM0 st ∧
        P6MergeInv hb1 hh2 hu2 s63 r st SBC FS := by
    intro r; induction r with
    | zero => intro _; exact ⟨sM0, initSeatsByCol, initFreeSeats, by simpa using reachLe_refl sM0, hM0_inv⟩
    | succ m ih =>
      intro hm
      obtain ⟨st, SBC, FS, hr_prev, hinv⟩ := ih (by omega)
      obtain ⟨st', SBC', FS', hr_g, hinv'⟩ :=
        phase6_merge_group hb hh2 hu2 s63 hs63_full hs63_reg_bm hms_nod hms_ne0 hreg_not_ms m (by omega) st SBC FS hinv
      refine ⟨st', SBC', FS', reachLe_mono ?_ (reachLe_trans hr_prev hr_g), hinv'⟩
      change m * (b * (2 * (D - b) + 2 * b)) + b * (2 * (D - b) + 2 * b) ≤ (m + 1) * (b * (2 * (D - b) + 2 * b))
      linarith
  obtain ⟨sMend, SBCend, FSend, hr_merge, hinvMend⟩ := hmerge_all (u - 1) le_rfl
  obtain ⟨hMend0, hMendPerm, hMendSBClen, hMendFSlen, hMendFSval, hMendSBCval, hMendDone, _⟩ := hinvMend
  -- Return FSend (b seats of length Lseat = D - b balls) from 0!
  let retLens := FSend.map (fun _ => Lseat)
  have hretLens_sum : retLens.sum = (sMend 0).length := by
    simp [retLens, hMendFSlen, hMend0, hbLseat]; rfl
  let retSlices := sliceList retLens (sMend 0)
  have hretSlices_len : retSlices.length = FSend.length := by simp [retSlices, sliceList_length, retLens]
  let retDsts : List (Fin (z + 1) × List (Fin (z + 1))) :=
    (FSend.zip retSlices.reverse).map (fun q => (q.1, q.2.reverse))
  have hretDsts_fst : retDsts.map Prod.fst = FSend := by
    simp only [retDsts, List.map_map, Function.comp_def]; exact List.map_fst_zip (by simp [hretSlices_len])
  have hretDsts_sum : (retDsts.map (fun q => q.2.length)).sum = D - b := by
    have h1 : retDsts.map (fun q => q.2.length) = retLens := by
      apply List.ext_getElem (by simp [retDsts, hretSlices_len, retLens])
      intro k hk1 hk2
      simp only [retDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : retSlices.length - 1 - k < retLens.length := by simp [retLens, hretSlices_len] at hk1 ⊢; omega
      have hk_s : retSlices.length - 1 - k < retSlices.length := by simp [retLens, hretSlices_len] at hk_e ⊢; omega
      have h := sliceList_getElem_length retLens (sMend 0) hretLens_sum (retSlices.length - 1 - k) hk_e
      change (retSlices[retSlices.length - 1 - k]'hk_s).length = retLens[retSlices.length - 1 - k]'hk_e at h
      rw [h]; simp [retLens]
    rw [h1, hretLens_sum, hMend0]
  have hsMend_0_eq : sMend 0 = [] ++ retDsts.reverse.flatMap (fun q => q.2.reverse) := by
    rw [List.nil_append]
    have hmap : retDsts.reverse.map (fun q => q.2.reverse) = retSlices := by
      apply List.ext_getElem (by simp [retDsts, hretSlices_len])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_reverse, retDsts, List.getElem_zip, List.reverse_reverse]
      have : retSlices.length - 1 - (min FSend.length retSlices.length - 1 - k) = k := by omega
      simp [this]
    rw [list_flatMap_eq_flatten_map, hmap]
    exact (sliceList_flatten retLens (sMend 0) hretLens_sum).symm
  have hFSend_nod : FSend.Nodup := (List.nodup_append.mp (hMendPerm.nodup_iff.mpr hms_nod)).2.1
  have hFSend_ne0 : (0 : Fin (z + 1)) ∉ FSend := fun hm => hms_ne0 (hMendPerm.subset (List.mem_append_right _ hm))
  have hcap_ret : ∀ q ∈ retDsts, (sMend q.1).length + q.2.length ≤ D := by
    intro q hq
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hk_f : k < FSend.length := by simp [retDsts, hretSlices_len] at hk; omega
    have hq1 : q.1 = FSend[k]'hk_f := by rw [← hqk]; simp [retDsts]
    have hq2_len : q.2.length = Lseat := by
      rw [← hqk]; simp only [retDsts, List.getElem_map, List.getElem_zip, List.getElem_reverse, List.length_reverse]
      have hk_e : retSlices.length - 1 - k < retLens.length := by simp [retLens, hretSlices_len]; omega
      have hk_s : retSlices.length - 1 - k < retSlices.length := by simp [retLens, hretSlices_len] at hk_e ⊢; omega
      have h := sliceList_getElem_length retLens (sMend 0) hretLens_sum (retSlices.length - 1 - k) hk_e
      change (retSlices[retSlices.length - 1 - k]'hk_s).length = retLens[retSlices.length - 1 - k]'hk_e at h
      rw [h]; simp [retLens]
    have hx_fs : q.1 ∈ FSend := hq1 ▸ List.getElem_mem hk_f
    have hne0 : q.1 ≠ 0 := fun h0 => hFSend_ne0 (h0 ▸ hx_fs)
    rw [hMendFSval _ hx_fs, List.length_take, hs63_full _ hne0, hq2_len]; omega
  obtain ⟨sMret, hrMret, hsMret_0, hsMret_free, hsMret_other⟩ :=
    push_slices_from_one retDsts sMend [] (hretDsts_fst.symm ▸ hFSend_nod) (hretDsts_fst.symm ▸ hFSend_ne0)
      hsMend_0_eq hcap_ret
  refine ⟨sMret, ?_, hsMret_0, ?_, ?_⟩
  · have h1 := reachLe_trans (reachLe_trans hrM0 hr_merge) hrMret
    rw [hfs64_sum, hretDsts_sum] at h1; exact h1
  · intro j hj0
    have hne : h2Core (h := h) hb1 j ≠ 0 := fun h0 => hj0 (by have := congrArg Fin.val h0; simpa [h2Core] using this)
    have hidx_ms : h2Core (h := h) hb1 j ∈ mergeSeats := by
      unfold mergeSeats sec6MergeSeats
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, (hcorePos_mem j).mpr hj0, rfl⟩))
    by_cases hmf : h2Core (h := h) hb1 j ∈ FSend
    · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hmf
      have hk_r : k < retDsts.length := by simp [retDsts, hretSlices_len]; exact hk
      have hq1 : (retDsts[k]'hk_r).1 = h2Core hb1 j := by simp [retDsts, hgk]
      have hrf := hsMret_free (retDsts[k]'hk_r) (List.getElem_mem hk_r)
      rw [hq1] at hrf; rw [hrf, hMendFSval _ hmf]
      have hlen_t : ((s63 (h2Core hb1 j)).take (D - Lseat)).length = D - Lseat := by
        rw [List.length_take, hs63_full _ hne]; omega
      exact List.take_left' hlen_t
    · rw [hsMret_other _ hne (hretDsts_fst.symm ▸ hmf)]
      have hm' := hMendPerm.symm.subset hidx_ms
      rcases List.mem_append.mp hm' with hsbc | hfs
      · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hsbc
        rw [hMendSBCval c _ hc]
        have hlen_t : ((s63 (h2Core hb1 j)).take (D - Lseat)).length = D - Lseat := by
          rw [List.length_take, hs63_full _ hne]; omega
        exact List.take_left' hlen_t
      · exact absurd hfs hmf
  · intro r p
    have hne : h2Aux (h := h) hb1 (Sp p ⟨r.val, by omega⟩) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; dsimp [h2Aux] at this; omega
    have hnot_ms : h2Aux (h := h) hb1 (Sp p ⟨r.val, by omega⟩) ∉ mergeSeats := hreg_not_ms p r
    have hnot_fs : h2Aux (h := h) hb1 (Sp p ⟨r.val, by omega⟩) ∉ FSend := fun h => hnot_ms (hMendPerm.subset (List.mem_append_right _ h))
    rw [hsMret_other _ hne (hretDsts_fst.symm ▸ hnot_fs)]
    exact (hMendDone r r.isLt p).2

-- Complete Section VI: from s45 to an exact Goal z configuration!
lemma phase6_finish {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b)
    (σ' : Equiv.Perm (Fin (b * b)))
    (s45 : Config (b * b - 1 + h * b))
    (openHoles : List (Fin (h * b)))
    (hs45_glob : Finset.univ.sum (fun idx => Multiset.ofList (s45 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (init (b * b - 1 + h * b) idx)))
    (hs45_core : ∀ j : Fin (b * b),
      s45 (h2Core (by omega) j) = List.replicate (b * b - 1 + h * b) (h2HighCol (by omega) (σ' j)))
    (hopen_nod : openHoles.Nodup) (hopen_len : openHoles.length = h)
    (hopen_sz : ∀ i ∈ openHoles, (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1 - b)
    (hfull_sz : ∀ i : Fin (h * b), i ∉ openHoles → (s45 (h2Aux (by omega) i)).length = b * b - 1 + h * b + 1)
    (hreg_mid : ∀ p : Fin b, 0 < p.val → ∀ r : Fin (h - 1),
      (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (p, ⟨r.val, by omega⟩)))).take
        (b * b - 1 + h * b + 1 - b) =
        expBot (by omega) ⟨r.val, by omega⟩ ++
          (lowGroup (by omega) ⟨r.val, by omega⟩).flatMap (fun c => List.replicate b c))
    (hb0_bot : ∀ r : Fin (h - 1),
      (s45 (h2Aux (by omega) ((auxPairEquiv (by omega) hh2).symm (⟨0, by omega⟩, ⟨r.val, by omega⟩)))).take
        ((h - 1) * b) = expBot (by omega) ⟨r.val, by omega⟩) :
    ∃ t,
      ReachLe (b * b - 1 + h * b)
        (2 * (h - 2) * b * (b * b + (h - 1) * b) + 12000 * b * b * b * bitLen (b * b - 1 + h * b + 1))
        s45 t ∧
      Goal (b * b - 1 + h * b) t := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  let y := b * b - 1
  let d := h * b
  let z := y + d
  let D := z + 1
  let u := h - 1
  have hD_eq : D = b * b + h * b := by dsimp [D, z, y, d]; omega
  have hhb_split : h * b = u * b + b := by
    have : h = u + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hD_sub : D - b = u * b + b * b := by omega
  let Sp : Fin b → Fin h → Fin d := fun p r => (auxPairEquiv hb1 hh2).symm (p, r)
  let colStar : Fin (z + 1) := h2HighCol hb1 (σ' ⟨0, hb2⟩)
  obtain ⟨s61, hr61, hs61_0, hs61_full, hs61_core, hs61_aux_take, hs61_glob⟩ :=
    phase6_step1 hb hh2 hhb σ' s45 openHoles hs45_glob hs45_core hopen_nod hopen_len hopen_sz hfull_sz
  by_cases hu1 : u = 1
  · have hh_eq2 : h = 2 := by omega
    let π_fwd : Fin (z + 1) → Fin (z + 1) := fun idx =>
      if hlt : idx.val < b * b then h2HighCol hb1 (σ' ⟨idx.val, hlt⟩)
      else h2LowCol hb1 ⟨idx.val - b * b, by omega⟩
    have hπ_inj : Function.Injective π_fwd := by
      intro a c heq; dsimp [π_fwd] at heq
      split_ifs at heq with h1 h2 h2
      · have := σ'.injective (h2HighCol_inj hb1 heq); exact Fin.ext (congrArg (@Fin.val (b * b)) this)
      · exfalso; exact h2LowCol_ne_highCol hb1 _ _ heq.symm
      · exfalso; exact h2LowCol_ne_highCol hb1 _ _ heq
      · have := h2LowCol_inj hb1 heq; ext; have := congrArg Fin.val this; dsimp at this; omega
    let π : Equiv.Perm (Fin (z + 1)) := Equiv.ofBijective π_fwd ((Fintype.bijective_iff_injective_and_card π_fwd).mpr ⟨hπ_inj, rfl⟩)
    have hπ0 : π 0 = colStar := by simp [π, π_fwd, colStar, show 0 < b * b by omega]
    let sFinal : Config z := fun idx => if idx = 0 then [] else List.replicate z (π idx) ++ [π 0]
    have hsFinal_glob : Finset.univ.sum (fun idx => Multiset.ofList (s61 idx)) =
        Finset.univ.sum (fun idx => Multiset.ofList (sFinal idx)) := by
      rw [hs61_glob, goal_plus_top_multiset 0 π]
    let lenU1 : Fin (z + 1) → ℕ := fun idx => if idx.val < b * b then 0 else D
    have hbotU1 : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
        (s61 idx).take (D - lenU1 idx) = (sFinal idx).take (D - lenU1 idx) := by
      intro idx hne
      by_cases hlt : idx.val < b * b
      · simp only [lenU1, hlt, ↓reduceIte, Nat.sub_zero]
        have heq : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
        have hj0 : idx.val ≠ 0 := fun h0 => hne (by ext; exact h0)
        rw [← heq, hs61_core ⟨idx.val, hlt⟩ hj0, heq]
        dsimp [sFinal]; simp only [hne, ↓reduceIte, hπ0]
        have hπ_idx : π idx = h2HighCol hb1 (σ' ⟨idx.val, hlt⟩) := by dsimp [π, π_fwd]; simp [hlt]
        rw [hπ_idx]
      · simp [lenU1, hlt]
    have hVU1 : (Finset.univ.erase (0 : Fin (z + 1))).sum lenU1 ≤ 3 * b * b * b := by
      let auxImg := Finset.univ.image (h2Aux (h := h) hb1)
      have hsub : (Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b) ⊆ auxImg := by
        intro x hx; have hge := (Finset.mem_filter.mp hx).2
        exact Finset.mem_image.mpr ⟨⟨x.val - b * b, by omega⟩, Finset.mem_univ _, by ext; dsimp [h2Aux]; omega⟩
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (z + 1))) (fun idx => ¬ idx.val < b * b)]
      have h0 : ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ ¬ idx.val < b * b)).sum lenU1 = 0 :=
        Finset.sum_eq_zero (fun x hx => by
          have h1 : x.val < b * b := by simpa using (Finset.mem_filter.mp hx).2
          simp [lenU1, h1])
      rw [h0, add_zero]
      have hle : ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b)).sum lenU1 ≤ auxImg.card * D := by
        calc ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b)).sum lenU1
            ≤ ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b)).sum (fun _ => D) :=
              Finset.sum_le_sum (fun x _ => by change (if x.val < b * b then 0 else D) ≤ D; split_ifs <;> omega)
          _ = ((Finset.univ.erase (0 : Fin (z + 1))).filter (fun idx => ¬ idx.val < b * b)).card * D := by simp
          _ ≤ auxImg.card * D := Nat.mul_le_mul_right D (Finset.card_le_card hsub)
      have hcard_a : auxImg.card ≤ 2 * b := by
        calc auxImg.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
          _ = 2 * b := by simp [d, hh_eq2]
      have hD_le : 2 * b * D ≤ 3 * b * b * b := by
        have hD2 : D = b * b + 2 * b := by dsimp [D, z, y, d]; rw [hh_eq2]; omega
        rw [hD2]
        have h1 : 2 * b * (b * b + 2 * b) = 2 * b * b * b + 4 * b * b := by ring
        have h2 : 4 * b * b ≤ b * b * b := by nlinarith only [hb]
        linarith only [h1, h2]
      exact hle.trans ((Nat.mul_le_mul_right D hcard_a).trans hD_le)
    have hroomU1 : 5 * (3 * b * b * b / D + 1) + 3 ≤ z := by
      have hdiv : 3 * b * b * b / D ≤ 3 * b :=
        Nat.div_le_of_le_mul (by
          have hbbD : b * b ≤ D := by omega
          nlinarith only [hbbD])
      have : 15 * b + 8 ≤ b * b - 1 := by
        have h9 : 15 * b + 9 ≤ b * b := by nlinarith only [hb]
        omega
      omega
    have hr_u1 := top_slice_perm_of_global hs61_0 (by simp [sFinal]) hs61_full
      (fun idx hne => by simp [sFinal, hne, z, y, d]) hsFinal_glob lenU1 (fun idx => by dsimp [lenU1]; split_ifs <;> omega)
      hbotU1 (3 * b * b * b) hVU1 hroomU1
    obtain ⟨t, hr_fin, hgoal⟩ := phase6_finish_step π sFinal (by simp [sFinal]) (fun idx hne => by simp [sFinal, hne])
    refine ⟨t, ?_, hgoal⟩
    have htot := reachLe_trans (reachLe_trans hr61 hr_u1) hr_fin
    refine reachLe_mono ?_ htot
    have hdiv : 3 * b * b * b / D ≤ 3 * b :=
      Nat.div_le_of_le_mul (by
          have hbbD : b * b ≤ D := by omega
          nlinarith only [hbbD])
    have hD_le : D ≤ 2 * b * b := by
      have h1 : h * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      have h2 : 2 * b * b = b * b + b * b := by ring
      omega
    have hbl_pos : 1 ≤ bitLen D := by unfold bitLen; omega
    have h1 : 300 * (3 * b * b * b / D + 1) * D * bitLen D ≤ 2400 * b * b * b * bitLen D := by
      have : 3 * b * b * b / D + 1 ≤ 4 * b := by omega
      calc 300 * (3 * b * b * b / D + 1) * D * bitLen D
          ≤ 300 * (4 * b) * (2 * b * b) * bitLen D := by gcongr
        _ = 2400 * b * b * b * bitLen D := by ring
    have h2 : z + z ≤ 100 * b * b * b * bitLen D := by
      have hz2 : z ≤ 2 * b * b := by omega
      have h4 : 4 * b * b ≤ 100 * b * b * b := by
        calc 4 * b * b ≤ 100 * b * b := by linarith
          _ ≤ 100 * b * b * b := Nat.le_mul_of_pos_right _ hb1
      calc z + z ≤ 100 * b * b * b * 1 := by linarith only [hz2, h4]
        _ ≤ 100 * b * b * b * bitLen D := Nat.mul_le_mul_left _ hbl_pos
    have hsum : 2400 * b * b * b * bitLen D + 100 * b * b * b * bitLen D ≤ 12000 * b * b * b * bitLen D := by linarith
    change z + 300 * (3 * b * b * b / D + 1) * D * bitLen D + z ≤
      2 * (h - 2) * b * (b * b + (h - 1) * b) + 12000 * b * b * b * bitLen D
    have h0 := Nat.zero_le (2 * (h - 2) * b * (b * b + (h - 1) * b))
    linarith only [h0, h1, h2, hsum]
  · have hu2 : 2 ≤ u := by omega
    have hh3 : 3 ≤ h := by omega
    let Lseat := b + u
    have hLseat_le : Lseat ≤ D := by dsimp [Lseat]; have : b ≤ b * b := Nat.le_mul_self b; omega
    obtain ⟨s62, hr62, hs62_0, hs62_full, hs62_core, hs62_reg_bm⟩ :=
      phase6_step2 hb hh2 hhb hu2 σ' s45 s61 hs61_0 hs61_full hs61_core hs61_aux_take hs61_glob hreg_mid hb0_bot
    obtain ⟨s63, hr63, hs63_0, hs63_full, hs63_core_take, hs63_reg_bm, hs63_seat⟩ :=
      phase6_step3 hb hh2 hhb hu2 s62 hs62_0 hs62_full hs62_reg_bm
    obtain ⟨sMret, hr64, hsMret_0, hsMret_core_take, hsMret_reg_done⟩ :=
      phase6_step4 hb hh2 hhb hu2 s63 hs63_0 hs63_full hs63_reg_bm hs63_seat
    -- ------------------------------------------------------------------------
    -- Step 6.5: Final cleanup top_slice_perm_of_global (sMret -> sFinal, V <= 5 * b^3)!
    -- ------------------------------------------------------------------------
    -- Define the final permutation π : Equiv.Perm (Fin (z + 1))!
    --   core j       -> h2HighCol (σ' j)
    --   aux (Sp p r) -> h2LowCol (((r + u - 1) % u) * b + p)  if r < u
    --                   h2LowCol (u * b + p)                  if r = u
    let shiftR (r : Fin h) : Fin h :=
      if r.val < u then ⟨(r.val + u - 1) % u, by have := Nat.mod_lt (r.val + u - 1) (by omega : 0 < u); omega⟩
      else ⟨u, by omega⟩
    have hshiftR_inj : Function.Injective shiftR := by
      intro r1 r2 heq
      have hv := congrArg Fin.val heq; dsimp [shiftR] at hv
      split_ifs at hv with h1 h2 h2
      · -- (r1 + u - 1) % u = (r2 + u - 1) % u with r1, r2 < u
        have hmc : ∀ x < u, (x + u - 1) % u = if x = 0 then u - 1 else x - 1 := by
          intro x hx; by_cases hx0 : x = 0
          · subst hx0; simp [Nat.mod_eq_of_lt (by omega : u - 1 < u)]
          · have : x + u - 1 = u + (x - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; simp [hx0]
        dsimp only at hv
        rw [hmc r1.val h1, hmc r2.val h2] at hv
        ext; split_ifs at hv <;> omega
      · dsimp only at hv; have := Nat.mod_lt (r1.val + u - 1) (by omega : 0 < u); omega
      · dsimp only at hv; have := Nat.mod_lt (r2.val + u - 1) (by omega : 0 < u); omega
      · ext; omega
    let π_fwd : Fin (z + 1) → Fin (z + 1) := fun idx =>
      if hlt : idx.val < b * b then h2HighCol hb1 (σ' ⟨idx.val, hlt⟩)
      else
        let i : Fin d := ⟨idx.val - b * b, by omega⟩
        let p := (auxPairEquiv hb1 hh2 i).1
        let r := shiftR (auxPairEquiv hb1 hh2 i).2
        h2LowCol hb1 ⟨r.val * b + p.val, by
          have hr1 : r.val + 1 ≤ h := r.isLt; have := Nat.mul_le_mul_right b hr1
          have : (r.val + 1) * b = r.val * b + b := by ring
          omega⟩
    have hπ_inj : Function.Injective π_fwd := by
      intro a c heq; dsimp [π_fwd] at heq
      split_ifs at heq with h1 h2 h2
      · have := σ'.injective (h2HighCol_inj hb1 heq); exact Fin.ext (congrArg (@Fin.val (b * b)) this)
      · exfalso; exact h2LowCol_ne_highCol hb1 _ _ heq.symm
      · exfalso; exact h2LowCol_ne_highCol hb1 _ _ heq
      · have hv := congrArg Fin.val (h2LowCol_inj hb1 heq); dsimp at hv
        let ia : Fin d := ⟨a.val - b * b, by omega⟩
        let ic : Fin d := ⟨c.val - b * b, by omega⟩
        have hpa : (auxPairEquiv hb1 hh2 ia).1.val < b := (auxPairEquiv hb1 hh2 ia).1.isLt
        have hpc : (auxPairEquiv hb1 hh2 ic).1.val < b := (auxPairEquiv hb1 hh2 ic).1.isLt
        have hdiv : (shiftR (auxPairEquiv hb1 hh2 ia).2).val = (shiftR (auxPairEquiv hb1 hh2 ic).2).val := by
          have h1' : ((shiftR (auxPairEquiv hb1 hh2 ia).2).val * b + (auxPairEquiv hb1 hh2 ia).1.val) / b =
              (shiftR (auxPairEquiv hb1 hh2 ia).2).val := by rw [mul_comm _ b, Nat.mul_add_div hb1, Nat.div_eq_of_lt hpa, add_zero]
          have h2' : ((shiftR (auxPairEquiv hb1 hh2 ic).2).val * b + (auxPairEquiv hb1 hh2 ic).1.val) / b =
              (shiftR (auxPairEquiv hb1 hh2 ic).2).val := by rw [mul_comm _ b, Nat.mul_add_div hb1, Nat.div_eq_of_lt hpc, add_zero]
          rw [← h1', ← h2', hv]
        have hr_eq : (auxPairEquiv hb1 hh2 ia).2 = (auxPairEquiv hb1 hh2 ic).2 := hshiftR_inj (Fin.ext hdiv)
        have hp_eq : (auxPairEquiv hb1 hh2 ia).1 = (auxPairEquiv hb1 hh2 ic).1 := by
          ext; rw [hdiv] at hv; exact Nat.add_left_cancel hv
        have hi_eq : ia = ic := (auxPairEquiv hb1 hh2).injective (Prod.ext hp_eq hr_eq)
        ext; have := congrArg Fin.val hi_eq; dsimp [ia, ic] at this; omega
    let π : Equiv.Perm (Fin (z + 1)) := Equiv.ofBijective π_fwd ((Fintype.bijective_iff_injective_and_card π_fwd).mpr ⟨hπ_inj, rfl⟩)
    have hπ0 : π 0 = colStar := by simp [π, π_fwd, colStar, show 0 < b * b by omega]
    let sFinal : Config z := fun idx => if idx = 0 then [] else List.replicate z (π idx) ++ [π 0]
    have hr_to_Mret : ReachLe z
        (z + 300 * (3 * b * b * b / D + 1) * D * bitLen D + 300 * (3 * b * b * b / D + 1) * D * bitLen D +
          ((D - b) + (u - 1) * (b * (2 * (D - b) + 2 * b)) + (D - b)))
        s45 sMret :=
      reachLe_trans (reachLe_trans (reachLe_trans hr61 hr62) hr63) hr64
    have hsMret_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sMret idx).length = D := by
      have hr61_Mret := reachLe_trans (reachLe_trans hr62 hr63) hr64
      have hs61_len : ∀ idx, (s61 idx).length ≤ D := by
        intro idx; by_cases h0 : idx = 0
        · rw [h0, hs61_0]; simp
        · rw [hs61_full idx h0]
      have hs61_sum : ∑ idx : Fin (z + 1), (s61 idx).length = z * D := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (z + 1))), hs61_0, List.length_nil, zero_add]
        have hc : (Finset.univ.erase (0 : Fin (z + 1))).sum (fun idx => (s61 idx).length) =
            (Finset.univ.erase (0 : Fin (z + 1))).sum (fun _ => D) :=
          Finset.sum_congr rfl (fun idx hidx => hs61_full idx (Finset.ne_of_mem_erase hidx))
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      obtain ⟨hMret_len, hMret_sum⟩ := reachLe_preserves_invariants hr61_Mret hs61_len hs61_sum
      exact empty_implies_others_full hMret_len hMret_sum hsMret_0
    have hsMret_glob : Finset.univ.sum (fun idx => Multiset.ofList (sMret idx)) =
        Finset.univ.sum (fun idx => Multiset.ofList (sFinal idx)) := by
      rw [reachLe_preserves_multiset hr_to_Mret, hs45_glob, init_global_multiset z, goal_plus_top_multiset 0 π]
    have hsFinal_0 : sFinal 0 = [] := by simp [sFinal]
    have hsFinal_full : ∀ idx, idx ≠ (0 : Fin (z + 1)) → (sFinal idx).length = D := by
      intro idx hne; simp [sFinal, hne, D]
    let lenFinal : Fin (z + 1) → ℕ := fun idx =>
      if hlt : idx.val < b * b then Lseat
      else
        let i : Fin d := ⟨idx.val - b * b, by omega⟩
        let r := (auxPairEquiv hb1 hh2 i).2
        if r.val < u - 1 then b else D
    have hbotFinal : ∀ idx, idx ≠ (0 : Fin (z + 1)) →
        (sMret idx).take (D - lenFinal idx) = (sFinal idx).take (D - lenFinal idx) := by
      intro idx hne
      by_cases hlt : idx.val < b * b
      · simp only [lenFinal, hlt, ↓reduceDIte]
        have hj0 : idx.val ≠ 0 := fun h0 => hne (by ext; exact h0)
        have hidx_core : h2Core (h := h) hb1 ⟨idx.val, hlt⟩ = idx := by ext; rfl
        have htk_Mret : (sMret idx).take (D - Lseat) = (s63 idx).take (D - Lseat) := by
          rw [← hidx_core, hsMret_core_take ⟨idx.val, hlt⟩ hj0, hidx_core]
        have htk_63 : (s63 idx).take (D - Lseat) = (s61 idx).take (D - Lseat) := by
          rw [← hidx_core, hs63_core_take ⟨idx.val, hlt⟩ hj0, hs62_core ⟨idx.val, hlt⟩, hidx_core]
        rw [htk_Mret, htk_63, ← hidx_core, hs61_core ⟨idx.val, hlt⟩ hj0, hidx_core]
        dsimp [sFinal]; simp only [hne, ↓reduceIte]
        have hπ_idx : π idx = h2HighCol hb1 (σ' ⟨idx.val, hlt⟩) := by dsimp [π, π_fwd]; simp [hlt]
        rw [hπ_idx, List.take_append_of_le_length (by rw [List.length_replicate]; dsimp [D, Lseat]; omega),
          List.take_append_of_le_length (by rw [List.length_replicate]; dsimp [D, Lseat]; omega)]
      · simp only [lenFinal, hlt, ↓reduceDIte]
        let i : Fin d := ⟨idx.val - b * b, by omega⟩
        have heq : h2Aux (h := h) hb1 i = idx := by ext; dsimp [h2Aux, i]; omega
        let p := (auxPairEquiv hb1 hh2 i).1
        let r := (auxPairEquiv hb1 hh2 i).2
        have hi_Sp : i = Sp p r := (Equiv.symm_apply_apply (auxPairEquiv hb1 hh2) i).symm
        by_cases hrlt : r.val < u - 1
        · dsimp only [r, i] at hrlt; simp only [hrlt, ↓reduceIte]
          have hdone := hsMret_reg_done ⟨r.val, hrlt⟩ p
          rw [← heq, hi_Sp]
          have hcast_r : (⟨r.val, by omega⟩ : Fin h) = r := by ext; rfl
          rw [hcast_r] at hdone
          rw [hdone]
          have hne_aux : h2Aux (h := h) hb1 (Sp p r) ≠ 0 := by rw [← hi_Sp, heq]; exact hne
          dsimp [sFinal]; simp only [hne_aux, ↓reduceIte]
          have hπ_idx : π (h2Aux hb1 (Sp p r)) = h2LowCol hb1 ⟨((r.val + u - 1) % u) * b + p.val, by
              have hm' : (r.val + u - 1) % u < u := Nat.mod_lt _ (by omega)
              have h1 : (r.val + u - 1) % u + 1 ≤ h := by omega
              have := Nat.mul_le_mul_right b h1
              have : ((r.val + u - 1) % u + 1) * b = ((r.val + u - 1) % u) * b + b := by ring
              omega⟩ := by
            have hnot_lt' : ¬ ((h2Aux hb1 (Sp p r)).val < b * b) := by dsimp [h2Aux]; omega
            have hi_eq' : (⟨(h2Aux hb1 (Sp p r)).val - b * b, by omega⟩ : Fin d) = Sp p r := by ext; dsimp [h2Aux]; omega
            have hru : r.val < u := by dsimp only [r, i]; omega
            dsimp [π, π_fwd]; simp only [hnot_lt', ↓reduceDIte, hi_eq', Sp, Equiv.apply_symm_apply, shiftR, hru, ↓reduceIte]
          rw [hπ_idx, List.take_append_of_le_length (by rw [List.length_replicate]; dsimp [D]; omega),
            List.take_replicate, min_eq_left (by dsimp [D]; omega)]
        · dsimp only [r, i] at hrlt; simp [hrlt]
    have hVFinal : (Finset.univ.erase (0 : Fin (z + 1))).sum lenFinal ≤ 4 * b * b * b := by
      have hle_univ : (Finset.univ.erase (0 : Fin (z + 1))).sum lenFinal ≤ Finset.univ.sum lenFinal :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      refine hle_univ.trans ?_
      -- Split Finset.univ into core + aux using h2Core / h2Aux!
      have hsp_nat : Finset.univ.sum lenFinal =
          Finset.univ.sum (fun j : Fin (b * b) => lenFinal (h2Core hb1 j)) +
          Finset.univ.sum (fun i : Fin d => lenFinal (h2Aux hb1 i)) := by
        have hdisj : Disjoint (Finset.univ.image (h2Core (h := h) hb1)) (Finset.univ.image (h2Aux (h := h) hb1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
          exact h2Core_ne_aux hb1 j i hi.symm
        have hunion : Finset.univ.image (h2Core (h := h) hb1) ∪ Finset.univ.image (h2Aux (h := h) hb1) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          by_cases hx : x.val < b * b
          · left; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
          · right; exact ⟨⟨x.val - b * b, by omega⟩, by ext; dsimp [h2Aux]; omega⟩
        rw [← hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ c _ h => h2Core_inj hb1 h),
          Finset.sum_image (fun a _ c _ h => h2Aux_inj hb1 h)]
      rw [hsp_nat]
      have hcore_sum : Finset.univ.sum (fun j : Fin (b * b) => lenFinal (h2Core hb1 j)) = b * b * Lseat := by
        have hpt : ∀ j : Fin (b * b), lenFinal (h2Core hb1 j) = Lseat := fun j => by
          dsimp [lenFinal, h2Core]; simp [j.isLt]
        simp [hpt]
      have haux_sum : Finset.univ.sum (fun i : Fin d => lenFinal (h2Aux hb1 i)) ≤ d * b + 2 * b * D := by
        rw [← Equiv.sum_comp (auxPairEquiv hb1 hh2).symm, Fintype.sum_prod_type]
        have hpt : ∀ (p : Fin b) (r : Fin h), lenFinal (h2Aux hb1 (Sp p r)) ≤
            b + (if r.val = u - 1 then D else 0) + (if r.val = u then D else 0) := by
          intro p r
          have hnot_lt : ¬ ((h2Aux hb1 (Sp p r)).val < b * b) := by dsimp [h2Aux]; omega
          have hi_eq : (⟨(h2Aux hb1 (Sp p r)).val - b * b, by omega⟩ : Fin d) = Sp p r := by ext; dsimp [h2Aux]; omega
          dsimp [lenFinal]; simp only [hnot_lt, ↓reduceDIte, hi_eq, Sp, Equiv.apply_symm_apply]
          split_ifs <;> omega
        calc Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h => lenFinal (h2Aux hb1 (Sp p r))))
            ≤ Finset.univ.sum (fun p : Fin b => Finset.univ.sum (fun r : Fin h =>
                b + (if r.val = u - 1 then D else 0) + (if r.val = u then D else 0))) :=
              Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun r _ => hpt p r))
          _ = Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun _ : Fin h => b)) +
              Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun r : Fin h => if r.val = u - 1 then D else 0)) +
              Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0)) := by
                simp_rw [Finset.sum_add_distrib]
          _ = d * b + b * D + b * D := by
              have h1 : Finset.univ.sum (fun _ : Fin b => Finset.univ.sum (fun _ : Fin h => b)) = d * b := by simp [d]; ring
              have h2 : Finset.univ.sum (fun r : Fin h => if r.val = u - 1 then D else 0) = D := by
                have hc : Finset.univ.sum (fun r : Fin h => if r.val = u - 1 then D else 0) =
                    Finset.univ.sum (fun r : Fin h => if r = ⟨u - 1, by omega⟩ then D else 0) :=
                  Finset.sum_congr rfl (fun r _ => by simp [Fin.ext_iff])
                rw [hc, Finset.sum_ite_eq']; simp
              have h3 : Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0) = D := by
                have hc : Finset.univ.sum (fun r : Fin h => if r.val = u then D else 0) =
                    Finset.univ.sum (fun r : Fin h => if r = ⟨u, by omega⟩ then D else 0) :=
                  Finset.sum_congr rfl (fun r _ => by simp [Fin.ext_iff])
                rw [hc, Finset.sum_ite_eq']; simp
              rw [h1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2, h3]
          _ = d * b + 2 * b * D := by ring
      rw [hcore_sum]
      have h1 : 4 * u ≤ b := by omega
      have h2 : 4 * d ≤ b * b := by have := Nat.mul_le_mul_right b hhb; dsimp [d]; linarith
      have h3 : 4 * D ≤ 5 * (b * b) := by omega
      have h4 : b * b * Lseat + (d * b + 2 * b * D) ≤ 4 * b * b * b := by
        dsimp [Lseat]; nlinarith only [h1, h2, h3]
      omega
    have hroomFinal : 5 * (4 * b * b * b / D + 1) + 3 ≤ z := by
      have hdiv : 4 * b * b * b / D ≤ 4 * b :=
        Nat.div_le_of_le_mul (by
          have hbbD : b * b ≤ D := by omega
          nlinarith only [hbbD])
      have : 20 * b + 8 ≤ b * b - 1 := by
        have h9 : 20 * b + 9 ≤ b * b := by nlinarith only [hb]
        omega
      omega
    have hrFinal := top_slice_perm_of_global hsMret_0 hsFinal_0 hsMret_full hsFinal_full hsMret_glob
      lenFinal (fun idx => by dsimp [lenFinal]; split_ifs <;> omega) hbotFinal (4 * b * b * b) hVFinal hroomFinal
    obtain ⟨t, hrt, hgt⟩ := phase6_finish_step π sFinal hsFinal_0 (fun idx hne => by simp [sFinal, hne])
    refine ⟨t, reachLe_mono ?_ (reachLe_trans (reachLe_trans hr_to_Mret hrFinal) hrt), hgt⟩
    -- Final move budget bound for phase6_finish (u >= 2)!
    have hbl1 : 1 ≤ bitLen D := by unfold bitLen; omega
    have hD_le : 4 * D ≤ 5 * (b * b) := by
      have h1 : 4 * (h * b) ≤ b * b := by have := Nat.mul_le_mul_right b hhb; linarith
      omega
    have hdiv3 : 3 * b * b * b / D ≤ 3 * b :=
      Nat.div_le_of_le_mul (by
          have hbbD : b * b ≤ D := by omega
          nlinarith only [hbbD])
    have hdiv4 : 4 * b * b * b / D ≤ 4 * b :=
      Nat.div_le_of_le_mul (by
          have hbbD : b * b ≤ D := by omega
          nlinarith only [hbbD])
    have hc3_le : (3 * b * b * b / D + 1) * D ≤ 4 * b * b * b := by
      have h1 : (3 * b * b * b / D + 1) * D ≤ (3 * b + 1) * D := Nat.mul_le_mul_right D (by omega)
      have h2 : 4 * ((3 * b + 1) * D) ≤ (3 * b + 1) * (5 * (b * b)) := by nlinarith only [hD_le]
      have h3 : (3 * b + 1) * (5 * (b * b)) ≤ 4 * (4 * b * b * b) := by nlinarith only [hb]
      omega
    have hc4_le : (4 * b * b * b / D + 1) * D ≤ 6 * b * b * b := by
      have h1 : (4 * b * b * b / D + 1) * D ≤ (4 * b + 1) * D := Nat.mul_le_mul_right D (by omega)
      have h2 : 4 * ((4 * b + 1) * D) ≤ (4 * b + 1) * (5 * (b * b)) := by nlinarith only [hD_le]
      have h3 : (4 * b + 1) * (5 * (b * b)) ≤ 4 * (6 * b * b * b) := by nlinarith only [hb]
      omega
    have htsp_sum :
        300 * (3 * b * b * b / D + 1) * D * bitLen D +
        300 * (3 * b * b * b / D + 1) * D * bitLen D +
        300 * (4 * b * b * b / D + 1) * D * bitLen D ≤ 4200 * b * b * b * bitLen D := by
      have h1 : 300 * (3 * b * b * b / D + 1) * D * bitLen D ≤ 1200 * b * b * b * bitLen D := by
        have := Nat.mul_le_mul_left 300 hc3_le
        have := Nat.mul_le_mul_right (bitLen D) this
        linarith
      have h2 : 300 * (4 * b * b * b / D + 1) * D * bitLen D ≤ 1800 * b * b * b * bitLen D := by
        have := Nat.mul_le_mul_left 300 hc4_le
        have := Nat.mul_le_mul_right (bitLen D) this
        linarith
      linarith
    have hmerge_split :
        (u - 1) * (b * (2 * (D - b) + 2 * b)) =
        2 * (h - 2) * b * (b * b + (h - 1) * b) + 2 * (h - 2) * (b * b) := by
      have hu1' : u - 1 = h - 2 := by omega
      have h2D : 2 * (D - b) + 2 * b = 2 * D := by omega
      have hD_sp : D = b * b + (h - 1) * b + b := by dsimp [u] at hhb_split; omega
      rw [hu1', h2D, hD_sp]; ring
    have hextra_le : 2 * (h - 2) * (b * b) + z + (D - b) + (D - b) + z ≤ 4 * b * b * b * bitLen D := by
      have h1 : 2 * (h - 2) * (b * b) ≤ 2 * b * b * b := by
        have hh2b : h - 2 ≤ b := by omega
        nlinarith only [hh2b]
      have h2 : z + (D - b) + (D - b) + z ≤ 4 * D := by omega
      have h3 : 4 * D ≤ 2 * b * b * b := by nlinarith only [hD_le, hb]
      have h4 : 2 * b * b * b + 2 * b * b * b ≤ 4 * b * b * b * bitLen D := by
        have := Nat.mul_le_mul_left (4 * b * b * b) hbl1; linarith
      omega
    change z + 300 * (3 * b * b * b / D + 1) * D * bitLen D + 300 * (3 * b * b * b / D + 1) * D * bitLen D +
        ((D - b) + (u - 1) * (b * (2 * (D - b) + 2 * b)) + (D - b)) +
        300 * (4 * b * b * b / D + 1) * D * bitLen D + z ≤
      2 * (h - 2) * b * (b * b + (h - 1) * b) + 12000 * b * b * b * bitLen D
    rw [hmerge_split]
    have hfin : 4200 * b * b * b * bitLen D + 4 * b * b * b * bitLen D ≤ 12000 * b * b * b * bitLen D := by
      have : 0 ≤ b * b * b * bitLen D := Nat.zero_le _
      linarith
    linarith only [htsp_sum, hextra_le, hfin]


-- ============================================================================
-- Master Natural-Number Bound for H2 (chaining Phases III + IV/V + VI)
-- ============================================================================

lemma T_h2_nat_bound {b h : ℕ} (hb : 100 ≤ b) (hh2 : 2 ≤ h) (hhb : 4 * h ≤ b) :
    let y := b * b - 1
    let z := y + h * b
    T z ≤ T y + 4 * (z * z - y * y) + 23000 * b * b * b * bitLen (z + 1) := by
  intro y z
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b * b := Nat.mul_pos hb1 hb1
  have hy2 : 2 ≤ y := by
    have h4 : 4 ≤ b * b := by nlinarith only [hb]
    dsimp [y]; omega
  have hy1 : y + 1 = b * b := by dsimp [y]; omega
  -- 1. Extract an optimal path for y of length T y, and augment it to empty every stack!
  obtain ⟨t0, hr0, hg0⟩ := T_upper_bound y hy2
  obtain ⟨k0, _, hk0⟩ := hr0
  have hne_S : ({k : ℕ | ∃ t, ReachIn y k (init y) t ∧ Goal y t}).Nonempty := ⟨k0, t0, hk0, hg0⟩
  obtain ⟨t_opt, hr_opt, hg_opt⟩ := Nat.sInf_mem hne_S
  obtain ⟨P0, hP0_0, hP0_L, hP0_path⟩ := reachIn_to_path hr_opt
  have hg_P0 : Goal y (P0 (T y)) := hP0_L.symm ▸ hg_opt
  obtain ⟨L', P', hL'_le, hP'_0, hP'_L, hP'_path, hP'_emp⟩ :=
    augment_path hy2 hP0_0 hg_P0 hP0_path
  have hg_P' : Goal y (P' L') := hP'_L.symm ▸ hg_P0
  obtain ⟨σ, hσ⟩ := hg_P'
  -- 2. Run Phases IV-V simulation along P'!
  obtain ⟨ev, _, s45, openHoles, hr45, hs45_core, hopen_nod, hopen_len, hopen_sz, hfull_sz, hreg_mid, hb0_bot⟩ :=
    phase45_simulate (b := b) (h := h) hb hh2 hhb hP'_0 hσ hP'_path hP'_emp
  -- Cast σ : Perm (Fin (y + 1)) to σ' : Perm (Fin (b * b))!
  let eqY : Fin (y + 1) ≃ Fin (b * b) := finCongr hy1
  let σ' : Equiv.Perm (Fin (b * b)) := Equiv.permCongr eqY σ
  let highBatch : Fin (b * b) → Fin b := fun c =>
    ⟨(ev.symm ⟨(σ.symm ⟨c.val, by omega⟩).val, by omega⟩).val / b,
      (Nat.div_lt_iff_lt_mul hb1).mpr (ev.symm _).isLt⟩
  have hhb_eq : highBatch = (fun c : Fin (b * b) =>
      ⟨(ev.symm (σ'.symm c)).val / b, (Nat.div_lt_iff_lt_mul hb1).mpr (ev.symm (σ'.symm c)).isLt⟩) := by
    funext c; apply Fin.ext; dsimp only [highBatch]; congr 2
  have hcard : ∀ p : Fin b, (highGroupSeq (h := h) hb1 highBatch p).length = b := by
    intro p; rw [hhb_eq]; exact highGroupSeq_length_of_bij hb1 ev σ' p
  -- 3. Run Phase III preparation (init z -> sec3Config)!
  have hr3 := phase3_prepare (b := b) (h := h) hb hh2 hhb highBatch hcard
  have hr345 := reachLe_trans hr3 hr45
  have hs45_glob : Finset.univ.sum (fun idx => Multiset.ofList (s45 idx)) =
      Finset.univ.sum (fun idx => Multiset.ofList (init z idx)) :=
    reachLe_preserves_multiset hr345
  have hs45_core' : ∀ j : Fin (b * b),
      s45 (h2Core (h := h) hb1 j) = List.replicate z (h2HighCol (h := h) hb1 (σ' j)) := by
    intro j
    have h1 := hs45_core j
    have hσ'_j : σ' j = ⟨(σ ⟨j.val, by omega⟩).val, by omega⟩ := by
      ext; dsimp [σ', eqY]; rfl
    rw [hσ'_j]; exact h1
  -- 4. Run Phase VI finish (s45 -> Goal z)!
  obtain ⟨t_end, hr6, hg_end⟩ :=
    phase6_finish (b := b) (h := h) hb hh2 hhb σ' s45 openHoles hs45_glob hs45_core'
      hopen_nod hopen_len hopen_sz hfull_sz hreg_mid hb0_bot
  have hr_all := reachLe_trans hr345 hr6
  have hT_le := T_le_of_reachLe hr_all hg_end
  -- 5. Combine all move budgets!
  have hbl1 : 1 ≤ bitLen (z + 1) := by unfold bitLen; omega
  have hmain_le :
      2 * h * b * b * b + 2 * (h - 1) * (h - 1) * b * b +
      2 * (h * b) * (b * b - 1) + (b - 1) * (2 * h - 3) * b * b +
      2 * (h - 2) * b * (b * b + (h - 1) * b) ≤ 4 * (z * z - y * y) := by
    have hzy_sq : z * z - y * y = 2 * h * b * y + h * h * b * b := by
      have : z * z = y * y + (2 * h * b * y + h * h * b * b) := by dsimp [z]; ring
      omega
    rw [hzy_sq]
    set h2 := h - 2
    set b1 := b - 1
    have hh : h = h2 + 2 := by omega
    have hh1 : h - 1 = h2 + 1 := by omega
    have h2h3 : 2 * h - 3 = 2 * h2 + 1 := by omega
    have hb' : b = b1 + 1 := by omega
    have h4zy : 4 * (2 * h * b * y + h * h * b * b) + 8 * h * b = 8 * h * b * b * b + 4 * h * h * b * b := by
      calc 4 * (2 * h * b * y + h * h * b * b) + 8 * h * b
          = 8 * h * b * (y + 1) + 4 * h * h * b * b := by ring
        _ = 8 * h * b * (b * b) + 4 * h * h * b * b := by rw [hy1]
        _ = 8 * h * b * b * b + 4 * h * h * b * b := by ring
    have h2hb : 2 * (h * b) * (b * b - 1) + 2 * h * b = 2 * h * b * b * b := by
      calc 2 * (h * b) * (b * b - 1) + 2 * h * b
          = 2 * h * b * ((b * b - 1) + 1) := by ring
        _ = 2 * h * b * (b * b) := by rw [hy1]
        _ = 2 * h * b * b * b := by ring
    have hid :
        2 * h * b * b * b + 2 * (h - 1) * (h - 1) * b * b +
        (2 * h * b * b * b) + (b - 1) * (2 * h - 3) * b * b +
        2 * (h - 2) * b * (b * b + (h - 1) * b) +
        (7 * b * b * b + (12 * h2 + 15) * b * b) =
        (8 * h * b * b * b + 4 * h * h * b * b) := by
      rw [hh1, h2h3]; change 2 * h * b * b * b + 2 * (h2 + 1) * (h2 + 1) * b * b +
        (2 * h * b * b * b) + b1 * (2 * h2 + 1) * b * b +
        2 * h2 * b * (b * b + (h2 + 1) * b) +
        (7 * b * b * b + (12 * h2 + 15) * b * b) =
        (8 * h * b * b * b + 4 * h * h * b * b)
      rw [hh, hb']; ring
    have h6le : 6 * h * b ≤ (12 * h2 + 15) * b * b := by
      have h1 : 6 * h ≤ (12 * h2 + 15) * b := by nlinarith only [hh, hb]
      exact Nat.mul_le_mul_right b h1
    have h7nn := Nat.zero_le (7 * b * b * b)
    linarith only [h4zy, h2hb, hid, h6le, h7nn]
  have haug_le : 2 * (y + 1) ≤ 1000 * b * b * b * bitLen (z + 1) := by
    have h1 : 2 * (y + 1) ≤ 2 * b * b * b := by nlinarith only [hy1, hb]
    have h2 : 2 * b * b * b ≤ 1000 * b * b * b * bitLen (z + 1) := by
      calc 2 * b * b * b ≤ 1000 * b * b * b := by linarith
        _ = 1000 * b * b * b * 1 := by ring
        _ ≤ 1000 * b * b * b * bitLen (z + 1) := Nat.mul_le_mul_left _ hbl1
    omega
  refine hT_le.trans ?_
  have hL'_le' : L' ≤ T y + 2 * (y + 1) := hL'_le
  linarith

end OMA.P0026H2

-- ============================================================================
-- Main Theorem: OMA.solution for R1.H3.R1.H2
-- ============================================================================

theorem OMA.solution :
    OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1_H3_R1.H2 := by
  refine ⟨(10000000 : ℝ), by norm_num, 10000, ?_⟩
  intro b k hN hk2 hkb
  dsimp only
  have hb : 100 ≤ b := by
    by_contra hlt; push Not at hlt
    have : b * b ≤ 99 * 99 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnat := OMA.P0026H2.T_h2_nat_bound hb hk2 hkb
  set y := b * b - 1
  set z := y + 2 ^ k * b
  have hy1 : 1 ≤ y := by omega
  have hy_le_z : y ≤ z := Nat.le_add_right _ _
  have hyy_le_zz : y * y ≤ z * z := Nat.mul_le_mul hy_le_z hy_le_z
  have hR : (OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T z : ℝ) ≤
      (OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T y : ℝ) +
      4 * ((z : ℝ) ^ 2 - (y : ℝ) ^ 2) +
      23000 * (b : ℝ) ^ 3 * (OMA.P0026H2.bitLen (z + 1) : ℝ) := by
    have hcast : ((OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T z : ℕ) : ℝ) ≤
        ((OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.T y +
          4 * (z * z - y * y) + 23000 * b * b * b * OMA.P0026H2.bitLen (z + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hyy_le_zz] at hcast
    linarith
  have hz_le_2y : z + 1 ≤ 2 * y := by
    have h1 : 4 * (2 ^ k * b) ≤ b * b := by
      have := Nat.mul_le_mul_right b hkb
      linarith
    have h2 : 4 ≤ b * b := by nlinarith only [hb]
    have hy_def : y = b * b - 1 := rfl
    have hz_def : z = y + 2 ^ k * b := rfl
    omega
  have hbl_R : (OMA.P0026H2.bitLen (z + 1) : ℝ) ≤ 40 * (y : ℝ) ^ ((1 : ℝ) / 8) :=
    OMA.P0026H2.bitLen_le_rpow_eighth hy1 hz_le_2y
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have hb_le : (b : ℝ) ≤ 2 * (y : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (b : ℝ) ^ 2 ≤ (2 * Real.sqrt (y : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hy_pos.le]
      have hnat2 : b * b ≤ 4 * y := by
        have h4 : 4 ≤ b * b := by nlinarith only [hb]
        have hy_def : y = b * b - 1 := rfl
        omega
      have hR2 : ((b * b : ℕ) : ℝ) ≤ ((4 * y : ℕ) : ℝ) := by exact_mod_cast hnat2
      push_cast at hR2; linarith
    have hnonneg : (0 : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := by positivity
    nlinarith [sq_nonneg ((b : ℝ) - 2 * Real.sqrt (y : ℝ))]
  have hb3_le : (b : ℝ) ^ 3 ≤ 8 * (y : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (b : ℝ) ^ 3 ≤ (2 * (y : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hb_le 3
      _ = 8 * ((y : ℝ) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := by ring
      _ = 8 * (y : ℝ) ^ (((1 : ℝ) / 2) * (3 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
      _ = 8 * (y : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
  have herr_le : 23000 * (b : ℝ) ^ 3 * (OMA.P0026H2.bitLen (z + 1) : ℝ) ≤ 10000000 * (y : ℝ) ^ ((7 : ℝ) / 4) := by
    calc 23000 * (b : ℝ) ^ 3 * (OMA.P0026H2.bitLen (z + 1) : ℝ)
        ≤ 23000 * (8 * (y : ℝ) ^ ((3 : ℝ) / 2)) * (40 * (y : ℝ) ^ ((1 : ℝ) / 8)) := by
          have h1 : 0 ≤ (23000 : ℝ) * (b : ℝ) ^ 3 := by positivity
          have h2 : 0 ≤ (40 : ℝ) * (y : ℝ) ^ ((1 : ℝ) / 8) := by positivity
          have h3 : (b : ℝ) ^ 3 * (OMA.P0026H2.bitLen (z + 1) : ℝ) ≤
              (8 * (y : ℝ) ^ ((3 : ℝ) / 2)) * (40 * (y : ℝ) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul hb3_le hbl_R (by positivity) (by positivity)
          linarith
      _ = 7360000 * ((y : ℝ) ^ ((3 : ℝ) / 2) * (y : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ = 7360000 * (y : ℝ) ^ ((13 : ℝ) / 8) := by
          rw [← Real.rpow_add hy_pos]; norm_num
      _ ≤ 7360000 * (y : ℝ) ^ ((7 : ℝ) / 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hy_ge1 (by norm_num)
      _ ≤ 10000000 * (y : ℝ) ^ ((7 : ℝ) / 4) := by
          have : (0 : ℝ) ≤ (y : ℝ) ^ ((7 : ℝ) / 4) := by positivity
          linarith
  linarith
