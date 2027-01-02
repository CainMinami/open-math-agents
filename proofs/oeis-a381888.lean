import OMAStatements.S_oeis_a381888

-- Problem: A381888 conjecture: T(n, k) = Sum_{j=0..n} b(n+1, j+1, k+1), with b = A381706.
-- Upstream: statements/oeis-a381888.lean (declaration OMA.S_oeis_a381888.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  Call des(w) the A381706 statistic.  (1) For a fixed first letter x, the
-- distribution of des over the duplicate-free words starting with x does not depend on x:
-- for y = x + 1 the map phi below (x u -> y x u if y is not in u; x y u -> y u; otherwise
-- exchange the letters x and y) is a des-preserving bijection from the words starting with x
-- to the words starting with y.  (2) For words starting with the largest letter, no unchosen
-- letter is larger, so des(w) = 1 + (descents of the rest) unless the rest is empty.  (3) Sorting
-- the remaining words by their set of letters gives Sum_j C(n, j) * #(permutations of [j] with
-- k - 1 descents), and complementing the values turns k - 1 descents into j - k descents.

namespace OMA.P381888
open OMA.S_oeis_a381888 Finset List Fin Equiv

/-- `0` on the empty word, `1 +` the number of descents otherwise. -/
def st {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | a :: l => wordDes (a :: l) + 1

lemma wordDes_map {m k : ℕ} (f : Fin m → Fin k) :
    ∀ l : List (Fin m), (∀ p ∈ l, ∀ q ∈ l, f p < f q ↔ p < q) → wordDes (l.map f) = wordDes l
  | [], _ | [_], _ => rfl
  | a :: b :: l, hf => by
    simp only [List.map_cons, wordDes, hf b (by simp) a (by simp)]
    exact congrArg _ (wordDes_map f (b :: l) fun p hp q hq =>
      hf p (mem_cons_of_mem _ hp) q (mem_cons_of_mem _ hq))

lemma st_map {m k : ℕ} (f : Fin m ↪o Fin k) : ∀ l : List (Fin m), st (l.map f) = st l
  | [] => rfl
  | a :: l => congrArg (· + 1) (wordDes_map f (a :: l) fun _ _ _ _ => f.lt_iff_lt)

/-! ### The exchange of two adjacent letters -/

lemma des_adj {m : ℕ} (a b : Fin m) (l : List (Fin m))
    (h : a.val + 1 = b.val ∨ b.val + 1 = a.val) (ha : a ∉ b :: l) :
    chowDes (a :: b :: l) = chowDes (b :: l) := by
  have e : ({t | t ∉ a :: b :: l ∧ a < t} : Finset (Fin m))
      = ({t | t ∉ b :: l ∧ b < t} : Finset (Fin m)).erase a := by
    ext t
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_erase, List.mem_cons, not_or, ne_eq,
      and_assoc]
    refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun _ => ?_
    have := val_ne_of_ne h1
    have := val_ne_of_ne h2
    rw [Fin.lt_def, Fin.lt_def]; omega
  have key : a ∈ ({t | t ∉ b :: l ∧ b < t} : Finset (Fin m)) ↔ b < a := by
    simp only [Finset.mem_filter, mem_univ, true_and, and_iff_right ha]
  simp only [chowDes, wordDes, e]
  split_ifs with hba
  · have := card_erase_add_one (key.mpr hba); omega
  · rw [erase_eq_of_notMem (mt key.mp hba), zero_add]

lemma des_swap {m : ℕ} (x y : Fin m) (h : x.val + 1 = y.val ∨ y.val + 1 = x.val)
    (u : List (Fin m)) (hxu : x ∉ u) (hyu : y ∈ u) (h1 : u.head? ≠ some y) :
    chowDes ((x :: u).map (swap x y)) = chowDes (x :: u) := by
  cases u with
  | nil => cases hyu
  | cons z u =>
    have hzx : z ≠ x := ne_of_mem_of_not_mem mem_cons_self hxu
    have hzy : z ≠ y := fun e => h1 (e ▸ rfl)
    have hs : swap x y z = z := swap_apply_of_ne_of_ne hzx hzy
    have hA : wordDes ((z :: u).map (swap x y)) = wordDes (z :: u) :=
      wordDes_map _ _ fun p hp q hq => by
        have hp := ne_of_mem_of_not_mem hp hxu
        have hq := ne_of_mem_of_not_mem hq hxu
        simp only [swap_apply_def, hp, hq, if_false]
        split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
    have hB : z < y ↔ z < x := by
      have := val_ne_of_ne hzx
      have := val_ne_of_ne hzy
      rw [Fin.lt_def, Fin.lt_def]; omega
    have hF : #{t | t ∉ (x :: z :: u).map (swap x y) ∧ y < t} = #{t | t ∉ x :: z :: u ∧ x < t} := by
      refine congrArg card (filter_congr fun t _ => ?_)
      have hm : swap x y t ∈ x :: z :: u ↔ t ∈ x :: z :: u := by
        rw [swap_apply_def]
        split_ifs <;> simp only [*, List.mem_cons_self, mem_cons_of_mem x hyu]
      rw [mem_map_of_involutive (swap_apply_self x y), hm]
      refine and_congr_right fun ht => ?_
      have := val_ne_of_ne (ne_of_mem_of_not_mem mem_cons_self ht)
      have := val_ne_of_ne (ne_of_mem_of_not_mem (mem_cons_of_mem x hyu) ht)
      rw [Fin.lt_def, Fin.lt_def]; omega
    simp only [List.map_cons, swap_apply_left, hs] at hA hF ⊢
    simp only [chowDes, wordDes, hA, hB, hF]

/-- The map from words starting with `x` to words starting with `y`. -/
def phi {m : ℕ} (x y : Fin m) : List (Fin m) → List (Fin m)
  | [] => []
  | _ :: u => if u.head? = some y then u else if y ∈ u then y :: u.map (swap x y) else y :: x :: u

/-! ### Counting -/

/-- The finite set of duplicate-free words over `Fin m`. -/
def NL (m : ℕ) := univ.map (Function.Embedding.subtype fun l : List (Fin m) => l.Nodup)

lemma mem_NL {m : ℕ} (l : List (Fin m)) : l ∈ NL m ↔ l.Nodup := by
  simp [NL]

/-- The duplicate-free words with first letter `a` and statistic `i`. -/
def Fw (m : ℕ) (a : Fin m) (i : ℕ) := {w ∈ NL m | w.head? = some a ∧ chowDes w = i}

lemma phi_spec {m i : ℕ} (x y : Fin m) (h : x.val + 1 = y.val ∨ y.val + 1 = x.val)
    (w : List (Fin m)) (hw : w ∈ Fw m x i) : phi x y w ∈ Fw m y i ∧ phi y x (phi x y w) = w := by
  obtain ⟨hn, hh, rfl⟩ := mem_filter.mp hw
  obtain ⟨u, rfl⟩ := head?_eq_some_iff.mp hh
  rw [mem_NL] at hn
  obtain ⟨hxu, hu⟩ := nodup_cons.mp hn
  have hne : x ≠ y := fun e => by rw [e] at h; omega
  simp only [Fw, Finset.mem_filter, mem_NL]
  by_cases h1 : u.head? = some y
  · obtain ⟨v, rfl⟩ := head?_eq_some_iff.mp h1
    have hxv : x ∉ v := fun e => hxu (mem_cons_of_mem _ e)
    have : v.head? ≠ some x := fun e => hxv (mem_of_mem_head? e)
    rw [show phi x y (x :: y :: v) = y :: v by simp [phi]]
    exact ⟨⟨hu, rfl, (des_adj x y v h hxu).symm⟩, by simp [phi, this, hxv]⟩
  by_cases h2 : y ∈ u
  · rw [show phi x y (x :: u) = (x :: u).map (swap x y) by simp [phi, h1, h2]]
    refine ⟨⟨hn.map (swap x y).injective, by simp, des_swap x y h u hxu h2 h1⟩, ?_⟩
    have hm : x ∈ u.map (swap x y) := mem_map.mpr ⟨y, h2, swap_apply_right x y⟩
    have : (u.map (swap x y)).head? ≠ some x := by simpa [swap_apply_eq_iff] using h1
    simp only [List.map_cons, swap_apply_left, phi, if_neg this, if_pos hm, List.map_map]
    simp [swap_comm y x, Function.comp_def]
  · rw [show phi x y (x :: u) = y :: x :: u by simp [phi, h1, h2]]
    have hy : y ∉ x :: u := by simp [h2, hne.symm]
    exact ⟨⟨nodup_cons.mpr ⟨hy, hn⟩, rfl, des_adj y x u h.symm hy⟩, by simp [phi]⟩

/-! ### Sorting words by their set of letters -/

/-- Number of permutations `σ` of `Fin j` whose one-line notation has `st = i`. -/
def Pc (j i : ℕ) := #{σ : Equiv.Perm (Fin j) | st (ofFn σ) = i}

lemma support_count {n : ℕ} (S : Finset (Fin n)) (i : ℕ) :
    #{v ∈ NL n | st v = i ∧ v.toFinset = S} = Pc #S i := by
  let e := S.orderEmbOfFin rfl
  symm
  refine card_bij (fun σ _ => (ofFn σ).map e) (fun σ hσ => ?_)
    (fun _ _ _ _ h => Equiv.ext <| congrFun <| ofFn_injective <| map_injective_iff.mpr e.injective h)
    fun v hv => ?_
  · have : ((ofFn σ).map e).toFinset = S := by
      ext a
      rw [mem_toFinset, map_ofFn, mem_ofFn', σ.surjective.range_comp, range_orderEmbOfFin, mem_coe]
    exact mem_filter.mpr ⟨(mem_NL _).mpr ((nodup_ofFn.mpr σ.injective).map e.injective),
      (st_map e _).trans (mem_filter.mp hσ).2, this⟩
  · obtain ⟨hn, hst, hS⟩ := mem_filter.mp hv
    rw [mem_NL] at hn
    obtain ⟨w, rfl⟩ : v ∈ Set.range (List.map e) := by
      rw [Set.range_list_map]
      exact fun a ha => by rwa [range_orderEmbOfFin, mem_coe, ← hS, mem_toFinset]
    have hl : w.length = #S := by rw [← length_map e, ← toFinset_card_of_nodup hn, hS]
    have hw : ofFn (fun t : Fin #S => w.get (t.cast hl.symm)) = w :=
      ext_getElem (by simp [hl]) (by simp)
    have hf : Function.Injective fun t : Fin #S => w.get (t.cast hl.symm) :=
      nodup_ofFn.mp (by rw [hw]; exact hn.of_map _)
    refine ⟨ofBijective _ (Finite.injective_iff_bijective.mp hf), ?_, congrArg (List.map e) hw⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [← hst, st_map]; exact congrArg st hw⟩

/-! ### Words starting with a given letter -/

lemma head_all (n i : ℕ) (a : Fin (n + 1)) :
    #(Fw (n + 1) a i) = ∑ j ∈ range (n + 1), n.choose j * Pc j i := by
  induction a using reverseInduction with
  | cast j ih =>
    have h : (j.castSucc : ℕ) + 1 = j.succ := by simp
    exact (card_nbij' (phi j.castSucc j.succ) (phi j.succ j.castSucc)
      (fun w hw => (phi_spec _ _ (.inl h) w hw).1) (fun w hw => (phi_spec _ _ (.inr h) w hw).1)
      (fun w hw => (phi_spec _ _ (.inl h) w hw).2)
      (fun w hw => (phi_spec _ _ (.inr h) w hw).2)).trans ih
  | last =>
    have key (v : List (Fin n)) : chowDes (last n :: v.map castSucc) = st v := by
      rw [← st_map castSuccOrderEmb]
      cases v <;> simp [chowDes, wordDes, st, (le_last _).not_gt, castSucc_lt_last, add_comm] <;> rfl
    trans #{v ∈ NL n | st v = i}
    · symm
      refine card_bij (fun v _ => last n :: v.map castSucc) (fun v hv => ?_)
        (fun _ _ _ _ e => map_injective_iff.mpr (castSucc_injective n) (cons.inj e).2)
        fun w hw => ?_
      · rw [Finset.mem_filter, mem_NL] at hv
        exact mem_filter.mpr ⟨(mem_NL _).mpr (nodup_cons.mpr ⟨by simp [castSucc_ne_last],
          hv.1.map (castSucc_injective n)⟩), rfl, (key v).trans hv.2⟩
      · obtain ⟨hn, hh, hd⟩ := mem_filter.mp hw
        obtain ⟨u, rfl⟩ := head?_eq_some_iff.mp hh
        rw [mem_NL, nodup_cons] at hn
        obtain ⟨v, rfl⟩ : u ∈ Set.range (List.map castSucc) := by
          rw [Set.range_list_map]
          exact fun c hc => exists_castSucc_eq.mpr (ne_of_mem_of_not_mem hc hn.1)
        exact ⟨v, mem_filter.mpr ⟨(mem_NL _).mpr (hn.2.of_map _), (key v).symm.trans hd⟩, rfl⟩
    · rw [card_eq_sum_card_fiberwise (f := List.toFinset) (t := univ) fun _ _ => mem_univ _]
      simp only [Finset.filter_filter, support_count]
      rw [← powerset_univ, sum_powerset_apply_card (Pc · i)]
      simp

/-! ### Complementing the values of a permutation -/

lemma rev_des {m : ℕ} : ∀ l : List (Fin m), l.Nodup → wordDes (l.map rev) + st l = l.length
  | [], _ | [_], _ => rfl
  | a :: b :: l, h => by
    have ih := rev_des (b :: l) h.of_cons
    rcases lt_or_gt_of_ne (ne_of_not_mem_cons (nodup_cons.mp h).1) with hab | hab <;>
      simp [wordDes, st, hab, hab.not_gt] at ih ⊢ <;> omega

lemma Pc_eq (j i : ℕ) : Pc j i = if i ≤ j then eulerian1 j (j - i) else 0 := by
  have key (σ : Equiv.Perm (Fin j)) : wordDes (ofFn (rev ∘ σ)) + st (ofFn σ) = j := by
    simpa [map_ofFn] using rev_des _ (nodup_ofFn.mpr σ.injective)
  split_ifs with hij
  · rw [eulerian1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_equiv (Equiv.mulLeft revPerm) fun σ => ?_
    have := key σ
    simp only [Finset.mem_filter, mem_univ, true_and]
    show _ ↔ wordDes (ofFn (rev ∘ σ)) = j - i
    omega
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun σ _ h => ?_)
    have := key σ
    omega

end OMA.P381888

open OMA.S_oeis_a381888 OMA.P381888 Finset List in
theorem OMA.solution : type_of% @OMA.S_oeis_a381888.main := by
  intro n k _
  have h : #{w ∈ NL (n + 1) | w ≠ [] ∧ chowDes w = k}
      = ∑ j ∈ range (n + 1), b (n + 1) (j + 1) (k + 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun w => w.length - 1) (t := range (n + 1)) fun w hw => ?_]
    · refine sum_congr rfl fun j _ => (Nat.subtype_card _ fun w => ?_).symm
      cases w <;> simp [mem_NL] <;> tauto
    · have := ((mem_NL _).mp (mem_filter.mp hw).1).length_le_card
      simp at this ⊢
      omega
  have e (a : Fin (n + 1)) : {w ∈ NL (n + 1) | (w ≠ [] ∧ chowDes w = k) ∧ w.headI = a}
      = Fw (n + 1) a k :=
    filter_congr fun w _ => by cases w <;> simp [and_comm]
  rw [← h, card_eq_sum_card_fiberwise (f := headI) (t := univ) fun _ _ => mem_univ _, T]
  simp only [Finset.filter_filter, e, head_all, Pc_eq, Finset.sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_ite, mul_zero, ← sum_filter]
  congr 2
  ext
  simp
  omega
