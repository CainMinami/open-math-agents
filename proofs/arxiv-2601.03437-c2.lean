import OMAStatements.S_arxiv_2601_03437_c2

namespace Arxiv260103437C2

open OMA.S_arxiv_2601_03437_c2

/-! ### Part 1: Basic action lemmas -/

private lemma actLetter_add_exp {n : ℕ} (k : ℕ) (l : ℕ × ℕ) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) :
    actLetter k l (σ, e) = (actLetter k l (σ, 0)).map (fun s => (s.1, fun t => e t + s.2 t)) := by
  simp only [actLetter]
  split_ifs <;> simp

private lemma act_some_append {n : ℕ} (k : ℕ) (u v : Word) (s : State n) :
    act k (some (u ++ v)) s = (act k (some v) s).bind (act k (some u)) := by
  induction u with
  | nil =>
    change act k (some v) s = (act k (some v) s).bind some
    cases act k (some v) s <;> rfl
  | cons a u ih =>
    change (act k (some (u ++ v)) s).bind (actLetter k a) = (act k (some v) s).bind (fun t => (act k (some u) t).bind (actLetter k a))
    rw [ih]
    cases act k (some v) s <;> rfl

private lemma act_some_add_exp {n : ℕ} (k : ℕ) (w : Word) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) :
    act k (some w) (σ, e) = (act k (some w) (σ, 0)).map (fun s => (s.1, fun t => e t + s.2 t)) := by
  induction w with
  | nil => simp [act]
  | cons a w ih =>
    simp only [act, List.foldr_cons] at ih ⊢
    rw [ih]
    cases h : w.foldr (fun letter value => value.bind (actLetter k letter)) (some (σ, 0)) with
    | none => simp
    | some s1 =>
      rcases s1 with ⟨τ, f⟩
      simp only [Option.map_some, Option.bind_some]
      rw [actLetter_add_exp k a τ (fun t => e t + f t), actLetter_add_exp k a τ f]
      cases h2 : actLetter k a (τ, 0) with
      | none => simp
      | some s2 =>
        rcases s2 with ⟨ρ, g⟩
        simp [Nat.add_assoc]

private lemma act_none_eq {n : ℕ} (k : ℕ) (s : State n) : act k none s = none := rfl

private lemma equiv_iff_zero_exp {n : ℕ} (u v : Operator) :
    Equivalent n u v ↔ ∀ k, 0 < k → k < n → ∀ σ : Equiv.Perm (Fin n), act k u (σ, 0) = act k v (σ, 0) := by
  constructor
  · intro h k hk1 hk2 σ; exact h k hk1 hk2 (σ, 0)
  · intro h k hk1 hk2 ⟨σ, e⟩
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some wv =>
        have h0 := h k hk1 hk2 σ
        simp only [act_none_eq] at h0 ⊢
        rw [act_some_add_exp, ← h0]; rfl
    | some wu =>
      cases v with
      | none =>
        have h0 := h k hk1 hk2 σ
        simp only [act_none_eq] at h0 ⊢
        rw [act_some_add_exp, h0]; rfl
      | some wv =>
        rw [act_some_add_exp k wu σ e, act_some_add_exp k wv σ e, h k hk1 hk2 σ]

private lemma equiv_refl {n : ℕ} (u : Operator) : Equivalent n u u := fun _ _ _ _ => rfl
private lemma equiv_symm {n : ℕ} {u v : Operator} (h : Equivalent n u v) : Equivalent n v u :=
  fun k hk1 hk2 s => (h k hk1 hk2 s).symm
private lemma equiv_trans {n : ℕ} {u v w : Operator} (h1 : Equivalent n u v) (h2 : Equivalent n v w) :
    Equivalent n u w := fun k hk1 hk2 s => (h1 k hk1 hk2 s).trans (h2 k hk1 hk2 s)

private lemma equiv_context {n : ℕ} (b a : Word) {u v : Operator} (h : Equivalent n u v) :
    Equivalent n (inContext b a u) (inContext b a v) := by
  intro k hk1 hk2 s
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some wv =>
      simp only [inContext, Option.map_none, Option.map_some, act_some_append, act_none_eq]
      cases ha : act k (some a) s with
      | none => rfl
      | some s1 => simp only [Option.bind_some]; rw [← h k hk1 hk2 s1]; rfl
  | some wu =>
    cases v with
    | none =>
      simp only [inContext, Option.map_none, Option.map_some, act_some_append, act_none_eq]
      cases ha : act k (some a) s with
      | none => rfl
      | some s1 => simp only [Option.bind_some]; rw [h k hk1 hk2 s1]; rfl
    | some wv =>
      simp only [inContext, Option.map_some, act_some_append]
      cases ha : act k (some a) s with
      | none => rfl
      | some s1 => simp only [Option.bind_some]; rw [h k hk1 hk2 s1]

private lemma act_pair {n : ℕ} (k : ℕ) (l1 l2 : ℕ × ℕ) (s : State n) :
    act k (some [l1, l2]) s = (actLetter k l2 s).bind (actLetter k l1) := rfl

private lemma actLetter_spec {n : ℕ} (k : ℕ) (a b : ℕ) (ha : a < n) (hb : b < n)
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) (e' : Fin n → ℕ)
    (h : actLetter k (a, b) (σ, e) = some (τ, e')) :
    let af : Fin n := ⟨a, ha⟩
    let bf : Fin n := ⟨b, hb⟩
    let i := σ.symm af
    let j := σ.symm bf
    i.val < k ∧ k ≤ j.val ∧ τ = Equiv.swap af bf * σ ∧
    ((a < b ∧ ∀ t : Fin n, i < t → t < j → ¬ (a < (σ t).val ∧ (σ t).val < b)) ∨
     (b < a ∧ ∀ t : Fin n, i < t → t < j → b < (σ t).val ∧ (σ t).val < a)) := by
  simp only [actLetter, ha, hb, ↓reduceDIte] at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h1.1, h1.2, h.1.symm, Or.inl ⟨h2.1, h2.2⟩⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h1.1, h1.2, h.1.symm, Or.inr ⟨h3.1, h3.2⟩⟩

private lemma actLetter_some_of {n : ℕ} (k : ℕ) (a b : ℕ) (ha : a < n) (hb : b < n)
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ)
    (hi : (σ.symm ⟨a, ha⟩).val < k) (hj : k ≤ (σ.symm ⟨b, hb⟩).val)
    (hcond : (a < b ∧ ∀ t : Fin n, σ.symm ⟨a, ha⟩ < t → t < σ.symm ⟨b, hb⟩ → ¬ (a < (σ t).val ∧ (σ t).val < b)) ∨
             (b < a ∧ ∀ t : Fin n, σ.symm ⟨a, ha⟩ < t → t < σ.symm ⟨b, hb⟩ → b < (σ t).val ∧ (σ t).val < a)) :
    ∃ e', actLetter k (a, b) (σ, e) = some (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ * σ, e') := by
  simp only [actLetter, ha, hb, ↓reduceDIte, hi, hj, and_self, ↓reduceIte]
  rcases hcond with ⟨hab, hbet⟩ | ⟨hba, hbet⟩
  · refine ⟨e, ?_⟩
    rw [if_pos ⟨hab, fun t ht1 ht2 hc => hbet t ht1 ht2 hc⟩]
  · have hnab : ¬ ((⟨a, ha⟩ : Fin n) < ⟨b, hb⟩) := by intro hh; change a < b at hh; omega
    refine ⟨fun t => e t + if σ.symm ⟨a, ha⟩ ≤ t ∧ t < σ.symm ⟨b, hb⟩ then 1 else 0, ?_⟩
    rw [if_neg (fun h => hnab h.1), if_pos ⟨hba, fun t ht1 ht2 => hbet t ht1 ht2⟩]

/-! ### Part 2: Lifting permutations from a Nodup list of elements -/

private noncomputable def permOfList {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) (hlen : L.length = n) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij => ?_, rfl⟩
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  Equiv.ofBijective f hbij

private lemma permOfList_apply {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) (hlen : L.length = n) (i : Fin n) :
    permOfList L hnd hlen i = L[i.val]'(by omega) := rfl

private lemma permOfList_symm_eq {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) (hlen : L.length = n)
    (i : Fin n) (x : Fin n) (h : L[i.val]'(by omega) = x) :
    (permOfList L hnd hlen).symm x = i :=
  (permOfList L hnd hlen).symm_apply_eq.mpr h.symm

private lemma lift_act2 {n : ℕ} (af bf cf df : Fin n) (p : List (Fin n))
    (k ia ib ic id_ : ℕ)
    (hk1 : 0 < k) (hk2 : k < p.length)
    (hia : ia < p.length) (hib : ib < p.length) (hic : ic < p.length) (hid : id_ < p.length)
    (hndp : p.Nodup)
    (hpa : p[ia]'hia = af) (hpb : p[ib]'hib = bf)
    (h1c : ((p.set ia bf).set ib af)[ic]'(by simp [hic]) = cf)
    (h1d : ((p.set ia bf).set ib af)[id_]'(by simp [hid]) = df)
    (hi1 : ia < k) (hj1 : k ≤ ib) (hi2 : ic < k) (hj2 : k ≤ id_)
    (hbet1 : (af.val < bf.val ∧ ∀ t : Fin p.length, ia < t.val → t.val < ib → ¬ (af.val < (p[t.val]'t.isLt).val ∧ (p[t.val]'t.isLt).val < bf.val)) ∨
             (bf.val < af.val ∧ ∀ t : Fin p.length, ia < t.val → t.val < ib → bf.val < (p[t.val]'t.isLt).val ∧ (p[t.val]'t.isLt).val < af.val))
    (hbet2 : (cf.val < df.val ∧ ∀ t : Fin p.length, ic < t.val → t.val < id_ → ¬ (cf.val < (((p.set ia bf).set ib af)[t.val]'(by simp [t.isLt])).val ∧ (((p.set ia bf).set ib af)[t.val]'(by simp [t.isLt])).val < df.val)) ∨
             (df.val < cf.val ∧ ∀ t : Fin p.length, ic < t.val → t.val < id_ → df.val < (((p.set ia bf).set ib af)[t.val]'(by simp [t.isLt])).val ∧ (((p.set ia bf).set ib af)[t.val]'(by simp [t.isLt])).val < cf.val)) :
    ¬ Equivalent n (some [(cf.val, df.val), (af.val, bf.val)]) none := by
  let extras : List (Fin n) := (List.finRange n).filter (fun x => decide (x ∉ p))
  let L : List (Fin n) := extras ++ p
  have hnd_ex : extras.Nodup := (List.nodup_finRange n).filter _
  have hdisj : List.Disjoint extras p := fun x hx hp => by simp [extras] at hx; exact hx hp
  have hndL : L.Nodup := List.nodup_append.mpr ⟨hnd_ex, hndp, fun x hx y hy he => hdisj (he ▸ hx) hy⟩
  have hmemL : ∀ x : Fin n, x ∈ L := fun x => by
    by_cases hp : x ∈ p
    · exact List.mem_append_right _ hp
    · exact List.mem_append_left _ (by simp [extras, hp])
  have hlenL : L.length = n := by
    have hsub : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (hmemL x)
    have hcard : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hndL).symm
    rw [hcard, hsub, Finset.card_univ, Fintype.card_fin]
  let σ := permOfList L hndL hlenL
  let off := extras.length
  let K := off + k
  have hlen_app : L.length = off + p.length := List.length_append
  have hK1 : 0 < K := by omega
  have hK2 : K < n := by omega
  have hL_p : ∀ (r : ℕ) (hr : r < p.length), L[off + r]'(by omega) = p[r]'hr := fun r hr => by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hpos_a : σ.symm af = ⟨off + ia, by omega⟩ :=
    permOfList_symm_eq L hndL hlenL _ af (by rw [hL_p ia hia, hpa])
  have hpos_b : σ.symm bf = ⟨off + ib, by omega⟩ :=
    permOfList_symm_eq L hndL hlenL _ bf (by rw [hL_p ib hib, hpb])
  have hcond1 : (af.val < bf.val ∧ ∀ t : Fin n, σ.symm af < t → t < σ.symm bf → ¬ (af.val < (σ t).val ∧ (σ t).val < bf.val)) ∨
                (bf.val < af.val ∧ ∀ t : Fin n, σ.symm af < t → t < σ.symm bf → bf.val < (σ t).val ∧ (σ t).val < af.val) := by
    have hσt : ∀ (t : Fin n), σ.symm af < t → t < σ.symm bf →
        ∃ (r : ℕ) (hr : r < p.length), ia < r ∧ r < ib ∧ σ t = p[r]'hr := by
      intro t ht1 ht2
      rw [hpos_a] at ht1; rw [hpos_b] at ht2
      change off + ia < t.val at ht1; change t.val < off + ib at ht2
      refine ⟨t.val - off, by omega, by omega, by omega, ?_⟩
      rw [permOfList_apply]
      have hte : t.val = off + (t.val - off) := by omega
      have h1 := hL_p (t.val - off) (by omega)
      have h2 : L[t.val]'(by omega) = L[off + (t.val - off)]'(by omega) := by congr 1
      exact h2.trans h1
    rcases hbet1 with ⟨h, hb_⟩ | ⟨h, hb_⟩
    · left; refine ⟨h, fun t ht1 ht2 => ?_⟩
      rcases hσt t ht1 ht2 with ⟨r, hr, h1, h2, he⟩; rw [he]; exact hb_ ⟨r, hr⟩ h1 h2
    · right; refine ⟨h, fun t ht1 ht2 => ?_⟩
      rcases hσt t ht1 ht2 with ⟨r, hr, h1, h2, he⟩; rw [he]; exact hb_ ⟨r, hr⟩ h1 h2
  obtain ⟨e1, he1⟩ := actLetter_some_of K af.val bf.val af.isLt bf.isLt σ 0
    (by rw [hpos_a]; dsimp; omega) (by rw [hpos_b]; dsimp; omega) hcond1
  let τ : Equiv.Perm (Fin n) := Equiv.swap af bf * σ
  have hτ_p : ∀ (r : ℕ) (hr : r < p.length),
      τ ⟨off + r, by omega⟩ = ((p.set ia bf).set ib af)[r]'(by simp [hr]) := by
    intro r hr
    have hσr : σ ⟨off + r, by omega⟩ = p[r]'hr := by rw [permOfList_apply, hL_p r hr]
    change Equiv.swap af bf (σ ⟨off + r, _⟩) = _
    rw [hσr]
    by_cases hrb : r = ib
    · subst hrb; rw [hpb, Equiv.swap_apply_right, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hrb)]
      by_cases hra : r = ia
      · subst hra; rw [hpa, Equiv.swap_apply_left, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hra), Equiv.swap_apply_of_ne_of_ne]
        · intro he; exact hra ((List.Nodup.getElem_inj_iff hndp).mp (he.trans hpa.symm))
        · intro he; exact hrb ((List.Nodup.getElem_inj_iff hndp).mp (he.trans hpb.symm))
  have hpos_c : τ.symm cf = ⟨off + ic, by omega⟩ :=
    τ.symm_apply_eq.mpr ((hτ_p ic hic).trans h1c).symm
  have hpos_d : τ.symm df = ⟨off + id_, by omega⟩ :=
    τ.symm_apply_eq.mpr ((hτ_p id_ hid).trans h1d).symm
  have hcond2 : (cf.val < df.val ∧ ∀ t : Fin n, τ.symm cf < t → t < τ.symm df → ¬ (cf.val < (τ t).val ∧ (τ t).val < df.val)) ∨
                (df.val < cf.val ∧ ∀ t : Fin n, τ.symm cf < t → t < τ.symm df → df.val < (τ t).val ∧ (τ t).val < cf.val) := by
    have hτt : ∀ (t : Fin n), τ.symm cf < t → t < τ.symm df →
        ∃ (r : ℕ) (hr : r < p.length), ic < r ∧ r < id_ ∧ τ t = ((p.set ia bf).set ib af)[r]'(by simp [hr]) := by
      intro t ht1 ht2
      rw [hpos_c] at ht1; rw [hpos_d] at ht2
      change off + ic < t.val at ht1; change t.val < off + id_ at ht2
      refine ⟨t.val - off, by omega, by omega, by omega, ?_⟩
      have hte : t = ⟨off + (t.val - off), by omega⟩ := Fin.ext (by dsimp; omega)
      exact (congrArg τ hte).trans (hτ_p (t.val - off) (by omega))
    rcases hbet2 with ⟨h, hb_⟩ | ⟨h, hb_⟩
    · left; refine ⟨h, fun t ht1 ht2 => ?_⟩
      rcases hτt t ht1 ht2 with ⟨r, hr, h1, h2, he⟩; rw [he]; exact hb_ ⟨r, hr⟩ h1 h2
    · right; refine ⟨h, fun t ht1 ht2 => ?_⟩
      rcases hτt t ht1 ht2 with ⟨r, hr, h1, h2, he⟩; rw [he]; exact hb_ ⟨r, hr⟩ h1 h2
  obtain ⟨e2, he2⟩ := actLetter_some_of K cf.val df.val cf.isLt df.isLt τ e1
    (by rw [hpos_c]; dsimp; omega) (by rw [hpos_d]; dsimp; omega) hcond2
  intro heq
  have h0 := heq K hK1 hK2 (σ, 0)
  rw [act_pair, he1, Option.bind_some, he2, act_none_eq] at h0
  exact absurd h0 (by simp)

/-! ### Part 3: Theorem 6.3 full proof -/

private lemma deg2_zero_sound {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hz : IsDeg2Zero a b c d) :
    Equivalent n (some [(c, d), (a, b)]) none := by
  intro k _ _ ⟨σ, e⟩
  rw [act_pair, act_none_eq]
  cases h1 : actLetter k (a, b) (σ, e) with
  | none => rfl
  | some s1 =>
    rcases s1 with ⟨τ, e1⟩
    simp only [Option.bind_some]
    by_contra hne
    obtain ⟨⟨ρ, e2⟩, h2⟩ := Option.ne_none_iff_exists'.mp hne
    rcases actLetter_spec k a b ha hb σ e τ e1 h1 with ⟨hi_a, hj_b, hτ, hc1⟩
    rcases actLetter_spec k c d hc hd τ e1 ρ e2 h2 with ⟨hi_c, hj_d, _, hc2⟩
    set pA := σ.symm ⟨a, ha⟩
    set pB := σ.symm ⟨b, hb⟩
    set pC := σ.symm ⟨c, hc⟩
    set pD := σ.symm ⟨d, hd⟩
    have hτ_symm : ∀ x : Fin n, τ.symm x = σ.symm (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ x) := by
      intro x; apply τ.injective; rw [τ.apply_symm_apply, hτ, Equiv.Perm.mul_apply, σ.apply_symm_apply, Equiv.swap_apply_self]
    have hτ_val : ∀ t : Fin n, τ t = Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ (σ t) := fun t => by rw [hτ]; rfl
    have hpos_a : τ.symm ⟨a, ha⟩ = pB := by rw [hτ_symm, Equiv.swap_apply_left]
    have hpos_b : τ.symm ⟨b, hb⟩ = pA := by rw [hτ_symm, Equiv.swap_apply_right]
    have hpos_eq : ∀ {x y : ℕ} {hx : x < n} {hy : y < n}, x = y → (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ :=
      fun h => Fin.ext h
    have hpos_ne : ∀ {x y : ℕ} {hx : x < n} {hy : y < n}, x ≠ y → (⟨x, hx⟩ : Fin n) ≠ ⟨y, hy⟩ :=
      fun h he => h (congrArg Fin.val he)
    have hτ_other : ∀ {x : ℕ} (hx : x < n), x ≠ a → x ≠ b → τ.symm ⟨x, hx⟩ = σ.symm ⟨x, hx⟩ :=
      fun hx hxa hxb => by rw [hτ_symm, Equiv.swap_apply_of_ne_of_ne (hpos_ne hxa) (hpos_ne hxb)]
    have hτ_pA : τ pA = ⟨b, hb⟩ := by rw [hτ_val, show σ pA = ⟨a, ha⟩ from σ.apply_symm_apply _, Equiv.swap_apply_left]
    have hτ_pB : τ pB = ⟨a, ha⟩ := by rw [hτ_val, show σ pB = ⟨b, hb⟩ from σ.apply_symm_apply _, Equiv.swap_apply_right]
    have hlt_p : ∀ x y : Fin n, x.val < k → k ≤ y.val → x < y := fun _ _ h1 h2 => by change _ < _; omega
    have hAB : pA < pB := hlt_p pA pB hi_a hj_b
    have h1f : a < b → ∀ t : Fin n, pA < t → t < pB → ¬ (a < (σ t).val ∧ (σ t).val < b) := by
      intro h; rcases hc1 with ⟨_, hh⟩ | ⟨_, _⟩
      · exact hh
      · omega
    have h1b : b < a → ∀ t : Fin n, pA < t → t < pB → b < (σ t).val ∧ (σ t).val < a := by
      intro h; rcases hc1 with ⟨_, _⟩ | ⟨_, hh⟩
      · omega
      · exact hh
    have h2f : c < d → ∀ t : Fin n, τ.symm ⟨c, hc⟩ < t → t < τ.symm ⟨d, hd⟩ → ¬ (c < (τ t).val ∧ (τ t).val < d) := by
      intro h; rcases hc2 with ⟨_, hh⟩ | ⟨_, _⟩
      · exact hh
      · omega
    have h2b : d < c → ∀ t : Fin n, τ.symm ⟨c, hc⟩ < t → t < τ.symm ⟨d, hd⟩ → d < (τ t).val ∧ (τ t).val < c := by
      intro h; rcases hc2 with ⟨_, _⟩ | ⟨_, hh⟩
      · omega
      · exact hh
    have hpc_lt : ∀ {x y : ℕ} {hx : x < n} {hy : y < n}, x ≠ y → ¬ σ.symm ⟨x, hx⟩ < σ.symm ⟨y, hy⟩ → σ.symm ⟨y, hy⟩ < σ.symm ⟨x, hx⟩ := by
      intro x y hx hy hne hnl
      refine lt_of_le_of_ne (le_of_not_gt hnl) fun he => hne ?_
      have := congrArg (fun t => (σ t).val) he
      simpa using this.symm
    have hi_c' : (τ.symm ⟨c, hc⟩).val < k := hi_c
    have hj_d' : k ≤ (τ.symm ⟨d, hd⟩).val := hj_d
    have kill_pos : ∀ {x y : ℕ} (hx : x < n) (hy : y < n), x = y → τ.symm ⟨x, hx⟩ = τ.symm ⟨y, hy⟩ :=
      fun _ _ h => congrArg τ.symm (Fin.ext h)
    have kill_ac : a = c → False := fun h => by
      have hcb : τ.symm ⟨c, hc⟩ = pB := (kill_pos hc ha h.symm).trans hpos_a
      rw [hcb] at hi_c'; omega
    have kill_bd : b = d → False := fun h => by
      have hda : τ.symm ⟨d, hd⟩ = pA := (kill_pos hd hb h.symm).trans hpos_b
      rw [hda] at hj_d'; omega
    have kill_c_in_AB : c ≠ a → c ≠ b → (b < a → ¬ (b < c ∧ c < a)) → (a < b → a < c ∧ c < b) → pA < pC → False := by
      intro hca hcb hb_ hf_ hlt
      have hτC := hτ_other hc hca hcb; rw [hτC] at hi_c'
      have hCB : pC < pB := hlt_p pC pB hi_c' hj_b
      rcases hc1 with ⟨hab, _⟩ | ⟨hba, _⟩
      · have := h1f hab pC hlt hCB; simp only [pC, Equiv.apply_symm_apply] at this; exact this (hf_ hab)
      · have := h1b hba pC hlt hCB; simp only [pC, Equiv.apply_symm_apply] at this; exact hb_ hba this
    have kill_d_in_AB : d ≠ a → d ≠ b → (b < a → ¬ (b < d ∧ d < a)) → (a < b → a < d ∧ d < b) → pD < pB → False := by
      intro hda hdb hb_ hf_ hlt
      have hτD := hτ_other hd hda hdb; rw [hτD] at hj_d'
      have hAD : pA < pD := hlt_p pA pD hi_a hj_d'
      rcases hc1 with ⟨hab, _⟩ | ⟨hba, _⟩
      · have := h1f hab pD hAD hlt; simp only [pD, Equiv.apply_symm_apply] at this; exact this (hf_ hab)
      · have := h1b hba pD hAD hlt; simp only [pD, Equiv.apply_symm_apply] at this; exact hb_ hba this
    have kill_b_in_CD : τ.symm ⟨c, hc⟩ < pA → pA < τ.symm ⟨d, hd⟩ → (d < c → ¬ (d < b ∧ b < c)) → (c < d → c < b ∧ b < d) → False := by
      intro h1_ h2_ hb_ hf_
      rcases hc2 with ⟨hcd, _⟩ | ⟨hdc, _⟩
      · have := h2f hcd pA h1_ h2_; rw [hτ_pA] at this; exact this (hf_ hcd)
      · have := h2b hdc pA h1_ h2_; rw [hτ_pA] at this; exact hb_ hdc this
    have kill_a_in_CD : τ.symm ⟨c, hc⟩ < pB → pB < τ.symm ⟨d, hd⟩ → (d < c → ¬ (d < a ∧ a < c)) → (c < d → c < a ∧ a < d) → False := by
      intro h1_ h2_ hb_ hf_
      rcases hc2 with ⟨hcd, _⟩ | ⟨hdc, _⟩
      · have := h2f hcd pB h1_ h2_; rw [hτ_pB] at this; exact this (hf_ hcd)
      · have := h2b hdc pB h1_ h2_; rw [hτ_pB] at this; exact hb_ hdc this
    unfold IsDeg2Zero at hz
    rcases hz with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact kill_ac h1
    · exact kill_ac h3
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · by_cases hD : pD < pB
        · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
        · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
            (by rw [hτ_other hd (by omega) (by omega)]; exact lt_trans hAB (hpc_lt (by omega) hD)) (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · by_cases hD : pD < pB
        · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
        · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
            (by rw [hτ_other hd (by omega) (by omega)]; exact lt_trans hAB (hpc_lt (by omega) hD)) (by intro _; omega) (by intro _; omega)
    · exact kill_bd h3
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [kill_pos hc hb h3.symm, hpos_b]; exact hAB)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · exact kill_ac h1
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [kill_pos hd ha h1.symm, hpos_a]; exact hAB) (by intro _; omega) (by intro _; omega)
    · exact kill_bd h3
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [kill_pos hd ha h3.symm, hpos_a]; exact hAB) (by intro _; omega) (by intro _; omega)
    · exact kill_ac h1
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [kill_pos hc hb h1.symm, hpos_b]; exact hAB)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · exact kill_bd h1
    · exact kill_ac h3
    · exact kill_bd h1.symm
    · exact kill_ac h3.symm
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [hτ_other hd (by omega) (by omega)] at hj_d' ⊢; exact hlt_p pA pD hi_a hj_d') (by intro _; omega) (by intro _; omega)
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [hτ_other hc (by omega) (by omega)] at hi_c' ⊢; exact hlt_p pC pB hi_c' hj_b)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [hτ_other hc (by omega) (by omega)] at hi_c' ⊢; exact hlt_p pC pB hi_c' hj_b)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [hτ_other hd (by omega) (by omega)] at hj_d' ⊢; exact hlt_p pA pD hi_a hj_d') (by intro _; omega) (by intro _; omega)
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [hτ_other hc (by omega) (by omega)] at hi_c' ⊢; exact hlt_p pC pB hi_c' hj_b)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [hτ_other hd (by omega) (by omega)] at hj_d' ⊢; exact hlt_p pA pD hi_a hj_d') (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [hτ_other hd (by omega) (by omega)] at hj_d' ⊢; exact hlt_p pA pD hi_a hj_d') (by intro _; omega) (by intro _; omega)
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [hτ_other hc (by omega) (by omega)] at hi_c' ⊢; exact hlt_p pC pB hi_c' hj_b)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · exact kill_bd h2
    · exact kill_ac h2
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
          (by rw [kill_pos hd ha h2.symm, hpos_a]; exact hAB) (by intro _; omega) (by intro _; omega)
    · exact kill_ac h2.symm
    · exact kill_bd h2.symm
    · by_cases hD : pD < pB
      · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
      · exact kill_a_in_CD (by rw [kill_pos hc hb h2, hpos_b]; exact hAB)
          (by rw [hτ_other hd (by omega) (by omega)]; exact hpc_lt (by omega) hD) (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · by_cases hD : pD < pB
        · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
        · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
            (by rw [hτ_other hd (by omega) (by omega)]; exact lt_trans hAB (hpc_lt (by omega) hD)) (by intro _; omega) (by intro _; omega)
    · by_cases hC : pA < pC
      · exact kill_c_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hC
      · by_cases hD : pD < pB
        · exact kill_d_in_AB (by omega) (by omega) (by intro _; omega) (by intro _; omega) hD
        · exact kill_b_in_CD (by rw [hτ_other hc (by omega) (by omega)]; exact hpc_lt (by omega) hC)
            (by rw [hτ_other hd (by omega) (by omega)]; exact lt_trans hAB (hpc_lt (by omega) hD)) (by intro _; omega) (by intro _; omega)

private lemma deg2_wit_m2 {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (heq : Equivalent n (some [(c, d), (a, b)]) none)
    (h : (a = d ∧ a < b ∧ b = c) ∨ (b = c ∧ b < a ∧ a = d)) : False := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨b, hb⟩] 1 0 1 0 1
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨b, hb⟩] 1 0 1 0 1
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq

private lemma deg2_wit_m3 {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (heq : Equivalent n (some [(c, d), (a, b)]) none)
    (h : (a < b ∧ b = c ∧ b < d) ∨ (a = d ∧ a < b ∧ b < c) ∨ (c < a ∧ a = d ∧ a < b) ∨ (d < a ∧ a < b ∧ b = c) ∨ (b = c ∧ b < d ∧ d < a) ∨ (b < c ∧ c < a ∧ a = d)) : False := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 1 0 1 0 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨b, hb⟩] 2 0 2 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩] 2 1 2 0 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨d, hd⟩, ⟨b, hb⟩] 1 0 2 0 1
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 1 0 1 0 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩] 2 1 2 0 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq

private lemma deg2_wit_m4 {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (heq : Equivalent n (some [(c, d), (a, b)]) none)
    (h : (a < b ∧ b < c ∧ c < d) ∨ (a < b ∧ b < d ∧ d < c) ∨ (a < c ∧ c < d ∧ d < b) ∨ (b < a ∧ a < c ∧ c < d) ∨ (c < a ∧ a < b ∧ b < d) ∨ (d < a ∧ a < b ∧ b < c) ∨ (d < b ∧ b < a ∧ a < c) ∨ (c < d ∧ d < a ∧ a < b) ∨ (d < c ∧ c < a ∧ a < b) ∨ (b < c ∧ c < d ∧ d < a) ∨ (b < d ∧ d < c ∧ c < a) ∨ (c < d ∧ d < b ∧ b < a)) : False := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 0 2 1 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 0 3 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 1 2 0 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 1 2 0 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 0 3 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 0 3 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 1 2 0 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 1 3 0 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 0 3 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 1 2 0 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨b, hb⟩] 2 0 3 1 2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq
  · exact lift_act2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ [⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] 2 1 2 0 3
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [List.nodup_cons]; omega)
      (by simp <;> omega) (by simp <;> omega)
      (by simp [List.set] <;> omega) (by simp [List.set] <;> omega)
      (by simp) (by simp) (by simp) (by simp)
      (by right; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩)
      (by left; refine ⟨by dsimp; omega, fun t ht1 ht2 => by fin_cases t <;> simp only [List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ht1 ht2 ⊢ <;> omega⟩) heq

private lemma deg2_fin4_cover (ra rb rc rd : Fin 4) (h1 : ra ≠ rb) (h2 : rc ≠ rd) :
    ((ra = rc ∧ rc < rb ∧ rb = rd) ∨ (rb = rd ∧ rd < ra ∧ ra = rc) ∨
       (ra < rd ∧ rd < rc ∧ rc < rb) ∨ (rc < rb ∧ rb < ra ∧ ra < rd) ∨
       (ra < rc ∧ rc < rb ∧ rb = rd) ∨ (ra < rd ∧ rd < rb ∧ rb = rc) ∨
       (ra = rc ∧ rc < rd ∧ rd < rb) ∨ (ra = rd ∧ rd < rc ∧ rc < rb) ∨
       (rc < ra ∧ ra < rb ∧ rb = rd) ∨ (rc < rb ∧ rb < ra ∧ ra = rd) ∨
       (ra = rc ∧ rc < rb ∧ rb < rd) ∨ (rb = rc ∧ rc < ra ∧ ra < rd) ∨
       (rb = rd ∧ rd < rc ∧ rc < ra) ∨ (rd < rb ∧ rb < ra ∧ ra = rc) ∨
       (rd = rb ∧ rb < ra ∧ ra < rc) ∨ (rb < rd ∧ rd < rc ∧ rc = ra) ∨
       (ra < rc ∧ rc < rb ∧ rb < rd) ∨ (rb < rc ∧ rc < ra ∧ ra < rd) ∨
       (ra < rd ∧ rd < rb ∧ rb < rc) ∨ (rb < rd ∧ rd < ra ∧ ra < rc) ∨
       (rc < ra ∧ ra < rd ∧ rd < rb) ∨ (rc < rb ∧ rb < rd ∧ rd < ra) ∨
       (rd < ra ∧ ra < rc ∧ rc < rb) ∨ (rd < rb ∧ rb < rc ∧ rc < ra) ∨
       (ra < rb ∧ rb = rd ∧ rd < rc) ∨ (rb < ra ∧ ra = rc ∧ rc < rd) ∨
       (rb < ra ∧ ra = rd ∧ rd < rc) ∨ (rd < rc ∧ rc = ra ∧ ra < rb) ∨
       (rc < rd ∧ rd = rb ∧ rb < ra) ∨ (rd < rc ∧ rc = rb ∧ rb < ra) ∨
       (rd < rc ∧ rc < rb ∧ rb < ra) ∨ (rb < ra ∧ ra < rd ∧ rd < rc)) ∨ ((ra = rd ∧ ra < rb ∧ rb = rc) ∨ (rb = rc ∧ rb < ra ∧ ra = rd)) ∨ ((ra < rb ∧ rb = rc ∧ rb < rd) ∨ (ra = rd ∧ ra < rb ∧ rb < rc) ∨ (rc < ra ∧ ra = rd ∧ ra < rb) ∨ (rd < ra ∧ ra < rb ∧ rb = rc) ∨ (rb = rc ∧ rb < rd ∧ rd < ra) ∨ (rb < rc ∧ rc < ra ∧ ra = rd)) ∨ ((ra < rb ∧ rb < rc ∧ rc < rd) ∨ (ra < rb ∧ rb < rd ∧ rd < rc) ∨ (ra < rc ∧ rc < rd ∧ rd < rb) ∨ (rb < ra ∧ ra < rc ∧ rc < rd) ∨ (rc < ra ∧ ra < rb ∧ rb < rd) ∨ (rd < ra ∧ ra < rb ∧ rb < rc) ∨ (rd < rb ∧ rb < ra ∧ ra < rc) ∨ (rc < rd ∧ rd < ra ∧ ra < rb) ∨ (rd < rc ∧ rc < ra ∧ ra < rb) ∨ (rb < rc ∧ rc < rd ∧ rd < ra) ∨ (rb < rd ∧ rd < rc ∧ rc < ra) ∨ (rc < rd ∧ rd < rb ∧ rb < ra)) := by
  have hb : ∀ x y z w : Fin 4,
      (x = y ∨ z = w) ∨
      ((x = z ∧ z < y ∧ y = w) ∨ (y = w ∧ w < x ∧ x = z) ∨
       (x < w ∧ w < z ∧ z < y) ∨ (z < y ∧ y < x ∧ x < w) ∨
       (x < z ∧ z < y ∧ y = w) ∨ (x < w ∧ w < y ∧ y = z) ∨
       (x = z ∧ z < w ∧ w < y) ∨ (x = w ∧ w < z ∧ z < y) ∨
       (z < x ∧ x < y ∧ y = w) ∨ (z < y ∧ y < x ∧ x = w) ∨
       (x = z ∧ z < y ∧ y < w) ∨ (y = z ∧ z < x ∧ x < w) ∨
       (y = w ∧ w < z ∧ z < x) ∨ (w < y ∧ y < x ∧ x = z) ∨
       (w = y ∧ y < x ∧ x < z) ∨ (y < w ∧ w < z ∧ z = x) ∨
       (x < z ∧ z < y ∧ y < w) ∨ (y < z ∧ z < x ∧ x < w) ∨
       (x < w ∧ w < y ∧ y < z) ∨ (y < w ∧ w < x ∧ x < z) ∨
       (z < x ∧ x < w ∧ w < y) ∨ (z < y ∧ y < w ∧ w < x) ∨
       (w < x ∧ x < z ∧ z < y) ∨ (w < y ∧ y < z ∧ z < x) ∨
       (x < y ∧ y = w ∧ w < z) ∨ (y < x ∧ x = z ∧ z < w) ∨
       (y < x ∧ x = w ∧ w < z) ∨ (w < z ∧ z = x ∧ x < y) ∨
       (z < w ∧ w = y ∧ y < x) ∨ (w < z ∧ z = y ∧ y < x) ∨
       (w < z ∧ z < y ∧ y < x) ∨ (y < x ∧ x < w ∧ w < z)) ∨
      ((x = w ∧ x < y ∧ y = z) ∨ (y = z ∧ y < x ∧ x = w)) ∨
      ((x < y ∧ y = z ∧ y < w) ∨ (x = w ∧ x < y ∧ y < z) ∨ (z < x ∧ x = w ∧ x < y) ∨ (w < x ∧ x < y ∧ y = z) ∨ (y = z ∧ y < w ∧ w < x) ∨ (y < z ∧ z < x ∧ x = w)) ∨
      ((x < y ∧ y < z ∧ z < w) ∨ (x < y ∧ y < w ∧ w < z) ∨ (x < z ∧ z < w ∧ w < y) ∨ (y < x ∧ x < z ∧ z < w) ∨ (z < x ∧ x < y ∧ y < w) ∨ (w < x ∧ x < y ∧ y < z) ∨ (w < y ∧ y < x ∧ x < z) ∨ (z < w ∧ w < x ∧ x < y) ∨ (w < z ∧ z < x ∧ x < y) ∨ (y < z ∧ z < w ∧ w < x) ∨ (y < w ∧ w < z ∧ z < x) ∨ (z < w ∧ w < y ∧ y < x)) := by
    intro x y z w
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp
  exact (hb ra rb rc rd).resolve_left (by simp [h1, h2])

private lemma deg2_zero_complete {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : a ≠ b) (hcd : c ≠ d) (heq : Equivalent n (some [(c, d), (a, b)]) none) :
    IsDeg2Zero a b c d := by
  let rkn (x : ℕ) : ℕ := (if a < x then 1 else 0) + (if b < x then 1 else 0) + (if c < x then 1 else 0) + (if d < x then 1 else 0)
  have hrk_lt4 : ∀ x : ℕ, (x = a ∨ x = b ∨ x = c ∨ x = d) → rkn x < 4 := fun x hx => by
    dsimp only [rkn]
    rcases hx with hx|hx|hx|hx <;> subst hx <;> (have : ¬ (x < x) := lt_irrefl x; split_ifs <;> omega)
  let rk (x : ℕ) : Fin 4 := ⟨if rkn x < 4 then rkn x else 3, by split_ifs <;> omega⟩
  have hrk_val : ∀ x : ℕ, (x = a ∨ x = b ∨ x = c ∨ x = d) → (rk x).val = rkn x := fun x hx => by
    dsimp only [rk]; rw [if_pos (hrk_lt4 x hx)]
  have hrk_mono : ∀ x y : ℕ, x ≤ y → rkn x ≤ rkn y := fun x y hxy => by
    have hle : ∀ z : ℕ, (if z < x then 1 else 0) ≤ (if z < y then 1 else 0) := fun z => by split_ifs <;> omega
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hle a) (hle b)) (hle c)) (hle d)
  have hrk_lt_imp : ∀ x y : ℕ, x < y → (x = a ∨ x = b ∨ x = c ∨ x = d) → rkn x < rkn y := fun x y hxy hx => by
    have hle : ∀ z : ℕ, (if z < x then 1 else 0) ≤ (if z < y then 1 else 0) := fun z => by split_ifs <;> omega
    have hlt_x : (if x < x then 1 else 0) < (if x < y then 1 else 0) := by
      rw [if_neg (lt_irrefl x), if_pos hxy]; omega
    rcases hx with hx|hx|hx|hx
    · rw [hx] at hlt_x hle ⊢; have hb_ := hle b; have hc_ := hle c; have hd_ := hle d; dsimp only [rkn]; omega
    · rw [hx] at hlt_x hle ⊢; have ha_ := hle a; have hc_ := hle c; have hd_ := hle d; dsimp only [rkn]; omega
    · rw [hx] at hlt_x hle ⊢; have ha_ := hle a; have hb_ := hle b; have hd_ := hle d; dsimp only [rkn]; omega
    · rw [hx] at hlt_x hle ⊢; have ha_ := hle a; have hb_ := hle b; have hc_ := hle c; dsimp only [rkn]; omega
  have hrk_lt : ∀ x y : ℕ, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) → (x < y ↔ rk x < rk y) := by
    intro x y hx hy
    have : rk x < rk y ↔ rkn x < rkn y := by
      change (rk x).val < (rk y).val ↔ rkn x < rkn y; rw [hrk_val x hx, hrk_val y hy]
    rw [this]; constructor
    · exact fun h => hrk_lt_imp x y h hx
    · intro h; by_contra hge
      exact absurd (lt_of_lt_of_le h (hrk_mono y x (by omega))) (lt_irrefl _)
  have hrk_eq : ∀ x y : ℕ, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) → (x = y ↔ rk x = rk y) := by
    intro x y hx hy; constructor
    · intro h; subst h; rfl
    · intro h; by_contra hne
      have hv : rkn x = rkn y := by rw [← hrk_val x hx, ← hrk_val y hy, h]
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · exact absurd (hrk_lt_imp x y h1 hx) (by rw [hv]; exact lt_irrefl _)
      · exact absurd (hrk_lt_imp y x h1 hy) (by rw [hv]; exact lt_irrefl _)
  have ma : a = a ∨ a = b ∨ a = c ∨ a = d := Or.inl rfl
  have mb : b = a ∨ b = b ∨ b = c ∨ b = d := Or.inr (Or.inl rfl)
  have mc : c = a ∨ c = b ∨ c = c ∨ c = d := Or.inr (Or.inr (Or.inl rfl))
  have md : d = a ∨ d = b ∨ d = c ∨ d = d := Or.inr (Or.inr (Or.inr rfl))
  have hcov := deg2_fin4_cover (rk a) (rk b) (rk c) (rk d) (fun h => hab ((hrk_eq a b ma mb).mpr h)) (fun h => hcd ((hrk_eq c d mc md).mpr h))
  simp only [← hrk_lt a b ma mb, ← hrk_lt b a mb ma, ← hrk_lt a c ma mc, ← hrk_lt c a mc ma,
    ← hrk_lt a d ma md, ← hrk_lt d a md ma, ← hrk_lt b c mb mc, ← hrk_lt c b mc mb,
    ← hrk_lt b d mb md, ← hrk_lt d b md mb, ← hrk_lt c d mc md, ← hrk_lt d c md mc,
    ← hrk_eq a b ma mb, ← hrk_eq b a mb ma, ← hrk_eq a c ma mc, ← hrk_eq c a mc ma,
    ← hrk_eq a d ma md, ← hrk_eq d a md ma, ← hrk_eq b c mb mc, ← hrk_eq c b mc mb,
    ← hrk_eq b d mb md, ← hrk_eq d b md mb, ← hrk_eq c d mc md, ← hrk_eq d c md mc] at hcov
  rcases hcov with hdeg | hm2 | hm3 | hm4
  · exact hdeg
  · exact (deg2_wit_m2 a b c d ha hb hc hd heq hm2).elim
  · exact (deg2_wit_m3 a b c d ha hb hc hd heq hm3).elim
  · exact (deg2_wit_m4 a b c d ha hb hc hd heq hm4).elim

private lemma deg2_zero_genC2 {n : ℕ} (a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hz : IsDeg2Zero a b c d) :
    GeneratedC2 n (some [(c, d), (a, b)]) none := by
  unfold IsDeg2Zero at hz
  rcases hz with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- a = c ∧ c < b ∧ b = d
    have h := GeneratedC2.relation (n := n) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false
      (fun i => if i = 0 then a else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega, show d = b by omega] using h
  · -- b = d ∧ d < a ∧ a = c
    have h := GeneratedC2.relation (n := n) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false
      (fun i => if i = 0 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega, show d = b by omega] using h
  · -- a < d ∧ d < c ∧ c < b
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 0), (3, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false
      (fun i => if i = 0 then a else if i = 1 then d else if i = 2 then c else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- c < b ∧ b < a ∧ a < d
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 0), (3, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true
      (fun i => if i = 0 then c else if i = 1 then b else if i = 2 then a else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- a < c ∧ c < b ∧ b = d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 true true
      (fun i => if i = 0 then a else if i = 1 then c else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- a < d ∧ d < b ∧ b = c
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true
      (fun i => if i = 0 then a else if i = 1 then d else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = b by omega] using h
  · -- a = c ∧ c < d ∧ d < b
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true
      (fun i => if i = 0 then a else if i = 1 then d else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- a = d ∧ d < c ∧ c < b
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true
      (fun i => if i = 0 then a else if i = 1 then c else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = a by omega] using h
  · -- c < a ∧ a < b ∧ b = d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 true false
      (fun i => if i = 0 then c else if i = 1 then a else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- c < b ∧ b < a ∧ a = d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false
      (fun i => if i = 0 then c else if i = 1 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = a by omega] using h
  · -- a = c ∧ c < b ∧ b < d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false
      (fun i => if i = 0 then a else if i = 1 then b else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- b = c ∧ c < a ∧ a < d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false
      (fun i => if i = 0 then b else if i = 1 then a else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = b by omega] using h
  · -- b = d ∧ d < c ∧ c < a
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true false
      (fun i => if i = 0 then b else if i = 1 then c else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- d < b ∧ b < a ∧ a = c
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false true
      (fun i => if i = 0 then d else if i = 1 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- d = b ∧ b < a ∧ a < c
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true true
      (fun i => if i = 0 then b else if i = 1 then a else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- b < d ∧ d < c ∧ c = a
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false
      (fun i => if i = 0 then b else if i = 1 then d else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- a < c ∧ c < b ∧ b < d
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false
      (fun i => if i = 0 then a else if i = 1 then c else if i = 2 then b else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- b < c ∧ c < a ∧ a < d
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true
      (fun i => if i = 0 then b else if i = 1 then c else if i = 2 then a else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- a < d ∧ d < b ∧ b < c
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false
      (fun i => if i = 0 then a else if i = 1 then d else if i = 2 then b else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- b < d ∧ d < a ∧ a < c
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false
      (fun i => if i = 0 then b else if i = 1 then d else if i = 2 then a else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- c < a ∧ a < d ∧ d < b
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true
      (fun i => if i = 0 then c else if i = 1 then a else if i = 2 then d else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- c < b ∧ b < d ∧ d < a
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true
      (fun i => if i = 0 then c else if i = 1 then b else if i = 2 then d else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- d < a ∧ a < c ∧ c < b
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false
      (fun i => if i = 0 then d else if i = 1 then a else if i = 2 then c else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- d < b ∧ b < c ∧ c < a
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 3), (0, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false true
      (fun i => if i = 0 then d else if i = 1 then b else if i = 2 then c else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- a < b ∧ b = d ∧ d < c
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false
      (fun i => if i = 0 then a else if i = 1 then b else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- b < a ∧ a = c ∧ c < d
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true
      (fun i => if i = 0 then b else if i = 1 then a else d)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- b < a ∧ a = d ∧ d < c
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false
      (fun i => if i = 0 then b else if i = 1 then a else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = a by omega] using h
  · -- d < c ∧ c = a ∧ a < b
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false
      (fun i => if i = 0 then d else if i = 1 then a else b)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = a by omega] using h
  · -- c < d ∧ d = b ∧ b < a
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true
      (fun i => if i = 0 then c else if i = 1 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show d = b by omega] using h
  · -- d < c ∧ c = b ∧ b < a
    have h := GeneratedC2.relation (n := n) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true
      (fun i => if i = 0 then d else if i = 1 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform, show c = b by omega] using h
  · -- d < c ∧ c < b ∧ b < a
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 0), (3, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false
      (fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · -- b < a ∧ a < d ∧ d < c
    have h := GeneratedC2.relation (n := n) (m := 4) (l := [(1, 0), (3, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true
      (fun i => if i = 0 then b else if i = 1 then a else if i = 2 then d else c)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h

/-! ### Part 4: Proposition 6.4 (all six degree-2 commutation relations) -/

private lemma prop64_equiv {n : ℕ} (x y u v : ℕ) (hx : x < n) (hy : y < n) (hu : u < n) (hv : v < n)
    (hdisj : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧ u ≠ v)
    (hsep : (x < y → u < v → (¬ (x < u ∧ u < y) ∧ ¬ (x < v ∧ v < y) ∧ ¬ (u < x ∧ x < v) ∧ ¬ (u < y ∧ y < v)) ∨
              (u < x ∧ y < v) ∨ (x < u ∧ v < y)) ∧
            (x < y → v < u → (x < v ∧ u < y) ∨ (v < x ∧ y < u) ∨ y < v ∨ u < x) ∧
            (y < x → u < v → (u < y ∧ x < v) ∨ (y < u ∧ v < x) ∨ v < y ∨ x < u) ∧
            (y < x → v < u → (y < v ∧ u < x) ∨ (v < y ∧ x < u))) :
    Equivalent n (some [(u, v), (x, y)]) (some [(x, y), (u, v)]) := by
  intro k _ _ ⟨σ, e⟩
  rw [act_pair, act_pair]
  rcases hdisj with ⟨hxu, hxv, hyu, hyv, hxy, huv⟩
  have hne : ∀ {p q : ℕ} {hp : p < n} {hq : q < n}, p ≠ q → (⟨p, hp⟩ : Fin n) ≠ ⟨q, hq⟩ :=
    fun h he => h (congrArg Fin.val he)
  let xf : Fin n := ⟨x, hx⟩
  let yf : Fin n := ⟨y, hy⟩
  let uf : Fin n := ⟨u, hu⟩
  let vf : Fin n := ⟨v, hv⟩
  have hxu' : xf ≠ uf := hne hxu
  have hxv' : xf ≠ vf := hne hxv
  have hyu' : yf ≠ uf := hne hyu
  have hyv' : yf ≠ vf := hne hyv
  have hswap_comm : Equiv.swap uf vf * Equiv.swap xf yf = Equiv.swap xf yf * Equiv.swap uf vf := by
    apply Equiv.ext; intro t; simp only [Equiv.Perm.mul_apply]
    by_cases h1 : t = xf
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu' hxv',
          Equiv.swap_apply_of_ne_of_ne hyu' hyv', Equiv.swap_apply_left]
    by_cases h2 : t = yf
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu' hxv',
          Equiv.swap_apply_of_ne_of_ne hyu' hyv', Equiv.swap_apply_right]
    by_cases h3 : t = uf
    · rw [h3, Equiv.swap_apply_of_ne_of_ne hxu'.symm hyu'.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hxv'.symm hyv'.symm]
    by_cases h4 : t = vf
    · rw [h4, Equiv.swap_apply_of_ne_of_ne hxv'.symm hyv'.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxu'.symm hyu'.symm]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hpos_l : ∀ {p : Fin n}, p ≠ xf → p ≠ yf → (Equiv.swap xf yf * σ).symm p = σ.symm p := by
    intro p h1 h2; apply (Equiv.swap xf yf * σ).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, σ.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hpos_r : ∀ {p : Fin n}, p ≠ uf → p ≠ vf → (Equiv.swap uf vf * σ).symm p = σ.symm p := by
    intro p h1 h2; apply (Equiv.swap uf vf * σ).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, σ.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- Helper: swapping `p, q` preserves membership in open interval `(lo, hi)` (whether `p, q` both in or both out)!
  have hmem_swap : ∀ (lo hi p q : Fin n),
      ((lo.val < p.val ∧ p.val < hi.val) ↔ (lo.val < q.val ∧ q.val < hi.val)) →
      ∀ z : Fin n,
        (lo < Equiv.swap p q z ∧ Equiv.swap p q z < hi) ↔ (lo < z ∧ z < hi) := by
    intro lo hi p q hpq z
    by_cases hzp : z = p
    · rw [hzp, Equiv.swap_apply_left]; exact hpq.symm
    by_cases hzq : z = q
    · rw [hzq, Equiv.swap_apply_right]; exact hpq
    rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]
  have hpq_xy : (xf.val < yf.val) → ((xf.val < uf.val ∧ uf.val < yf.val) ↔ (xf.val < vf.val ∧ vf.val < yf.val)) := by
    intro hxy'
    dsimp [xf, yf, uf, vf] at hxy' ⊢
    rcases Nat.lt_or_gt_of_ne huv with huv' | hvu'
    · rcases hsep.1 hxy' huv' with ⟨h1, h2, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (constructor <;> intro hh <;> omega)
    · rcases hsep.2.1 hxy' hvu' with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> (constructor <;> intro hh <;> omega)
  have hpq_yx : (yf.val < xf.val) → ((yf.val < uf.val ∧ uf.val < xf.val) ↔ (yf.val < vf.val ∧ vf.val < xf.val)) := by
    intro hyx'
    dsimp [xf, yf, uf, vf] at hyx' ⊢
    rcases Nat.lt_or_gt_of_ne huv with huv' | hvu'
    · rcases hsep.2.2.1 hyx' huv' with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> (constructor <;> intro hh <;> omega)
    · rcases hsep.2.2.2 hyx' hvu' with ⟨_, _⟩ | ⟨_, _⟩ <;> (constructor <;> intro hh <;> omega)
  have hpq_uv : (uf.val < vf.val) → ((uf.val < xf.val ∧ xf.val < vf.val) ↔ (uf.val < yf.val ∧ yf.val < vf.val)) := by
    intro huv'
    dsimp [xf, yf, uf, vf] at huv' ⊢
    rcases Nat.lt_or_gt_of_ne hxy with hxy' | hyx'
    · rcases hsep.1 hxy' huv' with ⟨_, _, h3, h4⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (constructor <;> intro hh <;> omega)
    · rcases hsep.2.2.1 hyx' huv' with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> (constructor <;> intro hh <;> omega)
  have hpq_vu : (vf.val < uf.val) → ((vf.val < xf.val ∧ xf.val < uf.val) ↔ (vf.val < yf.val ∧ yf.val < uf.val)) := by
    intro hvu'
    dsimp [xf, yf, uf, vf] at hvu' ⊢
    rcases Nat.lt_or_gt_of_ne hxy with hxy' | hyx'
    · rcases hsep.2.1 hxy' hvu' with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> (constructor <;> intro hh <;> omega)
    · rcases hsep.2.2.2 hyx' hvu' with ⟨_, _⟩ | ⟨_, _⟩ <;> (constructor <;> intro hh <;> omega)
  have hbet_xy_f :
      (xf < yf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → ¬ (xf < Equiv.swap uf vf (σ t) ∧ Equiv.swap uf vf (σ t) < yf)) ↔
      (xf < yf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → ¬ (xf < σ t ∧ σ t < yf)) :=
    ⟨fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => by rw [← hmem_swap xf yf uf vf (hpq_xy h) (σ t)]; exact hb_ t ht1 ht2⟩,
     fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => by rw [hmem_swap xf yf uf vf (hpq_xy h) (σ t)]; exact hb_ t ht1 ht2⟩⟩
  have hbet_xy_b :
      (yf < xf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → yf < Equiv.swap uf vf (σ t) ∧ Equiv.swap uf vf (σ t) < xf) ↔
      (yf < xf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → yf < σ t ∧ σ t < xf) :=
    ⟨fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => (hmem_swap yf xf uf vf (hpq_yx h) (σ t)).mp (hb_ t ht1 ht2)⟩,
     fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => (hmem_swap yf xf uf vf (hpq_yx h) (σ t)).mpr (hb_ t ht1 ht2)⟩⟩
  have hbet_uv_f :
      (uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < vf)) ↔
      (uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < σ t ∧ σ t < vf)) :=
    ⟨fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => by rw [← hmem_swap uf vf xf yf (hpq_uv h) (σ t)]; exact hb_ t ht1 ht2⟩,
     fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => by rw [hmem_swap uf vf xf yf (hpq_uv h) (σ t)]; exact hb_ t ht1 ht2⟩⟩
  have hbet_uv_b :
      (vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < uf) ↔
      (vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < σ t ∧ σ t < uf) :=
    ⟨fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => (hmem_swap vf uf xf yf (hpq_vu h) (σ t)).mp (hb_ t ht1 ht2)⟩,
     fun ⟨h, hb_⟩ => ⟨h, fun t ht1 ht2 => (hmem_swap vf uf xf yf (hpq_vu h) (σ t)).mpr (hb_ t ht1 ht2)⟩⟩
  simp only [actLetter, hx, hy, hu, hv, ↓reduceDIte]
  change (Option.bind (if (σ.symm xf).val < k ∧ k ≤ (σ.symm yf).val then if xf < yf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → ¬ (xf < σ t ∧ σ t < yf) then some (Equiv.swap xf yf * σ, e) else if yf < xf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → yf < σ t ∧ σ t < xf then some (Equiv.swap xf yf * σ, fun t => e t + if σ.symm xf ≤ t ∧ t < σ.symm yf then 1 else 0) else none else none) (actLetter k (u, v))) = (Option.bind (if (σ.symm uf).val < k ∧ k ≤ (σ.symm vf).val then if uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < σ t ∧ σ t < vf) then some (Equiv.swap uf vf * σ, e) else if vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < σ t ∧ σ t < uf then some (Equiv.swap uf vf * σ, fun t => e t + if σ.symm uf ≤ t ∧ t < σ.symm vf then 1 else 0) else none else none) (actLetter k (x, y)))
  by_cases h1 : (σ.symm xf).val < k ∧ k ≤ (σ.symm yf).val
  · by_cases h2 : (σ.symm uf).val < k ∧ k ≤ (σ.symm vf).val
    · have pl1 := hpos_l hxu'.symm hyu'.symm
      have pl2 := hpos_l hxv'.symm hyv'.symm
      have pr1 := hpos_r hxu' hxv'
      have pr2 := hpos_r hyu' hyv'
      have hmul_eq : Equiv.swap uf vf * (Equiv.swap xf yf * σ) = Equiv.swap xf yf * (Equiv.swap uf vf * σ) := by
        rw [← mul_assoc, ← mul_assoc, hswap_comm]
      rw [if_pos h1, if_pos h2]
      by_cases hxf : xf < yf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → ¬ (xf < σ t ∧ σ t < yf)
      · have hxf' := hbet_xy_f.mpr hxf
        rw [if_pos hxf]
        by_cases huf : uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < σ t ∧ σ t < vf)
        · have huf' := hbet_uv_f.mpr huf
          rw [if_pos huf]
          simp only [Option.bind_some, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply]
          rw [if_pos huf', if_pos hxf', hmul_eq]
        · have huf' : ¬ (uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < vf)) := fun h => huf (hbet_uv_f.mp h)
          rw [if_neg huf]
          by_cases hub : vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < σ t ∧ σ t < uf
          · have hub' := hbet_uv_b.mpr hub
            rw [if_pos hub]
            simp only [Option.bind_some, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply]
            rw [if_neg huf', if_pos hub', if_pos hxf', hmul_eq]
          · have hub' : ¬ (vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < uf) := fun h => hub (hbet_uv_b.mp h)
            rw [if_neg hub]
            simp only [Option.bind_some, Option.bind_none, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply, huf', hub']
      · have hxf' : ¬ (xf < yf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → ¬ (xf < Equiv.swap uf vf (σ t) ∧ Equiv.swap uf vf (σ t) < yf)) := fun h => hxf (hbet_xy_f.mp h)
        rw [if_neg hxf]
        by_cases hxb : yf < xf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → yf < σ t ∧ σ t < xf
        · have hxb' := hbet_xy_b.mpr hxb
          rw [if_pos hxb]
          by_cases huf : uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < σ t ∧ σ t < vf)
          · have huf' := hbet_uv_f.mpr huf
            rw [if_pos huf]
            simp only [Option.bind_some, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply]
            rw [if_pos huf', if_neg hxf', if_pos hxb', hmul_eq]
          · have huf' : ¬ (uf < vf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → ¬ (uf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < vf)) := fun h => huf (hbet_uv_f.mp h)
            rw [if_neg huf]
            by_cases hub : vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < σ t ∧ σ t < uf
            · have hub' := hbet_uv_b.mpr hub
              rw [if_pos hub]
              simp only [Option.bind_some, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply]
              rw [if_neg huf', if_pos hub', if_neg hxf', if_pos hxb', hmul_eq]
              first | rfl | exact congrArg some (Prod.ext rfl (funext fun t => by dsimp; omega))
            · have hub' : ¬ (vf < uf ∧ ∀ t : Fin n, σ.symm uf < t → t < σ.symm vf → vf < Equiv.swap xf yf (σ t) ∧ Equiv.swap xf yf (σ t) < uf) := fun h => hub (hbet_uv_b.mp h)
              rw [if_neg hub]
              simp only [Option.bind_some, Option.bind_none, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply, huf', hub']
        · have hxb' : ¬ (yf < xf ∧ ∀ t : Fin n, σ.symm xf < t → t < σ.symm yf → yf < Equiv.swap uf vf (σ t) ∧ Equiv.swap uf vf (σ t) < xf) := fun h => hxb (hbet_xy_b.mp h)
          rw [if_neg hxb]; simp only [Option.bind_none]
          split_ifs <;> simp only [Option.bind_some, Option.bind_none, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pr1, pr2, h1, h2, and_self, ↓reduceIte, Equiv.Perm.mul_apply, hxf', hxb']
    · have pl1 := hpos_l hxu'.symm hyu'.symm
      have pl2 := hpos_l hxv'.symm hyv'.symm
      split_ifs <;> simp only [Option.bind_some, Option.bind_none, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨u, hu⟩ : Fin n) = uf from rfl, show (⟨v, hv⟩ : Fin n) = vf from rfl, pl1, pl2, h2, ↓reduceIte]
  · have pr1 := hpos_r hxu' hxv'
    have pr2 := hpos_r hyu' hyv'
    split_ifs <;> simp only [Option.bind_some, Option.bind_none, actLetter, hx, hy, hu, hv, ↓reduceDIte, show (⟨x, hx⟩ : Fin n) = xf from rfl, show (⟨y, hy⟩ : Fin n) = yf from rfl, pr1, pr2, h1, ↓reduceIte]

private lemma prop64_all {n : ℕ} (hn : 4 ≤ n) (a b c d : ℕ) (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < n) :
    (Equivalent n (some [(d, c), (a, b)]) (some [(a, b), (d, c)]) ∧
     GeneratedC2 n (some [(d, c), (a, b)]) (some [(a, b), (d, c)])) ∧
    (Equivalent n (some [(d, a), (c, b)]) (some [(c, b), (d, a)]) ∧
     GeneratedC2 n (some [(d, a), (c, b)]) (some [(c, b), (d, a)])) ∧
    (Equivalent n (some [(d, a), (b, c)]) (some [(b, c), (d, a)]) ∧
     GeneratedC2 n (some [(d, a), (b, c)]) (some [(b, c), (d, a)])) ∧
    (Equivalent n (some [(c, d), (b, a)]) (some [(b, a), (c, d)]) ∧
     GeneratedC2 n (some [(c, d), (b, a)]) (some [(b, a), (c, d)])) ∧
    (Equivalent n (some [(a, b), (c, d)]) (some [(c, d), (a, b)]) ∧
     GeneratedC2 n (some [(a, b), (c, d)]) (some [(c, d), (a, b)])) ∧
    (Equivalent n (some [(a, d), (b, c)]) (some [(b, c), (a, d)]) ∧
     GeneratedC2 n (some [(a, d), (b, c)]) (some [(b, c), (a, d)])) := by
  have hemb_mono : StrictMonoOn (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d) (Set.Iio 4) := by
    intro i hi j hj hij; simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega
  have hemb_lt : ∀ i < 4, (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) < n := by
    intro i hi; interval_cases i <;> simp <;> omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact prop64_equiv a b d c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,3),(1,2)]) (r := some [(1,2),(0,3)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 3 false false _ hemb_mono hemb_lt
    simpa [transform] using h
  · exact prop64_equiv c b d a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,3),(1,2)]) (r := some [(1,2),(0,3)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false _ hemb_mono hemb_lt
    exact GeneratedC2.symm (by simpa [transform] using h)
  · exact prop64_equiv b c d a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,1),(2,3)]) (r := some [(2,3),(0,1)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false _ hemb_mono hemb_lt
    exact GeneratedC2.symm (by simpa [transform] using h)
  · exact prop64_equiv b a c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,3),(1,2)]) (r := some [(1,2),(0,3)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false _ hemb_mono hemb_lt
    exact GeneratedC2.symm (by simpa [transform] using h)
  · exact prop64_equiv c d a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,1),(2,3)]) (r := some [(2,3),(0,1)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false _ hemb_mono hemb_lt
    simpa [transform] using h
  · exact prop64_equiv b c a d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := GeneratedC2.relation (n := n) (m := 4) (l := [(0,3),(1,2)]) (r := some [(1,2),(0,3)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false _ hemb_mono hemb_lt
    simpa [transform] using h

/-! ### Part 5: Soundness and full completeness for n = 2 -/

private lemma genC2_sound_2 {u v : Operator} (h : GeneratedC2 2 u v) : Equivalent 2 u v := by
  induction h with
  | refl w => exact equiv_refl w
  | symm _ ih => exact equiv_symm ih
  | trans _ _ ih1 ih2 => exact equiv_trans ih1 ih2
  | context b a _ _ _ ih => exact equiv_context b a ih
  | @relation m l r hr sh hor ver embed hmono hlt =>
    have hm : m < 3 := by
      by_contra hge
      have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < m)) (Set.mem_Iio.2 (by omega : 1 < m)) (by omega)
      have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < m)) (Set.mem_Iio.2 (by omega : 2 < m)) (by omega)
      have h2 := hlt 2 (by omega); omega
    cases hr with
    | short hmem =>
      simp only [shortRelationsC2, shortRelations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h|h|h|h|h|h|h|h|h) | (h|h)
      all_goals try (cases h; omega)
      cases h
      have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 2)) (Set.mem_Iio.2 (by omega : 1 < 2)) (by omega)
      have h1 := hlt 1 (by omega)
      have he0 : embed 0 = 0 := by omega
      have he1 : embed 1 = 1 := by omega
      have hmod : sh % 2 = 0 ∨ sh % 2 = 1 := by omega
      rw [equiv_iff_zero_exp]
      intro k hk1 hk2 σ
      have hk : k = 1 := by omega
      subst hk
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
        have h01 : σ 0 ≠ σ 1 := fun he => by have := σ.injective he; omega
        have h10 : ∀ τ : Equiv.Perm (Fin 2), σ 0 = τ 0 → σ 1 = τ 1 → σ = τ :=
          fun τ a b => Equiv.ext fun i => by fin_cases i <;> assumption
        generalize ha : σ 0 = a at h01 h10; generalize hb : σ 1 = b at h01 h10
        fin_cases a <;> fin_cases b
        · exact absurd rfl h01
        · left; exact h10 1 rfl rfl
        · right; exact h10 (Equiv.swap 0 1) rfl rfl
        · exact absurd rfl h01
      rcases hmod with hs0 | hs1
      · have m0 : (0 + sh) % 2 = 0 := by omega
        have m1 : (1 + sh) % 2 = 1 := by omega
        cases hor <;> cases ver <;> rcases hσ with rfl | rfl <;>
          simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
          decide
      · have m0 : (0 + sh) % 2 = 1 := by omega
        have m1 : (1 + sh) % 2 = 0 := by omega
        cases hor <;> cases ver <;> rcases hσ with rfl | rfl <;>
          simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
          decide
    | longZero _ => omega
    | longNonzero _ => omega

private def alt2 (p : ℕ) (s : Bool) : Word :=
  (List.range p).map (fun i => if (i % 2 == 1) == s then (0, 1) else (1, 0))

private lemma alt2_valid (p : ℕ) (s : Bool) : (alt2 p s).Valid 2 := by
  intro g hg
  simp only [alt2, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨_, _, rfl⟩; split_ifs <;> decide

private lemma alt2_succ (p : ℕ) (s : Bool) :
    alt2 (p + 1) s = (if s then (1, 0) else (0, 1)) :: alt2 p (!s) := by
  simp only [alt2, List.range_succ_eq_map, List.map_cons, List.map_map]
  cases s <;> simp only [Function.comp_def, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    beq_iff_eq, List.cons.injEq]
  · refine ⟨by decide, List.map_congr_left fun i _ => ?_⟩
    by_cases hi : i % 2 = 0
    · have h1 : i.succ % 2 = 1 := by omega
      simp [hi, h1]
    · have h0 : i % 2 = 1 := by omega
      have h1 : i.succ % 2 = 0 := by omega
      simp [h0, h1]
  · refine ⟨by decide, List.map_congr_left fun i _ => ?_⟩
    by_cases hi : i % 2 = 0
    · have h1 : i.succ % 2 = 1 := by omega
      simp [hi, h1]
    · have h0 : i % 2 = 1 := by omega
      have h1 : i.succ % 2 = 0 := by omega
      simp [h0, h1]

private lemma gen2_01_01 : GeneratedC2 2 (some [(0, 1), (0, 1)]) none := by
  have := GeneratedC2.relation (n := 2) (m := 2) (l := [(0,1),(0,1)]) (r := none)
    (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false id
    (fun _ _ _ _ h => h) (fun _ h => h)
  simpa [transform] using this

private lemma gen2_10_10 : GeneratedC2 2 (some [(1, 0), (1, 0)]) none := by
  have := GeneratedC2.relation (n := 2) (m := 2) (l := [(0,1),(0,1)]) (r := none)
    (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false id
    (fun _ _ _ _ h => h) (fun _ h => h)
  simpa [transform] using this

private lemma reduce2_exists (w : Word) (hw : w.Valid 2) :
    GeneratedC2 2 (some w) none ∨ ∃ p s, w = alt2 p s := by
  induction w with
  | nil => right; exact ⟨0, false, rfl⟩
  | cons g rest ih =>
    have hg := hw g (List.mem_cons_self ..)
    have hrest : Word.Valid 2 rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hgc : g = (0, 1) ∨ g = (1, 0) := by
      rcases g with ⟨x, y⟩; rcases hg with ⟨hx, hy, hxy⟩
      interval_cases x <;> interval_cases y <;> simp_all
    rcases ih hrest with hz | ⟨p, s, rfl⟩
    · left
      have := GeneratedC2.context [g] [] (fun x hx => by simp at hx; rwa [hx]) (by simp [Word.Valid]) hz
      simpa [inContext] using this
    · cases p with
      | zero =>
        right
        rcases hgc with rfl | rfl
        · exact ⟨1, false, by simp [alt2]⟩
        · exact ⟨1, true, by simp [alt2]⟩
      | succ p =>
        rw [alt2_succ]
        rcases hgc with rfl | rfl <;> cases s
        · left
          have := GeneratedC2.context [] (alt2 p true) (by simp [Word.Valid]) (alt2_valid p true) gen2_01_01
          simpa [inContext] using this
        · right; exact ⟨p + 2, false, by rw [alt2_succ, alt2_succ]; rfl⟩
        · right; exact ⟨p + 2, true, by rw [alt2_succ, alt2_succ]; rfl⟩
        · left
          have := GeneratedC2.context [] (alt2 p false) (by simp [Word.Valid]) (alt2_valid p false) gen2_10_10
          simpa [inContext] using this

private lemma act_01_2 (e : Fin 2 → ℕ) :
    actLetter 1 (0, 1) (1, e) = some (Equiv.swap 0 1, e) ∧
    actLetter 1 (0, 1) (Equiv.swap 0 1, e) = none := by
  constructor
  · rw [actLetter_add_exp]; have h : actLetter 1 (0, 1) (1, (0 : Fin 2 → ℕ)) = some (Equiv.swap 0 1, 0) := by decide
    rw [h]; simp
  · rw [actLetter_add_exp]; have h : actLetter 1 (0, 1) (Equiv.swap 0 1, (0 : Fin 2 → ℕ)) = none := by decide
    rw [h]; simp

private lemma act_10_2 (e : Fin 2 → ℕ) :
    actLetter 1 (1, 0) (Equiv.swap 0 1, e) = some (1, fun t => e t + if t = 0 then 1 else 0) ∧
    actLetter 1 (1, 0) (1, e) = none := by
  constructor
  · rw [actLetter_add_exp]; have h : actLetter 1 (1, 0) (Equiv.swap 0 1, (0 : Fin 2 → ℕ)) = some (1, fun t => if t = 0 then 1 else 0) := by decide
    rw [h]; simp
  · rw [actLetter_add_exp]; have h : actLetter 1 (1, 0) (1, (0 : Fin 2 → ℕ)) = none := by decide
    rw [h]; simp

private def alt2End (p : ℕ) (s : Bool) : Equiv.Perm (Fin 2) :=
  if p % 2 == 0 then 1 else Equiv.swap 0 1

private lemma act_alt2_spec (p : ℕ) (s : Bool) :
    ∀ σ : Equiv.Perm (Fin 2),
      if p = 0 then act 1 (some (alt2 p s)) (σ, 0) = some (σ, 0)
      else
        let want := if (p % 2 == 0) == s then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1
        let finP := if s then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1
        let finExp := if s then (p + 1) / 2 else p / 2
        (act 1 (some (alt2 p s)) (want, 0) = some (finP, fun t => if t = 0 then finExp else 0)) ∧
        (act 1 (some (alt2 p s)) (Equiv.swap 0 1 * want, 0) = none) := by
  induction p generalizing s with
  | zero => intro σ; simp [alt2, act]
  | succ p ih =>
    intro σ
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases p with
    | zero =>
      cases s
      · simp only [alt2, List.range_one, List.map_cons, List.map_nil, act, List.foldr_cons, List.foldr_nil,
          Option.bind_some]
        constructor
        · exact (act_01_2 0).1.trans (congrArg some (Prod.ext rfl (funext fun t => by simp)))
        · exact (act_01_2 0).2
      · simp only [alt2, List.range_one, List.map_cons, List.map_nil, act, List.foldr_cons, List.foldr_nil,
          Option.bind_some]
        constructor
        · exact (act_10_2 0).1.trans (congrArg some (Prod.ext rfl (funext fun t => by simp)))
        · exact (act_10_2 0).2
    | succ q =>
      have ih' := ih (!s) 1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih'
      rcases ih' with ⟨ih1, ih2⟩
      have hhead : alt2 (q + 2) s = (if s then (1, 0) else (0, 1)) :: alt2 (q + 1) (!s) := alt2_succ (q + 1) s
      rw [hhead]
      have hpar : (((q + 2) % 2 == 0) == s) = (((q + 1) % 2 == 0) == !s) := by
        by_cases hq : q % 2 = 0
        · have h1 : (q + 1) % 2 = 1 := by omega
          have h2 : (q + 2) % 2 = 0 := by omega
          cases s <;> simp [h1, h2]
        · have h1 : (q + 1) % 2 = 0 := by omega
          have h2 : (q + 2) % 2 = 1 := by omega
          cases s <;> simp [h1, h2]
      have heq_f : ∀ (g : ℕ × ℕ) (τ : Equiv.Perm (Fin 2)),
          act 1 (some (g :: alt2 (q + 1) (!s))) (τ, 0) = (act 1 (some (alt2 (q + 1) (!s))) (τ, 0)).bind (actLetter 1 g) :=
        fun _ _ => rfl
      rw [heq_f, heq_f, hpar, ih1, ih2]
      cases s <;> simp only [Option.bind_some, Option.bind_none, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true]
      · rw [(act_01_2 _).1]
        refine ⟨congrArg some (Prod.ext rfl (funext fun t => by by_cases ht : t = 0 <;> simp [ht] <;> omega)), trivial⟩
      · rw [(act_10_2 _).1]
        refine ⟨congrArg some (Prod.ext rfl (funext fun t => by by_cases ht : t = 0 <;> simp [ht] <;> omega)), trivial⟩

private lemma alt2_inj {p1 p2 : ℕ} {s1 s2 : Bool}
    (h : Equivalent 2 (some (alt2 p1 s1)) (some (alt2 p2 s2))) :
    alt2 p1 s1 = alt2 p2 s2 := by
  have h1 := h 1 (by omega) (by omega) (1, 0)
  have h2 := h 1 (by omega) (by omega) (Equiv.swap 0 1, 0)
  cases p1 with
  | zero =>
    cases p2 with
    | zero => simp [alt2]
    | succ p2 =>
      have s2_ := act_alt2_spec (p2 + 1) s2 1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at s2_
      change some (1, 0) = act 1 (some (alt2 (p2 + 1) s2)) (1, 0) at h1
      change some (Equiv.swap 0 1, 0) = act 1 (some (alt2 (p2 + 1) s2)) (Equiv.swap 0 1, 0) at h2
      by_cases hw : ((p2 + 1) % 2 == 0) == s2
      · simp [hw] at s2_; rw [s2_.2] at h2; cases h2
      · simp [hw] at s2_; rw [s2_.2] at h1; cases h1
  | succ p1 =>
    cases p2 with
    | zero =>
      have s1_ := act_alt2_spec (p1 + 1) s1 1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at s1_
      change act 1 (some (alt2 (p1 + 1) s1)) (1, 0) = some (1, 0) at h1
      change act 1 (some (alt2 (p1 + 1) s1)) (Equiv.swap 0 1, 0) = some (Equiv.swap 0 1, 0) at h2
      by_cases hw : ((p1 + 1) % 2 == 0) == s1
      · simp [hw] at s1_; rw [s1_.2] at h2; cases h2
      · simp [hw] at s1_; rw [s1_.2] at h1; cases h1
    | succ p2 =>
      have s1_ := act_alt2_spec (p1 + 1) s1 1
      have s2_ := act_alt2_spec (p2 + 1) s2 1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at s1_ s2_
      have hne_sw : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
      have hsw_sq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := by decide
      have hw_eq : (((p1 + 1) % 2 == 0) == s1) = (((p2 + 1) % 2 == 0) == s2) := by
        by_contra hne
        cases hw1 : ((p1 + 1) % 2 == 0) == s1 <;> cases hw2 : ((p2 + 1) % 2 == 0) == s2 <;> simp_all
      rw [hw_eq] at s1_
      have hres : act 1 (some (alt2 (p1 + 1) s1)) (if ((p2 + 1) % 2 == 0) == s2 then 1 else Equiv.swap 0 1, 0) =
                  act 1 (some (alt2 (p2 + 1) s2)) (if ((p2 + 1) % 2 == 0) == s2 then 1 else Equiv.swap 0 1, 0) :=
        h 1 (by omega) (by omega) _
      rw [s1_.1, s2_.1] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      have hs_eq : s1 = s2 := by
        cases s1 <;> cases s2 <;> simp_all
      subst hs_eq
      have he0 := congrFun hres.2 0
      have hp_eq : p1 = p2 := by cases s1 <;> simp_all <;> omega
      rw [hp_eq]

private lemma complete_2 (u v : Operator) (hu : u.Valid 2) (hv : v.Valid 2) :
    Equivalent 2 u v ↔ GeneratedC2 2 u v := by
  constructor
  · intro heq
    have hnone_nz : ∀ p s, ¬ Equivalent 2 (some (alt2 p s)) none := by
      intro p s hh
      cases p with
      | zero => have := hh 1 (by omega) (by omega) (1, 0); simp [alt2, act] at this
      | succ p =>
        have sp := act_alt2_spec (p + 1) s 1
        simp only [Nat.succ_ne_zero, ↓reduceIte] at sp
        have := hh 1 (by omega) (by omega) (if ((p + 1) % 2 == 0) == s then 1 else Equiv.swap 0 1, 0)
        rw [sp.1, act_none_eq] at this; cases this
    cases u with
    | none =>
      cases v with
      | none => exact GeneratedC2.refl none
      | some wv =>
        rcases reduce2_exists wv hv with hz | ⟨p, s, rfl⟩
        · exact GeneratedC2.symm hz
        · exact absurd (equiv_symm heq) (hnone_nz p s)
    | some wu =>
      rcases reduce2_exists wu hu with hzu | ⟨pu, su, rfl⟩
      · cases v with
        | none => exact hzu
        | some wv =>
          rcases reduce2_exists wv hv with hzv | ⟨pv, sv, rfl⟩
          · exact GeneratedC2.trans hzu (GeneratedC2.symm hzv)
          · exfalso; exact hnone_nz pv sv (equiv_trans (equiv_symm heq) (genC2_sound_2 hzu))
      · cases v with
        | none => exact absurd heq (hnone_nz pu su)
        | some wv =>
          rcases reduce2_exists wv hv with hzv | ⟨pv, sv, rfl⟩
          · exfalso; exact hnone_nz pu su (equiv_trans heq (genC2_sound_2 hzv))
          · rw [alt2_inj heq]; exact GeneratedC2.refl _
  · exact genC2_sound_2

/-! ### Part 6: Soundness and full completeness for n = 3 -/

private abbrev T3 := Fin 3 × Fin 3 × Fin 3
private abbrev St3 := Fin 3 × Fin 3 × Fin 3 × ℕ × ℕ

private def get3 (p : T3) (i : Fin 3) : Fin 3 :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

private def pos3 (p : T3) (x : Fin 3) : Fin 3 :=
  if p.1 = x then 0 else if p.2.1 = x then 1 else 2

private def set3 (p : T3) (i x : Fin 3) : T3 :=
  if i = 0 then (x, p.2.1, p.2.2)
  else if i = 1 then (p.1, x, p.2.2)
  else (p.1, p.2.1, x)

private def evalL3 (k : ℕ) (g : ℕ × ℕ) (p : T3) : Option St3 :=
  if ha : g.1 < 3 then
    if hb : g.2 < 3 then
      let a : Fin 3 := ⟨g.1, ha⟩
      let b : Fin 3 := ⟨g.2, hb⟩
      let i := pos3 p a
      let j := pos3 p b
      let nxt := set3 (set3 p i b) j a
      if i.val < k ∧ k ≤ j.val then
        if a < b ∧ (∀ t : Fin 3, i < t → t < j → ¬ (a < get3 p t ∧ get3 p t < b)) then
          some (nxt.1, nxt.2.1, nxt.2.2, 0, 0)
        else if b < a ∧ (∀ t : Fin 3, i < t → t < j → b < get3 p t ∧ get3 p t < a) then
          some (nxt.1, nxt.2.1, nxt.2.2,
            if i.val ≤ 0 ∧ 0 < j.val then 1 else 0,
            if i.val ≤ 1 ∧ 1 < j.val then 1 else 0)
        else none
      else none
    else none
  else none

private def eval3 (k : ℕ) (w : Word) (p : T3) : Option St3 :=
  w.foldr (fun g acc => acc.bind (fun s =>
    (evalL3 k g (s.1, s.2.1, s.2.2.1)).map (fun r =>
      (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2))))
    (some (p.1, p.2.1, p.2.2, 0, 0))

private def eval3O (k : ℕ) (u : Operator) (p : T3) : Option St3 :=
  match u with
  | none => none
  | some w => eval3 k w p

private def toTriple (σ : Equiv.Perm (Fin 3)) : T3 := (σ 0, σ 1, σ 2)
private def toSt3 (s : State 3) : St3 := (s.1 0, s.1 1, s.1 2, s.2 0, s.2 1)

private def p012 : Equiv.Perm (Fin 3) := 1
private def p021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def p102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def p120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def p201 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
private def p210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma perm3_eq_six (σ : Equiv.Perm (Fin 3)) :
    σ = p012 ∨ σ = p021 ∨ σ = p102 ∨ σ = p120 ∨ σ = p201 ∨ σ = p210 := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have hext : ∀ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ :=
    fun τ a b c => Equiv.ext fun i => by fin_cases i <;> assumption
  generalize ha : σ 0 = a at h01 h02 hext
  generalize hb : σ 1 = b at h01 h12 hext
  generalize hc : σ 2 = c at h02 h12 hext
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
    | (left; exact hext p012 rfl rfl rfl)
    | (right; left; exact hext p021 rfl rfl rfl)
    | (right; right; left; exact hext p102 rfl rfl rfl)
    | (right; right; right; left; exact hext p120 rfl rfl rfl)
    | (right; right; right; right; left; exact hext p201 rfl rfl rfl)
    | (right; right; right; right; right; exact hext p210 rfl rfl rfl)

private def perms3 : List T3 :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

private lemma toTriple_mem_perms3 (σ : Equiv.Perm (Fin 3)) : toTriple σ ∈ perms3 := by
  rcases perm3_eq_six σ with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma exists_perm3 (p : T3) (hp : p ∈ perms3) : ∃ σ : Equiv.Perm (Fin 3), toTriple σ = p := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨p012, by decide⟩
  · exact ⟨p021, by decide⟩
  · exact ⟨p102, by decide⟩
  · exact ⟨p120, by decide⟩
  · exact ⟨p201, by decide⟩
  · exact ⟨p210, by decide⟩

private lemma toSt3_inj {s1 s2 : State 3} (he1 : s1.2 2 = s2.2 2) (h : toSt3 s1 = toSt3 s2) :
    s1 = s2 := by
  rcases s1 with ⟨σ1, e1⟩; rcases s2 with ⟨σ2, e2⟩
  simp only [toSt3, Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, he0, he1'⟩
  refine Prod.ext (Equiv.ext fun i => by fin_cases i <;> assumption)
    (funext fun i => by fin_cases i <;> assumption)

private lemma actLetter_exp2 (k : ℕ) (g : ℕ × ℕ) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℕ)
    (s : State 3) (h : actLetter k g (σ, e) = some s) : s.2 2 = e 2 := by
  simp only [actLetter] at h
  split_ifs at h with ha hb h1 h2 h3
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; simp; omega

private lemma act_exp2 (k : ℕ) (w : Word) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℕ)
    (s : State 3) (h : act k (some w) (σ, e) = some s) : s.2 2 = e 2 := by
  induction w generalizing s with
  | nil => simp [act] at h; subst h; rfl
  | cons g w ih =>
    simp only [act, List.foldr_cons] at h
    cases hw : w.foldr (fun letter value => value.bind (actLetter k letter)) (some (σ, e)) with
    | none => simp [hw] at h
    | some s1 =>
      rcases s1 with ⟨τ, f⟩
      simp only [hw, Option.bind_some] at h
      exact (actLetter_exp2 k g τ f s h).trans (ih (τ, f) hw)

private lemma get3_toTriple (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : get3 (toTriple σ) i = σ i := by
  fin_cases i <;> rfl

private lemma pos3_toTriple (σ : Equiv.Perm (Fin 3)) (x : Fin 3) : pos3 (toTriple σ) x = σ.symm x := by
  have h1 : σ 0 = x → σ.symm x = 0 := fun h => by rw [← h, σ.symm_apply_apply]
  have h2 : σ 1 = x → σ.symm x = 1 := fun h => by rw [← h, σ.symm_apply_apply]
  have h3 : σ 0 ≠ x → σ 1 ≠ x → σ.symm x = 2 := fun ha hb => by
    have := σ.apply_symm_apply x
    generalize σ.symm x = i at this ⊢; fin_cases i <;> simp_all
  simp only [pos3, toTriple]
  by_cases ha : σ 0 = x
  · change (if σ 0 = x then 0 else _) = _; rw [if_pos ha]; exact (h1 ha).symm
  · change (if σ 0 = x then 0 else _) = _; rw [if_neg ha]
    by_cases hb : σ 1 = x
    · change (if σ 1 = x then 1 else 2) = _; rw [if_pos hb]; exact (h2 hb).symm
    · change (if σ 1 = x then 1 else 2) = _; rw [if_neg hb]; exact (h3 ha hb).symm

private lemma set3_swap_toTriple (σ : Equiv.Perm (Fin 3)) (a b : Fin 3) (hab : a ≠ b) :
    set3 (set3 (toTriple σ) (σ.symm a) b) (σ.symm b) a = toTriple (Equiv.swap a b * σ) := by
  have hi : ∀ t : Fin 3, get3 (set3 (set3 (toTriple σ) (σ.symm a) b) (σ.symm b) a) t = Equiv.swap a b (σ t) := by
    intro t
    have hge : ∀ (p : T3) (i x j : Fin 3), get3 (set3 p i x) j = if j = i then x else get3 p j := by
      intro p i x j; fin_cases i <;> fin_cases j <;> simp [set3, get3]
    rw [hge, hge, get3_toTriple]
    by_cases htb : t = σ.symm b
    · subst htb; simp [Equiv.apply_symm_apply]
    · by_cases hta : t = σ.symm a
      · subst hta; simp [htb, Equiv.apply_symm_apply]
      · simp only [htb, hta, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · intro h; exact hta (by rw [← h, σ.symm_apply_apply])
        · intro h; exact htb (by rw [← h, σ.symm_apply_apply])
  have e0 := hi 0; have e1 := hi 1; have e2 := hi 2
  simp only [get3] at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

private lemma actLetter_toSt3 (k : ℕ) (g : ℕ × ℕ) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℕ) :
    (actLetter k g (σ, e)).map toSt3 =
    (evalL3 k g (toTriple σ)).map (fun r => (r.1, r.2.1, r.2.2.1, e 0 + r.2.2.2.1, e 1 + r.2.2.2.2)) := by
  simp only [actLetter, evalL3]
  by_cases ha : g.1 < 3
  · by_cases hb : g.2 < 3
    · simp only [ha, hb, ↓reduceDIte, pos3_toTriple, get3_toTriple]
      by_cases hij : (σ.symm ⟨g.1, ha⟩).val < k ∧ k ≤ (σ.symm ⟨g.2, hb⟩).val
      · have hab : (⟨g.1, ha⟩ : Fin 3) ≠ ⟨g.2, hb⟩ := fun he => by
          rw [he] at hij; omega
        rw [set3_swap_toTriple σ ⟨g.1, ha⟩ ⟨g.2, hb⟩ hab]
        simp only [hij, and_self, ↓reduceIte]
        have hle0 : (σ.symm ⟨g.1, ha⟩ ≤ 0) ↔ (σ.symm ⟨g.1, ha⟩).val ≤ 0 := Iff.rfl
        have hlt0 : (0 < σ.symm ⟨g.2, hb⟩) ↔ 0 < (σ.symm ⟨g.2, hb⟩).val := Iff.rfl
        have hle1 : (σ.symm ⟨g.1, ha⟩ ≤ 1) ↔ (σ.symm ⟨g.1, ha⟩).val ≤ 1 := Iff.rfl
        have hlt1 : (1 < σ.symm ⟨g.2, hb⟩) ↔ 1 < (σ.symm ⟨g.2, hb⟩).val := Iff.rfl
        split_ifs <;> simp_all [toSt3, toTriple, hle0, hlt0, hle1, hlt1]
      · simp only [hij, ↓reduceIte, Option.map_none]
    · simp [ha, hb]
  · simp [ha]

private lemma act_toSt3 (k : ℕ) (w : Word) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℕ) :
    (act k (some w) (σ, e)).map toSt3 =
    (eval3 k w (toTriple σ)).map (fun r => (r.1, r.2.1, r.2.2.1, e 0 + r.2.2.2.1, e 1 + r.2.2.2.2)) := by
  induction w with
  | nil => simp [act, eval3, toSt3, toTriple]
  | cons g w ih =>
    simp only [act, eval3, List.foldr_cons] at ih ⊢
    cases hw : w.foldr (fun letter value => value.bind (actLetter k letter)) (some (σ, e)) with
    | none =>
      rw [hw, Option.map_none] at ih
      cases hev : w.foldr (fun g acc => acc.bind (fun s =>
          (evalL3 k g (s.1, s.2.1, s.2.2.1)).map (fun r =>
            (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2))))
          (some ((toTriple σ).1, (toTriple σ).2.1, (toTriple σ).2.2, 0, 0)) with
      | none => simp
      | some r => rw [hev] at ih; simp at ih
    | some s1 =>
      rcases s1 with ⟨τ, f⟩
      rw [hw, Option.map_some] at ih
      cases hev : w.foldr (fun g acc => acc.bind (fun s =>
          (evalL3 k g (s.1, s.2.1, s.2.2.1)).map (fun r =>
            (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2))))
          (some ((toTriple σ).1, (toTriple σ).2.1, (toTriple σ).2.2, 0, 0)) with
      | none => rw [hev] at ih; simp at ih
      | some r1 =>
        rw [hev, Option.map_some, Option.some.injEq] at ih
        rcases r1 with ⟨a1, a2, a3, d0, d1⟩
        simp only [toSt3, Prod.mk.injEq] at ih
        rcases ih with ⟨h1, h2, h3, h4, h5⟩
        have htr : toTriple τ = (a1, a2, a3) := Prod.ext h1 (Prod.ext h2 h3)
        simp only [Option.bind_some]
        rw [actLetter_toSt3 k g τ f, htr, h4, h5]
        cases evalL3 k g (a1, a2, a3) with
        | none => simp
        | some r2 => rcases r2 with ⟨b1, b2, b3, c0, c1⟩; simp [Nat.add_assoc]

private lemma actO_toSt3 (k : ℕ) (u : Operator) (σ : Equiv.Perm (Fin 3)) :
    (act k u (σ, 0)).map toSt3 = eval3O k u (toTriple σ) := by
  cases u with
  | none => rfl
  | some w => simpa [eval3O] using act_toSt3 k w σ 0

private lemma equiv3_iff_eval3 (u v : Operator) :
    Equivalent 3 u v ↔ ∀ k, (k = 1 ∨ k = 2) → ∀ p ∈ perms3, eval3O k u p = eval3O k v p := by
  rw [equiv_iff_zero_exp]
  constructor
  · intro h k hk p hp
    obtain ⟨σ, rfl⟩ := exists_perm3 p hp
    have hk' : 0 < k ∧ k < 3 := by rcases hk with rfl|rfl <;> omega
    have := congrArg (Option.map toSt3) (h k hk'.1 hk'.2 σ)
    simpa only [actO_toSt3] using this
  · intro h k hk1 hk2 σ
    have hk : k = 1 ∨ k = 2 := by omega
    have heq := h k hk (toTriple σ) (toTriple_mem_perms3 σ)
    rw [← actO_toSt3, ← actO_toSt3] at heq
    cases hu : act k u (σ, 0) with
    | none =>
      rw [hu, Option.map_none] at heq
      exact (Option.map_eq_none_iff.mp heq.symm).symm
    | some s1 =>
      cases hv : act k v (σ, 0) with
      | none => rw [hu, hv] at heq; simp at heq
      | some s2 =>
        rw [hu, hv, Option.map_some, Option.map_some, Option.some.injEq] at heq
        congr 1
        refine toSt3_inj ?_ heq
        cases u with
        | none => simp [act] at hu
        | some wu =>
          cases v with
          | none => simp [act] at hv
          | some wv => exact (act_exp2 k wu σ 0 s1 hu).trans (act_exp2 k wv σ 0 s2 hv).symm

private lemma eval3_nil (k : ℕ) (p : T3) : eval3 k [] p = some (p.1, p.2.1, p.2.2, 0, 0) := rfl

private lemma eval3_append (k : ℕ) (u v : Word) (p : T3) :
    eval3 k (u ++ v) p = (eval3 k v p).bind (fun s =>
      (eval3 k u (s.1, s.2.1, s.2.2.1)).map (fun r =>
        (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2))) := by
  induction u with
  | nil =>
    change eval3 k v p = (eval3 k v p).bind (fun s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.1 + 0, s.2.2.2.2 + 0))
    cases eval3 k v p with
    | none => rfl
    | some s => rcases s with ⟨a, b, c, d0, d1⟩; rfl
  | cons g u ih =>
    change (eval3 k (u ++ v) p).bind (fun s => (evalL3 k g (s.1, s.2.1, s.2.2.1)).map (fun r => (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2))) =
      (eval3 k v p).bind (fun s => ((eval3 k u (s.1, s.2.1, s.2.2.1)).bind (fun r => (evalL3 k g (r.1, r.2.1, r.2.2.1)).map (fun t => (t.1, t.2.1, t.2.2.1, r.2.2.2.1 + t.2.2.2.1, r.2.2.2.2 + t.2.2.2.2)))).map (fun r => (r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2)))
    rw [ih]
    cases eval3 k v p with
    | none => rfl
    | some s =>
      rcases s with ⟨a, b, c, d0, d1⟩
      simp only [Option.bind_some]
      cases eval3 k u (a, b, c) with
      | none => rfl
      | some r =>
        rcases r with ⟨a', b', c', e0, e1⟩
        simp only [Option.map_some, Option.bind_some]
        cases evalL3 k g (a', b', c') with
        | none => rfl
        | some t => rcases t with ⟨x, y, z, f0, f1⟩; simp only [Option.map_some, Nat.add_assoc]


private lemma evalL3_mem_perms3 (k : ℕ) (g : ℕ × ℕ) (p : T3) (r : St3)
    (hp : p ∈ perms3) (h : evalL3 k g p = some r) : (r.1, r.2.1, r.2.2.1) ∈ perms3 := by
  have h1 : ∀ (a b : Fin 3) (i j : Fin 3), i ≠ j → p ∈ perms3 →
      set3 (set3 p i b) j a = (r.1, r.2.1, r.2.2.1) → True := fun _ _ _ _ _ _ _ => trivial
  obtain ⟨σ, rfl⟩ := exists_perm3 p hp
  have hst := actLetter_toSt3 k g σ 0
  rw [h, Option.map_some] at hst
  cases hact : actLetter k g (σ, 0) with
  | none => rw [hact] at hst; simp at hst
  | some s =>
    rw [hact, Option.map_some, Option.some.injEq] at hst
    have he : (r.1, r.2.1, r.2.2.1) = toTriple s.1 := by
      simp only [toSt3, Prod.mk.injEq] at hst
      exact Prod.ext hst.1.symm (Prod.ext hst.2.1.symm hst.2.2.1.symm)
    rw [he]; exact toTriple_mem_perms3 s.1

private lemma eval3_mem_perms3 (k : ℕ) (w : Word) (p : T3) (r : St3)
    (hp : p ∈ perms3) (h : eval3 k w p = some r) : (r.1, r.2.1, r.2.2.1) ∈ perms3 := by
  induction w generalizing r with
  | nil =>
    simp only [eval3, List.foldr_nil, Option.some.injEq] at h
    subst h; exact hp
  | cons g w ih =>
    simp only [eval3, List.foldr_cons] at h
    cases hw : eval3 k w p with
    | none => simp [eval3] at hw; simp [hw] at h
    | some s =>
      simp only [eval3] at hw
      rw [hw, Option.bind_some] at h
      cases hl : evalL3 k g (s.1, s.2.1, s.2.2.1) with
      | none => rw [hl] at h; simp at h
      | some t =>
        rw [hl, Option.map_some, Option.some.injEq] at h
        subst h
        exact evalL3_mem_perms3 k g (s.1, s.2.1, s.2.2.1) t (ih s hw) hl

private lemma genC2_sound_3 {u v : Operator} (h : GeneratedC2 3 u v) : Equivalent 3 u v := by
  induction h with
  | refl w => exact equiv_refl w
  | symm _ ih => exact equiv_symm ih
  | trans _ _ ih1 ih2 => exact equiv_trans ih1 ih2
  | context b a _ _ _ ih => exact equiv_context b a ih
  | @relation m l r hr sh hor ver embed hmono hlt =>
    have hm : m < 4 := by
      by_contra hge
      have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < m)) (Set.mem_Iio.2 (by omega : 1 < m)) (by omega)
      have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < m)) (Set.mem_Iio.2 (by omega : 2 < m)) (by omega)
      have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < m)) (Set.mem_Iio.2 (by omega : 3 < m)) (by omega)
      have h3 := hlt 3 (by omega); omega
    cases hr with
    | short hmem =>
      simp only [shortRelationsC2, shortRelations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h|h|h|h|h|h|h|h|h) | (h|h)
      all_goals try (cases h; omega)
      all_goals cases h
      · -- m = 3: [(1,2),(0,1),(1,0)] ↔ [(0,2),(2,0),(1,2)]
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 3)) (Set.mem_Iio.2 (by omega : 1 < 3)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 3)) (Set.mem_Iio.2 (by omega : 2 < 3)) (by omega)
        have h2 := hlt 2 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have hmod : sh % 3 = 0 ∨ sh % 3 = 1 ∨ sh % 3 = 2 := by omega
        rw [equiv3_iff_eval3]
        intro k hk p hp
        rcases hmod with hs0|hs1|hs2
        · have m0 : (0 + sh) % 3 = 0 := by omega
          have m1 : (1 + sh) % 3 = 1 := by omega
          have m2 : (2 + sh) % 3 = 2 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 1 := by omega
          have m1 : (1 + sh) % 3 = 2 := by omega
          have m2 : (2 + sh) % 3 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 2 := by omega
          have m1 : (1 + sh) % 3 = 0 := by omega
          have m2 : (2 + sh) % 3 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · -- m = 3: [(0,2),(0,1)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 3)) (Set.mem_Iio.2 (by omega : 1 < 3)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 3)) (Set.mem_Iio.2 (by omega : 2 < 3)) (by omega)
        have h2 := hlt 2 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have hmod : sh % 3 = 0 ∨ sh % 3 = 1 ∨ sh % 3 = 2 := by omega
        rw [equiv3_iff_eval3]
        intro k hk p hp
        rcases hmod with hs0|hs1|hs2
        · have m0 : (0 + sh) % 3 = 0 := by omega
          have m1 : (1 + sh) % 3 = 1 := by omega
          have m2 : (2 + sh) % 3 = 2 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 1 := by omega
          have m1 : (1 + sh) % 3 = 2 := by omega
          have m2 : (2 + sh) % 3 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 2 := by omega
          have m1 : (1 + sh) % 3 = 0 := by omega
          have m2 : (2 + sh) % 3 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · -- m = 2: [(0,1),(0,1)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 2)) (Set.mem_Iio.2 (by omega : 1 < 2)) (by omega)
        have h1 := hlt 1 (by omega)
        have hemb : (embed 0 = 0 ∧ embed 1 = 1) ∨ (embed 0 = 0 ∧ embed 1 = 2) ∨ (embed 0 = 1 ∧ embed 1 = 2) := by omega
        have hmod : sh % 2 = 0 ∨ sh % 2 = 1 := by omega
        rw [equiv3_iff_eval3]
        intro k hk p hp
        rcases hemb with ⟨he0, he1⟩|⟨he0, he1⟩|⟨he0, he1⟩ <;> rcases hmod with hs0|hs1
        · have m0 : (0 + sh) % 2 = 0 := by omega
          have m1 : (1 + sh) % 2 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 2 = 1 := by omega
          have m1 : (1 + sh) % 2 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 2 = 0 := by omega
          have m1 : (1 + sh) % 2 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 2 = 1 := by omega
          have m1 : (1 + sh) % 2 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 2 = 0 := by omega
          have m1 : (1 + sh) % 2 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 2 = 1 := by omega
          have m1 : (1 + sh) % 2 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, he0, he1,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · -- m = 3: [(1,2),(0,1),(1,2)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 3)) (Set.mem_Iio.2 (by omega : 1 < 3)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 3)) (Set.mem_Iio.2 (by omega : 2 < 3)) (by omega)
        have h2 := hlt 2 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have hmod : sh % 3 = 0 ∨ sh % 3 = 1 ∨ sh % 3 = 2 := by omega
        rw [equiv3_iff_eval3]
        intro k hk p hp
        rcases hmod with hs0|hs1|hs2
        · have m0 : (0 + sh) % 3 = 0 := by omega
          have m1 : (1 + sh) % 3 = 1 := by omega
          have m2 : (2 + sh) % 3 = 2 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 1 := by omega
          have m1 : (1 + sh) % 3 = 2 := by omega
          have m2 : (2 + sh) % 3 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 2 := by omega
          have m1 : (1 + sh) % 3 = 0 := by omega
          have m2 : (2 + sh) % 3 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      · -- m = 3: [(2,1),(1,0)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 3)) (Set.mem_Iio.2 (by omega : 1 < 3)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 3)) (Set.mem_Iio.2 (by omega : 2 < 3)) (by omega)
        have h2 := hlt 2 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have hmod : sh % 3 = 0 ∨ sh % 3 = 1 ∨ sh % 3 = 2 := by omega
        rw [equiv3_iff_eval3]
        intro k hk p hp
        rcases hmod with hs0|hs1|hs2
        · have m0 : (0 + sh) % 3 = 0 := by omega
          have m1 : (1 + sh) % 3 = 1 := by omega
          have m2 : (2 + sh) % 3 = 2 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 1 := by omega
          have m1 : (1 + sh) % 3 = 2 := by omega
          have m2 : (2 + sh) % 3 = 0 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        · have m0 : (0 + sh) % 3 = 2 := by omega
          have m1 : (1 + sh) % 3 = 0 := by omega
          have m2 : (2 + sh) % 3 = 1 := by omega
          rcases hk with rfl|rfl <;> cases hor <;> cases ver <;>
            simp only [transform, Option.map_some, Option.map_none, m0, m1, m2, he0, he1, he2,
              List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub] <;>
            (simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    | longZero _ => omega
    | longNonzero _ => omega

private def cLet3 : Fin 3 → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 0)

private def rLet3 : Fin 3 → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (2, 1)
  | 2 => (0, 2)

private lemma cLet3_valid (b : Fin 3) : Word.Valid 3 [cLet3 b] := by
  intro g hg; simp at hg; subst hg; fin_cases b <;> decide

private lemma rLet3_valid (b : Fin 3) : Word.Valid 3 [rLet3 b] := by
  intro g hg; simp at hg; subst hg; fin_cases b <;> decide

private lemma gen3_z2_mem (x y : ℕ × ℕ)
    (h : [x, y] ∈ [[(0, 1), (0, 1)], [(0, 1), (0, 2)], [(0, 1), (2, 1)], [(0, 2), (0, 1)], [(0, 2), (0, 2)], [(0, 2), (1, 0)], [(0, 2), (1, 2)], [(0, 2), (2, 1)], [(1, 0), (0, 2)], [(1, 0), (1, 0)], [(1, 0), (1, 2)], [(1, 0), (2, 0)], [(1, 0), (2, 1)], [(1, 2), (0, 2)], [(1, 2), (1, 0)], [(1, 2), (1, 2)], [(2, 0), (1, 0)], [(2, 0), (2, 0)], [(2, 0), (2, 1)], [(2, 1), (0, 1)], [(2, 1), (0, 2)], [(2, 1), (1, 0)], [(2, 1), (2, 0)], [(2, 1), (2, 1)]]) :
    GeneratedC2 3 (some [x, y]) none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [List.cons.injEq, and_true] at h
  all_goals rcases h with ⟨rfl, rfl⟩
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false (fun i => if i = 0 then 0 else 1)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false (fun i => if i = 0 then 0 else 2)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 true false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false (fun i => if i = 0 then 0 else 1)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 true true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false (fun i => if i = 0 then 1 else 2)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false (fun i => if i = 0 then 0 else 2)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false true (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(2, 1), (1, 0)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(0, 2), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false (id)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 2) (l := [(0, 1), (0, 1)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false (fun i => if i = 0 then 1 else 2)
      (fun i hi j hj hij => by simp only [Set.mem_Iio] at hi hj; interval_cases i <;> interval_cases j <;> simp <;> omega)
      (fun i hi => by interval_cases i <;> simp <;> omega)
    simpa [transform] using h

private lemma gen3_z3_mem (x y z : ℕ × ℕ)
    (h : [x, y, z] ∈ [[(0, 1), (1, 2), (0, 1)], [(0, 1), (2, 0), (0, 1)], [(1, 2), (0, 1), (1, 2)], [(1, 2), (2, 0), (1, 2)], [(2, 0), (0, 1), (2, 0)], [(2, 0), (1, 2), (2, 0)]]) :
    GeneratedC2 3 (some [x, y, z]) none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> simp only [List.cons.injEq, and_true] at h
  all_goals rcases h with ⟨rfl, rfl, rfl⟩
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 true false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 0 false false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1, 2), (0, 1), (1, 2)]) (r := none)
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 false false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform] using h

private lemma gen3_push_one (x b : Fin 3) (hxb : x ≠ b) :
    let z : Fin 3 := -(x + b)
    GeneratedC2 3 (some [cLet3 x, cLet3 b, rLet3 b]) (some [rLet3 z, cLet3 z, cLet3 x]) := by
  have h_x : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_x with rfl|rfl|rfl <;> rcases h_b with rfl|rfl|rfl
  all_goals try exact absurd rfl hxb
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false true id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using GeneratedC2.symm (h)
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 false false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using (h)
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true true id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using GeneratedC2.symm (h)
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 2 true false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using (h)
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true false id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using (h)
  · have h := GeneratedC2.relation (n := 3) (m := 3) (l := [(1,2),(0,1),(1,0)]) (r := some [(0,2),(2,0),(1,2)])
      (BaseRelationC2.short (by simp [shortRelationsC2, shortRelations])) 1 true true id
      (fun _ _ _ _ h => h) (fun _ h => h)
    simpa [transform, cLet3, rLet3, show -(0 + 1 : Fin 3) = 2 from rfl, show -(0 + 2 : Fin 3) = 1 from rfl, show -(1 + 0 : Fin 3) = 2 from rfl, show -(1 + 2 : Fin 3) = 0 from rfl, show -(2 + 0 : Fin 3) = 1 from rfl, show -(2 + 1 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl] using GeneratedC2.symm (h)

private def alt3 (p : ℕ) (b : Fin 3) (sr : Bool) : Word :=
  (List.range p).map (fun i => if (i % 2 == 1) == sr then cLet3 b else rLet3 b)

private def cyc3 (m : ℕ) (start : Fin 3) (d : Bool) : Word :=
  (List.range m).map (fun i => cLet3 (start + Fin.ofNat 3 i * (if d then 1 else 2)))

private def step3 (d : Bool) : Fin 3 := if d then 1 else 2

private lemma alt3_valid (p : ℕ) (b : Fin 3) (sr : Bool) : Word.Valid 3 (alt3 p b sr) := by
  intro g hg; simp only [alt3, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨_, _, rfl⟩; split_ifs <;> fin_cases b <;> decide

private lemma cyc3_valid (m : ℕ) (s : Fin 3) (d : Bool) : Word.Valid 3 (cyc3 m s d) := by
  intro g hg; simp only [cyc3, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨_, _, rfl⟩; generalize (s + _) = x; fin_cases x <;> decide

private lemma alt3_succ (p : ℕ) (b : Fin 3) (sr : Bool) :
    alt3 (p + 1) b sr = (if sr then rLet3 b else cLet3 b) :: alt3 p b (!sr) := by
  simp only [alt3, List.range_succ_eq_map, List.map_cons, List.map_map]
  cases sr <;> simp only [Function.comp_def, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    beq_iff_eq, List.cons.injEq]
  · refine ⟨by simp, List.map_congr_left fun i _ => ?_⟩
    by_cases hi : i % 2 = 0
    · have h1 : i.succ % 2 = 1 := by omega
      simp [hi, h1]
    · have h0 : i % 2 = 1 := by omega
      have h1 : i.succ % 2 = 0 := by omega
      simp [h0, h1]
  · refine ⟨by simp, List.map_congr_left fun i _ => ?_⟩
    by_cases hi : i % 2 = 0
    · have h1 : i.succ % 2 = 1 := by omega
      simp [hi, h1]
    · have h0 : i % 2 = 1 := by omega
      have h1 : i.succ % 2 = 0 := by omega
      simp [h0, h1]

private lemma alt3_add_even (a b' : ℕ) (b : Fin 3) (sr : Bool) :
    alt3 (2 * a + b') b sr = alt3 (2 * a) b sr ++ alt3 b' b sr := by
  induction a with
  | zero => simp [alt3]
  | succ a ih =>
    rw [show 2 * (a + 1) + b' = (2 * a + b') + 1 + 1 by omega,
        show 2 * (a + 1) = (2 * a) + 1 + 1 by omega,
        alt3_succ, alt3_succ, alt3_succ, alt3_succ, Bool.not_not, ih,
        List.cons_append, List.cons_append]

private lemma cyc3_succ (m : ℕ) (s : Fin 3) (d : Bool) :
    cyc3 (m + 1) s d = cLet3 s :: cyc3 m (s + step3 d) d := by
  simp only [cyc3, step3, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  have h0 : Fin.ofNat 3 0 = 0 := rfl
  simp only [h0, zero_mul, add_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  congr 1
  apply Fin.ext
  cases d <;> simp [Fin.ofNat, Fin.val_add, Fin.val_mul] <;> omega

private lemma cyc3_add (a b' : ℕ) (s : Fin 3) (d : Bool) :
    cyc3 (a + b') s d = cyc3 a s d ++ cyc3 b' (s + Fin.ofNat 3 a * step3 d) d := by
  induction a generalizing s with
  | zero =>
    have h0 : Fin.ofNat 3 0 = 0 := rfl
    simp [cyc3, h0]
  | succ a ih =>
    rw [show (a + 1) + b' = (a + b') + 1 by omega, cyc3_succ, cyc3_succ, ih, List.cons_append]
    have h_of : Fin.ofNat 3 (a + 1) = 1 + Fin.ofNat 3 a := Fin.ext (by change (a + 1) % 3 = (1 + a % 3) % 3; omega)
    exact congrArg (fun z => cLet3 s :: (cyc3 a (s + step3 d) d ++ cyc3 b' z d)) (show s + step3 d + Fin.ofNat 3 a * step3 d = s + Fin.ofNat 3 (a + 1) * step3 d by rw [h_of, add_mul, one_mul, ← add_assoc])

private lemma cyc3_add_6 (q b' : ℕ) (s : Fin 3) (d : Bool) :
    cyc3 (6 * q + b') s d = cyc3 (6 * q) s d ++ cyc3 b' s d := by
  rw [cyc3_add]
  have h0 : Fin.ofNat 3 (6 * q) = 0 := by apply Fin.ext; simp [Fin.ofNat]; omega
  rw [h0, zero_mul, add_zero]

private lemma gen3_ctx_l {g : ℕ × ℕ} (hg : Word.Valid 3 [g]) {u v : Operator}
    (h : GeneratedC2 3 u v) : GeneratedC2 3 (u.map (g :: ·)) (v.map (g :: ·)) := by
  have := GeneratedC2.context [g] [] hg (by simp [Word.Valid]) h
  simpa [inContext] using this

private lemma gen3_ctx_r {w : Word} (hw : Word.Valid 3 w) {u v : Operator}
    (h : GeneratedC2 3 u v) : GeneratedC2 3 (u.map (· ++ w)) (v.map (· ++ w)) := by
  have := GeneratedC2.context [] w (by simp [Word.Valid]) hw h
  simpa [inContext] using this

private lemma gen3_push_even (q : ℕ) (x b : Fin 3) (hxb : x ≠ b) :
    GeneratedC2 3 (some (cLet3 x :: alt3 (2 * q) b false))
      (some (alt3 (2 * q) (-(x + b)) true ++ [cLet3 x])) := by
  induction q with
  | zero => simp [alt3]; exact GeneratedC2.refl _
  | succ q ih =>
    have h1 : alt3 (2 * (q + 1)) b false = cLet3 b :: rLet3 b :: alt3 (2 * q) b false := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, alt3_succ, alt3_succ]; rfl
    have h2 : alt3 (2 * (q + 1)) (-(x + b)) true = rLet3 (-(x + b)) :: cLet3 (-(x + b)) :: alt3 (2 * q) (-(x + b)) true := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, alt3_succ, alt3_succ]; rfl
    rw [h1, h2]
    have s1 := GeneratedC2.context [] (alt3 (2 * q) b false) (by simp [Word.Valid]) (alt3_valid _ _ _)
      (gen3_push_one x b hxb)
    have s2 := GeneratedC2.context [rLet3 (-(x + b)), cLet3 (-(x + b))] []
      (fun g hg => by
        simp at hg
        rcases hg with rfl | rfl
        · exact rLet3_valid (-b + -x) _ (by simp)
        · exact cLet3_valid (-b + -x) _ (by simp))
      (by simp [Word.Valid]) ih
    have s1' : GeneratedC2 3 (some (cLet3 x :: cLet3 b :: rLet3 b :: alt3 (2 * q) b false))
        (some (rLet3 (-(x + b)) :: cLet3 (-(x + b)) :: cLet3 x :: alt3 (2 * q) b false)) := by
      simpa [inContext] using s1
    have s2' : GeneratedC2 3 (some (rLet3 (-(x + b)) :: cLet3 (-(x + b)) :: cLet3 x :: alt3 (2 * q) b false))
        (some (rLet3 (-(x + b)) :: cLet3 (-(x + b)) :: alt3 (2 * q) (-(x + b)) true ++ [cLet3 x])) := by
      simpa [inContext, List.cons_append, List.append_assoc] using s2
    exact GeneratedC2.trans s1' s2'

private lemma gen3_c_r_zero (x b : Fin 3) (hxb : x ≠ b) :
    GeneratedC2 3 (some [cLet3 x, rLet3 b]) none := by
  apply gen3_z2_mem; fin_cases x <;> fin_cases b <;> simp_all [cLet3, rLet3]

private lemma gen3_r_c_zero (x b : Fin 3) (hxb : x ≠ b) :
    GeneratedC2 3 (some [rLet3 x, cLet3 b]) none := by
  apply gen3_z2_mem; fin_cases x <;> fin_cases b <;> simp_all [cLet3, rLet3]

private lemma gen3_r_r_zero (x b : Fin 3) :
    GeneratedC2 3 (some [rLet3 x, rLet3 b]) none := by
  apply gen3_z2_mem; fin_cases x <;> fin_cases b <;> simp [cLet3, rLet3]

private lemma gen3_c_c_zero (x : Fin 3) :
    GeneratedC2 3 (some [cLet3 x, cLet3 x]) none := by
  apply gen3_z2_mem; fin_cases x <;> simp [cLet3]

private lemma gen3_c_c_c_zero (x b : Fin 3) (hxb : x ≠ b) :
    GeneratedC2 3 (some [cLet3 x, cLet3 b, cLet3 x]) none := by
  apply gen3_z3_mem; fin_cases x <;> fin_cases b <;> simp_all [cLet3]

private lemma prepend_c_alt_odd (q : ℕ) (x b : Fin 3) (hxb : x ≠ b) (tail : Word) (htail : Word.Valid 3 tail) :
    GeneratedC2 3 (some (cLet3 x :: alt3 (2 * q + 1) b false ++ tail))
      (some (alt3 (2 * q) (-(x + b)) true ++ (cLet3 x :: cLet3 b :: tail))) := by
  have heq : alt3 (2 * q + 1) b false = alt3 (2 * q) b false ++ [cLet3 b] := by
    induction q with
    | zero => simp [alt3]
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by omega,
          show 2 * (q + 1) = (2 * q) + 1 + 1 by omega]
      rw [alt3_succ (2 * q + 1 + 1) b false]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [alt3_succ (2 * q + 1) b true]
      simp only [↓reduceIte, Bool.not_true]
      rw [alt3_succ (2 * q + 1) b false]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [alt3_succ (2 * q) b true]
      simp only [↓reduceIte, Bool.not_true]
      rw [ih]
      rfl
  rw [heq]
  have hp := gen3_push_even q x b hxb
  have hctx := gen3_ctx_r (cLet3_valid b) hp
  have hctx2 := gen3_ctx_r htail (by simpa [List.append_assoc] using hctx :
    GeneratedC2 3 (some (cLet3 x :: alt3 (2 * q) b false ++ [cLet3 b]))
      (some (alt3 (2 * q) (-(x + b)) true ++ [cLet3 x, cLet3 b])))
  simpa [List.cons_append, List.append_assoc] using hctx2

private inductive NF : Type
  | empty : NF
  | alt (p : ℕ) (b : Fin 3) (sr : Bool) : NF
  | pureCyc (m : ℕ) (s : Fin 3) (d : Bool) : NF
  | cycE (q : ℕ) (b : Fin 3) (d : Bool) (m : ℕ) : NF
  | cycO (q : ℕ) (b : Fin 3) (d : Bool) (m : ℕ) : NF
  deriving DecidableEq

private def evalNF : NF → Word
  | .empty => []
  | .alt p b sr => alt3 (p + 1) b sr
  | .pureCyc m s d => cyc3 (m + 2) s d
  | .cycE q b d m => alt3 (2 * q + 2) b true ++ cyc3 (m + 1) (b + step3 d) d
  | .cycO q b d m => alt3 (2 * q + 3) b false ++ cyc3 (m + 1) (b + step3 d) d

private lemma word_valid_append {u v : Word} (hu : Word.Valid 3 u) (hv : Word.Valid 3 v) : Word.Valid 3 (u ++ v) :=
  fun g hg => (List.mem_append.mp hg).elim (hu g) (hv g)

private lemma gen3_prepend_exists (g : ℕ × ℕ) (hg : g.1 < 3 ∧ g.2 < 3 ∧ g.1 ≠ g.2) (nf : NF) :
    ∃ r : Option NF, GeneratedC2 3 (some (g :: evalNF nf)) (r.map evalNF) := by
  have hgc : (∃ x : Fin 3, g = cLet3 x) ∨ (∃ x : Fin 3, g = rLet3 x) := by
    rcases g with ⟨u, v⟩; rcases hg with ⟨hu, hv, hne⟩
    interval_cases u <;> interval_cases v <;> simp_all [cLet3, rLet3]
    all_goals first
      | (left; exact ⟨0, rfl⟩) | (left; exact ⟨1, rfl⟩) | (left; exact ⟨2, rfl⟩)
      | (right; exact ⟨0, rfl⟩) | (right; exact ⟨1, rfl⟩) | (right; exact ⟨2, rfl⟩)
  cases nf with
  | empty =>
    rcases hgc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨some (.alt 0 x false), by simp [evalNF, alt3]; exact GeneratedC2.refl _⟩
    · exact ⟨some (.alt 0 x true), by simp [evalNF, alt3]; exact GeneratedC2.refl _⟩
  | alt p b sr =>
    rcases hgc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · cases sr
      · by_cases hxb : x = b
        · subst hxb; refine ⟨none, ?_⟩
          rw [evalNF, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
          simpa using gen3_ctx_r (alt3_valid p x true) (gen3_c_c_zero x)
        · cases p with
          | zero =>
            refine ⟨some (.pureCyc 0 x (b - x == 1)), ?_⟩
            have hst : x + step3 (b - x == 1) = b := by fin_cases x <;> fin_cases b <;> simp_all [step3] <;> decide
            dsimp only [evalNF, Option.map_some]
            rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, cyc3_succ 1 x, hst, cyc3_succ 0 b]
            simp only [alt3, cyc3, List.range_one, List.range_zero, List.map_cons, List.map_nil,
              Bool.false_eq_true, ↓reduceIte, show Fin.ofNat 3 0 = 0 from rfl, zero_mul, add_zero]
            exact GeneratedC2.refl _
          | succ p' =>
            by_cases hp : p' % 2 = 0
            · set q := p' / 2
              have hpeq : p' + 1 + 1 = 2 * q + 2 := by omega
              refine ⟨some (.cycE q (-(x + b)) (b - x == 1) 0), ?_⟩
              have hst : -(x + b) + step3 (b - x == 1) = x := by fin_cases x <;> fin_cases b <;> simp_all [step3] <;> decide
              dsimp only [evalNF, Option.map_some]
              rw [hpeq, show (0 + 1 : ℕ) = 1 by rfl, cyc3_succ 0]
              simp only [cyc3, List.range_zero, List.map_nil, hst]
              rw [show 2 * q + 2 = 2 * (q + 1) by omega]
              exact gen3_push_even (q + 1) x b hxb
            · set q := p' / 2
              have hpeq : p' + 1 + 1 = 2 * (q + 1) + 1 := by omega
              refine ⟨some (.cycE q (-(x + b)) (b - x == 1) 1), ?_⟩
              have hst1 : -(x + b) + step3 (b - x == 1) = x := by fin_cases x <;> fin_cases b <;> simp_all [step3] <;> decide
              have hst2 : x + step3 (b - x == 1) = b := by fin_cases x <;> fin_cases b <;> simp_all [step3] <;> decide
              dsimp only [evalNF, Option.map_some]
              rw [hpeq, show (1 + 1 : ℕ) = 2 by rfl, cyc3_succ 1, hst1, cyc3_succ 0, hst2]
              simp only [cyc3, List.range_zero, List.map_nil]
              have hp := prepend_c_alt_odd (q + 1) x b hxb [] (fun _ h => by simp at h)
              rw [List.append_nil, show 2 * (q + 1) = 2 * q + 2 by omega, show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by omega] at hp
              exact hp
      · by_cases hxb : x = b
        · subst hxb; refine ⟨some (.alt (p + 1) x false), ?_⟩
          simp only [evalNF, Option.map_some]; rw [alt3_succ (p + 1) x false]; simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]; exact GeneratedC2.refl _
        · refine ⟨none, ?_⟩
          rw [evalNF, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
          simpa using gen3_ctx_r (alt3_valid p b false) (gen3_c_r_zero x b hxb)
    · cases sr
      · by_cases hxb : x = b
        · subst hxb; refine ⟨some (.alt (p + 1) x true), ?_⟩
          simp only [evalNF, Option.map_some]; rw [alt3_succ (p + 1) x true]; simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]; exact GeneratedC2.refl _
        · refine ⟨none, ?_⟩
          rw [evalNF, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
          simpa using gen3_ctx_r (alt3_valid p b true) (gen3_r_c_zero x b hxb)
      · refine ⟨none, ?_⟩
        rw [evalNF, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        simpa using gen3_ctx_r (alt3_valid p b false) (gen3_r_r_zero x b)
  | pureCyc m s d =>
    rcases hgc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hxs : x = s
      · subst hxs; refine ⟨none, ?_⟩
        simp only [evalNF, Option.map_none]
        rw [cyc3_succ]
        simpa using gen3_ctx_r (cyc3_valid (m + 1) (x + step3 d) d) (gen3_c_c_zero x)
      · by_cases hd' : (s - x == 1) = d
        · refine ⟨some (.pureCyc (m + 1) x d), ?_⟩
          have hxst : x + step3 d = s := by fin_cases x <;> fin_cases s <;> cases d <;> simp_all [step3] <;> first | contradiction | decide
          simp only [evalNF, Option.map_some]
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, cyc3_succ (m + 2) x, hxst]
          exact GeneratedC2.refl _
        · refine ⟨none, ?_⟩
          have h2x : s + step3 d = x := by fin_cases x <;> fin_cases s <;> cases d <;> simp_all [step3] <;> first | contradiction | decide
          simp only [evalNF, Option.map_none]
          rw [cyc3_succ, cyc3_succ, h2x]
          simpa using gen3_ctx_r (cyc3_valid m (x + step3 d) d) (gen3_c_c_c_zero x s hxs)
    · by_cases hxs : x = s
      · subst hxs; refine ⟨some (.cycE 0 x d m), ?_⟩
        simp only [evalNF, Option.map_some, Nat.mul_zero, zero_add]
        rw [show (2 : ℕ) = 1 + 1 by rfl, alt3_succ, alt3_succ, cyc3_succ]
        simp only [alt3, List.range_zero, List.map_nil, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true, List.cons_append, List.nil_append]
        exact GeneratedC2.refl _
      · refine ⟨none, ?_⟩
        simp only [evalNF, Option.map_none]
        rw [cyc3_succ]
        simpa using gen3_ctx_r (cyc3_valid (m + 1) (s + step3 d) d) (gen3_r_c_zero x s hxs)
  | cycE q b d m =>
    rcases hgc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hxb : x = b
      · subst hxb; refine ⟨some (.cycO q x d m), ?_⟩
        simp only [evalNF, Option.map_some]
        rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, alt3_succ (2 * q + 2) x false]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        exact GeneratedC2.refl _
      · refine ⟨none, ?_⟩
        simp only [evalNF, Option.map_none]
        rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        simpa [List.cons_append] using gen3_ctx_r (word_valid_append (alt3_valid _ _ _) (cyc3_valid _ _ _)) (gen3_c_r_zero x b hxb)
    · refine ⟨none, ?_⟩
      simp only [evalNF, Option.map_none]
      rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
      simpa [List.cons_append] using gen3_ctx_r (word_valid_append (alt3_valid _ _ _) (cyc3_valid _ _ _)) (gen3_r_r_zero x b)
  | cycO q b d m =>
    rcases hgc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hxb : x = b
      · subst hxb; refine ⟨none, ?_⟩
        simp only [evalNF, Option.map_none]
        rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        simpa [List.cons_append] using gen3_ctx_r (word_valid_append (alt3_valid _ _ _) (cyc3_valid _ _ _)) (gen3_c_c_zero x)
      · by_cases hd' : (b - x == 1) = d
        · refine ⟨some (.cycE q (-(x + b)) d (m + 2)), ?_⟩
          have hst1 : -(x + b) + step3 d = x := by fin_cases x <;> fin_cases b <;> cases d <;> simp_all [step3] <;> first | contradiction | decide
          have hst2 : x + step3 d = b := by fin_cases x <;> fin_cases b <;> cases d <;> simp_all [step3] <;> first | contradiction | decide
          dsimp only [evalNF, Option.map_some]
          rw [show m + 2 + 1 = (m + 1) + 1 + 1 by omega, cyc3_succ (m + 1 + 1) (-(x + b) + step3 d), hst1, cyc3_succ (m + 1) (x + step3 d), hst2]
          have hp := prepend_c_alt_odd (q + 1) x b hxb (cyc3 (m + 1) (b + step3 d) d) (cyc3_valid _ _ _)
          rw [show 2 * (q + 1) = 2 * q + 2 by omega] at hp
          exact hp
        · refine ⟨none, ?_⟩
          simp only [evalNF, Option.map_none]
          have hx_eq : b + step3 d = x := by fin_cases x <;> fin_cases b <;> cases d <;> simp_all [step3] <;> first | contradiction | decide
          have s1 := prepend_c_alt_odd (q + 1) x b hxb (cyc3 (m + 1) (b + step3 d) d) (cyc3_valid _ _ _)
          rw [cyc3_succ, hx_eq] at s1
          have s2 := GeneratedC2.context (alt3 (2 * (q + 1)) (-(x + b)) true) (cyc3 m (x + step3 d) d)
            (alt3_valid _ _ _) (cyc3_valid _ _ _) (gen3_c_c_c_zero x b hxb)
          rw [cyc3_succ m (b + step3 d) d, hx_eq]
          have s1' : GeneratedC2 3 (some (cLet3 x :: (alt3 (2 * q + 3) b false ++ cLet3 x :: cyc3 m (x + step3 d) d))) (some (alt3 (2 * (q + 1)) (-(x + b)) true ++ (cLet3 x :: cLet3 b :: cLet3 x :: cyc3 m (x + step3 d) d))) := by
            rw [show 2 * (q + 1) + 1 = 2 * q + 3 by omega] at s1
            exact s1
          exact GeneratedC2.trans s1' (by simpa [inContext] using s2)
    · by_cases hxb : x = b
      · subst hxb; refine ⟨some (.cycE (q + 1) x d m), ?_⟩
        simp only [evalNF, Option.map_some]
        rw [show 2 * (q + 1) + 2 = (2 * q + 3) + 1 by omega, alt3_succ (2 * q + 3) x true]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        exact GeneratedC2.refl _
      · refine ⟨none, ?_⟩
        simp only [evalNF, Option.map_none]
        rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, alt3_succ]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        simpa [List.cons_append] using gen3_ctx_r (word_valid_append (alt3_valid _ _ _) (cyc3_valid _ _ _)) (gen3_r_c_zero x b hxb)

private lemma reduce3_exists (w : Word) (hw : Word.Valid 3 w) :
    ∃ r : Option NF, GeneratedC2 3 (some w) (r.map evalNF) := by
  induction w with
  | nil => exact ⟨some .empty, by simp [evalNF]; exact GeneratedC2.refl _⟩
  | cons g rest ih =>
    have hg := hw g (List.mem_cons_self ..)
    have hrest : Word.Valid 3 rest := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨r, hr⟩ := ih hrest
    cases r with
    | none =>
      refine ⟨none, ?_⟩
      simpa using gen3_ctx_l (fun x hx => by simp at hx; rwa [hx]) hr
    | some nf =>
      obtain ⟨r2, hr2⟩ := gen3_prepend_exists g hg nf
      exact ⟨r2, GeneratedC2.trans (by simpa using gen3_ctx_l (fun x hx => by simp at hx; rwa [hx]) hr) hr2⟩

/-! #### Exact `eval3` formulas and injectivity of `NF` -/

private def altP1 : Fin 3 → Bool → T3
  | 0, false => (1, 0, 2)
  | 0, true => (0, 1, 2)
  | 1, false => (2, 1, 0)
  | 1, true => (1, 2, 0)
  | 2, false => (0, 2, 1)
  | 2, true => (2, 0, 1)

private def altP2 : Fin 3 → Bool → T3
  | 0, false => (2, 1, 0)
  | 0, true => (2, 0, 1)
  | 1, false => (0, 2, 1)
  | 1, true => (0, 1, 2)
  | 2, false => (1, 0, 2)
  | 2, true => (1, 2, 0)

private def cycP1 : Fin 3 → Bool → T3
  | 0, false => (1, 0, 2)
  | 0, true => (1, 2, 0)
  | 1, false => (2, 0, 1)
  | 1, true => (0, 2, 1)
  | 2, false => (0, 1, 2)
  | 2, true => (0, 1, 2)

private def cycP2 : Fin 3 → Bool → T3
  | 0, false => (1, 2, 0)
  | 0, true => (2, 1, 0)
  | 1, false => (2, 1, 0)
  | 1, true => (2, 0, 1)
  | 2, false => (0, 2, 1)
  | 2, true => (1, 0, 2)

private lemma eval3_alt3_2 (b : Fin 3) (sr : Bool) (p : T3) (hp : p ∈ perms3) :
    eval3 1 (alt3 2 b sr) p = (if p = altP1 b sr then some (p.1, p.2.1, p.2.2, 1, 0) else none) ∧
    eval3 2 (alt3 2 b sr) p = (if p = altP2 b sr then some (p.1, p.2.1, p.2.2, 0, 1) else none) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_b with rfl|rfl|rfl <;> cases sr <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_alt3_2q (q : ℕ) (b : Fin 3) (sr : Bool) (p : T3) (hp : p ∈ perms3) :
    eval3 1 (alt3 (2 * q) b sr) p =
      (if q = 0 then some (p.1, p.2.1, p.2.2, 0, 0)
       else if p = altP1 b sr then some (p.1, p.2.1, p.2.2, q, 0) else none) ∧
    eval3 2 (alt3 (2 * q) b sr) p =
      (if q = 0 then some (p.1, p.2.1, p.2.2, 0, 0)
       else if p = altP2 b sr then some (p.1, p.2.1, p.2.2, 0, q) else none) := by
  induction q with
  | zero => simp [alt3, eval3]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 2 by omega, alt3_add_even, eval3_append, eval3_append]
    rw [(eval3_alt3_2 b sr p hp).1, (eval3_alt3_2 b sr p hp).2]
    constructor
    · by_cases h : p = altP1 b sr
      · rw [if_pos h, if_pos h]; simp only [Option.bind_some, Nat.succ_ne_zero, ↓reduceIte]
        have := ih.1; rw [if_pos h] at this; rw [this]
        cases q <;> simp [Nat.add_comm]
      · simp [h]
    · by_cases h : p = altP2 b sr
      · rw [if_pos h, if_pos h]; simp only [Option.bind_some, Nat.succ_ne_zero, ↓reduceIte]
        have := ih.2; rw [if_pos h] at this; rw [this]
        cases q <;> simp [Nat.add_comm]
      · simp [h]

private lemma eval3_cyc3_6 (s : Fin 3) (d : Bool) (p : T3) (hp : p ∈ perms3) :
    eval3 (if d then 2 else 1) (cyc3 6 s d) p =
      (if p = cycP1 s d ∨ p = cycP2 s d
       then some (p.1, p.2.1, p.2.2, if d then 1 else 2, if d then 2 else 1)
       else none) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  rcases h_s with rfl|rfl|rfl <;> cases d <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_cyc3_6q (q : ℕ) (s : Fin 3) (d : Bool) (p : T3) (hp : p ∈ perms3) :
    eval3 (if d then 2 else 1) (cyc3 (6 * q) s d) p =
      (if q = 0 then some (p.1, p.2.1, p.2.2, 0, 0)
       else if p = cycP1 s d ∨ p = cycP2 s d
       then some (p.1, p.2.1, p.2.2, if d then q else 2 * q, if d then 2 * q else q)
       else none) := by
  induction q with
  | zero => simp [cyc3, eval3]
  | succ q ih =>
    rw [show 6 * (q + 1) = 6 * q + 6 by omega, cyc3_add_6, eval3_append, eval3_cyc3_6 s d p hp]
    by_cases h : p = cycP1 s d ∨ p = cycP2 s d
    · rw [if_pos h, if_pos h]; simp only [Option.bind_some, Nat.succ_ne_zero, ↓reduceIte]
      rw [ih, if_pos h]
      cases q <;> cases d <;> simp <;> omega
    · simp [h]

private def alt0Pair1 : Fin 3 → T3 × T3
  | 0 => ((0, 1, 2), (0, 2, 1))
  | 1 => ((1, 0, 2), (1, 2, 0))
  | 2 => ((2, 0, 1), (2, 1, 0))

private def alt0Pair2 : Fin 3 → T3 × T3
  | 0 => ((0, 2, 1), (2, 0, 1))
  | 1 => ((0, 1, 2), (1, 0, 2))
  | 2 => ((1, 2, 0), (2, 1, 0))

private lemma eval3_alt0_false (b : Fin 3) (p : T3) (hp : p ∈ perms3) :
    (eval3 1 (alt3 1 b false) p).isSome = (p == (alt0Pair1 b).1 || p == (alt0Pair1 b).2) ∧
    (eval3 2 (alt3 1 b false) p).isSome = (p == (alt0Pair2 b).1 || p == (alt0Pair2 b).2) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  fin_cases b <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def altSi : Fin 3 → Bool → Bool → T3
  | 0, false, false => (0, 1, 2)
  | 0, false, true => (1, 0, 2)
  | 0, true, false => (1, 0, 2)
  | 0, true, true => (0, 1, 2)
  | 1, false, false => (1, 2, 0)
  | 1, false, true => (2, 1, 0)
  | 1, true, false => (2, 1, 0)
  | 1, true, true => (1, 2, 0)
  | 2, false, false => (2, 0, 1)
  | 2, false, true => (0, 2, 1)
  | 2, true, false => (0, 2, 1)
  | 2, true, true => (2, 0, 1)

private def altSo : Fin 3 → Bool → Bool → T3
  | 0, false, false => (1, 0, 2)
  | 0, false, true => (1, 0, 2)
  | 0, true, false => (0, 1, 2)
  | 0, true, true => (0, 1, 2)
  | 1, false, false => (2, 1, 0)
  | 1, false, true => (2, 1, 0)
  | 1, true, false => (1, 2, 0)
  | 1, true, true => (1, 2, 0)
  | 2, false, false => (0, 2, 1)
  | 2, false, true => (0, 2, 1)
  | 2, true, false => (2, 0, 1)
  | 2, true, true => (2, 0, 1)

private def altEb : Fin 3 → Bool → Bool → ℕ
  | 0, false, false => 1
  | 0, false, true => 1
  | 0, true, false => 1
  | 0, true, true => 1
  | 1, false, false => 1
  | 1, false, true => 1
  | 1, true, false => 1
  | 1, true, true => 1
  | 2, false, false => 2
  | 2, false, true => 1
  | 2, true, false => 0
  | 2, true, true => 1

private def altInv : T3 → T3 → Option (Fin 3 × Bool × Bool)
  | (0, 1, 2), (1, 0, 2) => some (0, false, false)
  | (1, 0, 2), (1, 0, 2) => some (0, false, true)
  | (1, 0, 2), (0, 1, 2) => some (0, true, false)
  | (0, 1, 2), (0, 1, 2) => some (0, true, true)
  | (1, 2, 0), (2, 1, 0) => some (1, false, false)
  | (2, 1, 0), (2, 1, 0) => some (1, false, true)
  | (2, 1, 0), (1, 2, 0) => some (1, true, false)
  | (1, 2, 0), (1, 2, 0) => some (1, true, true)
  | (2, 0, 1), (0, 2, 1) => some (2, false, false)
  | (0, 2, 1), (0, 2, 1) => some (2, false, true)
  | (0, 2, 1), (2, 0, 1) => some (2, true, false)
  | (2, 0, 1), (2, 0, 1) => some (2, true, true)
  | _, _ => none

private lemma altInv_spec (b : Fin 3) (sr oddP : Bool) :
    altInv (altSi b sr oddP) (altSo b sr oddP) = some (b, sr, oddP) := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_b with rfl|rfl|rfl <;> cases sr <;> cases oddP <;> decide

private lemma eval3_alt_base (b : Fin 3) (sr oddP : Bool) (p : T3) (hp : p ∈ perms3) :
    let mode := if sr && !oddP then 1 else if oddP then 2 else 3
    (eval3 1 (alt3 mode b sr) p =
      if p = altSi b sr oddP then some ((altSo b sr oddP).1, (altSo b sr oddP).2.1, (altSo b sr oddP).2.2, altEb b sr oddP, 0)
      else none) ∧
    (altSo b sr oddP = altP1 b sr) ∧
    ((eval3 2 (alt3 mode b sr) p).all (fun s => (s.1, s.2.1, s.2.2.1) == altP2 b sr) = true) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_b with rfl|rfl|rfl <;> cases sr <;> cases oddP <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma alt_mode_cnt2 (b : Fin 3) (sr oddP : Bool) :
    (perms3.filter (fun r => (eval3 2 (alt3 (if sr && !oddP then 1 else if oddP then 2 else 3) b sr) r).isSome)).length = 1 := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_b with rfl|rfl|rfl <;> cases sr <;> cases oddP <;> decide

private lemma eval3_alt_nontriv (p : ℕ) (b : Fin 3) (sr : Bool) (hnt : p ≠ 0 ∨ sr = true) :
    let oddP : Bool := p % 2 == 1
    let q : ℕ := if !sr && !oddP then p / 2 - 1 else p / 2
    (∀ r ∈ perms3, eval3 1 (alt3 (p + 1) b sr) r =
      if r = altSi b sr oddP then some ((altSo b sr oddP).1, (altSo b sr oddP).2.1, (altSo b sr oddP).2.2, altEb b sr oddP + q, 0)
      else none) ∧
    (perms3.filter (fun r => (eval3 1 (alt3 (p + 1) b sr) r).isSome)).length = 1 ∧
    (perms3.filter (fun r => (eval3 2 (alt3 (p + 1) b sr) r).isSome)).length = 1 := by
  let oddP : Bool := p % 2 == 1
  let q : ℕ := if !sr && !oddP then p / 2 - 1 else p / 2
  let mode : ℕ := if sr && !oddP then 1 else if oddP then 2 else 3
  have hlen : p + 1 = 2 * q + mode := by
    cases sr <;> by_cases ho : p % 2 = 1 <;> simp [oddP, q, mode, ho] at hnt ⊢ <;> omega
  have hsp : alt3 (p + 1) b sr = alt3 (2 * q) b sr ++ alt3 mode b sr := by
    rw [hlen, alt3_add_even]
  have hev1 : ∀ r ∈ perms3, eval3 1 (alt3 (p + 1) b sr) r =
      if r = altSi b sr oddP then some ((altSo b sr oddP).1, (altSo b sr oddP).2.1, (altSo b sr oddP).2.2, altEb b sr oddP + q, 0)
      else none := by
    intro r hr
    rw [hsp, eval3_append]
    have hb := eval3_alt_base b sr oddP r hr
    rw [hb.1]
    by_cases h : r = altSi b sr oddP
    · rw [if_pos h, if_pos h]; simp only [Option.bind_some]
      have hmem : altSo b sr oddP ∈ perms3 := by
        have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        rcases h_b with rfl|rfl|rfl <;> cases sr <;> cases oddP <;> decide
      have hq := (eval3_alt3_2q q b sr (altSo b sr oddP) hmem).1
      rw [hb.2.1] at hq ⊢
      by_cases hq0 : q = 0 <;> simp [hq0] at hq ⊢ <;> exact hq
    · simp [h]
  have hc1 : (perms3.filter (fun r => (eval3 1 (alt3 (p + 1) b sr) r).isSome)).length = 1 := by
    have hfl : perms3.filter (fun r => (eval3 1 (alt3 (p + 1) b sr) r).isSome) =
        perms3.filter (fun r => r == altSi b sr oddP) :=
      List.filter_congr fun r hr => by rw [hev1 r hr]; split_ifs with h <;> simp [h]
    rw [hfl]
    have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases h_b with rfl|rfl|rfl <;> cases sr <;> cases oddP <;> decide
  have hc2 : (perms3.filter (fun r => (eval3 2 (alt3 (p + 1) b sr) r).isSome)).length = 1 := by
    have hmem_so : altP2 b sr ∈ perms3 := by
      have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      rcases h_b with rfl|rfl|rfl <;> cases sr <;> decide
    have hfl : perms3.filter (fun r => (eval3 2 (alt3 (p + 1) b sr) r).isSome) =
        perms3.filter (fun r => (eval3 2 (alt3 mode b sr) r).isSome) := by
      refine List.filter_congr fun r hr => ?_
      rw [hsp, eval3_append]
      have hb := eval3_alt_base b sr oddP r hr
      cases hmv : eval3 2 (alt3 mode b sr) r with
      | none => simp
      | some s =>
        have hso := hb.2.2
        rw [hmv, Option.all_some, beq_iff_eq] at hso
        simp only [Option.bind_some, hso]
        have hq := (eval3_alt3_2q q b sr (altP2 b sr) hmem_so).2
        rw [hq]
        by_cases hq0 : q = 0 <;> simp [hq0]
    rw [hfl]
    exact alt_mode_cnt2 b sr oddP
  exact ⟨hev1, hc1, hc2⟩

private def pureTbl : Bool → Fin 3 → Fin 6 → (T3 × T3 × ℕ × ℕ × T3 × T3 × ℕ × ℕ)
  | false, 0, 0 => ((2, 0, 1), (1, 2, 0), 1, 0, (2, 1, 0), (1, 0, 2), 1, 1)
  | false, 0, 1 => ((1, 0, 2), (1, 2, 0), 1, 0, (1, 2, 0), (1, 0, 2), 1, 1)
  | false, 0, 2 => ((0, 1, 2), (1, 2, 0), 1, 0, (0, 2, 1), (1, 0, 2), 1, 1)
  | false, 0, 3 => ((2, 0, 1), (1, 0, 2), 2, 1, (2, 1, 0), (1, 2, 0), 2, 1)
  | false, 0, 4 => ((1, 0, 2), (1, 0, 2), 2, 1, (1, 2, 0), (1, 2, 0), 2, 1)
  | false, 0, 5 => ((0, 1, 2), (1, 0, 2), 2, 1, (0, 2, 1), (1, 2, 0), 2, 1)
  | false, 1, 0 => ((0, 1, 2), (2, 0, 1), 0, 0, (0, 2, 1), (2, 1, 0), 0, 0)
  | false, 1, 1 => ((2, 0, 1), (2, 1, 0), 1, 0, (2, 1, 0), (2, 0, 1), 1, 1)
  | false, 1, 2 => ((1, 0, 2), (2, 1, 0), 1, 0, (1, 2, 0), (2, 0, 1), 1, 1)
  | false, 1, 3 => ((0, 1, 2), (2, 1, 0), 1, 0, (0, 2, 1), (2, 0, 1), 1, 1)
  | false, 1, 4 => ((2, 0, 1), (2, 0, 1), 2, 1, (2, 1, 0), (2, 1, 0), 2, 1)
  | false, 1, 5 => ((1, 0, 2), (2, 0, 1), 2, 1, (1, 2, 0), (2, 1, 0), 2, 1)
  | false, 2, 0 => ((1, 0, 2), (0, 2, 1), 1, 0, (1, 2, 0), (0, 1, 2), 1, 1)
  | false, 2, 1 => ((0, 1, 2), (0, 2, 1), 1, 0, (0, 2, 1), (0, 1, 2), 1, 1)
  | false, 2, 2 => ((2, 0, 1), (0, 1, 2), 2, 1, (2, 1, 0), (0, 2, 1), 2, 1)
  | false, 2, 3 => ((1, 0, 2), (0, 1, 2), 2, 1, (1, 2, 0), (0, 2, 1), 2, 1)
  | false, 2, 4 => ((0, 1, 2), (0, 1, 2), 2, 1, (0, 2, 1), (0, 2, 1), 2, 1)
  | false, 2, 5 => ((2, 0, 1), (0, 2, 1), 3, 1, (2, 1, 0), (0, 1, 2), 3, 2)
  | true, 0, 0 => ((0, 1, 2), (1, 2, 0), 0, 0, (1, 0, 2), (2, 1, 0), 0, 0)
  | true, 0, 1 => ((1, 2, 0), (2, 1, 0), 0, 1, (2, 1, 0), (1, 2, 0), 1, 1)
  | true, 0, 2 => ((0, 2, 1), (2, 1, 0), 0, 1, (2, 0, 1), (1, 2, 0), 1, 1)
  | true, 0, 3 => ((0, 1, 2), (2, 1, 0), 0, 1, (1, 0, 2), (1, 2, 0), 1, 1)
  | true, 0, 4 => ((1, 2, 0), (1, 2, 0), 1, 2, (2, 1, 0), (2, 1, 0), 1, 2)
  | true, 0, 5 => ((0, 2, 1), (1, 2, 0), 1, 2, (2, 0, 1), (2, 1, 0), 1, 2)
  | true, 1, 0 => ((1, 2, 0), (2, 0, 1), 0, 1, (2, 1, 0), (0, 2, 1), 1, 1)
  | true, 1, 1 => ((0, 2, 1), (2, 0, 1), 0, 1, (2, 0, 1), (0, 2, 1), 1, 1)
  | true, 1, 2 => ((0, 1, 2), (2, 0, 1), 0, 1, (1, 0, 2), (0, 2, 1), 1, 1)
  | true, 1, 3 => ((1, 2, 0), (0, 2, 1), 1, 2, (2, 1, 0), (2, 0, 1), 1, 2)
  | true, 1, 4 => ((0, 2, 1), (0, 2, 1), 1, 2, (2, 0, 1), (2, 0, 1), 1, 2)
  | true, 1, 5 => ((0, 1, 2), (0, 2, 1), 1, 2, (1, 0, 2), (2, 0, 1), 1, 2)
  | true, 2, 0 => ((0, 2, 1), (1, 0, 2), 0, 1, (2, 0, 1), (0, 1, 2), 1, 1)
  | true, 2, 1 => ((0, 1, 2), (1, 0, 2), 0, 1, (1, 0, 2), (0, 1, 2), 1, 1)
  | true, 2, 2 => ((1, 2, 0), (0, 1, 2), 1, 2, (2, 1, 0), (1, 0, 2), 1, 2)
  | true, 2, 3 => ((0, 2, 1), (0, 1, 2), 1, 2, (2, 0, 1), (1, 0, 2), 1, 2)
  | true, 2, 4 => ((0, 1, 2), (0, 1, 2), 1, 2, (1, 0, 2), (1, 0, 2), 1, 2)
  | true, 2, 5 => ((1, 2, 0), (1, 0, 2), 1, 3, (2, 1, 0), (0, 1, 2), 2, 3)

private def pureInv : Bool → T3 → T3 → Option (Fin 3 × Fin 6)
  | false, (2, 0, 1), (1, 2, 0) => some (0, 0)
  | false, (2, 1, 0), (1, 0, 2) => some (0, 0)
  | false, (1, 0, 2), (1, 2, 0) => some (0, 1)
  | false, (1, 2, 0), (1, 0, 2) => some (0, 1)
  | false, (0, 1, 2), (1, 2, 0) => some (0, 2)
  | false, (0, 2, 1), (1, 0, 2) => some (0, 2)
  | false, (2, 0, 1), (1, 0, 2) => some (0, 3)
  | false, (2, 1, 0), (1, 2, 0) => some (0, 3)
  | false, (1, 0, 2), (1, 0, 2) => some (0, 4)
  | false, (1, 2, 0), (1, 2, 0) => some (0, 4)
  | false, (0, 1, 2), (1, 0, 2) => some (0, 5)
  | false, (0, 2, 1), (1, 2, 0) => some (0, 5)
  | false, (0, 1, 2), (2, 0, 1) => some (1, 0)
  | false, (0, 2, 1), (2, 1, 0) => some (1, 0)
  | false, (2, 0, 1), (2, 1, 0) => some (1, 1)
  | false, (2, 1, 0), (2, 0, 1) => some (1, 1)
  | false, (1, 0, 2), (2, 1, 0) => some (1, 2)
  | false, (1, 2, 0), (2, 0, 1) => some (1, 2)
  | false, (0, 1, 2), (2, 1, 0) => some (1, 3)
  | false, (0, 2, 1), (2, 0, 1) => some (1, 3)
  | false, (2, 0, 1), (2, 0, 1) => some (1, 4)
  | false, (2, 1, 0), (2, 1, 0) => some (1, 4)
  | false, (1, 0, 2), (2, 0, 1) => some (1, 5)
  | false, (1, 2, 0), (2, 1, 0) => some (1, 5)
  | false, (1, 0, 2), (0, 2, 1) => some (2, 0)
  | false, (1, 2, 0), (0, 1, 2) => some (2, 0)
  | false, (0, 1, 2), (0, 2, 1) => some (2, 1)
  | false, (0, 2, 1), (0, 1, 2) => some (2, 1)
  | false, (2, 0, 1), (0, 1, 2) => some (2, 2)
  | false, (2, 1, 0), (0, 2, 1) => some (2, 2)
  | false, (1, 0, 2), (0, 1, 2) => some (2, 3)
  | false, (1, 2, 0), (0, 2, 1) => some (2, 3)
  | false, (0, 1, 2), (0, 1, 2) => some (2, 4)
  | false, (0, 2, 1), (0, 2, 1) => some (2, 4)
  | false, (2, 0, 1), (0, 2, 1) => some (2, 5)
  | false, (2, 1, 0), (0, 1, 2) => some (2, 5)
  | true, (0, 1, 2), (1, 2, 0) => some (0, 0)
  | true, (1, 0, 2), (2, 1, 0) => some (0, 0)
  | true, (1, 2, 0), (2, 1, 0) => some (0, 1)
  | true, (2, 1, 0), (1, 2, 0) => some (0, 1)
  | true, (0, 2, 1), (2, 1, 0) => some (0, 2)
  | true, (2, 0, 1), (1, 2, 0) => some (0, 2)
  | true, (0, 1, 2), (2, 1, 0) => some (0, 3)
  | true, (1, 0, 2), (1, 2, 0) => some (0, 3)
  | true, (1, 2, 0), (1, 2, 0) => some (0, 4)
  | true, (2, 1, 0), (2, 1, 0) => some (0, 4)
  | true, (0, 2, 1), (1, 2, 0) => some (0, 5)
  | true, (2, 0, 1), (2, 1, 0) => some (0, 5)
  | true, (1, 2, 0), (2, 0, 1) => some (1, 0)
  | true, (2, 1, 0), (0, 2, 1) => some (1, 0)
  | true, (0, 2, 1), (2, 0, 1) => some (1, 1)
  | true, (2, 0, 1), (0, 2, 1) => some (1, 1)
  | true, (0, 1, 2), (2, 0, 1) => some (1, 2)
  | true, (1, 0, 2), (0, 2, 1) => some (1, 2)
  | true, (1, 2, 0), (0, 2, 1) => some (1, 3)
  | true, (2, 1, 0), (2, 0, 1) => some (1, 3)
  | true, (0, 2, 1), (0, 2, 1) => some (1, 4)
  | true, (2, 0, 1), (2, 0, 1) => some (1, 4)
  | true, (0, 1, 2), (0, 2, 1) => some (1, 5)
  | true, (1, 0, 2), (2, 0, 1) => some (1, 5)
  | true, (0, 2, 1), (1, 0, 2) => some (2, 0)
  | true, (2, 0, 1), (0, 1, 2) => some (2, 0)
  | true, (0, 1, 2), (1, 0, 2) => some (2, 1)
  | true, (1, 0, 2), (0, 1, 2) => some (2, 1)
  | true, (1, 2, 0), (0, 1, 2) => some (2, 2)
  | true, (2, 1, 0), (1, 0, 2) => some (2, 2)
  | true, (0, 2, 1), (0, 1, 2) => some (2, 3)
  | true, (2, 0, 1), (1, 0, 2) => some (2, 3)
  | true, (0, 1, 2), (0, 1, 2) => some (2, 4)
  | true, (1, 0, 2), (1, 0, 2) => some (2, 4)
  | true, (1, 2, 0), (1, 0, 2) => some (2, 5)
  | true, (2, 1, 0), (0, 1, 2) => some (2, 5)
  | _, _, _ => none

private lemma pureInv_spec (d : Bool) (s : Fin 3) (r : Fin 6) :
    let t := pureTbl d s r
    pureInv d t.1 t.2.1 = some (s, r) ∧ pureInv d t.2.2.2.2.1 t.2.2.2.2.2.1 = some (s, r) := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_pure_base (d : Bool) (s : Fin 3) (r : Fin 6) (p : T3) (hp : p ∈ perms3) :
    let t := pureTbl d s r
    (eval3 (if d then 2 else 1) (cyc3 (r.val + 2) s d) p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1, t.2.2.2.1)
      else if p = t.2.2.2.2.1 then some (t.2.2.2.2.2.1.1, t.2.2.2.2.2.1.2.1, t.2.2.2.2.2.1.2.2, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2)
      else none) ∧
    (t.2.1 = cycP1 s d ∨ t.2.1 = cycP2 s d) ∧
    (t.2.2.2.2.2.1 = cycP1 s d ∨ t.2.2.2.2.2.1 = cycP2 s d) ∧
    (t.1 ≠ t.2.2.2.2.1) ∧
    (eval3 (if d then 1 else 2) (cyc3 2 s d) p = none) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma pureTbl_mem1 (d : Bool) (s : Fin 3) (r : Fin 6) : (pureTbl d s r).2.1 ∈ perms3 := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma pureTbl_mem2 (d : Bool) (s : Fin 3) (r : Fin 6) : (pureTbl d s r).2.2.2.2.2.1 ∈ perms3 := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma pureTbl_cnt (d : Bool) (s : Fin 3) (r : Fin 6) :
    (perms3.filter (fun p => p == (pureTbl d s r).1 || p == (pureTbl d s r).2.2.2.2.1)).length = 2 := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma pureTbl_si_mem (d : Bool) (s : Fin 3) (r : Fin 6) : (pureTbl d s r).1 ∈ perms3 := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma pureTbl_si_ne (d : Bool) (s : Fin 3) (r : Fin 6) : (pureTbl d s r).1 ≠ (pureTbl d s r).2.2.2.2.1 := by
  have h_s : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> rcases h_s with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_pureCyc (m : ℕ) (s : Fin 3) (d : Bool) :
    let q := m / 6
    let r : Fin 6 := ⟨m % 6, Nat.mod_lt _ (by omega)⟩
    let t := pureTbl d s r
    let c0 := if d then q else 2 * q
    let c1 := if d then 2 * q else q
    (∀ p ∈ perms3, eval3 (if d then 2 else 1) (cyc3 (m + 2) s d) p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1 + c0, t.2.2.2.1 + c1)
      else if p = t.2.2.2.2.1 then some (t.2.2.2.2.2.1.1, t.2.2.2.2.2.1.2.1, t.2.2.2.2.2.1.2.2, t.2.2.2.2.2.2.1 + c0, t.2.2.2.2.2.2.2 + c1)
      else none) ∧
    (∀ p ∈ perms3, eval3 (if d then 1 else 2) (cyc3 (m + 2) s d) p = none) ∧
    (perms3.filter (fun p => (eval3 (if d then 2 else 1) (cyc3 (m + 2) s d) p).isSome)).length = 2 := by
  let q := m / 6
  let r : Fin 6 := ⟨m % 6, Nat.mod_lt _ (by omega)⟩
  let t := pureTbl d s r
  have hm : m + 2 = 6 * q + (r.val + 2) := by simp [q, r]; omega
  have hsp : cyc3 (m + 2) s d = cyc3 (6 * q) s d ++ cyc3 (r.val + 2) s d := by
    rw [hm, cyc3_add_6]
  have hmem_so1 : t.2.1 ∈ perms3 := pureTbl_mem1 d s r
  have hmem_so2 : t.2.2.2.2.2.1 ∈ perms3 := pureTbl_mem2 d s r
  have hgood : ∀ p ∈ perms3, eval3 (if d then 2 else 1) (cyc3 (m + 2) s d) p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1 + (if d then q else 2 * q), t.2.2.2.1 + (if d then 2 * q else q))
      else if p = t.2.2.2.2.1 then some (t.2.2.2.2.2.1.1, t.2.2.2.2.2.1.2.1, t.2.2.2.2.2.1.2.2, t.2.2.2.2.2.2.1 + (if d then q else 2 * q), t.2.2.2.2.2.2.2 + (if d then 2 * q else q))
      else none := by
    intro p hp
    rw [hsp, eval3_append]
    have hb := eval3_pure_base d s r p hp
    rw [hb.1]
    by_cases h1 : p = t.1
    · rw [if_pos h1, if_pos h1]; simp only [Option.bind_some]
      have hq := eval3_cyc3_6q q s d t.2.1 hmem_so1
      rw [hq, if_pos hb.2.1]
      by_cases hq0 : q = 0 <;> cases d <;> simp [hq0, t]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : p = t.2.2.2.2.1
      · rw [if_pos h2, if_pos h2]; simp only [Option.bind_some]
        have hq := eval3_cyc3_6q q s d t.2.2.2.2.2.1 hmem_so2
        rw [hq, if_pos hb.2.2.1]
        by_cases hq0 : q = 0 <;> cases d <;> simp [hq0, t]
      · simp [h2, t]
  have hbad' : ∀ p ∈ perms3, eval3 (if d then 1 else 2) (cyc3 (m + 2) s d) p = none := by
    intro p hp
    rw [show m + 2 = 2 + m by omega, cyc3_add, eval3_append]
    cases hm' : eval3 (if d then 1 else 2) (cyc3 m (s + Fin.ofNat 3 2 * step3 d) d) p with
    | none => rfl
    | some mid =>
      have hmid := eval3_mem_perms3 _ _ _ _ hp hm'
      simp only [Option.bind_some]
      rw [(eval3_pure_base d s 0 (mid.1, mid.2.1, mid.2.2.1) hmid).2.2.2.2]; rfl
  have hcnt : (perms3.filter (fun p => (eval3 (if d then 2 else 1) (cyc3 (m + 2) s d) p).isSome)).length = 2 := by
    have hfl : perms3.filter (fun p => (eval3 (if d then 2 else 1) (cyc3 (m + 2) s d) p).isSome) =
        perms3.filter (fun p => p == t.1 || p == t.2.2.2.2.1) :=
      List.filter_congr fun p hp => by
        rw [hgood p hp]
        by_cases h1 : p = t.1
        · rw [if_pos h1]; simp [h1]
        · rw [if_neg h1]
          by_cases h2 : p = t.2.2.2.2.1
          · rw [if_pos h2]; simp [h2]
          · rw [if_neg h2]; simp [h1, h2]
    rw [hfl]
    exact pureTbl_cnt d s r
  exact ⟨hgood, hbad', hcnt⟩

private def cycTbl : Bool → Bool → Fin 3 → Fin 6 → (T3 × T3 × ℕ × ℕ)
  | false, false, 0, 0 => ((2, 1, 0), (0, 1, 2), 2, 1)
  | false, false, 0, 1 => ((1, 2, 0), (0, 1, 2), 2, 1)
  | false, false, 0, 2 => ((0, 2, 1), (0, 1, 2), 2, 1)
  | false, false, 0, 3 => ((2, 0, 1), (0, 1, 2), 3, 1)
  | false, false, 0, 4 => ((1, 0, 2), (0, 1, 2), 3, 1)
  | false, false, 0, 5 => ((0, 1, 2), (0, 1, 2), 3, 1)
  | false, false, 1, 0 => ((0, 2, 1), (1, 2, 0), 1, 0)
  | false, false, 1, 1 => ((2, 0, 1), (1, 2, 0), 2, 0)
  | false, false, 1, 2 => ((1, 0, 2), (1, 2, 0), 2, 0)
  | false, false, 1, 3 => ((0, 1, 2), (1, 2, 0), 2, 0)
  | false, false, 1, 4 => ((2, 1, 0), (1, 2, 0), 3, 1)
  | false, false, 1, 5 => ((1, 2, 0), (1, 2, 0), 3, 1)
  | false, false, 2, 0 => ((1, 0, 2), (2, 0, 1), 1, 0)
  | false, false, 2, 1 => ((0, 1, 2), (2, 0, 1), 1, 0)
  | false, false, 2, 2 => ((2, 1, 0), (2, 0, 1), 2, 1)
  | false, false, 2, 3 => ((1, 2, 0), (2, 0, 1), 2, 1)
  | false, false, 2, 4 => ((0, 2, 1), (2, 0, 1), 2, 1)
  | false, false, 2, 5 => ((2, 0, 1), (2, 0, 1), 3, 1)
  | false, true, 0, 0 => ((2, 1, 0), (1, 0, 2), 2, 1)
  | false, true, 0, 1 => ((1, 2, 0), (1, 0, 2), 2, 1)
  | false, true, 0, 2 => ((0, 2, 1), (1, 0, 2), 2, 1)
  | false, true, 0, 3 => ((2, 0, 1), (1, 0, 2), 3, 1)
  | false, true, 0, 4 => ((1, 0, 2), (1, 0, 2), 3, 1)
  | false, true, 0, 5 => ((0, 1, 2), (1, 0, 2), 3, 1)
  | false, true, 1, 0 => ((0, 2, 1), (2, 1, 0), 1, 0)
  | false, true, 1, 1 => ((2, 0, 1), (2, 1, 0), 2, 0)
  | false, true, 1, 2 => ((1, 0, 2), (2, 1, 0), 2, 0)
  | false, true, 1, 3 => ((0, 1, 2), (2, 1, 0), 2, 0)
  | false, true, 1, 4 => ((2, 1, 0), (2, 1, 0), 3, 1)
  | false, true, 1, 5 => ((1, 2, 0), (2, 1, 0), 3, 1)
  | false, true, 2, 0 => ((1, 0, 2), (0, 2, 1), 2, 0)
  | false, true, 2, 1 => ((0, 1, 2), (0, 2, 1), 2, 0)
  | false, true, 2, 2 => ((2, 1, 0), (0, 2, 1), 3, 1)
  | false, true, 2, 3 => ((1, 2, 0), (0, 2, 1), 3, 1)
  | false, true, 2, 4 => ((0, 2, 1), (0, 2, 1), 3, 1)
  | false, true, 2, 5 => ((2, 0, 1), (0, 2, 1), 4, 1)
  | true, false, 0, 0 => ((1, 0, 2), (2, 0, 1), 0, 1)
  | true, false, 0, 1 => ((1, 2, 0), (2, 0, 1), 0, 2)
  | true, false, 0, 2 => ((0, 2, 1), (2, 0, 1), 0, 2)
  | true, false, 0, 3 => ((0, 1, 2), (2, 0, 1), 0, 2)
  | true, false, 0, 4 => ((2, 1, 0), (2, 0, 1), 1, 3)
  | true, false, 0, 5 => ((2, 0, 1), (2, 0, 1), 1, 3)
  | true, false, 1, 0 => ((2, 1, 0), (0, 1, 2), 1, 2)
  | true, false, 1, 1 => ((2, 0, 1), (0, 1, 2), 1, 2)
  | true, false, 1, 2 => ((1, 0, 2), (0, 1, 2), 1, 2)
  | true, false, 1, 3 => ((1, 2, 0), (0, 1, 2), 1, 3)
  | true, false, 1, 4 => ((0, 2, 1), (0, 1, 2), 1, 3)
  | true, false, 1, 5 => ((0, 1, 2), (0, 1, 2), 1, 3)
  | true, false, 2, 0 => ((0, 2, 1), (1, 2, 0), 0, 1)
  | true, false, 2, 1 => ((0, 1, 2), (1, 2, 0), 0, 1)
  | true, false, 2, 2 => ((2, 1, 0), (1, 2, 0), 1, 2)
  | true, false, 2, 3 => ((2, 0, 1), (1, 2, 0), 1, 2)
  | true, false, 2, 4 => ((1, 0, 2), (1, 2, 0), 1, 2)
  | true, false, 2, 5 => ((1, 2, 0), (1, 2, 0), 1, 3)
  | true, true, 0, 0 => ((1, 0, 2), (2, 1, 0), 0, 1)
  | true, true, 0, 1 => ((1, 2, 0), (2, 1, 0), 0, 2)
  | true, true, 0, 2 => ((0, 2, 1), (2, 1, 0), 0, 2)
  | true, true, 0, 3 => ((0, 1, 2), (2, 1, 0), 0, 2)
  | true, true, 0, 4 => ((2, 1, 0), (2, 1, 0), 1, 3)
  | true, true, 0, 5 => ((2, 0, 1), (2, 1, 0), 1, 3)
  | true, true, 1, 0 => ((2, 1, 0), (0, 2, 1), 1, 2)
  | true, true, 1, 1 => ((2, 0, 1), (0, 2, 1), 1, 2)
  | true, true, 1, 2 => ((1, 0, 2), (0, 2, 1), 1, 2)
  | true, true, 1, 3 => ((1, 2, 0), (0, 2, 1), 1, 3)
  | true, true, 1, 4 => ((0, 2, 1), (0, 2, 1), 1, 3)
  | true, true, 1, 5 => ((0, 1, 2), (0, 2, 1), 1, 3)
  | true, true, 2, 0 => ((0, 2, 1), (1, 0, 2), 0, 2)
  | true, true, 2, 1 => ((0, 1, 2), (1, 0, 2), 0, 2)
  | true, true, 2, 2 => ((2, 1, 0), (1, 0, 2), 1, 3)
  | true, true, 2, 3 => ((2, 0, 1), (1, 0, 2), 1, 3)
  | true, true, 2, 4 => ((1, 0, 2), (1, 0, 2), 1, 3)
  | true, true, 2, 5 => ((1, 2, 0), (1, 0, 2), 1, 4)

private def cycInv : Bool → T3 → T3 → Option (Bool × Fin 3 × Fin 6)
  | false, (2, 1, 0), (0, 1, 2) => some (false, 0, 0)
  | false, (1, 2, 0), (0, 1, 2) => some (false, 0, 1)
  | false, (0, 2, 1), (0, 1, 2) => some (false, 0, 2)
  | false, (2, 0, 1), (0, 1, 2) => some (false, 0, 3)
  | false, (1, 0, 2), (0, 1, 2) => some (false, 0, 4)
  | false, (0, 1, 2), (0, 1, 2) => some (false, 0, 5)
  | false, (0, 2, 1), (1, 2, 0) => some (false, 1, 0)
  | false, (2, 0, 1), (1, 2, 0) => some (false, 1, 1)
  | false, (1, 0, 2), (1, 2, 0) => some (false, 1, 2)
  | false, (0, 1, 2), (1, 2, 0) => some (false, 1, 3)
  | false, (2, 1, 0), (1, 2, 0) => some (false, 1, 4)
  | false, (1, 2, 0), (1, 2, 0) => some (false, 1, 5)
  | false, (1, 0, 2), (2, 0, 1) => some (false, 2, 0)
  | false, (0, 1, 2), (2, 0, 1) => some (false, 2, 1)
  | false, (2, 1, 0), (2, 0, 1) => some (false, 2, 2)
  | false, (1, 2, 0), (2, 0, 1) => some (false, 2, 3)
  | false, (0, 2, 1), (2, 0, 1) => some (false, 2, 4)
  | false, (2, 0, 1), (2, 0, 1) => some (false, 2, 5)
  | false, (2, 1, 0), (1, 0, 2) => some (true, 0, 0)
  | false, (1, 2, 0), (1, 0, 2) => some (true, 0, 1)
  | false, (0, 2, 1), (1, 0, 2) => some (true, 0, 2)
  | false, (2, 0, 1), (1, 0, 2) => some (true, 0, 3)
  | false, (1, 0, 2), (1, 0, 2) => some (true, 0, 4)
  | false, (0, 1, 2), (1, 0, 2) => some (true, 0, 5)
  | false, (0, 2, 1), (2, 1, 0) => some (true, 1, 0)
  | false, (2, 0, 1), (2, 1, 0) => some (true, 1, 1)
  | false, (1, 0, 2), (2, 1, 0) => some (true, 1, 2)
  | false, (0, 1, 2), (2, 1, 0) => some (true, 1, 3)
  | false, (2, 1, 0), (2, 1, 0) => some (true, 1, 4)
  | false, (1, 2, 0), (2, 1, 0) => some (true, 1, 5)
  | false, (1, 0, 2), (0, 2, 1) => some (true, 2, 0)
  | false, (0, 1, 2), (0, 2, 1) => some (true, 2, 1)
  | false, (2, 1, 0), (0, 2, 1) => some (true, 2, 2)
  | false, (1, 2, 0), (0, 2, 1) => some (true, 2, 3)
  | false, (0, 2, 1), (0, 2, 1) => some (true, 2, 4)
  | false, (2, 0, 1), (0, 2, 1) => some (true, 2, 5)
  | true, (1, 0, 2), (2, 0, 1) => some (false, 0, 0)
  | true, (1, 2, 0), (2, 0, 1) => some (false, 0, 1)
  | true, (0, 2, 1), (2, 0, 1) => some (false, 0, 2)
  | true, (0, 1, 2), (2, 0, 1) => some (false, 0, 3)
  | true, (2, 1, 0), (2, 0, 1) => some (false, 0, 4)
  | true, (2, 0, 1), (2, 0, 1) => some (false, 0, 5)
  | true, (2, 1, 0), (0, 1, 2) => some (false, 1, 0)
  | true, (2, 0, 1), (0, 1, 2) => some (false, 1, 1)
  | true, (1, 0, 2), (0, 1, 2) => some (false, 1, 2)
  | true, (1, 2, 0), (0, 1, 2) => some (false, 1, 3)
  | true, (0, 2, 1), (0, 1, 2) => some (false, 1, 4)
  | true, (0, 1, 2), (0, 1, 2) => some (false, 1, 5)
  | true, (0, 2, 1), (1, 2, 0) => some (false, 2, 0)
  | true, (0, 1, 2), (1, 2, 0) => some (false, 2, 1)
  | true, (2, 1, 0), (1, 2, 0) => some (false, 2, 2)
  | true, (2, 0, 1), (1, 2, 0) => some (false, 2, 3)
  | true, (1, 0, 2), (1, 2, 0) => some (false, 2, 4)
  | true, (1, 2, 0), (1, 2, 0) => some (false, 2, 5)
  | true, (1, 0, 2), (2, 1, 0) => some (true, 0, 0)
  | true, (1, 2, 0), (2, 1, 0) => some (true, 0, 1)
  | true, (0, 2, 1), (2, 1, 0) => some (true, 0, 2)
  | true, (0, 1, 2), (2, 1, 0) => some (true, 0, 3)
  | true, (2, 1, 0), (2, 1, 0) => some (true, 0, 4)
  | true, (2, 0, 1), (2, 1, 0) => some (true, 0, 5)
  | true, (2, 1, 0), (0, 2, 1) => some (true, 1, 0)
  | true, (2, 0, 1), (0, 2, 1) => some (true, 1, 1)
  | true, (1, 0, 2), (0, 2, 1) => some (true, 1, 2)
  | true, (1, 2, 0), (0, 2, 1) => some (true, 1, 3)
  | true, (0, 2, 1), (0, 2, 1) => some (true, 1, 4)
  | true, (0, 1, 2), (0, 2, 1) => some (true, 1, 5)
  | true, (0, 2, 1), (1, 0, 2) => some (true, 2, 0)
  | true, (0, 1, 2), (1, 0, 2) => some (true, 2, 1)
  | true, (2, 1, 0), (1, 0, 2) => some (true, 2, 2)
  | true, (2, 0, 1), (1, 0, 2) => some (true, 2, 3)
  | true, (1, 0, 2), (1, 0, 2) => some (true, 2, 4)
  | true, (1, 2, 0), (1, 0, 2) => some (true, 2, 5)
  | _, _, _ => none

private lemma cycInv_spec (d eo : Bool) (b : Fin 3) (r : Fin 6) :
    let t := cycTbl d eo b r
    cycInv d t.1 t.2.1 = some (eo, b, r) := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_cyc_base (d eo : Bool) (b : Fin 3) (r : Fin 6) (p : T3) (hp : p ∈ perms3) :
    let t := cycTbl d eo b r
    let pref := if eo then alt3 3 b false else alt3 2 b true
    let k := if d then 2 else 1
    let s := b + step3 d
    (eval3 k (pref ++ cyc3 (r.val + 1) s d) p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1, t.2.2.2) else none) ∧
    (t.2.1 = if d then altP2 b (!eo) else altP1 b (!eo)) ∧
    ((eval3 k (cyc3 (r.val + 1) s d) p).all (fun mid => !(p == t.1) || ((mid.1, mid.2.1, mid.2.2.1) == cycP1 s d || (mid.1, mid.2.1, mid.2.2.1) == cycP2 s d)) = true) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_cyc_bad_pref (d eo : Bool) (b : Fin 3) (p : T3) (hp : p ∈ perms3) :
    eval3 (if d then 1 else 2) ((if eo then alt3 3 b false else alt3 2 b true) ++ cyc3 1 (b + step3 d) d) p = none := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma cycTbl_mem (d eo : Bool) (b : Fin 3) (r : Fin 6) : (cycTbl d eo b r).2.1 ∈ perms3 := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma cycTbl_si_mem (d eo : Bool) (b : Fin 3) (r : Fin 6) : (cycTbl d eo b r).1 ∈ perms3 := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma cycTbl_cnt (d eo : Bool) (b : Fin 3) (r : Fin 6) :
    (perms3.filter (fun p => p == (cycTbl d eo b r).1)).length = 1 := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
  cases d <;> cases eo <;> rcases h_b with rfl|rfl|rfl <;> rcases h_r with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma eval3_cyc_EO (q : ℕ) (b : Fin 3) (d eo : Bool) (m : ℕ) :
    let m6 := m / 6
    let r : Fin 6 := ⟨m % 6, Nat.mod_lt _ (by omega)⟩
    let t := cycTbl d eo b r
    let k := if d then 2 else 1
    let pref := if eo then alt3 (2 * q + 3) b false else alt3 (2 * q + 2) b true
    let w := pref ++ cyc3 (m + 1) (b + step3 d) d
    let c0 := if d then m6 else q + 2 * m6
    let c1 := if d then q + 2 * m6 else m6
    (∀ p ∈ perms3, eval3 k w p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1 + c0, t.2.2.2 + c1) else none) ∧
    (∀ p ∈ perms3, eval3 (if d then 1 else 2) w p = none) ∧
    (perms3.filter (fun p => (eval3 k w p).isSome)).length = 1 := by
  let m6 := m / 6
  let r : Fin 6 := ⟨m % 6, Nat.mod_lt _ (by omega)⟩
  let t := cycTbl d eo b r
  let k := if d then 2 else 1
  let s := b + step3 d
  let pref0 := if eo then alt3 3 b false else alt3 2 b true
  let pref := if eo then alt3 (2 * q + 3) b false else alt3 (2 * q + 2) b true
  have hm : m + 1 = 6 * m6 + (r.val + 1) := by simp [m6, r]; omega
  have hpref : pref = alt3 (2 * q) b (!eo) ++ pref0 := by
    cases eo <;> simp only [pref, pref0, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · exact alt3_add_even q 2 b true
    · exact alt3_add_even q 3 b false
  have hw : pref ++ cyc3 (m + 1) s d = alt3 (2 * q) b (!eo) ++ (pref0 ++ (cyc3 (6 * m6) s d ++ cyc3 (r.val + 1) s d)) := by
    rw [hpref, hm, cyc3_add_6]; simp only [List.append_assoc]
  have hmem_so : t.2.1 ∈ perms3 := cycTbl_mem d eo b r
  have hgood : ∀ p ∈ perms3, eval3 k (pref ++ cyc3 (m + 1) s d) p =
      if p = t.1 then some (t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1 + (if d then m6 else q + 2 * m6), t.2.2.2 + (if d then q + 2 * m6 else m6))
      else none := by
    intro p hp
    rw [hw, eval3_append, eval3_append, eval3_append]
    have hb := eval3_cyc_base d eo b r p hp
    by_cases hpt : p = t.1
    · rw [if_pos hpt]
      cases hcv : eval3 k (cyc3 (r.val + 1) s d) p with
      | none =>
        have h1 := hb.1; rw [eval3_append, hcv, Option.bind_none, if_pos hpt] at h1; cases h1
      | some mid =>
        have hmid_mem := eval3_mem_perms3 k _ p mid hp hcv
        have hmid_cyc : (mid.1, mid.2.1, mid.2.2.1) = cycP1 s d ∨ (mid.1, mid.2.1, mid.2.2.1) = cycP2 s d := by have h := hb.2.2; rw [hcv, hpt] at h; simpa only [Option.all_some, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, t, s] using h
        have hc6 := eval3_cyc3_6q m6 s d (mid.1, mid.2.1, mid.2.2.1) hmid_mem
        have hb1 := hb.1; rw [eval3_append, hcv, Option.bind_some, if_pos hpt] at hb1
        simp only [Option.bind_some, k, s] at hc6 hb1 ⊢
        rw [hc6]
        cases hm6 : m6 with
        | zero =>
          simp only [↓reduceIte, Option.map_some, Nat.add_zero] at hb1 ⊢
          dsimp only [pref0, k, s] at hb1 ⊢
          simp only [Option.bind_some] at hb1 ⊢
          rw [hb1]
          have hq2 := eval3_alt3_2q q b (!eo) t.2.1 hmem_so
          cases d with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
            simp only [Option.bind_some, Prod.mk.eta]
            dsimp only [t] at hq2 ⊢
            rw [hq2.1, hb.2.1]; by_cases hq0 : q = 0 <;> simp [hq0, Nat.add_comm, Nat.add_assoc]
          | true =>
            simp only [↓reduceIte] at hb ⊢
            simp only [Option.bind_some, Prod.mk.eta]
            dsimp only [t] at hq2 ⊢
            rw [hq2.2, hb.2.1]; by_cases hq0 : q = 0 <;> simp [hq0, Nat.add_comm, Nat.add_assoc]
        | succ m6' =>
          rw [if_pos hmid_cyc]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Option.map_some, Option.bind_some] at hb1 ⊢
          cases hpr : eval3 k pref0 (mid.1, mid.2.1, mid.2.2.1) with
          | none => rw [hpr] at hb1; simp at hb1
          | some out =>
            rw [hpr, Option.map_some, Option.some.injEq] at hb1
            rcases out with ⟨o1, o2, o3, od0, od1⟩
            simp only [Prod.mk.injEq] at hb1
            rcases hb1 with ⟨ho1, ho2, ho3, hd0, hd1⟩
            rw [ho1, ho2, ho3]
            have hq2 := eval3_alt3_2q q b (!eo) t.2.1 hmem_so
            cases d with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.bind_some, Prod.mk.eta] at hb hq2 ⊢
              dsimp only [t] at hq2 ⊢
              rw [hq2.1, hb.2.1]
              by_cases hq0 : q = 0 <;> simp [hq0] <;> omega
            | true =>
              simp only [↓reduceIte, Option.map_some, Option.bind_some, Prod.mk.eta] at hb hq2 ⊢
              dsimp only [t] at hq2 ⊢
              rw [hq2.2, hb.2.1]
              by_cases hq0 : q = 0 <;> simp [hq0] <;> omega
    · rw [if_neg hpt]
      cases hcv : eval3 k (cyc3 (r.val + 1) s d) p with
      | none => rfl
      | some mid =>
        have hmid_mem := eval3_mem_perms3 k _ p mid hp hcv
        have hb1 := hb.1; rw [eval3_append, hcv, Option.bind_some, if_neg hpt] at hb1
        simp only [Option.bind_some]
        rw [eval3_cyc3_6q m6 s d (mid.1, mid.2.1, mid.2.2.1) hmid_mem]
        by_cases hm6 : m6 = 0
        · simp only [hm6, ↓reduceIte, Option.map_some, Option.bind_some]
          cases hpr : eval3 k pref0 (mid.1, mid.2.1, mid.2.2.1) with
          | none => simp
          | some out => rw [hpr] at hb1; simp at hb1
        · rw [if_neg hm6]
          by_cases hcy : (mid.1, mid.2.1, mid.2.2.1) = cycP1 s d ∨ (mid.1, mid.2.1, mid.2.2.1) = cycP2 s d
          · rw [if_pos hcy]; simp only [Option.map_some, Option.bind_some]
            cases hpr : eval3 k pref0 (mid.1, mid.2.1, mid.2.2.1) with
            | none => simp
            | some out => rw [hpr] at hb1; simp at hb1
          · rw [if_neg hcy]; simp
  have hbad : ∀ p ∈ perms3, eval3 (if d then 1 else 2) (pref ++ cyc3 (m + 1) s d) p = none := by
    intro p hp
    cases m with
    | zero =>
      rw [hpref, List.append_assoc, eval3_append]
      cases hv : eval3 (if d then 1 else 2) (pref0 ++ cyc3 1 s d) p with
      | none => rfl
      | some _ => rw [eval3_cyc_bad_pref d eo b p hp] at hv; cases hv
    | succ m' =>
      rw [show m' + 1 + 1 = 2 + m' by omega, cyc3_add, show pref ++ (cyc3 2 s d ++ cyc3 m' (s + Fin.ofNat 3 2 * step3 d) d) =
          (pref ++ cyc3 2 s d) ++ cyc3 m' (s + Fin.ofNat 3 2 * step3 d) d by simp [List.append_assoc],
          eval3_append]
      cases hv : eval3 (if d then 1 else 2) (cyc3 m' (s + Fin.ofNat 3 2 * step3 d) d) p with
      | none => rfl
      | some mid =>
        have hmid := eval3_mem_perms3 _ _ _ _ hp hv
        simp only [Option.bind_some]
        rw [eval3_append, (eval3_pure_base d s 0 (mid.1, mid.2.1, mid.2.2.1) hmid).2.2.2.2]
        rfl
  have hcnt : (perms3.filter (fun p => (eval3 k (pref ++ cyc3 (m + 1) s d) p).isSome)).length = 1 := by
    have hfl : perms3.filter (fun p => (eval3 k (pref ++ cyc3 (m + 1) s d) p).isSome) =
        perms3.filter (fun p => p == t.1) :=
      List.filter_congr fun p hp => by rw [hgood p hp]; split_ifs with h <;> simp [h]
    rw [hfl]
    exact cycTbl_cnt d eo b r
  exact ⟨hgood, hbad, hcnt⟩

private def actCount (k : ℕ) (w : Word) : ℕ :=
  (perms3.filter (fun p => (eval3 k w p).isSome)).length

private lemma actCount_eq {{u v : Word}} (h : Equivalent 3 (some u) (some v)) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    actCount k u = actCount k v := by
  have hev := (equiv3_iff_eval3 (some u) (some v)).mp h k hk
  simp only [actCount]
  congr 1
  exact List.filter_congr fun p hp => by simpa [eval3O] using congrArg Option.isSome (hev p hp)

private lemma actCount_empty : actCount 1 [] = 6 ∧ actCount 2 [] = 6 := by decide

private lemma actCount_alt0_false (b : Fin 3) :
    actCount 1 (alt3 1 b false) = 2 ∧ actCount 2 (alt3 1 b false) = 2 := by
  have h_b : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h_b with rfl|rfl|rfl <;> decide

private def expectedCount : NF → ℕ × ℕ
  | .empty => (6, 6)
  | .alt 0 _ false => (2, 2)
  | .alt _ _ _ => (1, 1)
  | .pureCyc _ _ true => (0, 2)
  | .pureCyc _ _ false => (2, 0)
  | .cycE _ _ true _ => (0, 1)
  | .cycE _ _ false _ => (1, 0)
  | .cycO _ _ true _ => (0, 1)
  | .cycO _ _ false _ => (1, 0)

private lemma nf_actCount (nf : NF) :
    actCount 1 (evalNF nf) = (expectedCount nf).1 ∧ actCount 2 (evalNF nf) = (expectedCount nf).2 := by
  cases nf with
  | empty => exact actCount_empty
  | alt p b sr =>
    cases p with
    | zero =>
      cases sr
      · exact actCount_alt0_false b
      · have h := eval3_alt_nontriv 0 b true (Or.inr rfl); exact ⟨h.2.1, h.2.2⟩
    | succ p' =>
      have h := eval3_alt_nontriv (p' + 1) b sr (Or.inl (by omega)); exact ⟨h.2.1, h.2.2⟩
  | pureCyc m s d =>
    have h := eval3_pureCyc m s d
    have hz : actCount (if d then 1 else 2) (cyc3 (m + 2) s d) = 0 := by
      simp only [actCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; rw [h.2.1 p hp]; simp
    cases d
    · exact ⟨h.2.2, hz⟩
    · exact ⟨hz, h.2.2⟩
  | cycE q b d m =>
    have h := eval3_cyc_EO q b d false m
    have hz : actCount (if d then 1 else 2) (alt3 (2 * q + 2) b true ++ cyc3 (m + 1) (b + step3 d) d) = 0 := by
      simp only [actCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; have hb_ := h.2.1 p hp; simp only [Bool.false_eq_true, ↓reduceIte] at hb_; rw [hb_]; simp
    cases d
    · exact ⟨h.2.2, hz⟩
    · exact ⟨hz, h.2.2⟩
  | cycO q b d m =>
    have h := eval3_cyc_EO q b d true m
    have hz : actCount (if d then 1 else 2) (alt3 (2 * q + 3) b false ++ cyc3 (m + 1) (b + step3 d) d) = 0 := by
      simp only [actCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; have hb_ := h.2.1 p hp; simp only [↓reduceIte] at hb_; rw [hb_]; simp
    cases d
    · exact ⟨h.2.2, hz⟩
    · exact ⟨hz, h.2.2⟩

private lemma nf_ne_none (nf : NF) : ¬ Equivalent 3 (some (evalNF nf)) none := by
  intro heq
  have h0 : ∀ k, (k = 1 ∨ k = 2) → actCount k (evalNF nf) = 0 := by
    intro k hk
    simp only [actCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    have := (equiv3_iff_eval3 (some (evalNF nf)) none).mp heq k hk p hp
    simp [eval3O] at this; simp [this]
  have c1 := h0 1 (Or.inl rfl)
  have c2 := h0 2 (Or.inr rfl)
  have hc := nf_actCount nf
  cases nf with
  | empty => simp only [expectedCount] at hc; omega
  | alt p b sr => cases p <;> cases sr <;> (simp only [expectedCount] at hc; omega)
  | pureCyc m s d => cases d <;> (simp only [expectedCount] at hc; omega)
  | cycE q b d m => cases d <;> (simp only [expectedCount] at hc; omega)
  | cycO q b d m => cases d <;> (simp only [expectedCount] at hc; omega)

private lemma nf_pair_alt_inj {{p1 p2 : ℕ}} {{b1 b2 : Fin 3}} {{sr1 sr2 : Bool}}
    (h1 : p1 ≠ 0 ∨ sr1 = true) (h2 : p2 ≠ 0 ∨ sr2 = true)
    (heq : Equivalent 3 (some (alt3 (p1 + 1) b1 sr1)) (some (alt3 (p2 + 1) b2 sr2))) :
    p1 = p2 ∧ b1 = b2 ∧ sr1 = sr2 := by
  have ev1 := (eval3_alt_nontriv p1 b1 sr1 h1).1
  have ev2 := (eval3_alt_nontriv p2 b2 sr2 h2).1
  set odd1 : Bool := p1 % 2 == 1
  set odd2 : Bool := p2 % 2 == 1
  have hmem : altSi b1 sr1 odd1 ∈ perms3 := by
    have h_b : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by fin_cases b1 <;> simp
    rcases h_b with rfl|rfl|rfl <;> cases sr1 <;> cases odd1 <;> decide
  have hs := (equiv3_iff_eval3 _ _).mp heq 1 (Or.inl rfl) (altSi b1 sr1 odd1) hmem
  simp only [eval3O] at hs
  rw [ev1 _ hmem, ev2 _ hmem, if_pos rfl] at hs
  by_cases hsi : altSi b1 sr1 odd1 = altSi b2 sr2 odd2
  · rw [if_pos hsi] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨hso1, hso2, hso3, hq_eq, _⟩
    have hso : altSo b1 sr1 odd1 = altSo b2 sr2 odd2 := Prod.ext hso1 (Prod.ext hso2 hso3)
    have hinv : altInv (altSi b1 sr1 odd1) (altSo b1 sr1 odd1) = altInv (altSi b2 sr2 odd2) (altSo b2 sr2 odd2) := by rw [hsi, hso]
    simp only [altInv_spec, Option.some.injEq, Prod.mk.injEq] at hinv
    rcases hinv with ⟨rfl, rfl, hodd⟩
    refine ⟨?_, rfl, rfl⟩
    have hodd' : (p1 % 2 == 1) = (p2 % 2 == 1) := hodd
    have hm1 : p1 % 2 = 0 ∨ p1 % 2 = 1 := Nat.mod_two_eq_zero_or_one p1
    have hm2 : p2 % 2 = 0 ∨ p2 % 2 = 1 := Nat.mod_two_eq_zero_or_one p2
    cases sr1 <;> rcases hm1 with ho1|ho1 <;> rcases hm2 with ho2|ho2 <;>
      simp [odd1, odd2, ho1, ho2] at h1 h2 hodd' hq_eq ⊢ <;> omega
  · rw [if_neg hsi] at hs; cases hs

private lemma nf_pair_pure_inj {{m1 m2 : ℕ}} {{s1 s2 : Fin 3}} {{d : Bool}}
    (heq : Equivalent 3 (some (cyc3 (m1 + 2) s1 d)) (some (cyc3 (m2 + 2) s2 d))) :
    m1 = m2 ∧ s1 = s2 := by
  have ev1 := (eval3_pureCyc m1 s1 d).1
  have ev2 := (eval3_pureCyc m2 s2 d).1
  set r1 : Fin 6 := ⟨m1 % 6, Nat.mod_lt _ (by omega)⟩
  set r2 : Fin 6 := ⟨m2 % 6, Nat.mod_lt _ (by omega)⟩
  set t1 := pureTbl d s1 r1
  set t2 := pureTbl d s2 r2
  have hmem : t1.1 ∈ perms3 := pureTbl_si_mem d s1 r1
  have hs := (equiv3_iff_eval3 _ _).mp heq (if d then 2 else 1) (by cases d <;> simp) t1.1 hmem
  simp only [eval3O] at hs
  rw [ev1 _ hmem, ev2 _ hmem, if_pos rfl] at hs
  by_cases ha : t1.1 = t2.1
  · rw [if_pos ha] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨hso1, hso2, hso3, he0, he1⟩
    have hso : t1.2.1 = t2.2.1 := Prod.ext hso1 (Prod.ext hso2 hso3)
    have hi : pureInv d t1.1 t1.2.1 = pureInv d t2.1 t2.2.1 := by rw [ha, hso]
    rw [(pureInv_spec d s1 r1).1, (pureInv_spec d s2 r2).1] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, hr⟩
    have hmod : m1 % 6 = m2 % 6 := congrArg Fin.val hr
    have hr' : r1 = r2 := hr
    refine ⟨?_, rfl⟩
    cases d <;> simp [t1, t2, hr'] at he0 he1 <;> omega
  · rw [if_neg ha] at hs
    by_cases hb : t1.1 = t2.2.2.2.2.1
    · rw [if_pos hb] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨hso1, hso2, hso3, he0, he1⟩
      have hso : t1.2.1 = t2.2.2.2.2.2.1 := Prod.ext hso1 (Prod.ext hso2 hso3)
      have hi : pureInv d t1.1 t1.2.1 = pureInv d t2.2.2.2.2.1 t2.2.2.2.2.2.1 := by rw [hb, hso]
      rw [(pureInv_spec d s1 r1).1, (pureInv_spec d s2 r2).2] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, hr⟩
      have : r1 = r2 := hr
      have ht_eq : t1 = t2 := by simp only [t1, t2, this]
      rw [ht_eq] at hb
      exact absurd hb (pureTbl_si_ne d s1 r2)
    · rw [if_neg hb] at hs; cases hs

private lemma nf_pair_cycEO_inj {{q1 q2 : ℕ}} {{b1 b2 : Fin 3}} {{d eo1 eo2 : Bool}} {{m1 m2 : ℕ}}
    (heq : Equivalent 3
      (some ((if eo1 then alt3 (2 * q1 + 3) b1 false else alt3 (2 * q1 + 2) b1 true) ++ cyc3 (m1 + 1) (b1 + step3 d) d))
      (some ((if eo2 then alt3 (2 * q2 + 3) b2 false else alt3 (2 * q2 + 2) b2 true) ++ cyc3 (m2 + 1) (b2 + step3 d) d))) :
    eo1 = eo2 ∧ q1 = q2 ∧ b1 = b2 ∧ m1 = m2 := by
  have ev1 := (eval3_cyc_EO q1 b1 d eo1 m1).1
  have ev2 := (eval3_cyc_EO q2 b2 d eo2 m2).1
  set r1 : Fin 6 := ⟨m1 % 6, Nat.mod_lt _ (by omega)⟩
  set r2 : Fin 6 := ⟨m2 % 6, Nat.mod_lt _ (by omega)⟩
  set t1 := cycTbl d eo1 b1 r1
  set t2 := cycTbl d eo2 b2 r2
  have hmem : t1.1 ∈ perms3 := cycTbl_si_mem d eo1 b1 r1
  have hs := (equiv3_iff_eval3 _ _).mp heq (if d then 2 else 1) (by cases d <;> simp) t1.1 hmem
  simp only [eval3O] at hs
  rw [ev1 _ hmem, ev2 _ hmem, if_pos rfl] at hs
  by_cases hsi : t1.1 = t2.1
  · rw [if_pos hsi] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨hso1, hso2, hso3, he0, he1⟩
    have hso : t1.2.1 = t2.2.1 := Prod.ext hso1 (Prod.ext hso2 hso3)
    have hi : cycInv d t1.1 t1.2.1 = cycInv d t2.1 t2.2.1 := by rw [hsi, hso]
    rw [cycInv_spec d eo1 b1 r1, cycInv_spec d eo2 b2 r2] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl, hr⟩
    have hmod : m1 % 6 = m2 % 6 := congrArg Fin.val hr
    have hr' : r1 = r2 := hr
    cases d <;> simp [t1, t2, hr'] at he0 he1 ⊢ <;> omega
  · rw [if_neg hsi] at hs; cases hs

private lemma nf_inj {{nf1 nf2 : NF}} (heq : Equivalent 3 (some (evalNF nf1)) (some (evalNF nf2))) :
    nf1 = nf2 := by
  have c1 := actCount_eq heq 1 (Or.inl rfl)
  have c2 := actCount_eq heq 2 (Or.inr rfl)
  have h1 := nf_actCount nf1
  have h2 := nf_actCount nf2
  cases nf1 with
  | empty =>
    cases nf2 with

    | empty => rfl
    | alt p b sr => cases p <;> cases sr <;> (simp only [expectedCount] at h1 h2; omega)
    | pureCyc m s d => cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycE q b d m => cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycO q b d m => cases d <;> (simp only [expectedCount] at h1 h2; omega)
  | alt p1 b1 sr1 =>
    cases nf2 with

    | empty => cases p1 <;> cases sr1 <;> (simp only [expectedCount] at h1 h2; omega)
    | pureCyc m s d => cases p1 <;> cases sr1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycE q b d m => cases p1 <;> cases sr1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycO q b d m => cases p1 <;> cases sr1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | alt p2 b2 sr2 =>
      cases p1 with
      | zero =>
        cases sr1
        · cases p2 with
          | zero =>
            cases sr2
            · congr 1
              by_contra hne
              have hs := (equiv3_iff_eval3 _ _).mp heq 1 (Or.inl rfl) (alt0Pair1 b1).1
                (by
                  have h_b : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by fin_cases b1 <;> simp
                  rcases h_b with rfl|rfl|rfl <;> decide)
              have e1 := (eval3_alt0_false b1 (alt0Pair1 b1).1 (by
                  have h_b : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by fin_cases b1 <;> simp
                  rcases h_b with rfl|rfl|rfl <;> decide)).1
              have e2 := (eval3_alt0_false b2 (alt0Pair1 b1).1 (by
                  have h_b : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by fin_cases b1 <;> simp
                  rcases h_b with rfl|rfl|rfl <;> decide)).1
              simp only [evalNF, eval3O] at hs
              have := congrArg Option.isSome hs
              rw [e1, e2] at this
              fin_cases b1 <;> fin_cases b2 <;> simp_all [alt0Pair1]
            · (simp only [expectedCount] at h1 h2; omega)
          | succ _ => (simp only [expectedCount] at h1 h2; omega)
        · have hnt2 : p2 ≠ 0 ∨ sr2 = true := by cases p2 <;> cases sr2 <;> first | exact Or.inr rfl | exact Or.inl (by omega) | (simp only [expectedCount] at h1 h2; omega)
          obtain ⟨rfl, rfl, rfl⟩ := nf_pair_alt_inj (Or.inr rfl) hnt2 heq; rfl
      | succ p1' =>
        have hnt2 : p2 ≠ 0 ∨ sr2 = true := by cases p2 <;> cases sr2 <;> first | exact Or.inr rfl | exact Or.inl (by omega) | (simp only [expectedCount] at h1 h2; omega)
        obtain ⟨rfl, rfl, rfl⟩ := nf_pair_alt_inj (Or.inl (by omega)) hnt2 heq; rfl
  | pureCyc m1 s1 d1 =>
    cases nf2 with

    | empty => cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | alt p b sr => cases p <;> cases sr <;> cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | cycE q b d m => cases d1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycO q b d m => cases d1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | pureCyc m2 s2 d2 =>
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | (simp only [expectedCount] at h1 h2; omega)
      subst hd
      obtain ⟨rfl, rfl⟩ := nf_pair_pure_inj heq; rfl
  | cycE q1 b1 d1 m1 =>
    cases nf2 with

    | empty => cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | alt p b sr => cases p <;> cases sr <;> cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | pureCyc m s d => cases d1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycE q2 b2 d2 m2 =>
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | (simp only [expectedCount] at h1 h2; omega)
      subst hd
      obtain ⟨_, rfl, rfl, rfl⟩ := nf_pair_cycEO_inj (eo1 := false) (eo2 := false) heq; rfl
    | cycO q2 b2 d2 m2 =>
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | (simp only [expectedCount] at h1 h2; omega)
      subst hd
      obtain ⟨habs, _, _, _⟩ := nf_pair_cycEO_inj (eo1 := false) (eo2 := true) heq; cases habs
  | cycO q1 b1 d1 m1 =>
    cases nf2 with

    | empty => cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | alt p b sr => cases p <;> cases sr <;> cases d1 <;> (simp only [expectedCount] at h1 h2; omega)
    | pureCyc m s d => cases d1 <;> cases d <;> (simp only [expectedCount] at h1 h2; omega)
    | cycE q2 b2 d2 m2 =>
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | (simp only [expectedCount] at h1 h2; omega)
      subst hd
      obtain ⟨habs, _, _, _⟩ := nf_pair_cycEO_inj (eo1 := true) (eo2 := false) heq; cases habs
    | cycO q2 b2 d2 m2 =>
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | (simp only [expectedCount] at h1 h2; omega)
      subst hd
      obtain ⟨_, rfl, rfl, rfl⟩ := nf_pair_cycEO_inj (eo1 := true) (eo2 := true) heq; rfl

private lemma complete_3 (u v : Operator) (hu : u.Valid 3) (hv : v.Valid 3) :
    Equivalent 3 u v ↔ GeneratedC2 3 u v := by
  constructor
  · intro heq
    cases u with
    | none =>
      cases v with
      | none => exact GeneratedC2.refl none
      | some wv =>
        obtain ⟨rv, hrv⟩ := reduce3_exists wv hv
        cases rv with
        | none => exact GeneratedC2.symm hrv
        | some nf => exact absurd (equiv_trans (equiv_symm (genC2_sound_3 hrv)) (equiv_symm heq)) (nf_ne_none nf)
    | some wu =>
      obtain ⟨ru, hru⟩ := reduce3_exists wu hu
      cases v with
      | none =>
        cases ru with
        | none => exact hru
        | some nf => exact absurd (equiv_trans (equiv_symm (genC2_sound_3 hru)) heq) (nf_ne_none nf)
      | some wv =>
        obtain ⟨rv, hrv⟩ := reduce3_exists wv hv
        cases ru with
        | none =>
          cases rv with
          | none => exact GeneratedC2.trans hru (GeneratedC2.symm hrv)
          | some nfv =>
            exact absurd (equiv_trans (equiv_symm (genC2_sound_3 hrv)) (equiv_trans (equiv_symm heq) (genC2_sound_3 hru))) (nf_ne_none nfv)
        | some nfu =>
          cases rv with
          | none =>
            exact absurd (equiv_trans (equiv_symm (genC2_sound_3 hru)) (equiv_trans heq (genC2_sound_3 hrv))) (nf_ne_none nfu)
          | some nfv =>
            have hnf_eq : Equivalent 3 (some (evalNF nfu)) (some (evalNF nfv)) :=
              equiv_trans (equiv_symm (genC2_sound_3 hru)) (equiv_trans heq (genC2_sound_3 hrv))
            rw [nf_inj hnf_eq] at hru
            exact GeneratedC2.trans hru (GeneratedC2.symm hrv)
  · exact genC2_sound_3

/-! ### Part 7: Both omitted Figure 15 witnesses are unprovable in `Generated` -/

private lemma gen_inv_word (n : ℕ) (target : Word)
    (hshort : ∀ m l r sh hor ver embed,
      (m, l, r) ∈ shortRelations →
      StrictMonoOn embed (Set.Iio m) → (∀ i < m, embed i < n) →
      ∀ b a : Word,
        inContext b a (some (transform m sh hor ver embed l)) = some target ↔
        inContext b a (r.map (transform m sh hor ver embed)) = some target)
    (hlen_t : target.length ≤ 2)
    {{u v : Operator}} (h : Generated n u v) (b a : Word) :
    inContext b a u = some target ↔ inContext b a v = some target := by
  induction h generalizing b a with
  | refl => rfl
  | symm _ ih => exact (ih b a).symm
  | trans _ _ ih1 ih2 => exact (ih1 b a).trans (ih2 b a)
  | context b' a' _ _ _ ih =>
    simpa only [inContext, Option.map_map, Function.comp_def, List.append_assoc] using ih (b ++ b') (a' ++ a)
  | @relation m l r hr sh hor ver embed hmono hlt =>
    cases hr with
    | short hmem => exact hshort m l r sh hor ver embed hmem hmono hlt b a
    | longZero d =>
      simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
      intro heq
      have hl := congrArg List.length heq
      simp only [List.length_append, transform, List.length_reverse, List.length_map, adjacent,
        List.length_range'] at hl
      split_ifs at hl <;> simp at hl <;> omega
    | longNonzero d =>
      simp only [inContext, Option.map_some, Option.some.injEq]
      constructor <;> (intro heq; have hl := congrArg List.length heq; simp only [List.length_append, transform, List.length_reverse, List.length_map, adjacent, List.length_range'] at hl; split_ifs at hl <;> simp at hl <;> omega)

private lemma witness_3_21_10 :
    Equivalent 3 (some [(2, 1), (1, 0)]) none ∧ ¬ Generated 3 (some [(2, 1), (1, 0)]) none := by
  constructor
  · exact deg2_zero_sound 1 0 2 1 (by omega) (by omega) (by omega) (by omega) (by unfold IsDeg2Zero; omega)
  · intro hg
    have hinv := gen_inv_word 3 [(2, 1), (1, 0)] ?_ (by simp) hg [] []
    · simpa [inContext] using hinv.mp rfl
    · intro m l r sh hor ver embed hmem hmono hlt b a
      have hm : m < 4 := by
        by_contra hge
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < m)) (Set.mem_Iio.2 (by omega : 1 < m)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < m)) (Set.mem_Iio.2 (by omega : 2 < m)) (by omega)
        have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < m)) (Set.mem_Iio.2 (by omega : 3 < m)) (by omega)
        have h3 := hlt 3 (by omega); omega
      simp only [shortRelations, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h
      all_goals try (cases h; omega)
      all_goals cases h
      all_goals simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
      · -- m = 3, [(1,2),(0,1),(1,0)] ↔ [(0,2),(2,0),(1,2)]
        have hlen : ∀ (w1 w2 : Word), w1.length = 3 → w2.length = 3 →
            (b ++ w1 ++ a = [(2, 1), (1, 0)] ↔ b ++ w2 ++ a = [(2, 1), (1, 0)]) := by
          intro w1 w2 hw1 hw2
          constructor <;> (intro he; have := congrArg List.length he; simp [hw1, hw2] at this; omega)
        exact hlen _ _ (by cases hor <;> cases ver <;> simp [transform]) (by cases hor <;> cases ver <;> simp [transform])
      · -- m = 3, [(0,2),(0,1)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 3)) (Set.mem_Iio.2 (by omega : 1 < 3)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 3)) (Set.mem_Iio.2 (by omega : 2 < 3)) (by omega)
        have h2 := hlt 2 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have hmod : sh % 3 = 0 ∨ sh % 3 = 1 ∨ sh % 3 = 2 := by omega
        rcases hmod with hsh|hsh|hsh <;> cases hor <;> cases ver <;>
          simp [transform, hsh, he0, he1, he2, List.append_eq_cons_iff, List.cons_eq_append_iff] <;> omega
      · -- m = 2, [(0,1),(0,1)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 2)) (Set.mem_Iio.2 (by omega : 1 < 2)) (by omega)
        have h1 := hlt 1 (by omega)
        have hmod : sh % 2 = 0 ∨ sh % 2 = 1 := by omega
        rcases hmod with hsh|hsh <;> cases hor <;> cases ver <;>
          simp [transform, hsh, List.append_eq_cons_iff, List.cons_eq_append_iff] <;> omega
      · -- m = 3, [(1,2),(0,1),(1,2)] → none
        intro he; have := congrArg List.length he; cases hor <;> cases ver <;> simp [transform] at this <;> omega

private lemma witness_4_10_32 :
    Equivalent 4 (some [(1, 0), (3, 2)]) none ∧ ¬ Generated 4 (some [(1, 0), (3, 2)]) none := by
  constructor
  · exact deg2_zero_sound 3 2 1 0 (by omega) (by omega) (by omega) (by omega) (by unfold IsDeg2Zero; omega)
  · intro hg
    have hinv := gen_inv_word 4 [(1, 0), (3, 2)] ?_ (by simp) hg [] []
    · simpa [inContext] using hinv.mp rfl
    · intro m l r sh hor ver embed hmem hmono hlt b a
      have hm : m < 5 := by
        by_contra hge
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < m)) (Set.mem_Iio.2 (by omega : 1 < m)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < m)) (Set.mem_Iio.2 (by omega : 2 < m)) (by omega)
        have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < m)) (Set.mem_Iio.2 (by omega : 3 < m)) (by omega)
        have h34 := hmono (Set.mem_Iio.2 (by omega : 3 < m)) (Set.mem_Iio.2 (by omega : 4 < m)) (by omega)
        have h4 := hlt 4 (by omega); omega
      simp only [shortRelations, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h
      all_goals cases h
      · -- m = 4, [(0,1),(2,3)] ↔ [(2,3),(0,1)]
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 4)) (Set.mem_Iio.2 (by omega : 1 < 4)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 4)) (Set.mem_Iio.2 (by omega : 2 < 4)) (by omega)
        have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < 4)) (Set.mem_Iio.2 (by omega : 3 < 4)) (by omega)
        have h3 := hlt 3 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have he3 : embed 3 = 3 := by omega
        have hmod : sh % 4 = 0 ∨ sh % 4 = 1 ∨ sh % 4 = 2 ∨ sh % 4 = 3 := by omega
        simp only [inContext, Option.map_some, Option.some.injEq]
        rcases hmod with hsh|hsh|hsh|hsh <;> cases hor <;> cases ver <;>
          simp [transform, Nat.add_mod, hsh, he0, he1, he2, he3, List.append_eq_cons_iff, List.cons_eq_append_iff]
      · -- m = 4, [(0,3),(1,2)] ↔ [(1,2),(0,3)]
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 4)) (Set.mem_Iio.2 (by omega : 1 < 4)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 4)) (Set.mem_Iio.2 (by omega : 2 < 4)) (by omega)
        have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < 4)) (Set.mem_Iio.2 (by omega : 3 < 4)) (by omega)
        have h3 := hlt 3 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have he3 : embed 3 = 3 := by omega
        have hmod : sh % 4 = 0 ∨ sh % 4 = 1 ∨ sh % 4 = 2 ∨ sh % 4 = 3 := by omega
        simp only [inContext, Option.map_some, Option.some.injEq]
        rcases hmod with hsh|hsh|hsh|hsh <;> cases hor <;> cases ver <;>
          simp [transform, Nat.add_mod, hsh, he0, he1, he2, he3, List.append_eq_cons_iff, List.cons_eq_append_iff]
      · -- m = 4, [(0,2),(2,3),(1,2)] ↔ [(1,2),(0,1),(1,3)] (len 3)
        simp only [inContext, Option.map_some, Option.some.injEq]
        constructor <;> (intro he; have := congrArg List.length he; cases hor <;> cases ver <;> simp [transform] at this <;> omega)
      · -- m = 3, [(1,2),(0,1),(1,0)] ↔ [(0,2),(2,0),(1,2)] (len 3)
        simp only [inContext, Option.map_some, Option.some.injEq]
        constructor <;> (intro he; have := congrArg List.length he; cases hor <;> cases ver <;> simp [transform] at this <;> omega)
      · -- m = 4, [(1,3),(0,2)] → none
        have h01 := hmono (Set.mem_Iio.2 (by omega : 0 < 4)) (Set.mem_Iio.2 (by omega : 1 < 4)) (by omega)
        have h12 := hmono (Set.mem_Iio.2 (by omega : 1 < 4)) (Set.mem_Iio.2 (by omega : 2 < 4)) (by omega)
        have h23 := hmono (Set.mem_Iio.2 (by omega : 2 < 4)) (Set.mem_Iio.2 (by omega : 3 < 4)) (by omega)
        have h3 := hlt 3 (by omega)
        have he0 : embed 0 = 0 := by omega
        have he1 : embed 1 = 1 := by omega
        have he2 : embed 2 = 2 := by omega
        have he3 : embed 3 = 3 := by omega
        have hmod : sh % 4 = 0 ∨ sh % 4 = 1 ∨ sh % 4 = 2 ∨ sh % 4 = 3 := by omega
        simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
        rcases hmod with hsh|hsh|hsh|hsh <;> cases hor <;> cases ver <;>
          simp [transform, Nat.add_mod, hsh, he0, he1, he2, he3, List.append_eq_cons_iff, List.cons_eq_append_iff]
      · -- m = 3, [(0,2),(0,1)] → none (image size ≤ 3 < 4!)
        simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
        intro he
        have hlen := congrArg List.length he
        have hba : b = [] ∧ a = [] := by
          cases hor <;> cases ver <;> simp [transform] at hlen <;>
            exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
        rcases hba with ⟨rfl, rfl⟩
        simp only [List.nil_append, List.append_nil] at he
        have hmem_e : ∀ g ∈ transform 3 sh hor ver embed [(0, 2), (0, 1)],
            (∃ i < 3, g.1 = embed i) ∧ (∃ j < 3, g.2 = embed j) := by
          intro g hg
          simp only [transform] at hg
          split_ifs at hg <;> simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
          all_goals rcases hg with rfl | rfl
          all_goals (constructor <;> (first | exact ⟨_, by omega, rfl⟩ | (dsimp only; first | exact ⟨_, by omega, rfl⟩ | (split_ifs <;> exact ⟨_, by omega, rfl⟩))))
        rw [he] at hmem_e
        obtain ⟨⟨i1, hi1, h1⟩, ⟨i0, hi0, h0⟩⟩ := hmem_e (1, 0) (by simp)
        obtain ⟨⟨i3, hi3, h3⟩, ⟨i2, hi2, h2⟩⟩ := hmem_e (3, 2) (by simp)
        have hne : ∀ x y : ℕ, x < 3 → y < 3 → embed x = embed y → x = y := fun x y hx hy hxy => by
          by_contra hne_
          rcases Nat.lt_or_gt_of_ne hne_ with hlt_ | hgt_
          · exact absurd hxy (ne_of_lt (hmono (Set.mem_Iio.2 hx) (Set.mem_Iio.2 hy) hlt_))
          · exact absurd hxy (ne_of_gt (hmono (Set.mem_Iio.2 hy) (Set.mem_Iio.2 hx) hgt_))
        dsimp at h0 h1 h2 h3
        have : i0 ≠ i1 := fun hh => by rw [hh] at h0; omega
        have : i0 ≠ i2 := fun hh => by rw [hh] at h0; omega
        have : i0 ≠ i3 := fun hh => by rw [hh] at h0; omega
        have : i1 ≠ i2 := fun hh => by rw [hh] at h1; omega
        have : i1 ≠ i3 := fun hh => by rw [hh] at h1; omega
        have : i2 ≠ i3 := fun hh => by rw [hh] at h2; omega
        omega
      · -- m = 2, [(0,1),(0,1)] → none (both letters have same pair up to swap!)
        simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
        intro he
        have hlen := congrArg List.length he
        have hba : b = [] ∧ a = [] := by
          cases hor <;> cases ver <;> simp [transform] at hlen <;>
            exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
        rcases hba with ⟨rfl, rfl⟩
        cases hor <;> cases ver <;> simp [transform] at he <;> omega
      · -- m = 3, [(1,2),(0,1),(1,2)] → none (len 3)
        simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
        intro he; have := congrArg List.length he; cases hor <;> cases ver <;> simp [transform] at this <;> omega
      · -- m = 4, [(1,3),(0,1),(2,0)] → none (len 3)
        simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
        intro he; have := congrArg List.length he; cases hor <;> cases ver <;> simp [transform] at this <;> omega

end Arxiv260103437C2

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_03437_c2.main := by
  refine ⟨?_, ?_, Arxiv260103437C2.complete_2, Arxiv260103437C2.complete_3,
    Arxiv260103437C2.witness_3_21_10, Arxiv260103437C2.witness_4_10_32⟩
  · intro n _ a b c d ha hb hc hd hab hcd
    exact ⟨⟨Arxiv260103437C2.deg2_zero_complete a b c d ha hb hc hd hab hcd,
            Arxiv260103437C2.deg2_zero_sound a b c d ha hb hc hd⟩,
           Arxiv260103437C2.deg2_zero_genC2 a b c d ha hb hc hd⟩
  · intro n hn a b c d ha hb hc hd
    exact Arxiv260103437C2.prop64_all hn a b c d ha hb hc hd
