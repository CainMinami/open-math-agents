-- Credit: @CainMinami
import OMAReductions.R_mo_161434_R1

open OMA.S_mo_161434

private lemma isolated_diff {T : Set (List Bool)} {p : ℕ → Bool} (hp : IsIsolatedPath T p) :
    ∃ N : ℕ, ∀ q : ℕ → Bool, IsPath T q → q ≠ p → ∃ r < N, p r ≠ q r := by
  obtain ⟨_, w, hw_ext, hw_uniq⟩ := hp
  refine ⟨w.length, fun q hq hne => ?_⟩
  by_contra h
  push Not at h
  apply hne
  apply hw_uniq q hq
  intro r
  rw [hw_ext r]
  exact h r.val r.isLt

private def diffWithin (f : ℕ → ℕ → Bool) (i j n : ℕ) : Bool :=
  Nat.rec false (fun r acc => acc || !(f i r == f j r)) n

private lemma diffWithin_eq_true (f : ℕ → ℕ → Bool) (i j n : ℕ) :
    diffWithin f i j n = true ↔ ∃ r < n, f i r ≠ f j r := by
  induction n with
  | zero => simp [diffWithin]
  | succ n ih =>
    change (diffWithin f i j n || !(f i n == f j n)) = true ↔ _
    rw [Bool.or_eq_true, ih]
    have hneq : (!(f i n == f j n)) = true ↔ f i n ≠ f j n := by
      cases f i n <;> cases f j n <;> simp
    rw [hneq]
    constructor
    · rintro (⟨r, hr, hne⟩ | hne)
      · exact ⟨r, Nat.lt_succ_of_lt hr, hne⟩
      · exact ⟨n, Nat.lt_succ_self n, hne⟩
    · rintro ⟨r, hr, hne⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact Or.inl ⟨r, hlt, hne⟩
      · exact Or.inr hne

private lemma computable_diffWithin {f : ℕ → ℕ → Bool} (hf : Computable₂ f) :
    Computable (fun z : (ℕ × ℕ) × ℕ => diffWithin f z.1.1 z.1.2 z.2) := by
  have hstep : Computable₂ (fun (z : (ℕ × ℕ) × ℕ) (p : ℕ × Bool) =>
      p.2 || !(f z.1.1 p.1 == f z.1.2 p.1)) := by
    have hleft : Computable (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => f q.1.1.1 q.2.1) :=
      hf.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd)
    have hright : Computable (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => f q.1.1.2 q.2.1) :=
      hf.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd)
    exact (Primrec.or.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hleft hright))).to₂
  exact Computable.nat_rec Computable.snd (Computable.const false) hstep

private def freshAux (f : ℕ → ℕ → Bool) (L : List ℕ) (i n m : ℕ) : Bool :=
  Nat.rec true (fun k acc => acc && diffWithin f i (L.getD k 0) n) m

private def fresh (f : ℕ → ℕ → Bool) (L : List ℕ) (i n : ℕ) : Bool :=
  freshAux f L i n L.length

private lemma freshAux_eq_true (f : ℕ → ℕ → Bool) (L : List ℕ) (i n m : ℕ) :
    freshAux f L i n m = true ↔ ∀ k < m, ∃ r < n, f i r ≠ f (L.getD k 0) r := by
  induction m with
  | zero => simp [freshAux]
  | succ m ih =>
    change (freshAux f L i n m && diffWithin f i (L.getD m 0) n) = true ↔ _
    rw [Bool.and_eq_true, ih, diffWithin_eq_true]
    constructor
    · rintro ⟨hprev, hlast⟩ k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact hprev k hlt
      · exact hlast
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩

private lemma fresh_eq_true (f : ℕ → ℕ → Bool) (L : List ℕ) (i n : ℕ) :
    fresh f L i n = true ↔ ∀ j ∈ L, ∃ r < n, f i r ≠ f j r := by
  rw [fresh, freshAux_eq_true]
  constructor
  · intro h j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
    have hget : L.getD k 0 = L[k] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [← hget]
    exact h k hk
  · intro h k hk
    have hget : L.getD k 0 = L[k] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    exact h L[k] (List.getElem_mem hk)

private lemma computable_fresh {f : ℕ → ℕ → Bool} (hf : Computable₂ f) :
    Computable (fun z : List ℕ × (ℕ × ℕ) => fresh f z.1 z.2.1 z.2.2) := by
  have hdiff := computable_diffWithin hf
  have hstep : Computable₂ (fun (z : List ℕ × (ℕ × ℕ)) (p : ℕ × Bool) =>
      p.2 && diffWithin f z.2.1 (z.1.getD p.1 0) z.2.2) := by
    have hget : Computable (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × Bool) => q.1.1.getD q.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hi : Computable (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × Bool) => q.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hn : Computable (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × Bool) => q.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have h1 := hi.pair hget
    have h2 := h1.pair hn
    have hd := Computable.comp hdiff h2
    exact (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) hd).to₂
  exact Computable.nat_rec
    (Primrec.list_length.to_comp.comp Computable.fst)
    (Computable.const true)
    hstep

private lemma finite_case {T : Set (List Bool)} {f : ℕ → ℕ → Bool}
    (hf : Computable₂ f) (hpaths : ∀ i, IsIsolatedPath T (f i))
    (hcover : ∀ p, IsIsolatedPath T p → ∃ i, f i = p)
    (hfin : Finite {p : ℕ → Bool // IsIsolatedPath T p}) :
    ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ (∀ i, IsIsolatedPath T (g i)) ∧
      (∀ p, IsIsolatedPath T p → ∃ i, g i = p) ∧ REPred (fun u : ℕ × ℕ => g u.1 = g u.2) := by
  classical
  let P := {p : ℕ → Bool // IsIsolatedPath T p}
  let _ : Fintype P := Fintype.ofFinite P
  let m : ℕ := Fintype.card P
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨f 0, hpaths 0⟩⟩
  let e : Fin m ≃ P := (Fintype.equivFin P).symm
  let idxFin : Fin m → ℕ := fun k => Classical.choose (hcover (e k).val (e k).property)
  have hidxFin : ∀ k : Fin m, f (idxFin k) = (e k).val :=
    fun k => Classical.choose_spec (hcover (e k).val (e k).property)
  let L : List ℕ := List.ofFn idxFin
  let d : ℕ := idxFin ⟨0, hm⟩
  let idx : ℕ → ℕ := fun i => L.getD i d
  have hidx_prim : Primrec idx := (Primrec.list_getD d).comp (Primrec.const L) Primrec.id
  let canon (i : ℕ) : Fin m := if h : i < m then ⟨i, h⟩ else ⟨0, hm⟩
  have hidx_eq : ∀ i : ℕ, idx i = idxFin (canon i) := by
    intro i
    by_cases h : i < m
    · simp [idx, canon, h, List.getD_eq_getElem?_getD, L]
    · have hlen : L.length ≤ i := by simpa [L] using Nat.le_of_not_lt h
      simp [idx, canon, h, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, d]
  let g (i n : ℕ) : Bool := f (idx i) n
  have hg_comp : Computable₂ g :=
    (hf.comp (hidx_prim.to_comp.comp Computable.fst) Computable.snd).to₂
  have hg_eq : ∀ i : ℕ, g i = (e (canon i)).val := by
    intro i
    change f (idx i) = (e (canon i)).val
    rw [hidx_eq i, hidxFin]
  refine ⟨g, hg_comp, fun i => hpaths (idx i), ?_, ?_⟩
  · intro p hp
    let k : Fin m := e.symm ⟨p, hp⟩
    refine ⟨k.val, ?_⟩
    rw [hg_eq k.val]
    have hck : canon k.val = k := by simp [canon, k.isLt]
    rw [hck]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  · have hpred : PrimrecPred (fun u : ℕ × ℕ => idx u.1 = idx u.2) :=
      Primrec.eq.comp (hidx_prim.comp Primrec.fst) (hidx_prim.comp Primrec.snd)
    refine hpred.computablePred.to_re.of_eq ?_
    intro u
    constructor
    · intro h
      change f (idx u.1) = f (idx u.2)
      rw [h]
    · intro h
      rw [hg_eq u.1, hg_eq u.2] at h
      have hc : canon u.1 = canon u.2 := e.injective (Subtype.ext h)
      rw [hidx_eq u.1, hidx_eq u.2, hc]

private lemma infinite_case {T : Set (List Bool)} {f : ℕ → ℕ → Bool}
    (hf : Computable₂ f) (hpaths : ∀ i, IsIsolatedPath T (f i))
    (hcover : ∀ p, IsIsolatedPath T p → ∃ i, f i = p)
    (hinf : ¬ Finite {p : ℕ → Bool // IsIsolatedPath T p}) :
    ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ (∀ i, IsIsolatedPath T (g i)) ∧
      (∀ p, IsIsolatedPath T p → ∃ i, g i = p) ∧ REPred (fun u : ℕ × ℕ => g u.1 = g u.2) := by
  classical
  let good (L : List ℕ) (c : ℕ) : Prop :=
    fresh f L (Nat.unpair c).1 (Nat.unpair c).2 = true
  have hgood_comp : ComputablePred (fun p : List ℕ × ℕ => good p.1 p.2) := by
    have harg : Computable (fun p : List ℕ × ℕ => (p.1, Nat.unpair p.2)) :=
      Computable.fst.pair (Computable.unpair.comp Computable.snd)
    have hfn := Computable.comp (computable_fresh hf) harg
    exact ComputablePred.computable_iff.mpr ⟨_, hfn, rfl⟩
  have hgood_ex : ∀ L : List ℕ, ∃ c : ℕ, good L c := by
    intro L
    let P := {p : ℕ → Bool // IsIsolatedPath T p}
    let S : Finset P := (L.map (fun j => (⟨f j, hpaths j⟩ : P))).toFinset
    have hex_not : ∃ x : P, x ∉ S := by
      by_contra hall
      push Not at hall
      have _ : Fintype P := ⟨S, hall⟩
      exact hinf (Finite.of_fintype P)
    obtain ⟨⟨p, hp⟩, hp_not⟩ := hex_not
    obtain ⟨i, hi⟩ := hcover p hp
    obtain ⟨N, hN⟩ := isolated_diff hp
    refine ⟨Nat.pair i N, ?_⟩
    change fresh f L (Nat.unpair (Nat.pair i N)).1 (Nat.unpair (Nat.pair i N)).2 = true
    rw [Nat.unpair_pair, fresh_eq_true]
    intro j hj
    have hne : f j ≠ p := by
      intro heq
      apply hp_not
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨j, hj, Subtype.ext heq⟩
    rw [hi]
    exact hN (f j) (hpaths j).1 hne
  let findCode (L : List ℕ) : ℕ := Nat.find (hgood_ex L)
  have hfind : Computable findCode := Computable.find hgood_comp hgood_ex
  let step (L : List ℕ) : List ℕ := (Nat.unpair (findCode L)).1 :: L
  have hstep : Computable step :=
    Primrec.list_cons.to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp hfind)) Computable.id
  let hist (s : ℕ) : List ℕ := Nat.rec [] (fun _ L => step L) s
  have hhist : Computable hist :=
    Computable.nat_rec Computable.id (Computable.const [])
      (hstep.comp (Computable.snd.comp Computable.snd)).to₂
  let a (s : ℕ) : ℕ := (Nat.unpair (findCode (hist s))).1
  have ha : Computable a :=
    Computable.fst.comp (Computable.unpair.comp (hfind.comp hhist))
  let g (s n : ℕ) : Bool := f (a s) n
  have hg_comp : Computable₂ g :=
    (hf.comp (ha.comp Computable.fst) Computable.snd).to₂
  have mem_hist_iff : ∀ s j, j ∈ hist s ↔ ∃ m < s, a m = j := by
    intro s
    induction s with
    | zero =>
      intro j
      simp [hist]
    | succ s ih =>
      intro j
      change j ∈ a s :: hist s ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨s, Nat.lt_succ_self s, rfl⟩
        · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
        · exact Or.inr ⟨m, hlt, rfl⟩
        · exact Or.inl rfl
  have g_ne_of_lt : ∀ {s t : ℕ}, s < t → g s ≠ g t := by
    intro s t hlt heq
    have hmem : a s ∈ hist t := (mem_hist_iff t (a s)).mpr ⟨s, hlt, rfl⟩
    have hspec : fresh f (hist t) (a t) (Nat.unpair (findCode (hist t))).2 = true :=
      Nat.find_spec (hgood_ex (hist t))
    obtain ⟨r, _, hne⟩ := (fresh_eq_true f (hist t) (a t) _).mp hspec (a s) hmem
    exact hne (congrFun heq.symm r)
  have g_inj : Function.Injective g := by
    intro s t h
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact False.elim (g_ne_of_lt hlt h)
    · rfl
    · exact False.elim (g_ne_of_lt hgt h.symm)
  have a_inj : Function.Injective a := by
    intro s t h
    apply g_inj
    funext n
    simp [g, h]
  refine ⟨g, hg_comp, fun s => hpaths (a s), ?_, ?_⟩
  · intro p hp
    by_contra hno
    push Not at hno
    obtain ⟨k, rfl⟩ := hcover p hp
    obtain ⟨N, hN⟩ := isolated_diff hp
    let C := Nat.pair k N
    have hbound : ∀ s, a s ≤ C := by
      intro s
      have hgoodC : good (hist s) C := by
        change fresh f (hist s) (Nat.unpair (Nat.pair k N)).1 (Nat.unpair (Nat.pair k N)).2 = true
        rw [Nat.unpair_pair, fresh_eq_true]
        intro j hj
        obtain ⟨m, _, rfl⟩ := (mem_hist_iff s j).mp hj
        exact hN (f (a m)) (hpaths (a m)).1 (hno m)
      have hle : findCode (hist s) ≤ C := Nat.find_min' (hgood_ex (hist s)) hgoodC
      exact le_trans (Nat.unpair_left_le _) hle
    have hsub : (Finset.range (C + 2)).image a ⊆ Finset.range (C + 1) := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound s))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ a_inj, Finset.card_range, Finset.card_range] at hcard
    omega
  · exact Primrec.eq.computablePred.to_re.of_eq (fun u => g_inj.eq_iff.symm)

theorem OMA.solution : OMA.R_mo_161434_R1.H2 := by
  intro T _ hlist
  obtain ⟨f, hf, hpaths, hcover⟩ := hlist
  by_cases hfin : Finite {p : ℕ → Bool // IsIsolatedPath T p}
  · exact finite_case hf hpaths hcover hfin
  · exact infinite_case hf hpaths hcover hfin
