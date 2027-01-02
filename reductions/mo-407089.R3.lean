import OMAStatements.S_mo_407089

/-!
# Minimal obstructions in maximal Ramsey colourings
Source https://mathoverflow.net/questions/407089

Based on the extension and triangle lemmas of @gearashi (R1), capacity lemmas
of @Deldor14 (R2), and exchange lemmas of @ihor-sokoliuk (R1.H2.R1 and its H1).
The proof below uses only the statement import.
-/

namespace OMA.R_mo_407089_R3
open OMA.S_mo_407089 Finset
open scoped BigOperators

private abbrev Paint (V : Type) (k : ℕ) := Sym2 V → Fin k
private def Mono {V : Type} {k : ℕ} (c : Paint V k) (i : Fin k) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
private def Good {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) : Prop :=
  ∀ i S, Mono c i S → S.card < a i
private def Stable {V : Type} {k : ℕ} (c : Paint V (k+1)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0

private theorem mono_sub {V : Type} {k : ℕ} {c : Paint V k} {i} {A B : Finset V}
    (h : A ⊆ B) (hB : Mono c i B) : Mono c i A :=
  fun x hx y hy => hB x (h hx) y (h hy)

private theorem good_iff {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :
    Good a c ↔ ∀ i S, S.card = a i → ¬ Mono c i S := by
  constructor
  · intro h i S he hm
    exact (h i S hm).ne he
  · intro h i S hm
    by_contra! hh
    obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq hh
    exact h i T sz (mono_sub ht hm)
private theorem finite_bound {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type}
    [DecidableEq V] (c : Sym2 V → Fin k) (S : Finset V)
    (large : (k+1) ^ (∑ i, a i) ≤ S.card) :
    ∃ i T, T ⊆ S ∧ T.card = a i ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  induction hn : ∑ i, a i using Nat.strong_induction_on generalizing a S with
  | h n ih =>
    by_cases z : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := z
      exact ⟨i, ∅, empty_subset _, by simp [hi], by simp⟩
    push Not at z
    have hnpos : 0 < n := by
      have one := single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (mem_univ (0 : Fin k))
      have := z (0 : Fin k)
      omega
    have hS : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) large)
    obtain ⟨v, hv⟩ := hS
    let D := (k+1)^(n-1)
    have Dpos : 0 < D := by dsimp [D]; positivity
    have hsize : k * D ≤ (S.erase v).card := by
      rw [card_erase_of_mem hv]
      have poweq : (k+1)^n = (k+1)*D := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos, pow_succ']
      rw [hn, poweq, Nat.add_mul, one_mul] at large
      omega
    obtain ⟨j, _, bucket⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := S.erase v) (t := univ) (f := fun x => c s(v,x))
      (fun _ _ => mem_univ _) univ_nonempty (by simpa using hsize)
    let b := Function.update a j (a j-1)
    have same : ∑ i ∈ univ.erase j, b i = ∑ i ∈ univ.erase j, a i := by
      apply sum_congr rfl
      intro i hi
      exact Function.update_of_ne (ne_of_mem_erase hi) _ _
    have bj : b j = a j-1 := Function.update_self ..
    have dec : (∑ i, b i) + 1 = n := by
      have ha := sum_erase_add univ a (mem_univ j)
      have hb := sum_erase_add univ b (mem_univ j)
      have := z j
      omega
    have lower : (k+1)^(∑ i, b i) ≤ ((S.erase v).filter (fun x => c s(v,x) = j)).card := by
      simpa only [show (∑ i, b i) = n-1 by omega] using bucket
    obtain ⟨i, T, sub, size, clique⟩ := ih _ (show (∑ i, b i) < n by omega) b _ lower rfl
    have inS (x) (hx : x ∈ T) : x ∈ S := mem_of_mem_erase (mem_filter.mp (sub hx)).1
    by_cases eq : i = j
    · subst i
      have out : v ∉ T := fun h => (ne_of_mem_erase (mem_filter.mp (sub h)).1) rfl
      refine ⟨j, insert v T, insert_subset hv inS, ?_, ?_⟩
      · rw [card_insert_of_notMem out, size, bj]
        have := z j
        omega
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
        · exact (ne rfl).elim
        · exact (mem_filter.mp (sub hyt)).2
        · rw [Sym2.eq_swap]; exact (mem_filter.mp (sub hxt)).2
        · exact clique _ hxt _ hyt ne
    · exact ⟨i, T, fun x hx => inS x hx, size.trans (Function.update_of_ne eq _ _), clique⟩

private theorem arrows {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    ∀ c : Sym2 (Fin (ramsey a)) → Fin k, ∃ (i : Fin k) (S : Finset (Fin (ramsey a))), S.card = a i ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i := by
  let P (n : ℕ) := ∀ c : Sym2 (Fin n) → Fin k, ∃ (i : Fin k) (S : Finset (Fin n)),
    S.card = a i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
  change sInf {n | P n} ∈ {n | P n}
  apply Nat.sInf_mem
  refine ⟨(k+1)^(∑ i, a i), ?_⟩
  intro c
  obtain ⟨i, T, _, size, clique⟩ := finite_bound hk a c univ (by simp)
  exact ⟨i, T, size, clique⟩

private theorem ramsey_ge_two {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i) :
    2 ≤ ramsey a := by
  obtain ⟨i, S, size, _⟩ := arrows hk a (fun _ => ⟨0, hk⟩)
  have bound := card_le_univ S
  rw [size, Fintype.card_fin] at bound
  exact (ha i).trans bound

private theorem arrow_on_type {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type}
    [Fintype V] (hV : Fintype.card V = ramsey a) (c : Sym2 V → Fin k) :
    ∃ (i : Fin k) (T : Finset V), T.card = a i ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let e : Fin (ramsey a) ≃ V := (Fintype.equivFinOfCardEq hV).symm
  obtain ⟨i, S, size, clique⟩ := arrows hk a (fun q => c (q.map e))
  refine ⟨i, S.map e.toEmbedding, (card_map _).trans size, ?_⟩
  intro x hx y hy ne
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact clique _ hu _ hv (fun eq => ne (congrArg e eq))
private theorem add_vertex {V : Type} [DecidableEq V] {k : ℕ} (c : Sym2 V → Fin k)
    {i : Fin k} {v : V} {T : Finset V}
    (clique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)
    (joined : ∀ x ∈ T, c s(v,x) = i) :
    ∀ x ∈ insert v T, ∀ y ∈ insert v T, x ≠ y → c s(x,y) = i := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
  · exact (ne rfl).elim
  · exact joined _ hyt
  · rw [Sym2.eq_swap]; exact joined _ hxt
  · exact clique _ hxt _ hyt ne
private theorem arrow_in_set {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type} [DecidableEq V]
    (c : Sym2 V → Fin k) (S : Finset V) (enough : ramsey a ≤ S.card) :
    ∃ (i : Fin k) (T : Finset V), T ⊆ S ∧ T.card = a i ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq enough
  have hu : Fintype.card ↥U = ramsey a := by simpa using size
  obtain ⟨i, Q, card, mono⟩ := arrow_on_type hk a hu (fun e => c (e.map Subtype.val))
  refine ⟨i, Q.map (Function.Embedding.subtype _), ?_, (card_map _).trans card, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact sub u.2
  · intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    exact mono _ hu _ hw (fun eq => ne (congrArg Subtype.val eq))
private def Forced {k : ℕ} (a : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ c : Paint (Fin N) k, ∃ i S, S.card = a i ∧ Mono c i S

private theorem forced_at {k : ℕ} [NeZero k] (a : Fin k → ℕ) : Forced a (ramsey a) :=
  arrows (NeZero.pos _) a

private noncomputable def cap {k : ℕ} (a : Fin k → ℕ) := ramsey a - 1
private theorem ramsey_pos {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    0 < ramsey a := by
  by_contra! hz
  have e : ramsey a = 0 := by omega
  have h := forced_at a
  rw [e] at h
  obtain ⟨i,S,sz,_⟩ := h (fun _ => 0)
  have hs : S.card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hp := ha i
  omega

private theorem at_cap {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    ∃ c : Paint (Fin (cap a)) k, Good a c := by
  classical
  by_contra! h
  have mem : Forced a (cap a) := by
    intro c
    have hc := h c
    rw [good_iff] at hc
    push Not at hc
    exact hc
  have hle : ramsey a ≤ cap a := Nat.sInf_le (s:={n | Forced a n}) mem
  have := ramsey_pos ha
  unfold cap at hle
  omega

private theorem good_bound {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (h : Good a c) : Fintype.card V ≤ cap a := by
  classical
  by_contra! hn
  have hle : Fintype.card (Fin (ramsey a)) ≤ Fintype.card V := by
    simp only [Fintype.card_fin]; unfold cap at hn; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨i,S,sz,hm⟩ := forced_at a (c ∘ Sym2.map e)
  have H : Mono c i (S.map e) := by
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact hm _ hu _ hv (fun e' => hxy (congrArg e e'))
  have := h i _ H
  simp [sz] at this

private noncomputable def limit {k : ℕ} (b : Fin k → ℕ) (r : ℕ) := cap (Fin.cons (r+1) b)
private theorem params_pos {k : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0<b i) (r : ℕ) :
    ∀ i, 0 < (Fin.cons (r+1) b : Fin (k+1) → ℕ) i := Fin.cases (by simp) (fun i => by simpa using hb i)

private def joinPair {U V : Type} {k : ℕ} (c : Paint U (k+1)) (d : Paint V (k+1)) :
    U ⊕ V → U ⊕ V → Fin (k+1)
  | .inl x, .inl y => c s(x,y)
  | .inr x, .inr y => d s(x,y)
  | _, _ => 0
private def join {U V : Type} {k : ℕ} (c : Paint U (k+1)) (d : Paint V (k+1)) :
    Paint (U ⊕ V) (k+1) :=
  Sym2.lift ⟨joinPair c d,by
    intro x y
    cases x <;> cases y <;> simp only [joinPair] <;> first | rfl | rw [Sym2.eq_swap]⟩

private theorem join_good {U V : Type} {k r s t : ℕ} {b : Fin k → ℕ}
    {c : Paint U (k+1)} {d : Paint V (k+1)} (hc : Good (Fin.cons (r+1) b) c)
    (hd : Good (Fin.cons (s+1) b) d) (ht : r+s ≤ t) :
    Good (Fin.cons (t+1) b) (join c d) := by
  classical
  intro i S hm
  have hL : Mono c i S.toLeft := fun x hx y hy hxy =>
    hm (.inl x) (mem_toLeft.mp hx) (.inl y) (mem_toLeft.mp hy) (fun e => hxy (Sum.inl.inj e))
  have hR : Mono d i S.toRight := fun x hx y hy hxy =>
    hm (.inr x) (mem_toRight.mp hx) (.inr y) (mem_toRight.mp hy) (fun e => hxy (Sum.inr.inj e))
  have l := hc _ _ hL
  have r' := hd _ _ hR
  have sz := Finset.card_toLeft_add_card_toRight (u:=S)
  by_cases hi : i=0
  · subst i
    simp only [Fin.cons_zero] at l r' ⊢
    omega
  · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp only [Fin.cons_succ] at l r' ⊢
    by_cases h : S.toLeft.Nonempty
    · obtain ⟨x,hx⟩ := h
      have empty : S.toRight = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨y,hy⟩
        have bad : (0 : Fin (k+1)) = j.succ :=
          hm (.inl x) (mem_toLeft.mp hx) (.inr y) (mem_toRight.mp hy) (by simp)
        exact hi bad.symm
      simp only [empty,card_empty,add_zero] at sz
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp only [he,card_empty,zero_add] at sz
      omega

theorem capacity_join {k : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0 < b i)
    {r s t : ℕ} (ht : r+s ≤ t) : limit b r + limit b s ≤ limit b t := by
  obtain ⟨c,hc⟩ := at_cap (params_pos hb r)
  obtain ⟨d,hd⟩ := at_cap (params_pos hb s)
  simpa [limit] using good_bound (join_good hc hd ht)

private theorem base_capacity {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    cap b ≤ limit b 1 := by
  classical
  obtain ⟨c,hc⟩ := at_cap hb
  let d : Paint (Fin (cap b)) (k+1) := Fin.succ ∘ c
  have hd : Good (Fin.cons (1+1) b) d := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro S hm
      simp only [Fin.cons_zero]
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact Fin.succ_ne_zero _ (hm x hx y hy ne)
    · intro S hm
      exact hc j S (fun x hx y hy ne => Fin.succ_injective _ (hm x hx y hy ne))
  simpa [limit] using good_bound hd

theorem block_capacity {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) (t : ℕ) :
    t * cap b ≤ limit b t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul]
    exact (Nat.add_le_add ih (base_capacity hb)).trans (capacity_join hb (le_refl (t+1)))

private def restrict {V : Type} {k : ℕ} (c : Paint V k) (S : Finset V) : Paint S k :=
  c ∘ Sym2.map Subtype.val
private theorem mono_image {V : Type} {k : ℕ} {c : Paint V k} {A : Finset V}
    {i} {T : Finset A} (h : Mono (restrict c A) i T) :
    Mono c i (T.map (Function.Embedding.subtype (· ∈ A))) := by
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  exact h u hu v hv (fun e => ne (congrArg Subtype.val e))

private def RankLE {V : Type} {k : ℕ} (c : Paint V (k+1)) (A : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ A, Mono c 0 T → T.card ≤ r

private theorem restrict_good {V : Type} {k r s : ℕ} {b : Fin k → ℕ} {c : Paint V (k+1)}
    (hc : Good (Fin.cons (r+1) b) c) (A : Finset V) (hs : RankLE c A s) :
    Good (Fin.cons (s+1) b) (restrict c A) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro T hm
    have H := mono_image hm
    have h := hs _ (fun x hx => by obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx; exact u.property) H
    simpa [Nat.lt_succ_iff] using h
  · intro T hm
    simpa using hc _ _ (mono_image hm)

/-- Removing a set that lowers the red clique number by at least t costs the full
Ramsey capacity at red budget t, even if the original colouring is not a join. -/
theorem deletion_bound {V : Type} [Fintype V] [DecidableEq V] {k r s t : ℕ} {b : Fin k → ℕ}
    {c : Paint V (k+1)} (hb : ∀ i, 0<b i) (hc : Good (Fin.cons (r+1) b) c)
    (hmax : Fintype.card V = limit b r) (S : Finset V)
    (hr : RankLE c Sᶜ s) (ht : s+t ≤ r) : limit b t ≤ S.card := by
  classical
  obtain ⟨d,hd⟩ := at_cap (params_pos hb t)
  have bd := good_bound (join_good (restrict_good hc Sᶜ hr) hd ht)
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,Finset.card_compl] at bd
  change Fintype.card V - S.card + limit b t ≤ limit b r at bd
  have hS := Finset.card_le_univ S
  omega

private def HasStable {V : Type} {k : ℕ} (c : Paint V (k+1)) (l : ℕ) : Prop :=
  ∃ A : Finset V, A.card=l ∧ Stable c A
private theorem stable_of_large {V : Type} {k l : ℕ} {c : Paint V (k+1)} {S : Finset V}
    (hs : Stable c S) (hl : l ≤ S.card) : HasStable c l := by
  obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq hl
  exact ⟨T,sz,fun x hx y hy => hs x (ht hx) y (ht hy)⟩

/-- A checkable certificate uses a d-fold cover of a clique-transversal by
q stable sets. Repetitions give arbitrary rational weights. -/
private def CoverTest {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (b : Fin k → ℕ) (r : ℕ) (c : Paint V (k+1)) : Prop :=
  ∃ (S : Finset V) (s t d q : ℕ) (A : Fin q → Finset V),
    RankLE c Sᶜ s ∧ s+t ≤ r ∧ (∀ j, Stable c (A j)) ∧
    (∀ x ∈ S, d ≤ (Finset.univ.filter (fun j => x ∈ A j)).card) ∧
    q*(cap b-1) < limit b t*d

theorem cover_suffices {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 0<b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (h : CoverTest b r c) : HasStable c (cap b) := by
  classical
  by_contra hn
  obtain ⟨S,s,t,d,q,A,hr,ht,ha,hcov,hnum⟩ := h
  have bd := deletion_bound hb hc hmax S hr ht
  have cnt := Finset.card_nsmul_le_card_nsmul (s:=S) (t:=(univ : Finset (Fin q)))
    (R:=ℕ) (r:=fun x j => x ∈ A j) hcov (n:=cap b-1) (by
      intro j _
      have hsmall : (A j).card < cap b := by
        by_contra! hle
        exact hn (stable_of_large (ha j) hle)
      have hsub : S.bipartiteBelow (fun x j => x ∈ A j) j ⊆ A j :=
        fun _ hh => (Finset.mem_filter.mp hh).2
      change (S.bipartiteBelow (fun x j => x ∈ A j) j).card ≤ cap b-1
      exact (Finset.card_le_card hsub).trans (by omega))
  simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at cnt
  exact (not_lt_of_ge ((Nat.mul_le_mul_right d bd).trans cnt)) hnum

private def JoinPrime {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (c : Paint V (k+1)) : Prop :=
  ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, c s(x,y) ≠ 0

private theorem peak {V : Type} {k : ℕ} (c : Paint V (k+1)) (A : Finset V) :
    ∃ T ⊆ A, Mono c 0 T ∧ RankLE c A T.card := by
  classical
  let F := A.powerset.filter (Mono c 0)
  have he : ∅ ∈ F := by simp [F,Mono]
  obtain ⟨T,ht,e⟩ := Finset.exists_mem_eq_sup F ⟨∅,he⟩ Finset.card
  obtain ⟨ha,hm⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp ha,hm,?_⟩
  intro U hu hU
  rw [← e]
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hu,hU⟩)

private theorem peak_pos {V : Type} {k : ℕ} {c : Paint V (k+1)} {A : Finset V} {s : ℕ}
    (ha : A.Nonempty) (hs : RankLE c A s) : 0<s := by
  classical
  obtain ⟨x,hx⟩ := ha
  have := hs {x} (singleton_subset_iff.mpr hx) (by simp [Mono])
  simpa [Nat.succ_le_iff] using this

private theorem red_union {V : Type} [DecidableEq V] {k : ℕ} {c : Paint V (k+1)}
    {A B : Finset V} (ha : Mono c 0 A) (hb : Mono c 0 B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, c s(x,y)=0) : Mono c 0 (A∪B) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ha _ hx _ hy ne
  · exact hAB _ hx _ hy
  · rw [Sym2.eq_swap]; exact hAB _ hy _ hx
  · exact hb _ hx _ hy ne

private theorem stable_map {V : Type} {k l : ℕ} {c : Paint V (k+1)} {A : Finset V}
    (hs : HasStable (restrict c A) l) : HasStable c l := by
  obtain ⟨S,sz,h⟩ := hs
  refine ⟨S.map (Function.Embedding.subtype (· ∈ A)),by simpa using sz,?_⟩
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  exact h u hu v hv (fun e => ne (congrArg Subtype.val e))

private theorem cap_pos {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 2≤b i) : 0 < cap b := by
  let c : Paint (Fin 1) k := fun _ => 0
  have hc : Good b c := by
    intro i S _
    have h : S.card ≤ 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have := hb i
    omega
  have h := good_bound hc
  simpa only [Fintype.card_fin,Nat.succ_le_iff] using h

/-- Each side of a proper red join is itself a Ramsey-critical pattern for its
own red clique number and the original tuple of other colours. -/
theorem critical_join_sides {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} [NeZero k]
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 2≤b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (A : Finset V) (ha : A.Nonempty) (hb' : Aᶜ.Nonempty)
    (cross : ∀ x ∈ A, ∀ y ∈ Aᶜ, c s(x,y)=0) :
    ∃ s t, 0<s ∧ 0<t ∧ s+t=r ∧ RankLE c A s ∧ RankLE c Aᶜ t ∧
      A.card=limit b s ∧ Aᶜ.card=limit b t := by
  classical
  have hp : ∀ i, 0<b i := fun i => by have := hb i; omega
  obtain ⟨X,hx,mx,rx⟩ := peak c A
  obtain ⟨Y,hy,my,ry⟩ := peak c Aᶜ
  have dxy : Disjoint X Y := Finset.disjoint_left.mpr (fun z hz h'z =>
    (Finset.mem_compl.mp (hy h'z)) (hx hz))
  have big := hc 0 _ (red_union mx my (fun x ex y ey => cross x (hx ex) y (hy ey)))
  rw [Fin.cons_zero,Finset.card_union_of_disjoint dxy] at big
  have xs : A.card=limit b X.card := le_antisymm
    (by simpa [limit] using good_bound (restrict_good hc A rx))
    (deletion_bound hp hc hmax A ry (by omega))
  have ys : Aᶜ.card=limit b Y.card := le_antisymm
    (by simpa only [Fintype.card_coe,limit] using good_bound (restrict_good hc Aᶜ ry))
    (deletion_bound hp hc hmax Aᶜ (by simpa only [compl_compl] using rx) (by omega))
  refine ⟨X.card,Y.card,peak_pos ha rx,peak_pos hb' ry,?_,rx,ry,xs,ys⟩
  by_contra ne
  have hsum : X.card+Y.card+1≤r := by omega
  have add := (Nat.add_le_add_right
    (capacity_join hp (le_refl (X.card+Y.card))) (limit b 1)).trans (capacity_join hp hsum)
  have hp1 := (cap_pos hb).trans_le (base_capacity hp)
  have tot := Finset.card_add_card_compl A
  omega

/-- A q-colour, d-fold colouring of the entire red graph suffices whenever
q/d is at most the allowed red clique size. -/
theorem fractional_coloring {V : Type} [Fintype V] [DecidableEq V] {k r d q : ℕ} [NeZero k]
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 2≤b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (A : Fin q → Finset V) (ha : ∀ j, Stable c (A j))
    (cov : ∀ x, d ≤ (univ.filter (fun j => x ∈ A j)).card) (hq : 0<q) (ratio : q≤r*d) :
    HasStable c (cap b) := by
  classical
  have hp : ∀ i, 0<b i := fun i => by have := hb i; omega
  apply cover_suffices hp hc hmax
  refine ⟨univ,0,r,d,q,A,?_,by omega,ha,fun x _ => cov x,?_⟩
  · intro T ht _
    have he : T=∅ := Finset.subset_empty.mp (by simpa using ht)
    simp [he]
  · have cp := cap_pos hb
    calc
      q*(cap b-1) < q*cap b := Nat.mul_lt_mul_of_pos_left (by omega) hq
      _ ≤ (r*d)*cap b := Nat.mul_le_mul_right _ ratio
      _ = (r*cap b)*d := by ring
      _ ≤ limit b r*d := Nat.mul_le_mul_right _ (block_capacity hp r)
private theorem partition_obstruction {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    {V : Type} [Fintype V] (hmax : Fintype.card V = cap a)
    (c : Sym2 V → Fin k)
    (avoids : ∀ i (S : Finset (V)), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i))
    (f : V → Fin k) :
    ∃ (i : Fin k) (T : Finset (V)), T.card = a i-1 ∧
      (∀ x ∈ T, f x = i) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let edge : Option (V) → Option (V) → Fin k
    | none, none => ⟨0,hk⟩
    | some x, none => f x
    | none, some y => f y
    | some x, some y => c s(x,y)
  let ext : Sym2 (Option (V)) → Fin k := Sym2.lift
    ⟨edge, by intro x y; cases x <;> cases y <;> simp [edge, Sym2.eq_swap]⟩
  have cardV : Fintype.card (Option (V)) = ramsey a := by
    have := ramsey_ge_two hk a ha
    simp only [Fintype.card_option, hmax, cap]
    omega
  obtain ⟨i, U, size, clique⟩ := arrow_on_type hk a cardV ext
  have old : ∀ x ∈ eraseNone U, ∀ y ∈ eraseNone U, x ≠ y → c s(x,y) = i := by
    intro x hx y hy ne
    exact clique _ (mem_eraseNone.mp hx) _ (mem_eraseNone.mp hy) (by simpa using ne)
  have newVertex : none ∈ U := by
    by_contra hn
    exact avoids i _ ((card_eraseNone_of_not_mem hn).trans size) old
  refine ⟨i, eraseNone U, (card_eraseNone_of_mem newVertex).trans (by rw [size]), ?_, old⟩
  intro x hx
  exact clique none newVertex _ (mem_eraseNone.mp hx) (by simp)

private theorem rooted_cliques {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    {V : Type} [Fintype V] (hmax : Fintype.card V = cap a)
    (c : Sym2 V → Fin k)
    (avoids : ∀ i (S : Finset (V)), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i)) (color : Fin k) (v : V) :
    ∃ T : Finset (V), v ∈ T ∧ T.card = a color-1 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = color := by
  classical
  let f (x : V) := if x = v then color else c s(v,x)
  obtain ⟨i, T, size, labels, clique⟩ := partition_obstruction hk a ha hmax c avoids f
  by_cases hv : v ∈ T
  · have eq : color = i := by simpa [f] using labels v hv
    subst i
    exact ⟨T, hv, size, clique⟩
  · exfalso
    apply avoids i (insert v T) (by rw [card_insert_of_notMem hv, size]; have := ha i; omega)
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
    · exact (ne rfl).elim
    · simpa [f, ne.symm] using labels y hyt
    · rw [Sym2.eq_swap]; simpa [f, ne] using labels x hxt
    · exact clique _ hxt _ hyt ne
private theorem ramsey_one (a : Fin 1 → ℕ) : ramsey a = a 0 := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro c
    exact ⟨0, univ, by simp, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨i, S, size, _⟩ := arrows (by decide) a (fun _ => 0)
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [size, hi] using card_le_univ S
set_option maxRecDepth 30000 in
private theorem sixteen_lower : 17 ≤ ramsey (fun _ : Fin 3 => 3) := by
  let hue (t : ℕ) : Fin 3 :=
    if t ∈ ({1,8,10,12,15} : Finset ℕ) then 0
    else if t ∈ ({2,3,7,11,13} : Finset ℕ) then 1 else 2
  let c : Sym2 (Fin 16) → Fin 3 := Sym2.lift
    ⟨fun x y => hue (Nat.xor x.val y.val), fun x y => congrArg hue (Nat.xor_comm _ _)⟩
  have cert : ∀ x y z : Fin 16, x ≠ y → y ≠ z → x ≠ z →
      ¬ (c s(x,y) = c s(y,z) ∧ c s(x,y) = c s(x,z)) := by
    decide +kernel
  by_contra! lower
  have enough : ramsey (fun _ : Fin 3 => 3) ≤ (univ : Finset (Fin 16)).card := by
    simpa using (show ramsey (fun _ : Fin 3 => 3) ≤ 16 by omega)
  obtain ⟨i, T, _, size, mono⟩ := arrow_in_set (by decide) (fun _ : Fin 3 => 3) c _ enough
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
  have hxy := mono x (by simp) y (by simp) xy
  have hxz := mono x (by simp) z (by simp) xz
  have hyz := mono y (by simp) z (by simp) yz
  exact cert x y z xy yz xz ⟨hxy.trans hyz.symm, hxy.trans hxz.symm⟩

/- Double counting in an induced two-colour graph. F counts ordered edges. -/
section Count
open scoped Classical
variable {V : Type}
private def opp (p : Sym2 V → Prop) : Sym2 V → Prop := fun e => ¬ p e
private theorem twice (p : Sym2 V → Prop) : opp (opp p) = p := by
  funext e
  simp [opp]
private noncomputable def N (p : Sym2 V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => y ≠ x ∧ p s(x,y))
private noncomputable def F (p : Sym2 V → Prop) (A B : Finset V) :=
  ∑ x ∈ A, (N p B x).card
private def Thin (p : Sym2 V → Prop) (S : Finset V) (r : ℕ) :=
  ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → p s(x,y)) → T.card ≤ r
variable {p : Sym2 V → Prop} {S A B : Finset V} {x y : V} {r : ℕ}
private theorem memN : y ∈ N p S x ↔ y ∈ S ∧ y ≠ x ∧ p s(x,y) := mem_filter
private theorem subN : N p S x ⊆ S := filter_subset _ _
private theorem swapN (hx : x ∈ S) (hy : y ∈ A) : y ∈ N p A x ↔ x ∈ N p S y := by
  rw [memN, memN, Sym2.eq_swap, ne_comm]
  simp [hx,hy]
private theorem thinSub (h : Thin p S r) (ha : A ⊆ S) : Thin p A r :=
  fun T ht => h T (ht.trans ha)
private theorem down (h : Thin p S (r+1)) (hx : x ∈ S) : Thin p (N p S x) r := by
  intro T ht hm
  have out : x ∉ T := fun he => (memN.mp (ht he)).2.1 rfl
  have hh := h (insert x T) (insert_subset hx (ht.trans subN)) (by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | htu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (ne rfl).elim
    · exact (memN.mp (ht hv)).2.2
    · rw [Sym2.eq_swap]; exact (memN.mp (ht htu)).2.2
    · exact hm u htu v hv ne)
  rwa [card_insert_of_notMem out, Nat.add_le_add_iff_right] at hh

private theorem anti (h : Thin p S 1) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → opp p s(x,y) := by
  intro x hx y hy ne he
  have hh := h {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    all_goals first | exact (diff rfl).elim | exact he | rw [Sym2.eq_swap]; exact he)
  simp [ne] at hh

private theorem Fsym (p : Sym2 V → Prop) (A B : Finset V) : F p A B = F p B A := by
  unfold F N
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [Sym2.eq_swap, ne_comm]

private theorem sumsN (p : Sym2 V → Prop) (hx : x ∈ S) (f : V → ℕ) :
    ∑ y ∈ S, f y = f x + ∑ y ∈ N p S x, f y + ∑ y ∈ N (opp p) S x, f y := by
  have split : S.erase x = N p S x ∪ N (opp p) S x := by
    ext y
    simp only [mem_erase, mem_union, memN, opp]
    tauto
  have dj : Disjoint (N p S x) (N (opp p) S x) := by
    exact disjoint_left.mpr fun _ ha hb => (memN.mp hb).2.2 (memN.mp ha).2.2
  rw [← add_sum_erase _ _ hx, split, sum_union dj, add_assoc]
private theorem degs (p : Sym2 V → Prop) (hx : x ∈ S) :
    S.card = 1 + (N p S x).card + (N (opp p) S x).card := by
  simpa using sumsN p hx (fun _ => 1)
private theorem Feven (p : Sym2 V → Prop) (S : Finset V) : 2 ∣ F p S S := by
  induction S using Finset.induction_on with
  | empty => simp [F]
  | @insert x S hx ih =>
    have rule (A : Finset V) : F p (insert x S) A = (N p A x).card + F p S A :=
      sum_insert hx
    have loop : N p (insert x S) x = N p S x := by
      ext y
      simp only [memN,mem_insert]
      tauto
    rw [rule, loop, Fsym p S, rule, ← add_assoc, ← two_mul]
    exact dvd_add (dvd_mul_right _ _) ih
private theorem cut_count (p : Sym2 V → Prop) (hx : x ∈ S) :
    2 * F p (N p S x) S + F p (N (opp p) S x) (N (opp p) S x) =
      F p S S + F p (N p S x) (N p S x) := by
  let A := N p S x
  let B := N (opp p) S x
  have row (T : Finset V) : F p S T = (N p T x).card + F p A T + F p B T :=
    sumsN p hx _
  have loop : N p A x = A := by
    ext y
    exact ⟨fun h => subN h, fun h => memN.mpr ⟨h,(memN.mp h).2⟩⟩
  have nil : N p B x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y h
    exact (memN.mp (subN h)).2.2 (memN.mp h).2.2
  have rowA := row A
  have rowB := row B
  rw [loop,Fsym p S,Fsym p B] at rowA
  rw [nil,card_empty,Fsym p S] at rowB
  change 2 * F p A S + F p B B = F p S S + F p A A
  rw [row]
  change _ = A.card + _ + _ + _
  omega
private theorem sq_count (p : Sym2 V → Prop) (S : Finset V) :
    ∑ x ∈ S, F p (N p S x) S = ∑ x ∈ S, (N p S x).card * (N p S x).card := by
  unfold F
  simp_rw [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 2
  ext y
  simp only [mem_filter]
  rw [Sym2.eq_swap, ne_comm]

private theorem upperF {d : ℕ} (h : ∀ v ∈ A, (N p B v).card ≤ d) :
    F p A B ≤ A.card * d := by
  simpa [F] using sum_le_sum (s:=A) (g:=fun _ => d) h
private theorem lowerF {d : ℕ} (h : ∀ v ∈ A, d ≤ (N p B v).card) :
    A.card * d ≤ F p A B := by
  simpa [F] using sum_le_sum (s:=A) (f:=fun _ => d) h
private theorem noF (h : Thin p A 1) : F p A A = 0 := by
  apply sum_eq_zero
  intro v hv
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x h'
  obtain ⟨hx,ne,he⟩ := memN.mp h'
  exact anti h _ hv _ hx ne.symm he
private theorem through (p : Sym2 V → Prop) (hx : x ∈ S) :
    F p (N p S x) S = (N p S x).card + F p (N p S x) (N p S x) +
      F p (N (opp p) S x) (N p S x) := by
  have loop : N p (N p S x) x = N p S x := by
    ext y
    exact ⟨fun h => subN h, fun h => memN.mpr ⟨h,(memN.mp h).2⟩⟩
  rw [Fsym]
  simpa only [F,loop] using sumsN p hx (fun v => (N p (N p S x) v).card)
private theorem lowerDeg (h : Thin (opp p) S 2) (g : Thin p S r) (hx : x ∈ S) :
    S.card ≤ 1 + (N p S x).card + r := by
  have hh := anti (down h hx)
  rw [twice] at hh
  have hs := g _ subN hh
  exact (degs p hx).trans_le (Nat.add_le_add_left hs _)
private theorem upperDeg (g : Thin p S 2) (h : Thin (opp p) S r) (hx : x ∈ S) :
    (N p S x).card ≤ r := h _ subN (anti (down g hx))

private theorem b33 (g : Thin p S 2) (h : Thin (opp p) S 2) : S.card ≤ 5 := by
  by_contra! bad
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have := upperDeg g h hv
  have := lowerDeg h g hv
  omega
private theorem b34 (g : Thin p S 2) (h : Thin (opp p) S 3) : S.card ≤ 8 := by
  by_contra! bad
  have dg (v) (hv : v ∈ S) : (N p S v).card = 3 ∧ S.card = 9 := by
    have := upperDeg g h hv
    have := b33 (thinSub g subN) (down h hv)
    have := degs p hv
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have eq : F p S S = S.card * 3 := le_antisymm
    (upperF fun v hv => (dg v hv).1.le) (lowerF fun v hv => (dg v hv).1.ge)
  have he := Feven p S
  rw [eq,(dg x hx).2] at he
  omega

private theorem b35 (g : Thin p S 2) (h : Thin (opp p) S 4) : S.card ≤ 13 := by
  by_contra! bad
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have := upperDeg g h hv
  have := b34 (thinSub g subN) (down h hv)
  have := degs p hv
  omega
private theorem b43 (g : Thin p S 3) (h : Thin (opp p) S 2) : S.card ≤ 8 :=
  b34 h (by rw [twice]; exact g)
private theorem b44 (g : Thin p S 3) (h : Thin (opp p) S 3) : S.card ≤ 17 := by
  by_contra! bad
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have := b34 (down g hv) (thinSub h subN)
  have := b43 (thinSub g subN) (down h hv)
  have := degs p hv
  omega

/-- A six-regular (4,4) graph on fifteen vertices would give a six-vertex
triangle-free neighbourhood with too many paths of length two. -/
private theorem no_regular (g : Thin p S 3) (h : Thin (opp p) S 3) (sz : S.card = 15)
    (reg : ∀ v ∈ S, (N p S v).card = 6) : False := by
  have codeg (v) (hv : v ∈ S) (w) (hw : w ∈ N (opp p) S v) :
      (N p (N p S v) w).card ≤ 2 := by
    have d := lowerDeg (down h hv) (thinSub g subN) hw
    have count := degs p hv
    have both := sumsN p hv (fun u => if u ≠ w ∧ p s(w,u) then 1 else 0)
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one] at both
    change (N p S w).card = _ + (N p (N p S v) w).card + (N p (N (opp p) S v) w).card at both
    have := reg v hv
    have := reg w (subN hw)
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  let A := N p S v
  have szA : A.card = 6 := reg v hv
  have dense : 14 ≤ F p A A := by
    have low : A.card * 6 ≤ F p A S := lowerF (fun w hw => (reg w (subN hw)).ge)
    have up : F p (N (opp p) S v) A ≤ (N (opp p) S v).card * 2 := upperF (codeg v hv)
    have eq : F p A S = A.card + F p A A + F p (N (opp p) S v) A := through p hv
    have n : S.card = 1 + A.card + (N (opp p) S v).card := degs p hv
    omega
  have light (x) (hx : x ∈ A) : F p (N p A x) A ≤ 5 := by
    have small (y) (hy : y ∈ N (opp p) A x) : (N p (N p A x) y).card ≤ 1 := by
      have hyA := subN hy
      have yS : y ∈ S := subN hyA
      have bound := codeg x (subN hx) y (memN.mpr ⟨yS,(memN.mp hy).2⟩)
      have vx : v ∈ N p S x := (swapN hv (subN hx)).mp hx
      have vy : v ∈ N p S y := (swapN hv yS).mp hyA
      have inc : insert v (N p (N p A x) y) ⊆ N p (N p S x) y := by
        apply insert_subset (memN.mpr ⟨vx,(memN.mp vy).2⟩)
        intro z hz
        obtain ⟨hz',he⟩ := memN.mp hz
        exact memN.mpr ⟨memN.mpr ⟨subN (subN hz'),(memN.mp hz').2⟩,he⟩
      have out : v ∉ N p (N p A x) y := fun hv' => (memN.mp (subN (subN hv'))).2.1 rfl
      have cmp := card_le_card inc
      rw [card_insert_of_notMem out] at cmp
      omega
    have zero := noF (down (down g hv) hx)
    have bd := upperF small
    rw [through p hx,zero]
    have := degs p hx
    omega
  have up := sum_le_sum light
  rw [sq_count, sum_const, smul_eq_mul, szA] at up
  have low : ∑ x ∈ A, 5 * (N p A x).card ≤
      ∑ x ∈ A, ((N p A x).card * (N p A x).card + 6) := by
    apply sum_le_sum
    intro x _
    generalize (N p A x).card = d
    have hh : (d : ℤ) ≤ 2 ∨ 3 ≤ (d : ℤ) := by omega
    zify
    rcases hh with h'|h' <;> nlinarith
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, szA] at low
  unfold F at dense
  omega

private theorem min44 (g : Thin p S 3) (h : Thin (opp p) S 3) :
    S.card * (S.card - 9) ≤ F p S S := by
  apply lowerF
  intro v hv
  have := b43 (thinSub g subN) (down h hv)
  have := degs p hv
  omega
private theorem min15 (g : Thin p S 3) (h : Thin (opp p) S 3) (sz : S.card = 15) :
    92 ≤ F p S S := by
  have low := min44 g h
  have even := Feven p S
  rw [sz] at low
  by_contra! sm
  apply no_regular g h sz
  intro v hv
  have minD (x) (hx : x ∈ S) : 6 ≤ (N p S x).card := by
    have := b43 (thinSub g subN) (down h hx)
    have := degs p hx
    omega
  have rest : (S.erase v).card * 6 ≤ F p (S.erase v) S :=
    lowerF fun x hx => minD x (mem_of_mem_erase hx)
  rw [card_erase_of_mem hv, sz] at rest
  have eq : (N p S v).card + F p (S.erase v) S = F p S S :=
    add_sum_erase S (fun x => (N p S x).card) hv
  have := minD v hv
  omega

private theorem impossible29 (g : Thin p S 3) (h : Thin (opp p) S 4)
    (sz : S.card = 29) : False := by
  have per (v) (hv : v ∈ S) :
      33 * (N p S v).card + 1 + 2 * F p (N p S v) S ≤
      F p S S + 2 * ((N p S v).card * (N p S v).card) + 4 * (N p S v).card := by
    have d := b35 (down g hv) (thinSub h subN)
    have m := b44 (thinSub g subN) (down h hv)
    have sizes := degs p hv
    have lo := min44 (thinSub g subN) (down h hv)
    have hi : F p (N p S v) (N p S v) ≤ (N p S v).card * 4 :=
      upperF fun y hy => upperDeg (down g hv) (thinSub h subN) hy
    have eq := cut_count p hv
    have special := min15 (thinSub g subN) (down h hv)
    have cases : (N p S v).card = 11 ∨ (N p S v).card = 12 ∨ (N p S v).card = 13 := by omega
    rcases cases with e | e | e
    · have f : (N (opp p) S v).card = 17 := by omega
      rw [f] at lo
      rw [e]
      omega
    · have f : (N (opp p) S v).card = 16 := by omega
      rw [f] at lo
      rw [e]
      omega
    · have f : (N (opp p) S v).card = 15 := by omega
      have := special f
      rw [e]
      omega
  have tot := sum_le_sum per
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sz, sq_count] at tot
  unfold F at tot
  omega

end Count

/-- Merging all nonzero colours. The second parameter is the forbidden
stable size, so there is no extra plus one in that parameter. -/
private noncomputable def two (t l : ℕ) := ramsey ![t,l]

private theorem split_two {V : Type} {t l : ℕ} {c : Paint V 2}
    (hc : Good ![t,l] c) (S : Finset V) :
    Thin (fun e => c e = 0) S (t-1) ∧ Thin (opp (fun e => c e = 0)) S (l-1) := by
  constructor
  · intro T _ hm
    have h : T.card < t := hc 0 T hm
    omega
  · intro T _ hm
    have h : T.card < l := hc 1 T (by
      intro x hx y hy ne
      exact (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ (hm x hx y hy ne))
    omega

theorem two_33 : two 3 3 ≤ 6 := by
  obtain ⟨c,hc⟩ := at_cap (a:=![3,3]) (by decide)
  obtain ⟨g,h⟩ := split_two hc univ
  have b := b33 g h
  rw [Finset.card_univ,Fintype.card_fin,cap] at b
  unfold two
  omega

theorem two_35 : two 3 5 ≤ 14 := by
  obtain ⟨c,hc⟩ := at_cap (a:=![3,5]) (by decide)
  obtain ⟨g,h⟩ := split_two hc univ
  have b := b35 g h
  rw [Finset.card_univ,Fintype.card_fin,cap] at b
  unfold two
  omega

theorem two_45 : two 4 5 ≤ 29 := by
  obtain ⟨c,hc⟩ := at_cap (a:=![4,5]) (by decide)
  obtain ⟨g,h⟩ := split_two hc univ
  by_contra! bad
  have enough : 29 ≤ (univ : Finset (Fin (cap ![4,5]))).card := by
    unfold two at bad
    rw [card_univ,Fintype.card_fin,cap]
    omega
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq enough
  exact impossible29 (thinSub g sub) (thinSub h sub) sz

private theorem merge_bound {k t l : ℕ} {V : Type} (c : Paint V (k+1)) (S : Finset V)
    (red : ∀ T ⊆ S, Mono c 0 T → T.card < t)
    (blue : ∀ T ⊆ S, Stable c T → T.card < l) : S.card < two t l := by
  classical
  by_contra! enough
  let d (e : Sym2 V) : Fin 2 := if c e = 0 then 0 else 1
  obtain ⟨i,T,sub,sz,hm⟩ := arrow_in_set (by decide) ![t,l] d S enough
  fin_cases i
  · exact (red T sub (fun x hx y hy ne => by simpa [d] using hm x hx y hy ne)).ne sz
  · exact (blue T sub (fun x hx y hy ne => by simpa [d] using hm x hx y hy ne)).ne sz

/- Circulant on 29 points. The two masks encode distances
{4,8,9,10,11,13} and {1,3,7,12}, including their negatives. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private theorem lower29 : 29 ≤ cap ![4,3,3] := by
  let hue (x : Fin 29) : Fin 3 :=
    if Nat.testBit 37564176 x.val then 0
    else if Nat.testBit 339873930 x.val then 1 else 2
  have sym : ∀ x, hue x = hue (-x) := by decide +kernel
  let c : Paint (Fin 29) 3 := Sym2.lift
    ⟨fun x y => hue (x-y),fun x y => by simpa only [neg_sub] using sym (x-y)⟩
  have four : ∀ x : Fin 29, hue x = 0 → ∀ y : Fin 29, hue y = 0 → hue (x-y) = 0 →
      ∀ z : Fin 29, hue z = 0 → hue (x-z) = 0 → hue (y-z) ≠ 0 := by decide +kernel
  have tri : ∀ x y : Fin 29, x ≠ 0 → y ≠ 0 → x ≠ y → hue x ≠ 0 →
      hue x = hue y → hue (x-y) ≠ hue x := by decide +kernel
  have ok : Good ![4,3,3] c := by
    apply (good_iff _ _).mpr
    intro i S sz h
    by_cases hi : i = 0
    · subst i
      obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,rfl⟩ := card_eq_four.mp sz
      have bad := four (x-w) (h x (by simp) w (by simp) xw) (y-w)
        (h y (by simp) w (by simp) yw)
      simp only [sub_sub_sub_cancel_right] at bad
      have last := bad (h x (by simp) y (by simp) xy) (z-w) (h z (by simp) w (by simp) zw)
      simp only [sub_sub_sub_cancel_right] at last
      exact last (h x (by simp) z (by simp) xz) (h y (by simp) z (by simp) yz)
    · have si : (![4,3,3] : Fin 3 → ℕ) i = 3 := (show ∀ j : Fin 3, j ≠ 0 → (![4,3,3] : Fin 3 → ℕ) j = 3 by decide) i hi
      obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (sz.trans si)
      have ex : hue (x-z) = i := h x (by simp) z (by simp) xz
      have ey : hue (y-z) = i := h y (by simp) z (by simp) yz
      have bad := tri (x-z) (y-z) (sub_ne_zero.mpr xz) (sub_ne_zero.mpr yz)
        (by simpa using xy) (fun e => hi (ex.symm.trans e)) (ex.trans ey.symm)
      rw [sub_sub_sub_cancel_right,ex] at bad
      exact bad (h x (by simp) y (by simp) xy)
  simpa only [Fintype.card_fin] using good_bound ok

/-- For a counterexample every red clique has a short common neighbourhood.
Taking the empty clique gives the global two-colour obstruction. -/
theorem common_limit {V : Type} {k r l : ℕ} {b : Fin k → ℕ} {c : Paint V (k+1)}
    (g : Good (Fin.cons (r+1) b) c) (bad : ¬ HasStable c l) (A S : Finset V)
    (ma : Mono c 0 A) (apart : Disjoint A S) (cross : ∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) :
    S.card < two (r+1-A.card) l := by
  classical
  apply merge_bound c
  · intro T sub mt
    have h := g 0 _ (red_union ma mt (fun x hx y hy => cross x hx y (sub hy)))
    rw [Fin.cons_zero,card_union_of_disjoint (apart.mono_right sub)] at h
    omega
  · intro T _ st
    exact lt_of_not_ge fun ge => bad (stable_of_large st ge)

theorem two_suffices {V : Type} [Fintype V] {k r l : ℕ} {b : Fin k → ℕ}
    {c : Paint V (k+1)} (g : Good (Fin.cons (r+1) b) c)
    (large : two (r+1) l ≤ Fintype.card V) : HasStable c l := by
  by_contra bad
  have h := common_limit g bad ∅ univ (by simp [Mono]) (by simp) (by simp)
  rw [card_empty, Nat.sub_zero, card_univ] at h
  exact h.not_ge large

/-- Both three-colour base cases use just a lower witness and two-colour estimates. -/
theorem triangle_tail {V : Type} [Fintype V] {r : ℕ} (hr : r = 2 ∨ r = 3)
    (c : Paint V 3) (sz : Fintype.card V = limit ![3,3] r)
    (g : Good (Fin.cons (r+1) ![3,3]) c) : HasStable c (cap ![3,3]) := by
  have h : cap ![3,3] ≤ 5 := by
    have u := two_33
    unfold two at u
    unfold cap
    omega
  have big : two (r+1) 5 ≤ Fintype.card V := by
    rw [sz]
    rcases hr with rfl|rfl
    · apply two_35.trans
      have e : (Fin.cons (2+1) ![3,3] : Fin 3 → ℕ) = fun _ => 3 := by decide
      unfold limit cap
      rw [e]
      change 14 ≤ ramsey (fun _ : Fin 3 => 3) - 1
      have := sixteen_lower
      omega
    · exact two_45.trans lower29
  obtain ⟨S,eq,st⟩ := two_suffices g big
  exact stable_of_large st (h.trans eq.ge)

/-- Some vertex must have a degree compatible with both sides of the
two-colour recursion. At the endpoint the handshake lemma gives a saving. -/
private def ParityRoom (n l : ℕ) :=
  ∃ d : ℕ, d < l ∧ n ≤ d + two 3 (l-1) ∧ (d+1 = l → 2 ∣ n*d)

theorem parity_room {k l : ℕ} {V : Type} [Fintype V] {b : Fin k → ℕ}
    {c : Paint V (k+1)} (g : Good (Fin.cons 3 b) c) (bad : ¬ HasStable c l)
    (pos : 0 < Fintype.card V) : ParityRoom (Fintype.card V) l := by
  classical
  let p := fun e => c e = 0
  let S := (univ : Finset V)
  have all (v : V) : (N p S v).card < l ∧
      Fintype.card V ≤ (N p S v).card + two 3 (l-1) := by
    have hv : v ∈ S := mem_univ _
    have red : Thin p S 2 := by
      intro T _ hm
      have h : T.card < 3 := g 0 T hm
      omega
    have d : (N p S v).card < l :=
      lt_of_not_ge (fun ge => bad (stable_of_large (anti (down red hv)) ge))
    have m : (N (opp p) S v).card < two 3 (l-1) := by
      apply merge_bound c _ (fun T _ mt => g 0 T mt)
      intro T sub h
      have out : v ∉ T := fun he => (memN.mp (sub he)).2.1 rfl
      have st : Stable c (insert v T) := by
        intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
        · exact (ne rfl).elim
        · exact (memN.mp (sub hyt)).2.2
        · rw [Sym2.eq_swap]; exact (memN.mp (sub hxt)).2.2
        · exact h x hxt y hyt ne
      have lt : (insert v T).card < l := lt_of_not_ge fun ge => bad (stable_of_large st ge)
      rw [card_insert_of_notMem out] at lt
      omega
    have sz : Fintype.card V = 1 + (N p S v).card + (N (opp p) S v).card := degs p hv
    exact ⟨d, by omega⟩
  by_cases some : ∃ v, (N p S v).card + 1 ≠ l
  · obtain ⟨v,hv⟩ := some
    exact ⟨_,(all v).1,(all v).2,fun he => (hv he).elim⟩
  push Not at some
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  refine ⟨_,(all v).1,(all v).2,fun _ => ?_⟩
  have reg (x) (_ : x ∈ S) : (N p S x).card = (N p S v).card :=
    Nat.add_right_cancel ((some x).trans (some v).symm)
  have e := Feven p S
  unfold F at e
  rw [sum_congr rfl reg, sum_const, smul_eq_mul] at e
  exact e

private theorem move_colours {k : ℕ} [NeZero k] {a b : Fin k → ℕ} (e : Equiv.Perm (Fin k))
    (h : ∀ j, b (e j) = a j) (hp : ∀ j, 0 < a j) : cap a ≤ cap b := by
  obtain ⟨c,g⟩ := at_cap hp
  have gg : Good b (e ∘ c) := by
    intro i T hm
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [h]
    exact g j T (fun x hx y hy ne => e.injective (hm x hx y hy ne))
  simpa only [Fintype.card_fin] using good_bound gg

theorem tail34 : cap ![3,4] ≤ 8 := by
  obtain ⟨c,hc⟩ := at_cap (a:=![3,4]) (by decide)
  obtain ⟨g,h⟩ := split_two hc univ
  have u := b34 g h
  rw [card_univ,Fintype.card_fin] at u
  exact u

/-- The only numerical input to this implication is R(3,8) ≤ 29.
The circulant lower bound and the other two-colour estimate are internal. -/
theorem tail34_conditional (h38 : ramsey ![3,8] ≤ 29) (b : Fin 2 → ℕ)
    (cases : b = ![3,4] ∨ b = ![4,3]) {V : Type} [Fintype V] (c : Paint V 3)
    (sz : Fintype.card V = limit b 2) (g : Good (Fin.cons 3 b) c) :
    HasStable c (cap b) := by
  have sizes : 29 ≤ limit b 2 ∧ cap b ≤ 8 := by
    rcases cases with rfl|rfl
    · exact ⟨lower29.trans (move_colours (b:=![3,3,4]) (Equiv.swap 0 2) (by decide) (by decide)),tail34⟩
    · exact ⟨lower29.trans (move_colours (b:=![3,4,3]) (Equiv.swap 0 1) (by decide) (by decide)),
        (move_colours (a:=![4,3]) (b:=![3,4]) (Equiv.swap 0 1) (by decide) (by decide)).trans tail34⟩
  suffices h : HasStable c 8 by
    obtain ⟨A,ha,st⟩ := h
    exact stable_of_large st (sizes.2.trans ha.ge)
  exact two_suffices g (h38.trans (sizes.1.trans sz.ge))

/- A replacement block with simultaneously prescribed clique budgets.
Each retained vertex sends its entire row to the new block in its own label. -/
private def rows {U W : Type} {k : ℕ} (c : Paint U k) (d : Paint W k)
    (f : U → Fin k) : U ⊕ W → U ⊕ W → Fin k
  | .inl x, .inl y => c s(x,y)
  | .inr x, .inr y => d s(x,y)
  | .inl x, .inr _ => f x
  | .inr _, .inl x => f x

private def Replacement {V : Type} [Fintype V] {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :=
  ∀ (S : Finset V) (f : V → Fin k) (u : Fin k → ℕ), (∀ i, 0 < u i) →
    (∀ i T, T ⊆ S → (∀ x ∈ T, f x = i) → Mono c i T → T.card + u i ≤ a i) →
    S.card + cap u ≤ Fintype.card V

/-- A simultaneous deletion bound in every colour. The bound also allows
different clique constraints on each part of an arbitrary partial labelling. -/
theorem multicolour_deletion {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (g : Good a c) (sz : Fintype.card V = cap a) :
    Replacement a c := by
  classical
  intro S f u hp small
  obtain ⟨d,hd⟩ := at_cap hp
  let e := rows (restrict c S) d (fun x => f x.val)
  let paint : Paint (↥S ⊕ Fin (cap u)) k := Sym2.lift ⟨e, by
    intro x y
    cases x <;> cases y <;> simp only [e,rows] <;> first | rfl | rw [Sym2.eq_swap]⟩
  have ok : Good a paint := by
    intro i T hm
    have left : Mono (restrict c S) i T.toLeft := fun x hx y hy ne =>
      hm (.inl x) (mem_toLeft.mp hx) (.inl y) (mem_toLeft.mp hy) (fun h => ne (Sum.inl.inj h))
    have right : Mono d i T.toRight := fun x hx y hy ne =>
      hm (.inr x) (mem_toRight.mp hx) (.inr y) (mem_toRight.mp hy) (fun h => ne (Sum.inr.inj h))
    have l := mono_image left
    have r := hd i _ right
    have sum := card_toLeft_add_card_toRight (u:=T)
    by_cases non : T.toRight.Nonempty
    · obtain ⟨y,hy⟩ := non
      have bound := small i _ (by
        intro x hx
        obtain ⟨z,_,rfl⟩ := mem_map.mp hx
        exact z.property) (by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
        exact hm (.inl z) (mem_toLeft.mp hz) (.inr y) (mem_toRight.mp hy) (by simp)) l
      rw [card_map] at bound
      omega
    · have bd := g i _ l
      rw [card_map] at bd
      rw [not_nonempty_iff_eq_empty.mp non,card_empty] at sum
      omega
  rw [sz]
  simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using good_bound ok

/- Delete an arbitrary unused colour, including inside the tail tuple. -/
private theorem no_edge_two {V : Type} {k : ℕ} {a : Fin k → ℕ} {c : Paint V k}
    (g : Good a c) {i : Fin k} (hi : a i = 2) {x y : V} (ne : x ≠ y) :
    c s(x,y) ≠ i := by
  classical
  intro e
  have h := g i {x,y} (by
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    all_goals first | exact (diff rfl).elim | exact e | rw [Sym2.eq_swap]; exact e)
  rw [card_pair ne, hi] at h
  omega

private theorem drop_good {V : Type} {k : ℕ} [NeZero k] {a : Fin (k+1) → ℕ}
    {c : Paint V (k+1)} (g : Good a c) {i : Fin (k+1)} (hi : a i = 2) :
    ∃ d : Paint V k, Good (a ∘ i.succAbove) d ∧
      ∀ x y, x ≠ y → i.succAbove (d s(x,y)) = c s(x,y) := by
  classical
  let d := Function.invFun i.succAbove ∘ c
  have keep (x y) (ne : x ≠ y) : i.succAbove (d s(x,y)) = c s(x,y) := by
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (no_edge_two g hi ne)
    unfold d
    rw [Function.comp_apply,← hj, Function.leftInverse_invFun Fin.succAbove_right_injective j]
  refine ⟨d,?_,keep⟩
  intro j T hm
  exact g (i.succAbove j) T (fun x hx y hy ne => by rw [← keep x y ne,hm x hx y hy ne])

theorem drop_capacity {k : ℕ} [NeZero k] {a : Fin (k+1) → ℕ} (ha : ∀ j, 2 ≤ a j)
    {i : Fin (k+1)} (hi : a i = 2) : cap (a ∘ i.succAbove) = cap a := by
  classical
  have hp (j) : 0 < a j := by have := ha j; omega
  apply le_antisymm
  · obtain ⟨c,hc⟩ := at_cap (a:=a ∘ i.succAbove) (fun j => hp _)
    have g : Good a (i.succAbove ∘ c) := by
      intro j T ht
      rcases Fin.eq_self_or_eq_succAbove i j with rfl|⟨l,rfl⟩
      · by_contra! big
        obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
        exact Fin.succAbove_ne _ _ (ht x hx y hy ne)
      · exact hc l _ (fun x hx y hy ne => Fin.succAbove_right_injective (ht x hx y hy ne))
    simpa only [Fintype.card_fin] using good_bound g
  · obtain ⟨c,hc⟩ := at_cap hp
    obtain ⟨d,hd,_⟩ := drop_good hc hi
    simpa only [Fintype.card_fin] using good_bound hd

private def Claim {k : ℕ} (b : Fin (k+1) → ℕ) (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Paint V (k+2)),
    Fintype.card V = limit b r → Good (Fin.cons (r+1) b) c → HasStable c (cap b)

theorem drop_tail {k r : ℕ} {b : Fin (k+2) → ℕ} (hb : ∀ j, 2 ≤ b j) (hr : 0 < r)
    {i : Fin (k+2)} (hi : b i = 2) (ih : Claim (b ∘ i.succAbove) r) : Claim b r := by
  intro V _ _ c sz g
  let a : Fin (k+3) → ℕ := Fin.cons (r+1) b
  have ha : ∀ j, 2 ≤ a j := Fin.cases (by simp [a]; omega) (fun j => by simpa [a] using hb j)
  have hi' : a i.succ = 2 := by simpa [a] using hi
  obtain ⟨d,gd,keep⟩ := drop_good g hi'
  have eq : a ∘ i.succ.succAbove = Fin.cons (r+1) (b ∘ i.succAbove) :=
    Fin.cons_comp_succ_succAbove _ _ _
  change Good (a ∘ i.succ.succAbove) d at gd
  rw [eq] at gd
  have size : Fintype.card V = limit (b ∘ i.succAbove) r :=
    sz.trans ((drop_capacity ha hi').symm.trans (congrArg cap eq))
  obtain ⟨S,card,st⟩ := ih V d size gd
  refine ⟨S,card.trans (drop_capacity hb hi),?_⟩
  intro x hx y hy ne
  rw [← keep x y ne,← Fin.succ_succAbove_zero i]
  exact fun e => st x hx y hy ne (Fin.succAbove_right_injective e)

/- Minimality in the distinguished clique number saves one vertex even
when equality in the usual capacity inequality is arithmetically possible. -/
private def StrictRanks {V : Type} {k : ℕ} (b : Fin k → ℕ) (r : ℕ)
    (c : Paint V (k+1)) :=
  ∀ s, 0 < s → s < r → ∀ A, RankLE c A s → A.card < limit b s

private theorem strict_ranks {V : Type} {k r : ℕ} {b : Fin (k+1) → ℕ}
    {c : Paint V (k+2)} (g : Good (Fin.cons (r+1) b) c) (bad : ¬ HasStable c (cap b))
    (ih : ∀ s, 0 < s → s < r → Claim b s) : StrictRanks b r c := by
  classical
  intro s hs lt A rank
  have h := restrict_good g A rank
  have u : A.card ≤ limit b s := by simpa only [Fintype.card_coe,limit] using good_bound h
  apply u.lt_of_ne
  intro eq
  exact bad (stable_map (ih s hs lt A (restrict c A) (by simpa using eq) h))

theorem strict_deletion {V : Type} [Fintype V] [DecidableEq V] {k r s : ℕ}
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 0 < b i)
    (sz : Fintype.card V = limit b r) (strict : StrictRanks b r c)
    (hs : 0 < s) (lt : s < r) (S : Finset V) (h : RankLE c Sᶜ s) :
    limit b (r-s) < S.card := by
  have := strict s hs lt _ h
  have := capacity_join hb (show s+(r-s) ≤ r by omega)
  have := card_add_card_compl S
  omega

private theorem prime_of_strict {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    [NeZero k] {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 2 ≤ b i)
    (sz : Fintype.card V = limit b r) (g : Good (Fin.cons (r+1) b) c)
    (strict : StrictRanks b r c) : JoinPrime c := by
  intro A ha hd
  by_contra! cross
  obtain ⟨s,t,hs,ht,eq,rs,_,card,_⟩ := critical_join_sides hb g sz A ha hd cross
  exact (strict s hs (by omega) A rs).ne card

private theorem rank_layers {k j : ℕ} {V : Type} {c : Paint V (k+1)}
    (B : Fin j → Finset V) (h : ∀ i, Stable c (B i)) (S : Finset V)
    (cover : ∀ v ∈ S, ∃ i, v ∈ B i) : RankLE c S j := by
  intro T sub hm
  choose f hf using fun x : T => cover x (sub x.property)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    exact h (f x) _ (hf x) _ (eq.symm ▸ hf y) ne (hm _ x.property _ y.property ne)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Arbitrary stable layers suffice, even overlapping layers. -/
theorem peeling {k r j : ℕ} {V : Type} [Fintype V] [DecidableEq V] {b : Fin k → ℕ}
    {c : Paint V (k+1)} (hb : ∀ i, 0 < b i) (sz : Fintype.card V = limit b r)
    (g : Good (Fin.cons (r+1) b) c) (hj : j ≤ r)
    (B : Fin j → Finset V) (h : ∀ i, Stable c (B i)) (R : Finset V)
    (cover : ∀ v, (∀ i, v ∉ B i) → v ∈ R) :
    limit b (r-j) ≤ R.card ∧
      (StrictRanks b r c → 0 < j → j < r → limit b (r-j) < R.card) := by
  have rank : RankLE c Rᶜ j := rank_layers B h Rᶜ (by
    intro v hv
    by_contra! miss
    exact (mem_compl.mp hv) (cover v miss))
  exact ⟨deletion_bound hb g sz R rank (by omega),
    fun strict pos lt => strict_deletion hb sz strict pos lt R rank⟩

section Exchange
open scoped Classical

lemma expansion {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (U S : Finset V)
    (inside : S ⊆ U) (good : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0)
    (largest : ∀ A ⊆ U, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0) → A.card ≤ S.card)
    (T : Finset V) (sub : T ⊆ U) (apart : Disjoint T S)
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) ≠ 0) (W : Finset T) :
    W.card ≤ (W.biUnion (fun v => S.filter (fun u => c s(v.val,u) = 0))).card := by
  let N := W.biUnion (fun v => S.filter (fun u => c s(v.val,u) = 0))
  let A := W.image (fun v => v.val)
  have old : N ⊆ S := by
    intro x hx
    obtain ⟨v, _, hit⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hit).1
  have new : A ⊆ T := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.property
  have cross (v) (hv : v ∈ A) (u) (hu : u ∈ S \ N) : c s(v,u) ≠ 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    intro eq
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr
      ⟨(mem_sdiff.mp hu).1, eq⟩⟩)
  have fits : A ∪ (S \ N) ⊆ U :=
    union_subset (Subset.trans new sub) (Subset.trans sdiff_subset inside)
  have compare : (A ∪ (S \ N)).card ≤ S.card := by
    apply largest _ fits
    intro v hv u hu ne
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hu with hu | hu
    · exact free v (new hv) u (new hu) ne
    · exact cross v hv u hu
    · rw [Sym2.eq_swap]
      exact cross u hu v hv
    · exact good v (mem_sdiff.mp hv).1 u (mem_sdiff.mp hu).1 ne
  have disjoint : Disjoint A (S \ N) := apart.mono new sdiff_subset
  have exactSize : A.card = W.card :=
    card_image_of_injective _ (fun _ _ h => Subtype.ext h)
  rw [card_union_of_disjoint disjoint, exactSize] at compare
  have count := card_sdiff_add_card_eq_card old
  change W.card ≤ N.card
  omega
private theorem hall_match :
  ∀ (k : ℕ) (V : Type) (c : Sym2 V → Fin (k+1)) (U S : Finset V),
    S ⊆ U → Stable c S → (∀ A ⊆ U, Stable c A → A.card ≤ S.card) →
    ∀ T ⊆ U, Disjoint T S → Stable c T →
      ∃ f : T → V, Function.Injective f ∧ ∀ x, f x ∈ S ∧ c s(x.val,f x) = 0 := by
  intro k V c U S inside good largest T sub apart free
  let N := fun v : T => S.filter (fun u => c s(v.val,u) = 0)
  obtain ⟨f, inj, hits⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp
    (expansion c U S inside good largest T sub apart free)
  exact ⟨f, inj, fun v => mem_filter.mp (hits v)⟩
lemma maximum {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (U : Finset V) :
    let free := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
    ∃ S ⊆ U, free S ∧ ∀ A ⊆ U, free A → A.card ≤ S.card := by
  intro free
  have ne : (U.powerset.filter free).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [free]⟩⟩
  obtain ⟨S, mem, big⟩ := exists_max_image _ card ne
  obtain ⟨sub, ok⟩ := mem_filter.mp mem
  exact ⟨S, mem_powerset.mp sub, ok, fun A hA good =>
    big A (mem_filter.mpr ⟨mem_powerset.mpr hA, good⟩)⟩

/-- Vertices with only one possible representative form, together with
that representative, a zero clique. The one- and two-point cases of Hall
are enough for this bound. -/
lemma private_bound {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (r : ℕ)
    (avoid : ∀ A : Finset V, A.card = r →
      ¬ (∀ v ∈ A, ∀ u ∈ A, v ≠ u → c s(v,u) = 0))
    (W S : Finset V) (x : V) (hx : x ∈ S) (apart : Disjoint W S)
    (only : ∀ v ∈ W, ∀ u ∈ S, c s(v,u) = 0 → u = x)
    (matchable : ∀ T ⊆ W, (∀ v ∈ T, ∀ u ∈ T, v ≠ u → c s(v,u) ≠ 0) →
      ∃ f : T → V, Function.Injective f ∧ ∀ v, f v ∈ S ∧ c s(v.val,f v) = 0) :
    W.card + 2 ≤ r := by
  have cross (v) (hv : v ∈ W) : c s(v,x) = 0 := by
    obtain ⟨f, _, good⟩ := matchable {v} (singleton_subset_iff.mpr hv) (by simp)
    let t : ↥({v} : Finset V) := ⟨v, by simp⟩
    have eq := only v hv (f t) (good t).1 (good t).2
    rw [← eq]
    exact (good t).2
  have pairs (v) (hv : v ∈ W) (u) (hu : u ∈ W) (ne : v ≠ u) : c s(v,u) = 0 := by
    by_contra bad
    have sub : ({v,u} : Finset V) ⊆ W := insert_subset hv (singleton_subset_iff.mpr hu)
    have free : ∀ a ∈ ({v,u} : Finset V), ∀ b ∈ ({v,u} : Finset V),
        a ≠ b → c s(a,b) ≠ 0 := by
      simp only [mem_insert, mem_singleton]
      rintro a (rfl|rfl) b (rfl|rfl) h
      · exact (h rfl).elim
      · exact bad
      · rw [Sym2.eq_swap]
        exact bad
      · exact (h rfl).elim
    obtain ⟨f, inj, good⟩ := matchable _ sub free
    have eq (z) : f z = x := only z.val (sub z.property) _ (good z).1 (good z).2
    exact ne (congrArg Subtype.val (inj ((eq ⟨v, by simp⟩).trans (eq ⟨u, by simp⟩).symm)))
  have clique : ∀ v ∈ insert x W, ∀ u ∈ insert x W, v ≠ u → c s(v,u) = 0 := by
    intro v hv u hu ne
    rcases mem_insert.mp hv with rfl | hvw
    · have hu' := (mem_insert.mp hu).resolve_left (Ne.symm ne)
      rw [Sym2.eq_swap]
      exact cross u hu'
    rcases mem_insert.mp hu with rfl | huw
    · exact cross v hvw
    exact pairs v hvw u huw ne
  by_contra! small
  have xout : x ∉ W := fun h => disjoint_left.mp apart h hx
  have enough : r ≤ (insert x W).card := by rw [card_insert_of_notMem xout]; omega
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq enough
  exact avoid A size (fun v hv u hu ne => clique v (sub hv) u (sub hu) ne)

/-- Assemble the layerwise injections into one map. Thus the union of
the layers contains at least |J|·|T| distinct zero-neighbors of T. -/
lemma assemble {J V : Type} {k : ℕ} {c : Sym2 V → Fin (k+1)} (B : J → Finset V)
    (sep : ∀ j l, j ≠ l → Disjoint (B j) (B l)) (T : Finset V)
    (maps : ∀ j, ∃ f : T → V, Function.Injective f ∧
      ∀ z, f z ∈ B j ∧ c s(z.val,f z) = 0) :
    ∃ g : J × T → V, Function.Injective g ∧
      ∀ z, g z ∈ B z.1 ∧ c s(z.2.val,g z) = 0 := by
  choose f inj good using maps
  refine ⟨fun z => f z.1 z.2, ?_, fun z => good _ _⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  change f i x = f j y at eq
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (good i x).1 (eq.symm ▸ (good j y).1)
  subst j
  rw [inj i eq]

private def Layers {k : ℕ} {V : Type} (c : Paint V (k+1)) (r l : ℕ) :=
  ∃ B : Fin (r-1) → Finset V,
    (∀ j, Stable c (B j) ∧ (B j).card < l) ∧
    (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧
    (∀ j k, j < k → (B k).card ≤ (B j).card) ∧
    (∀ j (x : V), x ∈ B j → ∀ W : Finset V,
      (∀ k, k ≤ j → Disjoint W (B k)) →
      (∀ v ∈ W, ∀ u ∈ B j, c s(v,u) = 0 → u = x) → W.card + 2 ≤ r+1) ∧
    ∀ T : Finset V, Stable c T → (∀ j, Disjoint T (B j)) →
      ∃ f : Fin (r-1) × T → V, Function.Injective f ∧
        ∀ z, f z ∈ B z.1 ∧ c s(z.2.val,f z) = 0

private theorem greedy {V : Type} [Fintype V] {k r l : ℕ} {b : Fin k → ℕ}
    {c : Paint V (k+1)} (g : Good (Fin.cons (r+1) b) c) (bad : ¬ HasStable c l) :
    Layers c r l := by
  let J := Fin (r-1)
  let free := Stable c
  have pickable (U : Finset V) : ∃ A ⊆ U, free A ∧ ∀ D ⊆ U, free D → D.card ≤ A.card :=
    maximum c U
  choose pick inside ok big using pickable
  let R : ℕ → Finset V := Nat.rec (motive := fun _ => Finset V) univ
    (fun _ U => U \ pick U)
  let B : J → Finset V := fun j => pick (R j.val)
  have step (i : ℕ) : R (i+1) = R i \ pick (R i) := rfl
  have dec : Antitone R :=
    antitone_nat_of_succ_le (fun i => by rw [step]; exact sdiff_subset)
  have freeB (j : J) : free (B j) := ok _
  have nested (j k : J) (lt : j < k) : B k ⊆ R (j.val+1) :=
    Subset.trans (inside (R k.val)) (dec (show j.val+1 ≤ k.val from lt))
  have apart (j k : J) (lt : j < k) : Disjoint (B j) (B k) := by
    apply disjoint_left.mpr
    intro x hx hy
    have sub := nested j k lt hy
    rw [step] at sub
    exact (mem_sdiff.mp sub).2 hx
  have sep (j k : J) (ne : j ≠ k) : Disjoint (B j) (B k) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact apart _ _ lt
    · exact (apart _ _ gt).symm
  have sizes (j k : J) (lt : j < k) : (B k).card ≤ (B j).card :=
    big (R j.val) (B k) (Subset.trans (inside (R k.val)) (dec (le_of_lt lt))) (freeB k)
  have untouched (T : Finset V) (i : ℕ)
      (out : ∀ j : J, j.val < i → Disjoint T (B j)) (hi : i ≤ r-1) : T ⊆ R i := by
    induction i with
    | zero => exact subset_univ _
    | succ i ih =>
      have sub := ih (fun j hj => out j (by omega)) (by omega)
      rw [step]
      intro v hv
      exact mem_sdiff.mpr ⟨sub hv, disjoint_left.mp
        (out ⟨i, hi⟩ (by simp)) hv⟩
  have maps (j : J) (T : Finset V) (out : ∀ k, k ≤ j → Disjoint T (B k))
      (ft : free T) :
      ∃ f : T → V, Function.Injective f ∧ ∀ z, f z ∈ B j ∧ c s(z.val,f z) = 0 := by
    have sub := untouched T j.val (fun k hk => out k (le_of_lt hk)) j.isLt.le
    exact hall_match k V c (R j.val) (B j) (inside _) (freeB j) (big _) T sub
      (out j le_rfl) ft
  have thin (j : J) (x : V) (hx : x ∈ B j) (W : Finset V)
      (out : ∀ k, k ≤ j → Disjoint W (B k))
      (only : ∀ v ∈ W, ∀ u ∈ B j, c s(v,u) = 0 → u = x) : W.card+2 ≤ r+1 := by
    apply private_bound c (r+1) (fun T ht => (good_iff _ _).mp g 0 T (by simpa using ht)) W (B j) x hx (out j le_rfl) only
    exact fun T sub => maps j T (fun k hk => (out k hk).mono_left sub)

  refine ⟨B,fun j => ⟨freeB j,lt_of_not_ge fun ge => bad (stable_of_large (freeB j) ge)⟩,
    sep,sizes,thin,?_⟩
  intro T st out
  exact assemble (c:=c) B sep T (fun j => maps j T (fun i _ => out i) st)
end Exchange

/- Maximising colour zero is legitimate on the counterexample side.
A further edge of that colour would destroy a stable set, never create one. -/
private def Saturated {V : Type} {k : ℕ} (r : ℕ) (c : Paint V (k+1)) : Prop :=
  ∀ x y, x ≠ y → c s(x,y) ≠ 0 →
    ∃ T : Finset V, T.card = r-1 ∧ Mono c 0 T ∧ x ∉ T ∧ y ∉ T ∧
      ∀ z ∈ T, c s(x,z) = 0 ∧ c s(y,z) = 0

private theorem saturate {V : Type} [Fintype V] {k r l : ℕ} {b : Fin k → ℕ}
    {d : Paint V (k+1)} (gd : Good (Fin.cons (r+1) b) d) (bad : ¬ HasStable d l) :
    ∃ c : Paint V (k+1), Good (Fin.cons (r+1) b) c ∧ ¬ HasStable c l ∧ Saturated r c := by
  classical
  let a : Fin (k+1) → ℕ := Fin.cons (r+1) b
  let P := univ.filter (fun c : Paint V (k+1) => Good a c ∧ ¬ HasStable c l)
  let E (c : Paint V (k+1)) := univ.filter (fun e => c e = 0)
  have mem : d ∈ P := mem_filter.mpr ⟨mem_univ _,gd,bad⟩
  obtain ⟨c,hc,maximal⟩ := exists_max_image P (fun c => (E c).card) ⟨d,mem⟩
  obtain ⟨g,hn⟩ := (mem_filter.mp hc).2
  refine ⟨c,g,hn,?_⟩
  intro x y ne xy
  let f (e : Sym2 V) : Fin (k+1) := if e = s(x,y) then 0 else c e
  have plus (e) (he : c e = 0) : f e = 0 := by simp [f,he]
  have invalid : ¬ Good a f := by
    intro good
    have no : ¬ HasStable f l := by
      rintro ⟨S,sz,st⟩
      exact hn ⟨S,sz,fun u hu v hv diff e => st _ hu _ hv diff (plus _ e)⟩
    have sub : E c ⊂ E f := by
      constructor
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _,plus _ (mem_filter.mp he).2⟩
      · intro rev
        have hit : s(x,y) ∈ E f := by simp [E,f]
        exact xy (mem_filter.mp (rev hit)).2
    exact (card_lt_card sub).not_ge (maximal f (mem_filter.mpr ⟨mem_univ _,good,no⟩))
  rw [good_iff] at invalid
  push Not at invalid
  obtain ⟨i,U,sz,mono⟩ := invalid
  have hit : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ s(u,v) = s(x,y) := by
    by_contra! no
    apply (good_iff _ _).mp g i U sz
    intro u hu v hv diff
    simpa only [f,if_neg (no u hu v hv diff)] using mono _ hu _ hv diff
  obtain ⟨u,hu,v,hv,_,e⟩ := hit
  have both : x ∈ U ∧ y ∈ U := by
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv⟩
    · exact ⟨hv,hu⟩
  have zero : i = 0 := (mono x both.1 y both.2 ne).symm.trans (if_pos rfl)
  subst i
  let T := (U.erase x).erase y
  have away (z) (hz : z ∈ T) : z ≠ y ∧ z ≠ x ∧ z ∈ U := by
    simpa only [T,mem_erase] using hz
  have edge (w) (hw : w ∈ U) (z) (hz : z ∈ T) (diff : w ≠ z) : c s(w,z) = 0 := by
    have out : s(w,z) ≠ s(x,y) := by
      rw [Ne,Sym2.eq_iff]
      have := away z hz
      tauto
    simpa only [f,if_neg out] using mono _ hw _ (away z hz).2.2 diff
  refine ⟨T,?_,fun w hw => edge w (away w hw).2.2,fun h => (away x h).2.1 rfl,
    fun h => (away y h).1 rfl,fun z hz => ⟨edge _ both.1 z hz (away z hz).2.1.symm,
      edge _ both.2 z hz (away z hz).1.symm⟩⟩
  dsimp [T]
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,both.2⟩),card_erase_of_mem both.1,sz]
  simp [a]

/- The triangle budget, now on arbitrary finite vertex sets. -/
private def Budget {k : ℕ} (b : Fin (k+1) → ℕ) :=
  let a : Fin (k+2) → ℕ := Fin.cons 3 b
  ramsey a - 2 < cap b + ∑ j : Fin (k+1), cap (Function.update a j.succ (b j-1))

private theorem budget_lt {k : ℕ} {b : Fin (k+1) → ℕ} (hb : ∀ j, 2 ≤ b j)
    {V : Type} [Fintype V] [DecidableEq V] {c : Paint V (k+2)}
    (sz : Fintype.card V = limit b 2) (g : Good (Fin.cons 3 b) c)
    (bad : ¬ HasStable c (cap b)) : Budget b := by
  let a : Fin (k+2) → ℕ := Fin.cons 3 b
  have ha : ∀ i, 2 ≤ a i := Fin.cases (by simp [a]) (fun j => by simpa [a] using hb j)
  have pos : 0 < Fintype.card V := by rw [sz]; exact cap_pos ha
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  let star (i : Fin (k+2)) := (univ.erase v).filter (fun x => c s(v,x) = i)
  have part : ramsey a - 2 = ∑ i, (star i).card := by
    have h := card_eq_sum_card_fiberwise (s := univ.erase v) (t := univ) (f := fun x => c s(v,x))
      (by simp [Set.MapsTo])
    change Fintype.card V = ramsey a - 1 at sz
    simpa [star, card_erase_of_mem (mem_univ v), sz, Nat.sub_sub] using h
  have red : (star 0).card < cap b := by
    apply lt_of_not_ge
    intro ge
    refine bad (stable_of_large (S:=star 0) ?_ ge)
    intro x hx y hy ne e
    have vx := (ne_of_mem_erase (mem_filter.mp hx).1).symm
    have vy := (ne_of_mem_erase (mem_filter.mp hy).1).symm
    have h := g 0 {v,x,y} (add_vertex c (by
      intro u hu w hw diff
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      all_goals first | exact (diff rfl).elim | exact e | rw [Sym2.eq_swap]; exact e) (by
      intro u hu
      have sub : ({x,y} : Finset V) ⊆ star 0 := insert_subset hx (singleton_subset_iff.mpr hy)
      exact (mem_filter.mp (sub hu)).2))
    simp [ne,vx,vy] at h
  change ramsey a - 2 < cap b + ∑ j : Fin (k+1), cap (Function.update a j.succ (b j-1))
  rw [part, Fin.sum_univ_succ]
  apply Nat.add_lt_add_of_lt_of_le red
  apply sum_le_sum
  intro j _
  unfold cap
  suffices lt : (star j.succ).card < ramsey (Function.update a j.succ (b j - 1)) by omega
  by_contra! enough
  obtain ⟨i,T,sub,count,mono⟩ := arrow_in_set (by omega) _ c _ enough
  by_cases eq : i = j.succ
  · subst i
    have out : v ∉ T := fun h => (ne_of_mem_erase (mem_filter.mp (sub h)).1) rfl
    have h := g j.succ (insert v T) (add_vertex c mono (fun _ hx => (mem_filter.mp (sub hx)).2))
    rw [card_insert_of_notMem out,count,Function.update_self,Fin.cons_succ] at h
    have := hb j
    omega
  · exact (g i T mono).ne (count.trans (Function.update_of_ne eq _ _))

/- Structural conditions used in both residual problems. No recursive
appeal to the desired statement is included among these conditions. -/
private def Rigid {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (b : Fin (k+1) → ℕ) (r : ℕ) (c : Paint V (k+2)) : Prop :=
  let a : Fin (k+2) → ℕ := Fin.cons (r+1) b
  JoinPrime c ∧ ¬ CoverTest b r c ∧ Saturated r c ∧ Replacement a c ∧
  (∀ f : V → Fin (k+2), ∃ (i : Fin (k+2)) (T : Finset V), T.card = a i - 1 ∧ (∀ v ∈ T, f v = i) ∧ Mono c i T) ∧
  (∀ i v, ∃ T : Finset V, v ∈ T ∧ T.card = a i - 1 ∧ Mono c i T) ∧
  (∀ A S : Finset V, Mono c 0 A → Disjoint A S → (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) →
    S.card < two (r+1-A.card) (cap b)) ∧
  (∀ A S : Finset V, A.card + 2 = r+1 → Mono c 0 A → Disjoint A S →
    (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < cap b) ∧
  Layers c r (cap b) ∧
  (∀ j, 0 < j → j < r → ∀ B : Fin j → Finset V, (∀ i, Stable c (B i)) →
    ∀ R : Finset V, (∀ v, (∀ i, v ∉ B i) → v ∈ R) → limit b (r-j) < R.card)

private theorem rigid_of_minimal {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    {b : Fin (k+1) → ℕ} {c : Paint V (k+2)} (hb : ∀ j, 2 ≤ b j) (hr : 0 < r)
    (sz : Fintype.card V = limit b r) (g : Good (Fin.cons (r+1) b) c)
    (bad : ¬ HasStable c (cap b)) (sat : Saturated r c) (strict : StrictRanks b r c) :
    Rigid b r c := by
  let a : Fin (k+2) → ℕ := Fin.cons (r+1) b
  have ha : ∀ i, 2 ≤ a i := Fin.cases (by simp [a]; omega) (fun j => by simpa [a] using hb j)
  have hp (j) : 0 < b j := by have := hb j; omega
  have avoids := (good_iff a c).mp g
  refine ⟨prime_of_strict hb sz g strict,fun test => bad (cover_suffices hp g sz test),
    sat,multicolour_deletion g sz,partition_obstruction (by omega) a ha sz c avoids,
    rooted_cliques (by omega) a ha sz c avoids,common_limit g bad,?_,greedy g bad,?_⟩
  · intro A S card ma dj cross
    apply lt_of_not_ge
    intro enough
    refine bad (stable_of_large (S:=S) ?_ enough)
    intro x hx y hy ne red
    have pair : Mono c 0 {x,y} := by
      intro u hu w hw diff
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      all_goals first | exact (diff rfl).elim | exact red | rw [Sym2.eq_swap]; exact red
    have sub : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    have u := g 0 _ (red_union ma pair (fun v hv z hz => cross v hv z (sub hz)))
    rw [card_union_of_disjoint (dj.mono_right sub),card_pair ne,Fin.cons_zero] at u
    omega
  · exact fun j pos lt B h R cov => (peeling hp sz g lt.le B h R cov).2 strict pos lt

/-- The only triangle case left has at least two active tail colours.
All zero-edges that could be added have been added. The task is to
attain the one-block capacity on an induced subgraph of rank one. -/
def H1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (b : Fin (k+1) → ℕ), (∀ j, 3 ≤ b j) →
    (k ≠ 1 ∨ ∃ j, b j ≠ 3) → Budget b → ParityRoom (limit b 2) (cap b) → limit b 2 < two 3 (cap b) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → Fin (k+2)),
      Fintype.card V = limit b 2 → Good (Fin.cons 3 b) c → Rigid b 2 c →
      ∃ A : Finset V, RankLE c A 1 ∧ limit b 1 ≤ A.card

/-- For larger red clique numbers any smaller positive rank suffices.
A tight induced subgraph need not be a side of a join. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (k : ℕ), 1 ≤ k → ∀ (b : Fin (k+1) → ℕ), (∀ j, 3 ≤ b j) →
    (r ≠ 3 ∨ k ≠ 1 ∨ ∃ j, b j ≠ 3) → limit b r < two (r+1) (cap b) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → Fin (k+2)),
      Fintype.card V = limit b r → Good (Fin.cons (r+1) b) c → Rigid b r c →
      ∃ s, 0 < s ∧ s < r ∧ ∃ A : Finset V, RankLE c A s ∧ limit b s ≤ A.card

theorem single_tail (r : ℕ) (b : Fin 1 → ℕ) (hb : ∀ j, 2 ≤ b j)
    (hr : 0 < r) : Claim b r := by
  intro V _ _ c sz g
  let a : Fin 2 → ℕ := Fin.cons (r+1) b
  have ha : ∀ i, 2 ≤ a i := Fin.cases (by simp [a]; omega) (fun j => by simpa [a] using hb j)
  have pos : 0 < Fintype.card V := by rw [sz]; exact cap_pos ha
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨T,_,size,mono⟩ := rooted_cliques (by decide) a ha sz c ((good_iff a c).mp g)
    (0 : Fin 1).succ v
  refine ⟨T,?_,?_⟩
  · rw [cap,ramsey_one]
    exact size
  · intro x hx y hy ne
    rw [mono x hx y hy ne]
    exact Fin.succ_ne_zero _

theorem reduce (h1 : H1) (h2 : H2) (r k : ℕ) (b : Fin (k+1) → ℕ)
    (hb : ∀ j, 2 ≤ b j) (hr : 0 < r) : Claim b r := by
  classical
  induction hn : k+r using Nat.strong_induction_on generalizing k r with
  | h n ih =>
    by_cases zk : k = 0
    · subst k
      exact single_tail r b hb hr
    by_cases low : r = 1
    · subst r
      intro V _ _ c sz g
      apply stable_of_large (S:=univ)
      · exact fun _ _ _ _ ne => no_edge_two g (by simp) ne
      · rw [card_univ,sz]
        exact base_capacity (fun i => by have := hb i; omega)
    by_cases drop : ∃ i, b i = 2
    · obtain ⟨i,hi⟩ := drop
      cases k with
      | zero => contradiction
      | succ k =>
        exact drop_tail hb hr hi (ih (k+r) (by omega) r k _ (fun j => hb _) hr rfl)
    have active (j) : 3 ≤ b j := by
      have : b j ≠ 2 := fun e => drop ⟨j,e⟩
      have := hb j
      omega
    intro V inst dec d sz gd
    by_contra bad
    have rest : (r ≠ 2 ∧ r ≠ 3) ∨ k ≠ 1 ∨ ∃ j, b j ≠ 3 := by
      by_contra! equal
      obtain ⟨v,rfl,all⟩ := equal
      have eq : b = ![3,3] := by funext i; rw [all]; fin_cases i <;> rfl
      subst b
      exact bad (triangle_tail (by omega) d sz gd)
    obtain ⟨c,g,no,sat⟩ := saturate gd bad
    have strict := strict_ranks g no (fun s pos lt => ih (k+s) (by omega) s k b hb pos rfl)
    have rigid := rigid_of_minimal hb hr sz g no sat strict
    have lt : limit b r < two (r+1) (cap b) :=
      lt_of_not_ge fun le => no (two_suffices g (le.trans sz.ge))
    by_cases tri : r = 2
    · subst r
      have room := parity_room g no (by
        rw [sz]
        apply cap_pos
        exact Fin.cases (by simp) (fun j => by simpa using hb j))
      rw [sz] at room
      obtain ⟨A,rank,full⟩ := h1 k (Nat.one_le_iff_ne_zero.mpr zk) b active (by tauto)
        (budget_lt hb sz g no) room lt V c sz g rigid
      exact (strict 1 (by decide) (by decide) A rank).not_ge full
    · obtain ⟨s,pos,small,A,rank,full⟩ := h2 r (by clear rest; omega) k (Nat.one_le_iff_ne_zero.mpr zk) b active
        (by tauto) lt V c sz g rigid
      exact (strict s pos small A rank).not_ge full

theorem main : H1 → H2 → type_of% @OMA.S_mo_407089.main := by
  intro h1 h2 m a ha c hc
  let b := fun j : Fin (m+1) => a j.succ
  let r := a 0 - 1
  have h0 := ha 0
  have params : Fin.cons (r+1) b = a := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    simp [r]; omega
  exact reduce h1 h2 r m b (fun j => ha j.succ) (by dsimp [r]; omega) _ c
    (by simp [limit,params,cap]) (by rw [params]; exact (good_iff a c).2 hc)


end OMA.R_mo_407089_R3
