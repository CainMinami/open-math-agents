import OMAStatements.S_mo_371353_c2

open Finset OMA.S_mo_371353_c2

namespace ArrangementProof

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
  {W : Fin k → Submodule F (Space F n)}

omit [Fintype F] [DecidableEq F] in
/-- Translate a set of points whose differences lie in the already selected
subspaces to a private point of an unselected row. Only the remaining rows
can meet this translate. Each fibre adds one new constraint on differences. -/
private theorem bound (h : Cover W) (s : Finset (Fin k)) :
    ∀ D : Finset (Space F n),
    (∀ x ∈ D, ∀ y ∈ D, ∀ i ∉ s, x - y ∈ W i) → D.card ≤ s.card.factorial := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro D hd
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp only [card_empty, Nat.factorial_zero]
      exact card_le_one.mpr fun x hx y hy =>
        sub_eq_zero.mp (h.2.2.2 _ fun j => hd x hx y hy j (notMem_empty _))
    obtain ⟨a, _, ha⟩ := h.2.2.1 i
    rcases D.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    choose f hf using fun x : Space F n => h.2.1 (a + (x - b))
    have maps : ∀ x ∈ D, f x ∈ s := by
      intro x hx
      by_contra hn
      exact ha (f x) (by rintro e; exact hn (e.symm ▸ hi)) (by
        simpa using (W (f x)).sub_mem (hf x) (hd x hx b hb _ hn))
    by_contra! bad
    rw [show s.card.factorial = s.card * (s.card - 1).factorial by
      have hp := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
      have eq := Nat.factorial_succ (s.card - 1)
      rw [Nat.sub_add_cancel hp] at eq
      exact eq] at bad
    obtain ⟨j, hj, big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps bad
    rw [← card_erase_of_mem hj] at big
    apply big.not_ge
    apply ih _ (erase_ssubset hj)
    intro x hx y hy l hl
    obtain ⟨hx', ex⟩ := mem_filter.mp hx
    obtain ⟨hy', ey⟩ := mem_filter.mp hy
    by_cases e : l = j
    · subst l
      have h1 := hf x
      have h2 := hf y
      rw [ex] at h1
      rw [ey] at h2
      convert (W j).sub_mem h1 h2 using 1
      abel
    · exact hd x hx' y hy' l fun hm => hl (mem_erase.mpr ⟨e, hm⟩)

omit [DecidableEq F] in
private theorem total (h : Cover W) : Fintype.card F ^ n ≤ k.factorial := by
  simpa [Space, Fintype.card_fun] using bound h univ univ
    (fun _ _ _ _ i hi => (hi (mem_univ i)).elim)

omit [DecidableEq F] in
private theorem countRows (h : Cover W) : k ≤ Fintype.card F ^ n := by
  choose f hf hg using h.2.2.1
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact hg i j (Ne.symm hn) (he.symm ▸ hf j)
  simpa [Space, Fintype.card_fun] using Fintype.card_le_of_injective f inj

omit [Field F] in
private theorem alt (T : Fin k → Finset (Space F n)) (s : Finset (Fin k)) :
    alternating F T s = ((s.inf fun i => (T i)ᶜ).card : ℤ) :=
  (inclusion_exclusion_card_inf_compl s T).symm

private theorem classify (T : Fin k → Finset (Space F n)) :
    T ∈ arrangements F n k ↔ ∃ W : Fin k → Submodule F (Space F n),
      Cover W ∧ ∀ i x, x ∈ T i ↔ x ∈ W i := by
  rw [arrangements, mem_filter, Fintype.mem_piFinset]
  simp only [rows, mem_filter, mem_powerset, subset_univ, true_and, alt,
    Nat.cast_eq_zero, Nat.cast_pos, card_eq_zero, card_pos, card_eq_one_iff_existsUnique]
  constructor
  · rintro ⟨hr, ⟨u, hu, huniq⟩, hc, hp⟩
    let W : Fin k → Submodule F (Space F n) := fun i =>
      { carrier := ↑(T i)
        zero_mem' := (hr i).1
        add_mem' := fun {x y} hx hy => (hr i).2.2.1 x hx y hy
        smul_mem' := fun a x hx => (hr i).2.2.2 a x hx }
    have cov : ∀ x, ∃ i, x ∈ T i := by
      intro x
      by_contra! hn
      exact notMem_empty x (hc ▸ (show x ∈ univ.inf (fun i => (T i)ᶜ) from
        mem_inf.mpr fun i _ => mem_compl.mpr (hn i)))
    refine ⟨W, ⟨?_, cov, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
    · intro i he
      apply (hr i).2.1
      exact eq_univ_of_forall fun x => show x ∈ W i by rw [he]; trivial
    · intro i
      obtain ⟨x, hx⟩ := hp i
      have hnot : ∀ j, j ≠ i → x ∉ T j := fun j hj =>
        mem_compl.mp (mem_inf.mp hx j (mem_erase.mpr ⟨hj, mem_univ _⟩))
      obtain ⟨j, hj⟩ := cov x
      have e : j = i := Classical.byContradiction fun hn => hnot j hn hj
      exact ⟨x, e ▸ hj, hnot⟩
    · intro x hx
      exact (huniq x (mem_inf.mpr fun i _ => hx i)).trans
        (huniq 0 (mem_inf.mpr fun i _ => (hr i).1)).symm
  · rintro ⟨W, h, ht⟩
    refine ⟨?_, ⟨0, mem_inf.mpr fun i _ => (ht i 0).mpr (W i).zero_mem, ?_⟩, ?_, ?_⟩
    · intro i
      refine ⟨(ht i 0).mpr (W i).zero_mem, ?_, ?_, ?_⟩
      · intro he
        exact h.1 i (top_unique fun x _ => (ht i x).mp (by rw [he]; simp))
      · exact fun x hx y hy => (ht i _).mpr ((W i).add_mem ((ht i x).mp hx) ((ht i y).mp hy))
      · exact fun a x hx => (ht i _).mpr ((W i).smul_mem a ((ht i x).mp hx))
    · exact fun x hx => h.2.2.2 x fun i => (ht i x).mp (mem_inf.mp hx i (mem_univ _))
    · apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi⟩ := h.2.1 x
      exact mem_compl.mp (mem_inf.mp hx i (mem_univ _)) ((ht i x).mpr hi)
    · intro i
      obtain ⟨x, _, hx⟩ := h.2.2.1 i
      exact ⟨x, mem_inf.mpr fun j hj => mem_compl.mpr fun he =>
        hx j (mem_erase.mp hj).1 ((ht j x).mp he)⟩

private theorem existsTable :
    (arrangements F n k).Nonempty ↔ ∃ W : Fin k → Submodule F (Space F n), Cover W := by
  classical
  constructor
  · rintro ⟨T, ht⟩
    obtain ⟨W, hw, _⟩ := (classify T).mp ht
    exact ⟨W, hw⟩
  · rintro ⟨W, hw⟩
    exact ⟨fun i => univ.filter (· ∈ W i), (classify _).mpr ⟨W, hw, by simp⟩⟩

private theorem impossible :
    ¬ ∃ W : Fin 4 → Submodule (ZMod 2) (Space (ZMod 2) 4), Cover W := by
  classical
  rintro ⟨W, h⟩
  let V := Space (ZMod 2) 4
  have small (i : Fin 4) : Fintype.card (W i) ≤ 4 := by
    have lim := bound h (univ.erase i) (univ.filter (· ∈ W i)) (by
      intro x hx y hy j hj
      have e : j = i := by simpa using hj
      subst j
      exact (W i).sub_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    rw [← Fintype.card_subtype, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at lim
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at lim ⊢
    have d : Module.finrank (ZMod 2) (W i) ≤ 2 := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      exact (by decide : ¬ 2^3 ≤ (4-1).factorial) (this.trans lim)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) d
  choose f hf using h.2.1
  have big : (univ : Finset (Fin 4)).card * 3 < (univ.erase (0 : V)).card := by
    rw [card_erase_of_mem (mem_univ _)]
    simp [V, Space, ZMod.card]
  obtain ⟨i, _, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) big
  let D := (univ.erase (0 : V)).filter (fun x => f x = i)
  have sub : insert (0 : V) D ⊆ univ.filter (· ∈ W i) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact (W i).zero_mem
    · exact (mem_filter.mp hx).2 ▸ hf x
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [D]), ← Fintype.card_subtype] at le
  exact (show 4 < D.card + 1 from Nat.succ_lt_succ hi).not_ge (le.trans (small i))

private theorem twice (a : B) : a + a = 0 := by
  rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem eight : (univ : Finset B).card = 8 := by
  simp [B, Space, ZMod.card]

private theorem flip (x y : B) : x + (x + y) = y := by
  rw [← add_assoc, twice, zero_add]

private theorem cancelB {x y z : B} : x + y = z ↔ y = x + z := by
  constructor
  · rintro rfl
    exact (flip _ _).symm
  · rintro rfl
    exact flip _ _

private theorem independent {a b c : B} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (abc : a+b ≠ c) :
    [0, a, b, c, a+b, a+c, b+c, a+b+c].Nodup := by
  have z (x y : B) : x+y = 0 ↔ x = y := by rw [cancelB, add_zero, eq_comm]
  have e (x y : B) : x+y = x ↔ y = 0 := by rw [cancelB, twice]
  have f (x y : B) : x+y = y ↔ x = 0 := by rw [add_comm, e]
  have e1 : a+c ≠ b := by rw [ne_eq, cancelB]; exact fun h => abc h.symm
  have e2 : b+c ≠ a := by rw [ne_eq, cancelB, add_comm b a]; exact fun h => abc h.symm
  have e3 : a+b+c ≠ a := by rw [add_assoc, ne_eq, e, z]; exact bc
  have e4 : a+b+c ≠ b := by rw [add_comm a b, add_assoc, ne_eq, e, z]; exact ac
  have e5 : a+b+c ≠ a+c := by rw [ne_eq, add_left_inj, e]; exact hb
  have e6 : a+b+c ≠ b+c := by rw [ne_eq, add_left_inj, f]; exact ha
  have e7 : a+b ≠ b+c := by rw [add_comm b c, ne_eq, add_left_inj]; exact ac
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind [add_left_inj, add_right_inj]

set_option maxHeartbeats 800000 in
private theorem necessary (T : Fin 4 → Finset B) (ht : T ∈ arrangements (ZMod 2) 3 4) :
    Normal T := by
  obtain ⟨W, hw, htW⟩ := (classify T).mp ht
  choose p hp priv using hw.2.2.1
  have own (i j : Fin 4) (h : p i ∈ W j) : i = j :=
    Classical.byContradiction fun ne => priv i j (Ne.symm ne) h
  have inj : Function.Injective p := fun i j h => own i j (h.symm ▸ hp j)
  have pn (i) : p i ≠ 0 := by
    intro e
    obtain ⟨j, hj⟩ := exists_ne i
    exact priv i j hj (by rw [e]; exact (W j).zero_mem)
  let S := (insert (0 : B) (univ.image p))ᶜ
  have sm (x) : x ∈ S ↔ x ≠ 0 ∧ ∀ i, p i ≠ x := by simp [S]
  have sc : S.card = 3 := by
    have hh : (0 : B) ∉ univ.image p := by simp [pn]
    rw [show S = _ from rfl, card_compl, card_insert_of_notMem hh, card_image_of_injective _ inj,
      ← card_univ, eight, card_univ, Fintype.card_fin]
  have step (x) (hx : x ∈ S) (i) (hi : x ∈ W i) :
      ∃ y ∈ S, x ≠ y ∧ p i = x+y ∧ y ∈ W i := by
    have h := (sm x).mp hx
    have hy := (W i).add_mem hi (hp i)
    refine ⟨x+p i, (sm _).mpr ⟨?_, ?_⟩, ?_, (flip x _).symm, hy⟩
    · rw [ne_eq, cancelB, add_zero]
      exact h.2 i
    · intro j e
      have eji := own j i (e.symm ▸ hy)
      subst j
      exact h.1 (add_right_cancel (e.symm.trans (zero_add _).symm))
    · intro e
      exact pn i (add_left_cancel (e.symm.trans (add_zero _).symm))
  have start : ∃ a b c : B, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a,b,c} ∧
      ∃ i j, p i = a+b ∧ p j = a+c ∧ a ∈ W i ∧ b ∈ W i ∧ a ∈ W j ∧ c ∈ W j := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨i, hi⟩ := hw.2.1 x
    obtain ⟨y, hy, xy, pi, yi⟩ := step x hx i hi
    have hy' := mem_erase.mpr ⟨Ne.symm xy, hy⟩
    obtain ⟨c, he⟩ := card_eq_one.mp (show ((S.erase x).erase y).card = 1 by
      rw [card_erase_of_mem hy', card_erase_of_mem hx, sc])
    have seq : S = {x,y,c} := by rw [← he, insert_erase hy', insert_erase hx]
    have cm : c ∈ (S.erase x).erase y := by rw [he]; simp
    obtain ⟨cy, cm⟩ := mem_erase.mp cm
    obtain ⟨cx, hc⟩ := mem_erase.mp cm
    obtain ⟨j, hj⟩ := hw.2.1 c
    obtain ⟨d, hd, cd, pj, dj⟩ := step c hc j hj
    rw [seq, mem_insert, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | e
    · exact ⟨_, _, _, xy, cx.symm, cy.symm, seq, i, j, pi, pj.trans (add_comm ..), hi, yi, dj, hj⟩
    · exact ⟨_, _, _, xy.symm, cy.symm, cx.symm, seq.trans (insert_comm ..), i, j,
        pi.trans (add_comm ..), pj.trans (add_comm ..), yi, hi, dj, hj⟩
    · exact (cd e.symm).elim
  obtain ⟨a,b,c,ab,ac,bc,seq,i,j,pi,pj,ai,bi,aj,cj⟩ := start
  have ms (x) : x ∈ S ↔ x = a ∨ x = b ∨ x = c := by simp [seq]
  have sa := (ms a).mpr (.inl rfl)
  have sb := (ms b).mpr (.inr (.inl rfl))
  have sc' := (ms c).mpr (.inr (.inr rfl))
  have nd := independent ((sm _).mp sa).1 ((sm _).mp sb).1 ((sm _).mp sc').1
    ab ac bc (by rw [← pi]; exact ((sm _).mp sc').2 i)
  have outside (x : B) (h : 0 ≠ x) (u : a ≠ x) (v : b ≠ x) (w : c ≠ x) :
      ∃ r, p r = x := by
    by_contra! hn
    rcases (ms x).mp ((sm x).mpr ⟨h.symm, hn⟩) with e|e|e
    · exact u e.symm
    · exact v e.symm
    · exact w e.symm
  have ns := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at ns
  obtain ⟨l, pl⟩ := outside (b+c) ns.1.2.2.2.2.2.1 ns.2.1.2.2.2.2.1 ns.2.2.1.2.2.2.1 ns.2.2.2.1.2.2.1
  obtain ⟨m, pm⟩ := outside (a+b+c) ns.1.2.2.2.2.2.2.1 ns.2.1.2.2.2.2.2.1 ns.2.2.1.2.2.2.2.1 ns.2.2.2.1.2.2.2.1
  have distinct : [i,j,l,m].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind only
  have base (r) (x : B) : x ∈ T r ↔
      x = 0 ∨ x = p r ∨ (x ∈ S ∧ x ∈ W r) := by
    rw [htW]
    constructor
    · intro hx
      by_cases hz : x = 0
      · exact .inl hz
      by_cases hh : x = p r
      · exact .inr (.inl hh)
      refine .inr (.inr ⟨(sm x).mpr ⟨hz, ?_⟩, hx⟩)
      intro t e
      have er := own t r (e.symm ▸ hx)
      exact hh (er ▸ e.symm)
    · rintro (rfl | rfl | h)
      · exact (W r).zero_mem
      · exact hp r
      · exact h.2
  have aa (r) (ha : a ∈ W r) : r = i ∨ r = j := by
    obtain ⟨y, hy, ne, eq, _⟩ := step a sa r ha
    rcases (ms y).mp hy with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact .inl (inj (eq.trans pi.symm))
    · exact .inr (inj (eq.trans pj.symm))
  have bb (r) (hb : b ∈ W r) : r = i ∨ r = l := by
    obtain ⟨y, hy, ne, eq, _⟩ := step b sb r hb
    rcases (ms y).mp hy with rfl|rfl|rfl
    · exact .inl (inj (eq.trans ((add_comm ..).trans pi.symm)))
    · exact (ne rfl).elim
    · exact .inr (inj (eq.trans pl.symm))
  have cc (r) (hc : c ∈ W r) : r = j ∨ r = l := by
    obtain ⟨y, hy, ne, eq, _⟩ := step c sc' r hc
    rcases (ms y).mp hy with rfl|rfl|rfl
    · exact .inl (inj (eq.trans ((add_comm ..).trans pj.symm)))
    · exact .inr (inj (eq.trans ((add_comm ..).trans pl.symm)))
    · exact (ne rfl).elim
  have eqL : b ∈ W l ↔ c ∈ W l := by
    have hl : b+c ∈ W l := pl ▸ hp l
    constructor
    · intro hb
      simpa [flip] using (W l).add_mem hb hl
    · intro hc
      rw [add_comm] at hl
      simpa [flip] using (W l).add_mem hc hl
  refine ⟨a,b,c,i,j,l,m,nd,distinct,?_,?_,?_,?_⟩
  all_goals
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at distinct
  · ext x
    rw [base, ms, pi]
    simp only [mem_insert, mem_singleton]
    grind only
  · ext x
    rw [base, ms, pj]
    simp only [mem_insert, mem_singleton]
    grind only
  · by_cases bl : b ∈ W l
    · left
      ext x
      rw [base, ms, pl]
      simp only [mem_insert, mem_singleton]
      grind only
    · right
      ext x
      rw [base, ms, pl]
      simp only [mem_insert, mem_singleton]
      grind only
  · ext x
    rw [base, ms, pm]
    simp only [mem_insert, mem_singleton]
    grind only

private theorem makeRow (s : Finset (Space F n)) (hz : 0 ∈ s) (hs : s ≠ univ)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) (hm : ∀ t : F, ∀ x ∈ s, t • x ∈ s) :
    s ∈ rows F n := by
  simp only [rows, mem_filter, mem_powerset, subset_univ, true_and]
  exact ⟨hz, hs, ha, hm⟩

private theorem binaryRow (s : Finset B) (hz : 0 ∈ s) (hs : s.card ≤ 4)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) : s ∈ rows (ZMod 2) 3 := by
  refine makeRow s hz ?_ ha ?_
  · rintro rfl
    rw [eight] at hs
    omega
  · intro t x hx
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) t with rfl|rfl
    · simpa using hz
    · simpa using hx

private theorem line (a : B) : ({0,a} : Finset B) ∈ rows (ZMod 2) 3 := by
  apply binaryRow _ (by simp)
  · exact (card_insert_le ..).trans (by simp)
  · simp [twice]

private theorem plane (a b : B) : ({0,a,b,a+b} : Finset B) ∈ rows (ZMod 2) 3 := by
  apply binaryRow _ (by simp)
  · have h1 := card_insert_le (0 : B) {a,b,a+b}
    have h2 := card_insert_le a {b,a+b}
    have h3 := card_insert_le b {a+b}
    rw [card_singleton] at h3
    omega
  · have e : b + (a+b) = a := by rw [add_comm a b, flip]
    have f : a+b+b = a := by rw [add_assoc, twice, add_zero]
    have g : a+b+a = b := by rw [add_comm, flip]
    simp [twice, flip, e, f, g, add_comm b a]

private theorem exhaust {α : Type} [Fintype α] [DecidableEq α] {L : List α}
    (h : L.Nodup) (hc : L.length = Fintype.card α) (x : α) : x ∈ L := by
  rw [← List.mem_toFinset, eq_univ_of_card _ ((List.toFinset_card_of_nodup h).trans hc)]
  exact mem_univ _

set_option maxHeartbeats 800000 in
private theorem sufficient (T : Fin 4 → Finset B) (h : Normal T) :
    T ∈ arrangements (ZMod 2) 3 4 := by
  obtain ⟨a,b,c,i,j,l,m,nd,ni,ti,tj,tl,tm⟩ := h
  have idx := exhaust ni (by simp)
  have pts := exhaust nd (by rw [← card_univ, eight]; rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at idx pts
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or] at nd ni
  rw [arrangements, mem_filter, Fintype.mem_piFinset]
  simp only [alt, Nat.cast_eq_zero, Nat.cast_pos, card_eq_zero, card_pos, card_eq_one_iff_existsUnique]
  refine ⟨?_, ⟨0, ?_, ?_⟩, ?_, ?_⟩
  · intro r
    rcases idx r with rfl|rfl|rfl|rfl
    · rw [ti]; exact plane _ _
    · rw [tj]; exact plane _ _
    · rcases tl with e|e <;> rw [e]
      · exact plane _ _
      · exact line _
    · rw [tm]; exact line _
  · apply mem_inf.mpr
    intro r _
    rcases idx r with rfl|rfl|rfl|rfl <;> rcases tl with e|e <;> simp [ti,tj,e,tm]
  · intro x hx
    have h1 := mem_inf.mp hx i (mem_univ _)
    have h2 := mem_inf.mp hx m (mem_univ _)
    simp only [ti, tm, mem_insert, mem_singleton] at h1 h2
    grind only
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hin (r) := mem_compl.mp (mem_inf.mp hx r (mem_univ _))
    have hh := pts x
    have h1 := hin i
    have h2 := hin j
    have h3 := hin l
    have h4 := hin m
    rcases tl with e|e <;>
      simp only [ti,tj,e,tm,mem_insert,mem_singleton] at h1 h2 h3 h4 <;> grind only
  · intro r
    rcases idx r with rfl|rfl|rfl|rfl
    refine ⟨a+b, ?_⟩
    rotate_left
    refine ⟨a+c, ?_⟩
    rotate_left
    refine ⟨b+c, ?_⟩
    rotate_left
    refine ⟨a+b+c, ?_⟩
    all_goals
      apply mem_inf.mpr
      intro s hs
      have ne := (mem_erase.mp hs).1
      apply mem_compl.mpr
      rcases idx s with rfl|rfl|rfl|rfl <;> rcases tl with e|e <;>
        simp only [ti,tj,e,tm,mem_insert,mem_singleton] <;> grind only

end ArrangementProof

open ArrangementProof

theorem OMA.solution : type_of% @OMA.S_mo_371353_c2.main := by
  intro F _ _ _
  refine ⟨fun _ _ => classify, ?_, ?_, fun _ _ _ => total, impossible,
    fun T => ⟨necessary T, sufficient T⟩⟩
  · intro n k
    rw [sizes, mem_filter, mem_range, Nat.lt_succ_iff, existsTable]
    exact and_iff_right_of_imp fun ⟨_, h⟩ => countRows h
  · intro k n
    rw [dimensions, mem_filter, mem_range, Nat.lt_succ_iff, existsTable]
    exact and_iff_right_of_imp fun ⟨_, h⟩ => Nat.le_log_of_pow_le Fintype.one_lt_card (total h)
