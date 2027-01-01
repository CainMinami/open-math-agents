import OMAStatements.S_mo_470376

-- Reduction mo-470376.R2 of Connection properties of a single stone on an infinite Hex board
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_470376_R2

/-!
A local test for extending a template by one row.

A veto is an opening that lies in every finite Black-first winning
carrier. The lemma assemble shows that failure with White to move
produces such an opening as soon as a Black-first carrier exists.
There is no common size bound in that argument. One reference carrier
and one alternative per cell of that carrier suffice.

The theorem necessary filters possible vetoes at height n+1.
* The opening must come from two consecutive cells in the given
  lower support with its seed included. This works for every choice
  of that support, even one using cells above the old stone.
* The two direct moves must be blocked. Unless a seed is itself
  occupied, the opening must belong to a pair hitting all the
  Black-first carriers from that seed (pin).
* Three bridge moves must also fail (cut). Both cells of a bridge
  are reserved for the reply to an intrusion.
* After any first Black key, a single legal second White move has
  to stop all five ways of continuing through a lower seed (shut).
  This uses the possibility of playing the key before the seed.

H1 asks for at most one veto per row among these candidates. Reflection
then puts every veto on the axis. H2 tests only those axial openings,
using one Black key and finitely many exceptional second intrusions.
The theorem tests_necessary verifies the converse as well.

The base through row four uses two separated bridge continuations and
the third-row ziggurat. The finite unions can overlap in the general
argument.
-/

open OMA.S_mo_470376

/- A White move outside the smaller board can be treated as any White
   move in it. The shadow board may therefore shrink faster.
   Adapted from @ordinarybob, reductions/mo-470376.R1.lean, extend_game. -/
private theorem enlarge {s : Cell} {n : ℕ} {E A B : List Cell} {turn : Bool}
    (hE : E.Nodup) (hsub : E ⊆ A) (m : ℕ) (hn : n ≤ m) :
    blackWins s n E B turn = true → blackWins s m A B turn = true := by
  induction n generalizing m E A B turn with
  | zero =>
    intro h
    change connected B s = true at h
    cases m <;> simp [blackWins,h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := by omega
      by_cases hconn : connected B s = true
      · simp [blackWins,hconn]
      by_cases hnil : E = []
      · simp [blackWins,hconn,hnil]
      have hA : A ≠ [] := by
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E hnil
        intro he
        simpa [he] using hsub hx
      have erases (x y : Cell) (hxy : x = y ∨ y ∉ E) :
          E.erase x ⊆ A.erase y := by
        intro c hc
        have hcE : c ∈ E := List.mem_of_mem_erase hc
        have hne : c ≠ y := by
          rintro rfl
          rcases hxy with rfl | hn'
          · exact hE.not_mem_erase hc
          · exact hn' hcE
        simpa [List.mem_erase_of_ne hne] using hsub hcE
      cases turn with
      | false =>
        simp only [blackWins,hconn,hnil,hA,Bool.false_eq_true,if_false,List.any_eq_true]
        rintro ⟨x,hx,hw⟩
        exact ⟨x,hsub hx,ih (B := x::B) (turn := true) (hE.erase x) (erases x x (.inl rfl)) m hnm hw⟩
      | true =>
        simp only [blackWins,hconn,hnil,hA,Bool.false_eq_true,if_false,if_true,List.all_eq_true]
        intro hw y hy
        by_cases hyE : y ∈ E
        · exact ih (hE.erase y) (erases y y (.inl rfl)) m hnm (hw y hyE)
        · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E hnil
          exact ih (hE.erase x) (erases x y (.inr hyE)) m hnm (hw x hx)

private theorem force_mono {s : Cell} {B : List Cell} {U V : Set Cell} {t : Bool}
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B t = true)) (hs : U ⊆ V) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ V) ∧
        blackWins s L.length L B t = true) := by
  obtain ⟨E,hn,hu,hw⟩ := h
  exact ⟨E,hn,fun x hx => hs (hu x hx),hw⟩

/-- It is enough to avoid each single opening. Only finitely many
    exceptional replies are needed, even when U is infinite. -/
private theorem assemble {s : Cell} {B : List Cell} {U : Set Cell}
    (h0 : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B false = true))
    (h : ∀ x ∈ U, (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L B false = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true) := by
  classical
  obtain ⟨E,hn,hu,hw⟩ := h0
  by_cases hc : connected B s = true
  · exact ⟨[], by simp, by simp, hc⟩
  have hne : E ≠ [] := by
    rintro rfl
    exact hc hw
  have aux (T : List Cell) (ht : T ⊆ E) :
      ∃ F : List Cell, (∀ z ∈ F, z ∈ U) ∧ ∀ x ∈ T,
        ∃ G : List Cell, G.Nodup ∧ G ⊆ F ∧ x ∉ G ∧ blackWins s G.length G B false = true := by
    induction T with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons x T ih =>
      obtain ⟨F,hF,hFT⟩ := ih (fun _ hy => ht (List.mem_cons_of_mem _ hy))
      obtain ⟨G,hG,hGU,hW⟩ := h x (hu _ (ht (by simp)))
      refine ⟨G ++ F, ?_, ?_⟩
      · intro z hz
        exact (List.mem_append.mp hz).elim (fun hz => (hGU z hz).1) (hF z)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨G,hG,fun _ ha => List.mem_append.mpr (.inl ha),
            fun hx => (hGU _ hx).2 rfl,hW⟩
        obtain ⟨R,hR,hrf,hyR,hr⟩ := hFT y hy
        exact ⟨R,hR,fun _ ha => List.mem_append.mpr (.inr (hrf ha)),hyR,hr⟩
  obtain ⟨F,hf,hresp⟩ := aux E (by simp)
  let A := (E ++ F).dedup
  have mem (a : Cell) : a ∈ A ↔ a ∈ E ∨ a ∈ F := by simp [A]
  have hA : A ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E hne
    have := (mem x).mpr (.inl hx)
    intro e
    simp [e] at this
  refine ⟨A, List.nodup_dedup _, fun a ha => ((mem a).mp ha).elim (hu a) (hf a), ?_⟩
  rw [show A.length = (A.length - 1) + 1 by have := List.length_pos_iff.mpr hA; omega]
  simp only [blackWins,hc,hA,Bool.false_eq_true,if_false,if_true,List.all_eq_true]
  intro x hx
  have useBoard (G : List Cell) (hg : G.Nodup) (hs : G ⊆ A) (hxg : x ∉ G)
      (hwg : blackWins s G.length G B false = true) :
      blackWins s (A.length-1) (A.erase x) B false = true := by
    have hs' : G ⊆ A.erase x := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact hxg hy
      simpa [List.mem_erase_of_ne hne] using hs hy
    apply enlarge hg hs' _ _ hwg
    simpa [List.length_erase_of_mem hx] using (List.subperm_of_subset hg hs').length_le
  by_cases hxE : x ∈ E
  · obtain ⟨G,hg,hs,hxg,hgw⟩ := hresp x hxE
    exact useBoard G hg (fun _ ha => (mem _).mpr (.inr (hs ha))) hxg hgw
  exact useBoard E hn (fun _ ha => (mem _).mpr (.inl ha)) hxE hw

/- Characterize connection without tracking the order or multiplicity of
   the black stones. A closed region containing the seed must hit row 1. -/
private lemma grow_mem {x : Cell} {B L : List Cell} :
    x ∈ grow B L ↔ x ∈ L ∨ (x ∈ B ∧ ∃ y ∈ L, adj x y = true) := by
  by_cases hx : x ∈ L <;> simp [grow, hx, List.any_eq_true]

private lemma surrounded (B : List Cell) (s : Cell) :
    connected B s = true ↔
      ∀ P : Cell → Prop, P s → (∀ x ∈ B, ∀ y, P y → adj x y = true → P x) →
        ∃ z, P z ∧ z.1 = 1 := by
  classical
  let R (k : ℕ) := (grow B)^[k] [s]
  have step (k : ℕ) (x : Cell) :
      x ∈ R (k+1) ↔ x ∈ R k ∨ (x ∈ B ∧ ∃ y ∈ R k, adj x y = true) := by
    rw [show R (k+1) = grow B (R k) from Function.iterate_succ_apply' _ _ _]
    exact grow_mem
  unfold connected
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,he⟩ P hs hp
    have sub (k : ℕ) (x : Cell) (hx : x ∈ R k) : P x := by
      induction k generalizing x with
      | zero => simpa [show x = s by simpa [R] using hx] using hs
      | succ k ih =>
        obtain hx | ⟨hb,y,hy,ha⟩ := (step k x).mp hx
        · exact ih x hx
        exact hp x hb y (ih y hy) ha
    exact ⟨z,sub _ z hz,he⟩
  · intro h
    have up (i j : ℕ) (hij : i ≤ j) : R i ⊆ R j := by
      intro a ha
      induction j, hij using Nat.le_induction with
      | base => exact ha
      | succ j _ ih => exact (step j _).mpr (.inl ih)
    have fix : ∃ k ≤ B.length, R (k+1) ⊆ R k := by
      by_contra! no
      let V (k : ℕ) := (R k).toFinset
      have grow_card (i : ℕ) (hi : i ≤ B.length) : (V i).card < (V (i+1)).card := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · exact fun _ ha => List.mem_toFinset.mpr (up i (i+1) (by omega) (List.mem_toFinset.mp ha))
        · exact fun h => no i hi fun _ ha => List.mem_toFinset.mp (h (List.mem_toFinset.mpr ha))
      have lb (i : ℕ) (hi : i ≤ B.length+1) : i+1 ≤ (V i).card := by
        induction i with
        | zero => simp [V,R]
        | succ i ih => exact (ih (by omega)).trans_lt (grow_card i (by omega))
      have subB (i : ℕ) : R i ⊆ s::B := by
        intro x hx
        induction i with
        | zero => simp [R] at hx; simp [hx]
        | succ i ih =>
          obtain hx | ⟨hb,_⟩ := (step i x).mp hx
          · exact ih hx
          · exact List.mem_cons_of_mem _ hb
      have subV : V (B.length+1) ⊆ (s::B).toFinset := by
        exact fun _ ha => List.mem_toFinset.mpr (subB _ (List.mem_toFinset.mp ha))
      have ub := (Finset.card_le_card subV).trans (List.toFinset_card_le _)
      simp only [List.length_cons] at ub
      exact (Nat.not_succ_le_self _) ((lb _ le_rfl).trans ub)
    obtain ⟨k,hk,hclose⟩ := fix
    have hs : s ∈ R k := up 0 k (by omega) (by simp [R])
    obtain ⟨z,hz,he⟩ := h (fun x => x ∈ R k) hs
      (fun x hx y hy ha => hclose ((step k _).mpr (.inr ⟨hx,y,hy,ha⟩)))
    exact ⟨z,up k (B.length+1) (by omega) hz,he⟩

private theorem link {s t : Cell} {B C : List Cell}
    (h : connected B s = true)
    (init : ∀ P : Cell → Prop, P t → (∀ x ∈ C, ∀ y, P y → adj x y = true → P x) → P s)
    (sub : ∀ x ∈ B, x ∈ C ∨ x = t) :
    connected C t = true := by
  apply (surrounded _ _).mpr
  intro P ht hc
  apply (surrounded _ _).mp h P (init P ht hc)
  intro x hx y hy ha
  rcases sub x hx with h' | rfl
  · exact hc x h' y hy ha
  exact ht

private theorem done {s : Cell} {B : List Cell} (h : connected B s = true)
    (U : Set Cell) (t : Bool) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B t = true) :=
  ⟨[], by simp, by simp, h⟩

private theorem put {s x : Cell} {B : List Cell} {U : Set Cell} (hx : x ∈ U)
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L (x::B) true = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B false = true) := by
  obtain ⟨E,hn,hu,hw⟩ := h
  refine ⟨x::E, List.nodup_cons.mpr ⟨fun h => (hu _ h).2 rfl, hn⟩, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    exact (hu _ hy).1
  · by_cases hc : connected B s = true
    · simp [blackWins,hc]
    simp only [List.length_cons, blackWins, hc, Bool.false_eq_true, if_false,
      List.cons_ne_nil, List.any_eq_true]
    exact ⟨x,by simp, by simpa using hw⟩

private theorem go_first {s : Cell} {B : List Cell} {U : Set Cell}
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B false = true) := by
  obtain ⟨E,hn,hu,hw⟩ := h
  cases E with
  | nil => exact done hw _ _
  | cons x E =>
    by_cases hc : connected B s = true
    · exact done hc _ _
    simp only [List.length_cons, blackWins, hc, Bool.false_eq_true, if_false,
      List.cons_ne_nil, if_true, List.all_eq_true] at hw
    exact ⟨E,(List.nodup_cons.mp hn).2, fun a ha => hu a (by simp [ha]),
      by simpa using hw x (by simp)⟩

private lemma spare {E : List Cell} (hn : E.Nodup) (hne : E ≠ []) (y : Cell) :
    ∃ x ∈ E, y ∉ E.erase x := by
  by_cases hy : y ∈ E
  · exact ⟨y,hy,hn.not_mem_erase⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨x,hx,fun h => hy (List.mem_of_mem_erase h)⟩

/-- Change the seed when the new seed is already linked to the old one.
    An empty cell promoted to the new seed may be skipped when claimed. -/
private theorem relocate {s t : Cell} {B C E : List Cell} {U : Set Cell} {turn : Bool}
    (hn : E.Nodup) (hu : ∀ x ∈ E, x ∈ U ∨ x = t)
    (hs : ∀ x ∈ B, x ∈ C ∨ x = t)
    (hb : ∀ P : Cell → Prop, P t → (∀ x ∈ C, ∀ y, P y → adj x y = true → P x) → P s)
    (hw : blackWins s E.length E B turn = true) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins t L.length L C turn = true) := by
  generalize he : E.length = n at hw
  induction n generalizing E B C U turn with
  | zero => exact done (link hw hb hs) _ _
  | succ n ih =>
    by_cases hc : connected B s = true
    · exact done (link hc hb hs) _ _
    have hne : E ≠ [] := by intro h; simp [h] at he
    have len (x : Cell) (hx : x ∈ E) : (E.erase x).length = n := by
      simp [List.length_erase_of_mem hx, he]
    cases turn with
    | false =>
      simp only [blackWins,hc,hne,Bool.false_eq_true,if_false,List.any_eq_true] at hw
      obtain ⟨x,hx,hxw⟩ := hw
      rcases hu x hx with hxu | heq
      · apply put hxu
        refine ih (hn.erase x) ?_ ?_ ?_ (len x hx) hxw
        · intro a ha
          rcases hu a (List.mem_of_mem_erase ha) with ha' | h
          · exact .inl ⟨ha',by rintro rfl; exact hn.not_mem_erase ha⟩
          exact .inr h
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | h
          · exact .inl (by simp)
          exact (hs a h).imp_left (List.mem_cons_of_mem _)
        · exact fun P h g => hb P h (fun z hz => g z (List.mem_cons_of_mem _ hz))
      · apply go_first
        refine ih (hn.erase x) (fun a ha => hu a (List.mem_of_mem_erase ha)) ?_ hb (len x hx) hxw
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact .inr heq
        exact hs a h
    | true =>
      simp only [blackWins,hc,hne,Bool.false_eq_true,if_false,if_true,List.all_eq_true] at hw
      have reply (y : Cell) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {y})) ∧
          blackWins t L.length L C false = true) := by
        obtain ⟨x,hx,hxy⟩ := spare hn hne y
        refine ih (hn.erase x) ?_ hs hb (len x hx) (hw x hx)
        intro a ha
        rcases hu a (List.mem_of_mem_erase ha) with h | h
        · exact .inl ⟨h,by rintro rfl; exact hxy ha⟩
        exact .inr h
      exact assemble (force_mono (reply t) Set.sdiff_subset) (fun y _ => reply y)

/-- A reserved bridge composes with any winning continuation whose
    support misses both cells. On an intrusion, take the other cell
    and return to the suspended game with the same side to move. -/
private theorem reserve {s t p q : Cell} {B C E : List Cell} {U : Set Cell} {turn : Bool}
    (hpq : p ≠ q) (hn : E.Nodup) (hu : ∀ x ∈ E, x ∈ U ∨ x = t)
    (hd : ∀ x ∈ E, x ≠ p ∧ x ≠ q) (hp : p ∈ U) (hq : q ∈ U)
    (hs : ∀ x ∈ B, x ∈ C ∨ x = t)
    (hb : ∀ a : Cell, a = p ∨ a = q →
      ∀ P : Cell → Prop, P t → (∀ x ∈ a::C, ∀ y, P y → adj x y = true → P x) → P s)
    (hw : blackWins s E.length E B turn = true) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins t L.length L C turn = true) := by
  generalize he : E.length = n at hw
  induction n using Nat.strong_induction_on generalizing E B C U turn with
  | h n ih =>
    have pick (y : Cell) : ∃ a ∈ U \ ({y} : Set Cell), a = p ∨ a = q := by
      by_cases h : p = y
      · exact ⟨q,⟨hq,by subst y; exact Ne.symm hpq⟩,.inr rfl⟩
      exact ⟨p,⟨hp,h⟩,.inl rfl⟩
    have sub (a : Cell) : ∀ x ∈ B, x ∈ a::C ∨ x = t :=
      fun x hx => (hs x hx).imp_left (List.mem_cons_of_mem _)
    by_cases hc : connected B s = true
    · have reply (y : Cell) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {y})) ∧
        blackWins t L.length L C false = true) := by
        obtain ⟨a,ha,he'⟩ := pick y
        exact put ha (done (link hc (hb _ he') (sub a)) _ _)
      have both := assemble (force_mono (reply t) Set.sdiff_subset) (fun y _ => reply y)
      cases turn
      · exact go_first both
      · exact both
    cases n with
    | zero => exact (hc hw).elim
    | succ n =>
      have hne : E ≠ [] := by intro h; simp [h] at he
      have len (x : Cell) (hx : x ∈ E) : (E.erase x).length = n := by
        simp [List.length_erase_of_mem hx, he]
      have det (x : Cell) : ∀ z ∈ E.erase x, z ≠ p ∧ z ≠ q :=
        fun z hz => hd z (List.mem_of_mem_erase hz)
      have cut (x y : Cell) (hy : y ∉ E.erase x) :
          ∀ z ∈ E.erase x, z ∈ U \ ({y} : Set Cell) ∨ z = t := by
        intro z hz
        rcases hu z (List.mem_of_mem_erase hz) with h | h
        · exact .inl ⟨h,by rintro rfl; exact hy hz⟩
        exact .inr h

      cases turn with
      | false =>
        simp only [blackWins,hc,hne,Bool.false_eq_true,if_false,List.any_eq_true] at hw
        obtain ⟨x,hx,hxw⟩ := hw
        rcases hu x hx with hxu | heq
        · apply put hxu
          refine ih n (by omega) (hn.erase x) (cut _ _ hn.not_mem_erase) (det x)
            ⟨hp,Ne.symm (hd _ hx).1⟩ ⟨hq,Ne.symm (hd _ hx).2⟩ ?_ ?_ (len x hx) hxw
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | h
            · exact .inl (by simp)
            exact sub _ a h
          · intro z hz P h g
            apply hb z hz P h
            intro a ha
            apply g a
            simp at ha ⊢
            tauto
        · apply go_first
          refine ih n (by omega) (hn.erase x) (fun a ha => hu a (List.mem_of_mem_erase ha))
            (det x) hp hq ?_ hb (len x hx) hxw
          intro a ha
          rcases List.mem_cons.mp ha with rfl | h
          · exact .inr heq
          exact hs a h
      | true =>
        have reply (y : Cell) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {y})) ∧
            blackWins t L.length L C false = true) := by
          by_cases hit : y = p ∨ y = q
          · obtain ⟨a,ha,ha'⟩ := pick y
            apply put ha
            apply relocate (s := s) (B := B) hn _ (sub a) (hb _ ha') (by rw [he]; exact hw)
            intro z hz
            rcases hu z hz with h | h
            · obtain ⟨h₁,h₂⟩ := hd z hz
              exact .inl ⟨⟨h,by rcases hit with rfl | rfl <;> assumption⟩,
                by rcases ha' with rfl | rfl <;> assumption⟩
            exact .inr h
          obtain ⟨x,hx,hxy⟩ := spare hn hne y
          simp only [blackWins,hc,hne,Bool.false_eq_true,if_false,if_true,List.all_eq_true] at hw
          exact ih n (by omega) (hn.erase x) (cut _ _ hxy) (det x)
            ⟨hp,fun h => hit (.inl (Eq.symm h))⟩ ⟨hq,fun h => hit (.inr (Eq.symm h))⟩ hs hb
            (len x hx) (hw x hx)
        exact assemble (force_mono (reply t) Set.sdiff_subset) (fun y _ => reply y)

/-- A carrier is permitted to use the future higher seed. -/
private theorem directMove {t s : Cell} {U : Set Cell} (hs : s ∈ U)
    (ha : adj s t = true)
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {x | (x ∈ U ∨ x = t) ∧ x ≠ s}) ∧
        blackWins s L.length L [] true = true)) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins t L.length L [] false = true) := by
  obtain ⟨E,hn,hu,h⟩ := hw
  apply put hs
  refine relocate hn ?_ (by simp) ?_ h
  · intro x hx
    obtain ⟨hh,hx'⟩ := hu x hx
    exact hh.imp_left (fun he => ⟨he,hx'⟩)
  exact fun P ht g => g s (by simp) t ht ha

private theorem bridgeMove {t s p q : Cell} {U : Set Cell} (hs : s ∈ U)
    (hp : p ∈ U) (hq : q ∈ U) (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q)
    (ha : adj p t = true ∧ adj s p = true)
    (hb : adj q t = true ∧ adj s q = true)
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {x | (x ∈ U ∨ x = t) ∧ x ≠ s ∧ x ≠ p ∧ x ≠ q}) ∧
        blackWins s L.length L [] true = true)) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins t L.length L [] false = true) := by
  obtain ⟨E,hn,hu,h⟩ := hw
  apply put hs
  refine reserve hpq hn ?_ (fun x hx => (hu _ hx).2.2) ⟨hp,hps⟩ ⟨hq,hqs⟩ (by simp) ?_ h
  · intro x hx
    exact (hu _ hx).1.imp_left (fun he => ⟨he,(hu _ hx).2.1⟩)
  · intro a ha' P ht g
    obtain ⟨ha₁,ha₂⟩ : adj a t = true ∧ adj s a = true := by
      rcases ha' with rfl | rfl <;> assumption
    exact g s (by simp) a (g a (by simp) t ht ha₁) ha₂

private theorem force_iff_template {n : ℕ} :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ ((n:ℤ),0)}) ∧
        blackWins ((n:ℤ),0) L.length L [] true = true) ↔
      ∃ S, IsEdgeTemplate n S := by
  constructor
  · rintro ⟨S,hn,hu,hw⟩
    exact ⟨S,hn,fun x hx => (hu _ hx).1,fun hx => (hu _ hx).2 rfl,hw⟩
  · rintro ⟨S,hn,hu,hs,hw⟩
    exact ⟨S,hn,fun x hx => ⟨hu x hx,by rintro rfl; exact hs hx⟩,hw⟩

private theorem avoid {s : Cell} {B : List Cell} {U : Set Cell}
    (h : ∀ x : Cell, (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L B false = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true) :=
  assemble (force_mono (h s) Set.sdiff_subset) (fun y _ => h y)

private theorem required_opening {s : Cell} {B : List Cell} {U : Set Cell}
    (h : ¬ (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true)) (h' : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B false = true)) :
    ∃ x ∈ U, ¬ (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L B false = true) := by
  by_contra! no
  exact h (assemble h' no)

private theorem bottom {c : ℤ} (U : Set Cell) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
    blackWins (1,c) L.length L [] true = true) := by
  apply done
  simp [connected,grow]

/-- Strategy with an explicitly bounded carrier, using two disjoint
    virtual routes for the last fork. -/
private theorem fork {s : Cell} {U V W : Set Cell} (hV : V ⊆ U) (hW : W ⊆ U)
    (sep : ∀ x ∈ V, x ∉ W) (hv : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ V) ∧
        blackWins s L.length L [] false = true))
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ W) ∧
        blackWins s L.length L [] false = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L [] true = true) := by
  apply avoid
  intro x
  by_cases h : x ∈ V
  · exact force_mono hw fun y hy => ⟨hW hy,by rintro rfl; exact sep _ h hy⟩
  exact force_mono hv fun y hy => ⟨hV hy,by rintro rfl; exact h hy⟩

private theorem two (c : ℤ) {U : Set Cell} (h : (1,c) ∈ U) (h' : (1,c+1) ∈ U) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins (2,c) L.length L [] true = true) := by
  apply avoid
  intro x
  by_cases e : (1,c) = x
  · subst x
    exact directMove (s := (1,c+1)) ⟨h', by simp⟩ (by simp [adj]) (bottom _)
  exact directMove (s := (1,c)) ⟨h,e⟩ (by simp [adj]) (bottom _)

private theorem zigLeft {U : Set Cell}
    (h : ∀ z ∈ ([(3,-2),(2,-1),(2,-2),(1,-2),(1,-1),(2,0),(1,0),(1,1)] : List Cell), z ∈ U) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins (3,-1) L.length L [] true = true) := by
  refine fork (V := {z | z ∈ ([(3,-2),(2,-1),(2,-2),(1,-2),(1,-1)] : List Cell)})
    (W := {z | z ∈ ([(2,0),(1,0),(1,1)] : List Cell)}) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · simp [Prod.ext_iff]
    grind
  · refine bridgeMove (s := (2,-2)) (p := (3,-2)) (q := (2,-1))
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_
    exact two _ (by simp) (by norm_num)
  · refine directMove (s := (2,0)) (by simp) (by decide) ?_
    exact two _ (by simp) (by norm_num)

private theorem zigRight {U : Set Cell}
    (h : ∀ z ∈ ([(3,3),(2,3),(2,4),(1,4),(1,5),(2,2),(1,2),(1,3)] : List Cell), z ∈ U) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins (3,2) L.length L [] true = true) := by
  refine fork (V := {z | z ∈ ([(3,3),(2,3),(2,4),(1,4),(1,5)] : List Cell)})
    (W := {z | z ∈ ([(2,2),(1,2),(1,3)] : List Cell)}) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · simp [Prod.ext_iff]
    grind
  · refine bridgeMove (s := (2,4)) (p := (3,3)) (q := (2,3))
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_
    exact two _ (by simp) (by norm_num)
  · refine directMove (s := (2,2)) (by simp) (by decide) ?_
    exact two _ (by simp) (by norm_num)

theorem fourth : ∃ S, IsEdgeTemplate 4 S := by
  apply force_iff_template.mp
  apply avoid
  intro x
  change (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ ((4:ℤ),0)} \ {x})) ∧
      blackWins (4,0) L.length L [] false = true)
  by_cases h : x.1 + 2*x.2 ≤ 4
  · refine bridgeMove (s := (3,2)) (p := (4,1)) (q := (3,1)) ?_ ?_ ?_
      (by decide) (by decide) (by decide) (by decide) (by decide) (zigRight ?_)
    · simp [Prod.ext_iff]; omega
    · simp [Prod.ext_iff]; omega
    · simp [Prod.ext_iff]; omega
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Prod.ext_iff] <;> omega
  · refine bridgeMove (s := (3,-1)) (p := (4,-1)) (q := (3,0)) ?_ ?_ ?_
      (by decide) (by decide) (by decide) (by decide) (by decide) (zigLeft ?_)
    · simp [Prod.ext_iff]; omega
    · simp [Prod.ext_iff]; omega
    · simp [Prod.ext_iff]; omega
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Prod.ext_iff] <;> omega

/-- A failed one-cell deletion is witnessed by a second, distinct cell
    hitting every surviving first-player support. -/
private theorem two_hits {s x : Cell} {U : Set Cell}
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L [] true = true)) (hf : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L [] true = true)) :
    ∃ y ∈ U \ {x}, ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ((U \ {x}) \ {y})) ∧
        blackWins s L.length L [] false = true) := by
  apply required_opening hf
  obtain ⟨S,hn,hs,hw⟩ := hw
  have hxs : x ∈ S := by
    by_contra h
    exact hf ⟨S,hn,fun z hz => ⟨hs _ hz, by rintro rfl; exact h hz⟩,hw⟩
  have he : S ≠ [] := by rintro rfl; simp at hxs
  by_cases hc : connected [] s = true
  · exact done hc _ _
  have hp := List.length_pos_iff.mpr he
  rw [show S.length = S.length - 1 + 1 by omega] at hw
  simp only [blackWins,hc,he,Bool.false_eq_true,if_false,if_true,List.all_eq_true] at hw
  refine ⟨S.erase x,hn.erase x,fun z hz => ⟨hs _ (List.mem_of_mem_erase hz),?_⟩,?_⟩
  · rintro rfl; exact hn.not_mem_erase hz
  rw [List.length_erase_of_mem hxs]
  exact hw x hxs

/-- Isometries preserving the boundary row transport the entire game. -/
private theorem move_game {f : Cell → Cell} (hinj : Function.Injective f)
    (hadj : ∀ a b, adj a b = true → adj (f a) (f b) = true) (hrow : ∀ x, (f x).1 = x.1)
    {s : Cell} {n : ℕ} {E B : List Cell} {turn : Bool}
    (hw : blackWins s n E B turn = true) :
    blackWins (f s) n (E.map f) (B.map f) turn = true := by
  have lift (B : List Cell) (h : connected B s = true) : connected (B.map f) (f s) = true := by
    apply (surrounded _ _).mpr
    intro P h0 hstep
    obtain ⟨z,hz,hr⟩ := (surrounded _ _).mp h (fun x => P (f x)) h0
      (fun x hx y hy ha => hstep (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩) (f y) hy (hadj _ _ ha))
    exact ⟨f z,hz,(hrow z).trans hr⟩
  induction n generalizing E B turn with
  | zero => exact lift B hw
  | succ n ih =>
    by_cases hc : connected B s = true
    · simp [blackWins,lift B hc]
    by_cases hc' : connected (B.map f) (f s) = true
    · simp [blackWins,hc']
    by_cases he : E = []
    · simp [blackWins,hc,he] at hw
    have hne : E.map f ≠ [] := by simpa using he
    cases turn <;>
      simp only [blackWins,hc,hc',he,hne,Bool.false_eq_true,if_false,if_true,
        List.any_eq_true,List.all_eq_true] at hw ⊢
    · obtain ⟨a,ha,h⟩ := hw
      refine ⟨f a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
      rw [← List.map_erase hinj]
      exact ih h
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      rw [← List.map_erase hinj]
      exact ih (hw a ha)

private theorem shift {n : ℕ} (h : ∃ S, IsEdgeTemplate n S) (c : ℤ) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ ((n:ℤ),c)}) ∧
        blackWins ((n:ℤ),c) L.length L [] true = true) := by
  let f : Cell → Cell := fun z => (z.1,z.2+c)
  have hinj : Function.Injective f := by
    intro a b hab
    simpa [f,Prod.ext_iff] using hab
  have hadj (a b : Cell) : adj a b = true → adj (f a) (f b) = true := by
    simp [adj,f]
  obtain ⟨S,hn,hr,hs,hw⟩ := h
  refine ⟨S.map f,hn.map hinj,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    refine ⟨hr b hb,?_⟩
    intro he
    have : b = ((n:ℤ),0) := hinj (by simpa [f] using he)
    exact hs (this ▸ hb)
  simpa [f] using move_game hinj hadj (fun _ => rfl) hw

-- If Black cannot play through a direct neighbour, the intrusion
-- itself is that neighbour or belongs to a two-point obstruction.
private theorem direct_bad {t s x : Cell}
    (ht : 1 ≤ s.1) (hne : s ≠ t) (ha : adj s t = true)
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ s}) ∧
        blackWins s L.length L [] true = true))
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ t} \ {x})) ∧
        blackWins t L.length L [] false = true)) :
    x = s ∨ ∃ y : Cell, 1 ≤ y.1 ∧ y ≠ s ∧ y ≠ x ∧
      ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (({z | 1 ≤ z.1 ∧ z ≠ s} \ {x}) \ {y})) ∧
          blackWins s L.length L [] false = true) := by
  by_cases e : x = s
  · exact .inl e
  right
  have no : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ s} \ {x})) ∧
      blackWins s L.length L [] true = true) := by
    intro hw
    apply bad
    refine directMove (s := s) ⟨⟨ht,hne⟩,Ne.symm e⟩ ha ?_
    apply force_mono hw
    intro a h
    refine ⟨?_,h.1.2⟩
    by_cases he : a = t
    · exact .inr he
    exact .inl ⟨⟨h.1.1,he⟩,h.2⟩
  obtain ⟨y,hy,hy'⟩ := two_hits h no
  exact ⟨y,hy.1.1,hy.1.2,hy.2,hy'⟩

private theorem bridge_bad {t s p q x : Cell}
    (hs : 1 ≤ s.1 ∧ s ≠ t) (hp : 1 ≤ p.1 ∧ p ≠ t) (hq : 1 ≤ q.1 ∧ q ≠ t)
    (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q)
    (ha : adj p t = true ∧ adj s p = true)
    (hb : adj q t = true ∧ adj s q = true)
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ t} \ {x})) ∧
        blackWins t L.length L [] false = true)) :
    x = s ∨ x = p ∨ x = q ∨ ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ p ∧ z ≠ q}) ∧
        blackWins s L.length L [] true = true) := by
  by_contra! no
  obtain ⟨e,f,g,h⟩ := no
  apply bad
  refine bridgeMove (s := s) (p := p) (q := q) ⟨hs,Ne.symm e⟩ ⟨hp,Ne.symm f⟩
    ⟨hq,Ne.symm g⟩ hps hqs hpq ha hb (force_mono h ?_)
  intro a h
  obtain ⟨hr,h₁,h₂,h₃⟩ := h
  refine ⟨?_,h₁,h₃⟩
  by_cases he : a = t
  · exact .inr he
  exact .inl ⟨⟨hr,he⟩,h₂⟩

private theorem mirror {k : ℤ} {x : Cell}
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ (k,0)} \ {x})) ∧
        blackWins (k,0) L.length L [] false = true)) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ (k,0)} \ {(x.1,k-x.1-x.2)})) ∧
        blackWins (k,0) L.length L [] false = true) := by
  let f : Cell → Cell := fun a => (a.1,k-a.1-a.2)
  have inv : Function.Involutive f := by
    intro a
    simp [f]
  have adj_f (a b : Cell) : adj a b = true → adj (f a) (f b) = true := by
    simp [adj,f,Prod.ext_iff]
    omega
  have fix : f (k,0) = (k,0) := by simp [f]
  obtain ⟨E,hn,hu,hw⟩ := h
  refine ⟨E.map f,hn.map inv.injective,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨hr,hne⟩,hnx⟩ := hu b hb
    exact ⟨⟨hr,fun he => hne (inv.injective (he.trans fix.symm))⟩,
      fun he => hnx (inv.injective he)⟩
  simpa only [fix,List.length_map,List.map_nil] using move_game inv.injective adj_f (fun _ => rfl) hw

private theorem zigZero {U : Set Cell}
    (h : ∀ z ∈ ([(3,-1),(2,0),(2,-1),(1,-1),(1,0),(2,1),(1,1),(1,2)] : List Cell), z ∈ U) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins (3,0) L.length L [] true = true) := by
  refine fork (V := {z | z ∈ ([(3,-1),(2,0),(2,-1),(1,-1),(1,0)] : List Cell)})
    (W := {z | z ∈ ([(2,1),(1,1),(1,2)] : List Cell)}) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · intro z hz
    apply h
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil] at hz ⊢
    tauto
  · simp [Prod.ext_iff]
    grind
  · refine bridgeMove (s := (2,-1)) (p := (3,-1)) (q := (2,0))
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by decide) (by decide) ?_
    exact two _ (by simp) (by norm_num)
  · refine directMove (s := (2,1)) (by simp) (by decide) ?_
    exact two _ (by simp) (by norm_num)

theorem small (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 4) : ∃ S, IsEdgeTemplate n S := by
  interval_cases n
  · exact force_iff_template.mp (bottom _)
  · apply force_iff_template.mp
    exact two 0 (by norm_num) (by norm_num)
  · apply force_iff_template.mp
    apply zigZero
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact fourth

-- Any forced opening at the first missing height must also
-- lie inside two translated lower carriers, including the seeds.
private theorem in_footprint {t s x : Cell} (ht : 1 ≤ s.1)
    (hn : s ≠ t) (ha : adj s t = true)
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ t} \ {x})) ∧
        blackWins t L.length L [] false = true))
    {S : List Cell} (hd : S.Nodup) (hr : ∀ z ∈ S, 1 ≤ z.1)
    (hs : s ∉ S) (hw : blackWins s S.length S [] true = true) :
    x ∈ s::S := by
  by_contra no
  simp at no
  apply bad
  refine directMove (s := s) ⟨⟨ht,hn⟩,Ne.symm no.1⟩ ha ⟨S,hd,?_,hw⟩
  intro z hz
  refine ⟨?_,by rintro rfl; exact hs hz⟩
  by_cases h : z = t
  · exact .inr h
  exact .inl ⟨⟨hr z hz,h⟩,by rintro rfl; exact no.2 hz⟩

private theorem in_shift {n : ℕ} {t x : Cell} {S : List Cell} (hn : 4 ≤ n)
    (hS : IsEdgeTemplate n S) (c : ℤ) (hne : ((n:ℤ),c) ≠ t) (ha : adj ((n:ℤ),c) t = true)
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ t} \ {x})) ∧
        blackWins t L.length L [] false = true)) :
    (x.1,x.2-c) ∈ ((n:ℤ),0)::S := by
  let f : Cell → Cell := fun z => (z.1,z.2+c)
  have hinj : Function.Injective f := by
    intro a b e
    simpa [f,Prod.ext_iff] using e
  have hadj (a b : Cell) : adj a b = true → adj (f a) (f b) = true := by simp [adj,f]
  obtain ⟨hd,hr,hs,hw⟩ := hS
  have fin : x ∈ ((n:ℤ),c)::S.map f := by
    refine in_footprint (by simp; omega) hne ha bad (hd.map hinj) ?_ ?_ ?_
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact hr a ha
    · intro hx
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hx
      have eq : a = ((n:ℤ),0) := hinj (by simpa [f] using e)
      exact hs (eq ▸ ha)
    simpa [f] using move_game hinj hadj (fun _ => rfl) hw
  rcases List.mem_cons.mp fin with rfl | hh
  · simp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
  simpa [f] using (List.mem_cons_of_mem ((n:ℤ),0) ha)

private theorem exceptions {s : Cell} {B E : List Cell} {U : Set Cell}
    (hn : E.Nodup) (hu : ∀ z ∈ E, z ∈ U)
    (hw : blackWins s E.length E B false = true)
    (h : ∀ x ∈ E, (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L B false = true)) : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true) := by
  apply avoid
  intro x
  by_cases hx : x ∈ E
  · exact h x hx
  exact ⟨E,hn,fun z hz => ⟨hu _ hz,by rintro rfl; exact hx hz⟩,hw⟩

private theorem reverse_direct {t s x b y : Cell} (hs : 1 ≤ s.1 ∧ s ≠ t)
    (ha : adj s t = true)
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ((({z | 1 ≤ z.1 ∧ z ≠ t} \ {x}) \ {b}) \ {y})) ∧
        blackWins t L.length L [b] false = true))
    (ok : ∀ z ∈ [s], z ≠ x ∧ z ≠ b ∧ z ≠ y) :
    ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ ([] : List Cell)}) ∧
        blackWins s L.length L [b] true = true) := by
  rintro ⟨E,hn,hu,hw⟩
  apply bad
  obtain ⟨e,f,g⟩ := ok s (by simp)
  refine put (x := s) ⟨⟨⟨hs,e⟩,f⟩,g⟩ (relocate hn ?_ ?_ ?_ hw)
  · intro z hz
    obtain ⟨hr,hz',ex,eb,ey,_⟩ := hu z hz
    by_cases h : z = t
    · exact .inr h
    exact .inl ⟨⟨⟨⟨⟨hr,h⟩,ex⟩,eb⟩,ey⟩,hz'⟩
  · simp
  exact fun P ht h => h s (by simp) t ht ha

private theorem reverse_bridge {t s p q x b y : Cell}
    (hs : 1 ≤ s.1 ∧ s ≠ t) (hp : 1 ≤ p.1 ∧ p ≠ t) (hq : 1 ≤ q.1 ∧ q ≠ t)
    (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q)
    (ha : adj p t = true ∧ adj s p = true) (hb : adj q t = true ∧ adj s q = true)
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ((({z | 1 ≤ z.1 ∧ z ≠ t} \ {x}) \ {b}) \ {y})) ∧
        blackWins t L.length L [b] false = true))
    (ok : ∀ z ∈ [s,p,q], z ≠ x ∧ z ≠ b ∧ z ≠ y) :
    ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ [p,q]}) ∧
        blackWins s L.length L [b] true = true) := by
  rintro ⟨E,hn,hu,hw⟩
  apply bad
  obtain ⟨e,f,g⟩ := ok s (by simp)
  obtain ⟨e₁,f₁,g₁⟩ := ok p (by simp)
  obtain ⟨e₂,f₂,g₂⟩ := ok q (by simp)
  refine put (x := s) ⟨⟨⟨hs,e⟩,f⟩,g⟩ (reserve hpq hn ?_ ?_
    ⟨⟨⟨⟨hp,e₁⟩,f₁⟩,g₁⟩,hps⟩ ⟨⟨⟨⟨hq,e₂⟩,f₂⟩,g₂⟩,hqs⟩ ?_ ?_ hw)
  · intro z hz
    obtain ⟨hr,hz',ex,eb,ey,_⟩ := hu z hz
    by_cases h : z = t
    · exact .inr h
    exact .inl ⟨⟨⟨⟨⟨hr,h⟩,ex⟩,eb⟩,ey⟩,hz'⟩
  · intro z hz
    simpa using (hu z hz).2.2.2.2.2
  · simp
  · intro a h P ht hstep
    obtain ⟨h₁,h₂⟩ : adj a t = true ∧ adj s a = true := by
      rcases h with rfl | rfl <;> assumption
    exact hstep s (by simp) a (hstep a (by simp) t ht h₁) h₂

private theorem same_reply {n : ℕ} (hn : 4 ≤ n) {x : Cell}
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ ((n:ℤ)+1,0)} \ {x})) ∧
        blackWins ((n:ℤ)+1,0) L.length L [] false = true)) :
  let W := fun (s : Cell) (B : List Cell) (U : Set Cell) (turn : Bool) =>
    ∃ E : List Cell, E.Nodup ∧ (∀ z ∈ E, z ∈ U) ∧ blackWins s E.length E B turn = true
  let lower := fun s : Cell => {z : Cell | 1 ≤ z.1 ∧ z ≠ s}
  let i : ℤ := n
  let t : Cell := (i+1,0)
  let shut := fun (x b y s : Cell) (G : List Cell) =>
    (∀ z ∈ s::G, z ≠ x ∧ z ≠ b ∧ z ≠ y) →
    ¬W s [b] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ G} true
  ∀ b ∈ lower t \ ({x} : Set Cell), ∃ y ∈ (lower t \ {x}) \ {b},
        shut x b y (i,0) [] ∧ shut x b y (i,1) [] ∧
        shut x b y (i,-1) [(i+1,-1),(i,0)] ∧ shut x b y (i,2) [(i+1,1),(i,1)] ∧
        shut x b y (i-1,1) [(i,0),(i,1)] := by
  dsimp only
  intro b hb
  let U := ({z : Cell | 1 ≤ z.1 ∧ z ≠ ((n:ℤ)+1,0)} \ {x}) \ {b}
  have block : ∃ y ∈ U, ¬ (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {y})) ∧
      blackWins ((n:ℤ)+1,0) L.length L [b] false = true) := by
    by_contra! no
    have hU : ((1:ℤ),max x.2 b.2 + 1) ∈ U := by
      simp [U,Prod.ext_iff]
      omega
    exact bad (put hb (assemble (force_mono (no _ hU) Set.sdiff_subset) no))
  obtain ⟨y,hyU,hy⟩ := block
  refine ⟨y,hyU,reverse_direct (s := ((n:ℤ),0)) ?_ ?_ hy,
    reverse_direct (s := ((n:ℤ),1)) ?_ ?_ hy,
    reverse_bridge (s := ((n:ℤ),-1)) (p := ((n:ℤ)+1,-1)) (q := ((n:ℤ),0))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy,
    reverse_bridge (s := ((n:ℤ),2)) (p := ((n:ℤ)+1,1)) (q := ((n:ℤ),1))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy,
    reverse_bridge (s := ((n:ℤ)-1,1)) (p := ((n:ℤ),0)) (q := ((n:ℤ),1))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy⟩
  all_goals norm_num [adj,Prod.ext_iff] <;> omega

/-- Row uniqueness. Given two distinct surviving candidates on the same
    row, Black can avoid at least one of them with the first move. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
    ∀ A, IsEdgeTemplate n A → (∃ D, IsEdgeTemplate (n-1) D) →
  let W := fun (s : Cell) (B : List Cell) (U : Set Cell) (turn : Bool) =>
    ∃ E : List Cell, E.Nodup ∧ (∀ z ∈ E, z ∈ U) ∧ blackWins s E.length E B turn = true
  let lower := fun s : Cell => {z : Cell | 1 ≤ z.1 ∧ z ≠ s}
  let pin := fun (x s : Cell) => x = s ∨ ∃ y : Cell, 1 ≤ y.1 ∧ y ≠ s ∧ y ≠ x ∧
    ¬W s [] ((lower s \ {x}) \ {y}) false
  let cut := fun (x s p q : Cell) => x = s ∨ x = p ∨ x = q ∨
    ¬W s [] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ p ∧ z ≠ q} true
  let i : ℤ := n
  let t : Cell := (i+1,0)
  let shut := fun (x b y s : Cell) (G : List Cell) =>
    (∀ z ∈ s::G, z ≠ x ∧ z ≠ b ∧ z ≠ y) →
    ¬W s [b] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ G} true
  let candidate := fun x : Cell =>
    x ∈ lower t ∧ x ∈ (i,0)::A ∧ (x.1,x.2-1) ∈ (i,0)::A ∧
      pin x (i,0) ∧ pin x (i,1) ∧
      cut x (i,-1) (i+1,-1) (i,0) ∧ cut x (i,2) (i+1,1) (i,1) ∧
      cut x (i-1,1) (i,0) (i,1) ∧
      ∀ b ∈ lower t \ ({x} : Set Cell), ∃ y ∈ (lower t \ {x}) \ {b},
        shut x b y (i,0) [] ∧ shut x b y (i,1) [] ∧
        shut x b y (i,-1) [(i+1,-1),(i,0)] ∧ shut x b y (i,2) [(i+1,1),(i,1)] ∧
        shut x b y (i-1,1) [(i,0),(i,1)]
  ∀ x y : Cell, candidate x → candidate y → x.1 = y.1 → x ≠ y →
    W t [] (lower t \ {x}) false ∨ W t [] (lower t \ {y}) false

/-- Axial reply. For a surviving central intrusion it suffices to find
    one key on or left of the axis and one support with Black moving
    next. Only second intrusions inside it need alternate supports. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    ∀ A, IsEdgeTemplate n A → (∃ D, IsEdgeTemplate (n-1) D) →
  let W := fun (s : Cell) (B : List Cell) (U : Set Cell) (turn : Bool) =>
    ∃ E : List Cell, E.Nodup ∧ (∀ z ∈ E, z ∈ U) ∧ blackWins s E.length E B turn = true
  let lower := fun s : Cell => {z : Cell | 1 ≤ z.1 ∧ z ≠ s}
  let pin := fun (x s : Cell) => x = s ∨ ∃ y : Cell, 1 ≤ y.1 ∧ y ≠ s ∧ y ≠ x ∧
    ¬W s [] ((lower s \ {x}) \ {y}) false
  let cut := fun (x s p q : Cell) => x = s ∨ x = p ∨ x = q ∨
    ¬W s [] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ p ∧ z ≠ q} true
  let i : ℤ := n
  let t : Cell := (i+1,0)
  let shut := fun (x b y s : Cell) (G : List Cell) =>
    (∀ z ∈ s::G, z ≠ x ∧ z ≠ b ∧ z ≠ y) →
    ¬W s [b] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ G} true
  let candidate := fun x : Cell =>
    x ∈ lower t ∧ x ∈ (i,0)::A ∧ (x.1,x.2-1) ∈ (i,0)::A ∧
      pin x (i,0) ∧ pin x (i,1) ∧
      cut x (i,-1) (i+1,-1) (i,0) ∧ cut x (i,2) (i+1,1) (i,1) ∧
      cut x (i-1,1) (i,0) (i,1) ∧
      ∀ b ∈ lower t \ ({x} : Set Cell), ∃ y ∈ (lower t \ {x}) \ {b},
        shut x b y (i,0) [] ∧ shut x b y (i,1) [] ∧
        shut x b y (i,-1) [(i+1,-1),(i,0)] ∧ shut x b y (i,2) [(i+1,1),(i,1)] ∧
        shut x b y (i-1,1) [(i,0),(i,1)]
  ∀ x : Cell, candidate x → x.1 + 2*x.2 = i+1 →
    ∃ b ∈ lower t \ ({x} : Set Cell), b.1 + 2*b.2 ≤ i+1 ∧
      ∃ F : List Cell, F.Nodup ∧ (∀ z ∈ F, z ∈ (lower t \ {x}) \ {b}) ∧
        blackWins t F.length F [b] false = true ∧
        ∀ y ∈ F, W t [b] (((lower t \ {x}) \ {b}) \ {y}) false

/-- Tests that every obstruction to passing from row n to n+1 must pass. -/
theorem necessary {n : ℕ} (hn : 4 ≤ n) {A : List Cell} (hA : IsEdgeTemplate n A) {x : Cell}
    (hx : 1 ≤ x.1 ∧ x ≠ ((n:ℤ)+1,0))
    (bad : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ ((n:ℤ)+1,0)} \ {x})) ∧
        blackWins ((n:ℤ)+1,0) L.length L [] false = true)) :
  let W := fun (s : Cell) (B : List Cell) (U : Set Cell) (turn : Bool) =>
    ∃ E : List Cell, E.Nodup ∧ (∀ z ∈ E, z ∈ U) ∧ blackWins s E.length E B turn = true
  let lower := fun s : Cell => {z : Cell | 1 ≤ z.1 ∧ z ≠ s}
  let pin := fun (x s : Cell) => x = s ∨ ∃ y : Cell, 1 ≤ y.1 ∧ y ≠ s ∧ y ≠ x ∧
    ¬W s [] ((lower s \ {x}) \ {y}) false
  let cut := fun (x s p q : Cell) => x = s ∨ x = p ∨ x = q ∨
    ¬W s [] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ p ∧ z ≠ q} true
  let i : ℤ := n
  let t : Cell := (i+1,0)
  let shut := fun (x b y s : Cell) (G : List Cell) =>
    (∀ z ∈ s::G, z ≠ x ∧ z ≠ b ∧ z ≠ y) →
    ¬W s [b] {z | 1 ≤ z.1 ∧ z ≠ s ∧ z ≠ x ∧ z ≠ b ∧ z ≠ y ∧ z ∉ G} true
  let candidate := fun x : Cell =>
    x ∈ lower t ∧ x ∈ (i,0)::A ∧ (x.1,x.2-1) ∈ (i,0)::A ∧
      pin x (i,0) ∧ pin x (i,1) ∧
      cut x (i,-1) (i+1,-1) (i,0) ∧ cut x (i,2) (i+1,1) (i,1) ∧
      cut x (i-1,1) (i,0) (i,1) ∧
      ∀ b ∈ lower t \ ({x} : Set Cell), ∃ y ∈ (lower t \ {x}) \ {b},
        shut x b y (i,0) [] ∧ shut x b y (i,1) [] ∧
        shut x b y (i,-1) [(i+1,-1),(i,0)] ∧ shut x b y (i,2) [(i+1,1),(i,1)] ∧
        shut x b y (i-1,1) [(i,0),(i,1)]
  candidate x := by
  dsimp only
  have hl : ∃ S, IsEdgeTemplate n S := ⟨A,hA⟩
  have hzero := in_shift hn hA 0 (t := ((n:ℤ)+1,0)) (by simp) (by simp [adj]) bad
  simp only [sub_zero,Prod.mk.eta] at hzero
  refine ⟨hx, hzero, in_shift hn hA 1 (by simp) (by simp [adj]) bad,
    direct_bad ?_ ?_ ?_ (shift hl 0) bad, direct_bad ?_ ?_ ?_ (shift hl 1) bad,
    bridge_bad (s := ((n:ℤ),-1)) (p := ((n:ℤ)+1,-1)) (q := ((n:ℤ),0))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ bad,
    bridge_bad (s := ((n:ℤ),2)) (p := ((n:ℤ)+1,1)) (q := ((n:ℤ),1))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ bad,
    bridge_bad (s := ((n:ℤ)-1,1)) (p := ((n:ℤ),0)) (q := ((n:ℤ),1))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ bad, same_reply hn bad⟩
  all_goals norm_num [adj,Prod.ext_iff] <;> omega

/-- Second-player play permits a deletion and then a first move. -/
private theorem after_one {s : Cell} {B : List Cell} {U : Set Cell}
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L B true = true)) (x : Cell) :
    (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {x})) ∧
        blackWins s L.length L B false = true) := by
  obtain ⟨S,hd,hs,h⟩ := hw
  by_cases hx : x ∈ S
  · by_cases hc : connected B s = true
    · exact done hc _ _
    have he : S ≠ [] := by rintro rfl; simp at hx
    have hp := List.length_pos_iff.mpr he
    rw [show S.length = S.length-1+1 by omega] at h
    simp only [blackWins,hc,he,Bool.false_eq_true,if_false,if_true,List.all_eq_true] at h
    refine ⟨S.erase x,hd.erase x,fun z hz => ⟨hs _ (List.mem_of_mem_erase hz),?_⟩,?_⟩
    · rintro rfl; exact hd.not_mem_erase hz
    rw [List.length_erase_of_mem hx]
    exact h x hx
  exact go_first ⟨S,hd,fun z hz => ⟨hs z hz,by rintro rfl; exact hx hz⟩,h⟩

private theorem first_key {s : Cell} {U : Set Cell} (hn : s.1 ≠ 1)
    (hw : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
        blackWins s L.length L [] false = true)) :
    ∃ b ∈ U, (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {b})) ∧
        blackWins s L.length L [b] true = true) := by
  obtain ⟨E,hd,hu,h⟩ := hw
  have hc : connected [] s = false := by simp [connected,grow,hn]
  cases E with
  | nil => exact (Bool.noConfusion (hc.symm.trans (show connected [] s = true from h)))
  | cons a E =>
    simp only [List.length_cons, blackWins,hc,Bool.false_eq_true,if_false,
      List.cons_ne_nil,List.any_eq_true] at h
    obtain ⟨b,hb,h⟩ := h
    refine ⟨b,hu _ hb,(a::E).erase b,hd.erase b,fun z hz => ⟨hu _ (List.mem_of_mem_erase hz),?_⟩,?_⟩
    · rintro rfl; exact hd.not_mem_erase hz
    simpa only [List.length_erase_of_mem hb,List.length_cons,Nat.add_sub_cancel] using h

private theorem left_key {k : ℤ} (hk : k ≠ 1) {x : Cell} (hx : x.1 + 2*x.2 = k)
    (h : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ (k,0)} \ {x})) ∧
        blackWins (k,0) L.length L [] false = true)) :
    ∃ b ∈ ({z : Cell | 1 ≤ z.1 ∧ z ≠ (k,0)} \ {x}), b.1 + 2*b.2 ≤ k ∧
      (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (({z | 1 ≤ z.1 ∧ z ≠ (k,0)} \ {x}) \ {b})) ∧
          blackWins (k,0) L.length L [b] true = true) := by
  obtain ⟨b,hb,hw⟩ := first_key hk h
  by_cases hl : b.1 + 2*b.2 ≤ k
  · exact ⟨b,hb,hl,hw⟩
  let f : Cell → Cell := fun a => (a.1,k-a.1-a.2)
  have inv : Function.Involutive f := by intro a; simp [f]
  have adj_f (a b : Cell) : adj a b = true → adj (f a) (f b) = true := by
    simp [adj,f,Prod.ext_iff]
    omega
  have fix : f (k,0) = (k,0) := by simp [f]
  have fx : f x = x := by simp [f,Prod.ext_iff]; omega
  have legal (z : Cell) (hz : z ∈ ({a : Cell | 1 ≤ a.1 ∧ a ≠ (k,0)} \ {x})) :
      f z ∈ ({a : Cell | 1 ≤ a.1 ∧ a ≠ (k,0)} \ {x}) :=
    ⟨⟨hz.1.1,fun e => hz.1.2 (inv.injective (e.trans fix.symm))⟩,
      fun e => hz.2 (inv.injective (e.trans fx.symm))⟩
  obtain ⟨E,hd,hu,hw⟩ := hw
  refine ⟨f b,legal b hb,by dsimp [f]; omega,E.map f,hd.map inv.injective,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ⟨legal a (hu a ha).1,fun e => (hu a ha).2 (inv.injective e)⟩
  simpa only [List.length_map,List.map_cons,List.map_nil,fix] using
    move_game inv.injective adj_f (fun _ => rfl) hw

/-- The two local tests place no additional restriction on a solution. -/
theorem tests_necessary (h : type_of% @OMA.S_mo_470376.main) : H1 ∧ H2 := by
  have win (n : ℕ) (x : Cell) :
      (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ ((n:ℤ)+1,0)} \ {x})) ∧
          blackWins ((n:ℤ)+1,0) L.length L [] false = true) := by
    have hn := force_iff_template.mpr (h (n+1) (by omega))
    push_cast at hn
    exact after_one hn x
  constructor
  · intro n _ _ _ _
    dsimp only
    intro x y _ _ _ _
    exact .inl (win n x)
  · intro n hn _ _ _
    dsimp only
    intro x _ hx
    obtain ⟨b,hb,hl,hw⟩ := left_key (k := (n:ℤ)+1) (x := x) (by omega) hx (win n x)
    obtain ⟨F,hd,hu,hF⟩ := go_first hw
    exact ⟨b,hb,hl,F,hd,hu,hF,fun y _ => after_one hw y⟩

private theorem advance (uniqueRow : H1) (onAxis : H2) {n : ℕ} (hn : 4 ≤ n)
    (h : ∃ S, IsEdgeTemplate n S) (h' : ∃ S, IsEdgeTemplate (n-1) S) :
    ∃ S, IsEdgeTemplate (n+1) S := by
  apply force_iff_template.mp
  push_cast
  let i : ℤ := n
  let t : Cell := (i+1,0)
  let U := {z : Cell | 1 ≤ z.1 ∧ z ≠ t}
  have first : (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ U) ∧
      blackWins t L.length L [] false = true) := by
    refine directMove (s := (i,0)) ?_ ?_ (force_mono (shift h 0) ?_)
    · simp [U,t,Prod.ext_iff,i]
      omega
    · norm_num [t,adj]
    · intro z hz
      refine ⟨?_,hz.2⟩
      by_cases he : z = t
      · exact .inr he
      exact .inl ⟨hz.1,he⟩
  by_contra fail
  obtain ⟨x,hx,bad⟩ := required_opening fail first
  obtain ⟨A,hA⟩ := h
  have key := necessary hn hA hx bad
  have axis : x.1 + 2*x.2 = i+1 := by
    let y : Cell := (x.1,i+1-x.1-x.2)
    have hy : y ∈ U := by
      have hne := hx.2
      refine ⟨hx.1,?_⟩
      simp [t, y, Prod.ext_iff] at hne ⊢
      omega
    have bad' : ¬(∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ (U \ {y})) ∧
        blackWins t L.length L [] false = true) := by
      intro w
      have hm := mirror w
      have he : (y.1,i+1-y.1-y.2) = x := by
        simp [y]
      apply bad
      change (∃ L : List Cell, L.Nodup ∧ (∀ a ∈ L, a ∈ ({z | 1 ≤ z.1 ∧ z ≠ (i+1,0)} \ {(y.1,i+1-y.1-y.2)})) ∧
          blackWins (i+1,0) L.length L [] false = true) at hm
      rw [he] at hm
      exact hm
    by_contra hne
    have hxy : x ≠ y := by
      intro e
      have he := congrArg Prod.snd e
      dsimp [y] at he
      omega
    exact (uniqueRow n hn A hA h' x y key (necessary hn hA hy bad') rfl hxy).elim bad bad'
  obtain ⟨b,hb,_,F,hd,hu,hw,hresp⟩ := onAxis n hn A hA h' x key axis
  exact bad (put hb (exceptions hd hu hw hresp))

theorem main : H1 → H2 → type_of% @OMA.S_mo_470376.main := by
  intro uniqueRow onAxis m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h : m ≤ 4
    · exact small m hm h
    cases m with
    | zero => omega
    | succ n =>
      exact advance uniqueRow onAxis (by omega) (ih n (by omega) (by omega))
        (ih (n-1) (by omega) (by omega))

end OMA.R_mo_470376_R2
