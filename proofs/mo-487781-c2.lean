import OMAStatements.S_mo_487781_c2

open OMA.S_mo_487781_c2

/- Take the entire first layer above one marked rank-three rose in the
reduced spine. For instance the nested true sides {(0,true),(1,true)}
and {(0,true),(1,true),(2,true)} give a common expansion. In general
either edge of a two-edge tree can be retained, and the five loop
lengths certify that these choices give distinct marked graphs. -/
namespace RoseExample

abbrev Edge := {s : Split 3 // ideal true s}

def blowUp (s : Edge) : MarkedGraph 3 true :=
  ⟨1, {s.val}, by
    constructor
    · simpa using s.property
    · intro a ha b hb h
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact (h (ha.trans hb.symm)).elim⟩

abbrev Bits := Bool × Bool × Bool × Bool × Bool

def pack (a b c d e : Bool) : Split 3 :=
  fun p => if p.1.val = 0 then (if p.2 then a else false)
    else if p.1.val = 1 then (if p.2 then c else b)
    else if p.2 then e else d

-- The five cyclic words distinguish all 25 stable splits, including
-- the separating ones. Entries count tree traversals only.

def w0 : List (Dir 3) := [(0, false), (0, false), (1, false)]
def w1 : List (Dir 3) := [(0, false), (0, false), (2, false)]
def w2 : List (Dir 3) := [(0, false), (1, false), (2, false)]
def w3 : List (Dir 3) := [(0, false), (1, true), (2, true)]
def w4 : List (Dir 3) := [(0, false), (2, false), (1, true)]

def signatureOf (s : Split 3) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (crossings s w0, crossings s w1, crossings s w2, crossings s w3, crossings s w4)

def decode : ℕ × ℕ × ℕ × ℕ × ℕ → Bits
  | (0, 2, 2, 2, 2) => (false, false, false, true, true)
  | (1, 1, 2, 2, 0) => (false, false, true, false, true)
  | (1, 1, 0, 2, 2) => (false, false, true, true, false)
  | (1, 2, 1, 3, 1) => (false, false, true, true, true)
  | (1, 1, 2, 0, 2) => (false, true, false, false, true)
  | (1, 1, 2, 2, 2) => (false, true, false, true, false)
  | (1, 2, 3, 1, 3) => (false, true, false, true, true)
  | (2, 0, 2, 2, 2) => (false, true, true, false, false)
  | (2, 1, 3, 1, 1) => (false, true, true, false, true)
  | (2, 1, 1, 3, 3) => (false, true, true, true, false)
  | (2, 2, 2, 2, 2) => (false, true, true, true, true)
  | (2, 3, 2, 2, 2) => (true, false, false, false, true)
  | (2, 1, 2, 2, 0) => (true, false, false, true, false)
  | (2, 2, 3, 3, 1) => (true, false, false, true, true)
  | (3, 2, 2, 0, 2) => (true, false, true, false, false)
  | (3, 3, 3, 1, 1) => (true, false, true, false, true)
  | (3, 1, 1, 1, 1) => (true, false, true, true, false)
  | (3, 2, 2, 2, 0) => (true, false, true, true, true)
  | (1, 2, 0, 2, 2) => (true, true, false, false, false)
  | (1, 3, 1, 1, 3) => (true, true, false, false, true)
  | (1, 1, 1, 3, 1) => (true, true, false, true, false)
  | (1, 2, 2, 2, 2) => (true, true, false, true, true)
  | (2, 2, 1, 1, 3) => (true, true, true, false, false)
  | (2, 3, 2, 0, 2) => (true, true, true, false, true)
  | (2, 1, 0, 2, 2) => (true, true, true, true, false)
  | _ => (false, false, false, false, false)

def restore (p : Bits) := pack p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

set_option maxHeartbeats 2000000 in
theorem table (a b c d e : Bool)
    (h : ∀ v : Bool, 2 ≤ (Finset.univ.filter fun i => pack a b c d e i = v).card) :
    decode (signatureOf (pack a b c d e)) = (a,b,c,d,e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    first | rfl | exfalso; revert h; decide

theorem recover (s : Edge) : restore (decode (signatureOf s.val)) = s.val := by
  have eq : s.val = pack (s.val (0,true)) (s.val (1,false)) (s.val (1,true))
      (s.val (2,false)) (s.val (2,true)) := by
    funext ⟨i,b⟩
    fin_cases i <;> cases b <;> first | rfl | exact s.property.1 0 rfl
  have h := s.property.2.1
  rw [eq] at h ⊢
  rw [table _ _ _ _ _ h]
  rfl

theorem distinct (s t : Edge) (h : sameMarkedGraph (blowUp s) (blowUp t)) : s = t := by
  have test (w : List (Dir 3)) (hw : cyclic w) : crossings s.val w = crossings t.val w := by
    have he := h w w hw hw (IsConj.refl _)
    simpa [loopLength, blowUp] using he
  have he : signatureOf s.val = signatureOf t.val := by
    unfold signatureOf
    rw [test w0 (by unfold cyclic w0 turns; decide),
        test w1 (by unfold cyclic w1 turns; decide),
        test w2 (by unfold cyclic w2 turns; decide),
        test w3 (by unfold cyclic w3 turns; decide),
        test w4 (by unfold cyclic w4 turns; decide)]
  apply Subtype.ext
  exact (recover s).symm.trans ((congrArg (fun p => restore (decode p)) he).trans (recover t))

theorem shared (s : Edge) (y : MarkedGraph 3 true) (hy : y ∈ expansions 1 (blowUp s)) :
    ∃ t : Edge, t ≠ s ∧ y ∈ expansions 1 (blowUp t) := by
  obtain ⟨hh, a, ha, hf, he⟩ := hy
  change a ∉ ({s.val} : Finset (Split 3)) at ha
  have ne : a ≠ s.val := by simpa using ha
  let t : Edge := ⟨a, hf.1 a (Finset.mem_insert_self ..)⟩
  have hf' : forest true ({s.val, a} : Finset (Split 3)) := by
    rw [Finset.pair_comm]
    exact hf
  refine ⟨t, fun h => ne (congrArg Subtype.val h), hh, s.val, ?_, hf', ?_⟩
  · change s.val ∉ ({a} : Finset (Split 3))
    simpa using ne.symm
  · intro u v hu hv hc
    have eq := he u v hu hv hc
    simpa only [loopLength, blowUp, t, Finset.pair_comm s.val a] using eq

end RoseExample

open RoseExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487781_c2.main) := by
  classical
  intro claim
  have ex : Nonempty Edge := by
    refine ⟨pack true false true false true, ?_⟩
    unfold ideal
    decide
  let e := (Fintype.equivFin Edge).symm
  obtain ⟨i, y, hy, only⟩ := claim 3 (by decide) true 1 (Fintype.card Edge)
    (by decide) Fintype.card_pos (fun i => blowUp (e i))
    (fun i j hij h => hij (e.injective (distinct _ _ h)))
    (fun i => by simp [height, blowUp])
  obtain ⟨t, ne, ht⟩ := shared (e i) y hy
  obtain ⟨j, rfl⟩ := e.surjective t
  exact only j (fun h => ne (congrArg e h)) ht
