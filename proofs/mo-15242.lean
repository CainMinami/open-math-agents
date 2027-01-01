import OMAStatements.S_mo_15242
import Mathlib

/-!
A counterexample uses the 5 × 5 vertex grid and target (2, 4).
Deleting one horizontal and two vertical edges leaves at least 3780 connected
configurations, as certified by six explicit paths. With the deletion counts
reversed, at most 3779 configurations connect the endpoints: the three cuts
below detect an isolated origin, an isolated pair at the origin, or an isolated
target. These bounds suffice to contradict the proposed inequality.
-/

open OMA.S_mo_15242

namespace GridWitness

abbrev Vertex := Fin 25

def clear (used removed : List ℕ) : Bool :=
  used.all fun i => !(removed.contains i)

def forward (a b : ℕ) (u w : List ℕ) : Bool :=
  (u.any fun i => decide (i < 20 ∧ a = i / 4 * 5 + i % 4 ∧ b = a + 1)) ||
    decide (a < 20 ∧ a ∈ w ∧ b = a + 5)

def checkPath (u w : List ℕ) : Vertex → List Vertex → Bool
  | x, [] => x == 22
  | x, y :: l => (forward x y u w || forward y x u w) && checkPath u w y l

lemma sound {h v u w : List ℕ} (hh : clear u h = true) (hv : clear w v = true)
    (x : Vertex) (l : List Vertex) (hc : checkPath u w x l = true) :
    (grid 4 h v).Reachable x (22 : Vertex) := by
  have step (a b : Vertex) (e : forward a b u w = true) : (grid 4 h v).Adj a b := by
    simp only [forward, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at e
    simp [clear, List.all_eq_true] at hh hv
    rcases e with ⟨i, hi, il, ha, hb⟩ | ⟨il, ha, hb⟩
    · exact Or.inl ⟨i, il, hh _ hi, ha, hb⟩
    · exact Or.inr (Or.inr (Or.inl ⟨il, hv _ ha, hb⟩))
  induction l generalizing x with
  | nil =>
    simp [checkPath] at hc
    subst x
    exact .rfl
  | cons y l ih =>
    simp only [checkPath, Bool.and_eq_true, Bool.or_eq_true] at hc
    exact (SimpleGraph.Adj.reachable (hc.1.elim (step x y)
      (fun e => (step y x e).symm))).trans (ih y hc.2)

-- Horizontal indices, vertical indices and successive vertices after the origin.
def routes : List (List ℕ × List ℕ × List Vertex) :=
  [([0,1], [2,7,12,17], [1,2,7,12,17,22]),
   ([4,17], [0,6,11,16], [5,6,11,16,21,22]),
   ([0,5,6,18], [1,8,13,18], [1,6,7,8,13,18,23,22]),
   ([8,9,10,11,18,19], [0,5,14,19], [5,10,11,12,13,14,19,24,23,22]),
   ([0,4,16,17], [1,5,10,15], [1,6,5,10,15,20,21,22]),
   ([4,5,6,7,10,11,14,18], [0,9,12,18], [5,6,7,8,9,14,13,12,17,18,23,22])]

def routeOK (h v : List ℕ) : Bool :=
  routes.any fun r => clear r.1 h && clear r.2.1 v

lemma route_sound (h v : List ℕ) (hc : routeOK h v = true) : connectedTo 4 h v 2 4 := by
  have valid : (routes.all fun r => checkPath r.1 r.2.1 0 r.2.2) = true := by decide
  obtain ⟨r, hr, e⟩ := List.any_eq_true.mp hc
  obtain ⟨hh,hv⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨(22 : Vertex), rfl, sound hh hv 0 _ (List.all_eq_true.mp valid r hr)⟩

-- A cut separates the endpoints when every edge crossing it has been deleted.
def gone (cut removed : List ℕ) : Bool := cut.all fun e => removed.contains e

lemma cut_sound (h v hc vc : List ℕ) (mark : ℕ → Bool)
    (sides : mark 0 ≠ mark 22)
    (hor : ∀ i : Fin 20, i.val ∈ hc ∨
      mark (i.val / 4 * 5 + i.val % 4) = mark (i.val / 4 * 5 + i.val % 4 + 1))
    (ver : ∀ i : Fin 20, i.val ∈ vc ∨ mark i.val = mark (i.val + 5))
    (hh : gone hc h = true) (hv : gone vc v = true) : ¬ connectedTo 4 h v 2 4 := by
  have keepH : ∀ i ∈ hc, i ∈ h := by simpa [gone, List.all_eq_true] using hh
  have keepV : ∀ i ∈ vc, i ∈ v := by simpa [gone, List.all_eq_true] using hv
  have edge : ∀ x y : Vertex, (grid 4 h v).Adj x y → mark x.val = mark y.val := by
    intro x y e
    rcases e with ⟨i, il, hin, hx, hy⟩ | ⟨i, il, hin, hy, hx⟩ | ⟨il, hin, hy⟩ | ⟨il, hin, hx⟩
    · obtain hm := (hor ⟨i, il⟩).resolve_left (fun e => hin (keepH _ e))
      simpa only [hy, hx] using hm
    · obtain hm := (hor ⟨i, il⟩).resolve_left (fun e => hin (keepH _ e))
      simpa only [hx, hy] using hm.symm
    · simpa only [hy] using (ver ⟨x.val, il⟩).resolve_left (fun e => hin (keepV _ e))
    · simpa only [hx] using ((ver ⟨y.val, il⟩).resolve_left (fun e => hin (keepV _ e))).symm
  have invariant (t : Vertex) (path : Relation.ReflTransGen (grid 4 h v).Adj (origin 4) t) :
      mark (origin 4).val = mark t.val := by
    induction path with
    | refl => rfl
    | tail _ he ih => exact ih.trans (edge _ _ he)
  rintro ⟨t, ht, path⟩
  have same := invariant t ((SimpleGraph.reachable_iff_reflTransGen _ _).mp path)
  rw [ht] at same
  exact sides same

def cutOK (h v : List ℕ) : Bool :=
  (gone [0] h && gone [0] v) || ((gone [0,4] h && gone [5] v) ||
    (gone [17,18] h && gone [17] v))

lemma cut_block (h v : List ℕ) (hc : cutOK h v = true) : ¬ connectedTo 4 h v 2 4 := by
  simp only [cutOK, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact cut_sound h v [0] [0] (fun x => x == 0) (by decide) (by decide) (by decide) a b
  · exact cut_sound h v [0,4] [5] (fun x => x == 0 || x == 5) (by decide) (by decide) (by decide) a b
  · exact cut_sound h v [17,18] [17] (fun x => x == 22) (by decide) (by decide) (by decide) a b

def tally (f : List ℕ → List ℕ → Bool) (H V : List (List ℕ)) : ℕ :=
  (H.map fun h => (V.filter (f h)).length).sum

lemma filter_mono {α : Type} {f g : α → Bool} (h : ∀ a, f a = true → g a = true)
    (l : List α) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    specialize h a
    cases hf : f a <;> cases hg : g a <;> simp_all
    omega

lemma tally_mono {f g : List ℕ → List ℕ → Bool} (h : ∀ a b, f a b = true → g a b = true)
    (H V : List (List ℕ)) : tally f H V ≤ tally g H V := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    exact Nat.add_le_add (filter_mono (h a) V) ih

def single := (List.range 20).sublistsLen 1
def double := (List.range 20).sublistsLen 2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma lower : 3780 ≤ tally routeOK single double := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma upper : tally (fun h v => !(cutOK h v)) double single ≤ 3779 := by decide +kernel

end GridWitness

open GridWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_15242.main) := by
  classical
  intro claim
  have bounds := claim 4 2 4 19 18 (by decide) (by decide) (by decide) (by decide)
  let realTest := fun h v => decide (connectedTo 4 h v 2 4)
  change tally realTest single double ≤ tally realTest double single at bounds
  have hlo := tally_mono (f := routeOK) (g := realTest)
    (fun h v hv => decide_eq_true (route_sound h v hv)) single double
  have hhi := tally_mono (f := realTest) (g := fun h v => !(cutOK h v))
    (fun h v hv => by
      have hconn := of_decide_eq_true hv
      cases hcut : cutOK h v with
      | false => rfl
      | true => exact False.elim (cut_block h v hcut hconn)) double single
  have hlow := lower
  have hupp := upper
  omega
