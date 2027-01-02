import OMAStatements.S_ramsey_number_even_linked_double_stars

/-!
# Ramsey numbers of even-linked double stars

Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, Conjecture 1
(arXiv:2611.19632v1, §4). Statement by @cenyejinxi.

Write p for half the spine order and M = max(n, 2m+p). Lower bounds,
the p=2 case, and the pendant-cycle tools are credited below. For p≥3
the upper bound at n+M+2p−1 is in namespace Pendant.Star.Even.

* If n≤p, find a 2p-cycle with n+m pendant leaves in one color.
  A two-row contraction and a cycle switch force all rows except the
  attachment point to form a clique. A path through that clique can
  be completed through m exterior vertices (Frame.finish).
* For n≥p, first exclude two poles with opposite colors to a common
  set L of n+1 points. Put k=p−1. If few points have access to L in
  one color, the opposite pure set has high internal degree in the
  first color (Pole.numerous). Otherwise reserve up to m−1 pure points
  per color, then find a monochromatic 2k-cycle. A cycle with k low
  rows can be replaced by an opposite cycle. With fewer low rows use
  the first and second successors of the high rows. One spare successor
  supplements the reserve (Wheel.enough). If fewer than k exterior
  points have access, start with pairs of pure points and low rows,
  then pass through every accessible exterior point (Wheel.short).
* Without a polarized pair take a maximum single-color degree.
  Comparing the two sides of the cut gives either a direct extension
  or a path construction via the broom bound and a suffix reversal.

The nonpolar argument and ordered-interval proof of the broom bound
follow Cunzhe Li, "Even-linked double stars without a polarized pair
and an exact Ramsey range" (December 1, 2026). We also use Li's
dense-endpoint and cyclic-successor observations in the polarized case.
https://github.com/m04891327-collab/even-linked-double-star-ramsey
-/

-- Lower bounds by @PaulClark4AWC, reproducing the two Burr colorings.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/ramsey-number-even-linked-double-stars.R1.lean (via LTS Wiki)
namespace OMA.R_ramsey_number_even_linked_double_stars_R1

open OMA.S_ramsey_number_even_linked_double_stars SimpleGraph

/-- The tree `evenLinkedDoubleStar n m p` is connected (for `p ≥ 1`). -/
private theorem eld_connected (n m p : ℕ) (hp : 1 ≤ p) :
    (evenLinkedDoubleStar n m p).Connected := by
  let T := evenLinkedDoubleStar n m p
  have hpath : ∀ (k : ℕ) (hk : k < 2 * p),
      T.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < 2 * p := by omega
      have hadj : T.Adj (Sum.inl ⟨k, hk'⟩) (Sum.inl ⟨k + 1, hk⟩) := by
        dsimp only [T]
        rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
        refine ⟨?_, Or.inl ?_⟩
        · intro heq
          have hv := congrArg Fin.val (Sum.inl.inj heq)
          dsimp only at hv
          omega
        · dsimp only
          rw [SimpleGraph.pathGraph_adj]
          simp
      exact (ih hk').trans hadj.reachable
  have hreach0 : ∀ v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m),
      T.Reachable (Sum.inl ⟨0, by omega⟩) v := by
    intro v
    cases v with
    | inl i => exact hpath i.val i.isLt
    | inr v' =>
      cases v' with
      | inl x =>
        have hadj : T.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr (Sum.inl x)) := by
          dsimp only [T]
          rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
          exact ⟨(by intro h; cases h), Or.inl rfl⟩
        exact hadj.reachable
      | inr y =>
        have hadj : T.Adj (Sum.inl ⟨2 * p - 1, by omega⟩) (Sum.inr (Sum.inr y)) := by
          dsimp only [T]
          rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; cases h), Or.inl ?_⟩
          show 2 * p - 1 + 1 = 2 * p
          omega
        exact (hpath (2 * p - 1) (by omega)).trans hadj.reachable
  have : Nonempty (Fin (2 * p) ⊕ (Fin n ⊕ Fin m)) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private theorem col_proper (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    ∀ u v, (evenLinkedDoubleStar n m p).Adj u v → colr u ≠ colr v := by
  intro colr u v huv
  rw [evenLinkedDoubleStar, SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with hdir | hdir
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        dsimp only at hdir
        rw [SimpleGraph.pathGraph_adj] at hdir
        change decide (i.val % 2 = 1) ≠ decide (j.val % 2 = 1)
        rcases hdir with hdir | hdir <;> (intro heq; simp only [decide_eq_decide] at heq; omega)
      | inr v' =>
        cases v' with
        | inl _ =>
          change i.val = 0 at hdir
          change decide (i.val % 2 = 1) ≠ true
          simp [hdir]
        | inr _ =>
          change i.val + 1 = 2 * p at hdir
          change decide (i.val % 2 = 1) ≠ false
          have : i.val % 2 = 1 := by omega
          simp [this]
    | inr u' => cases u' <;> cases hdir
  · cases v with
    | inl j =>
      cases u with
      | inl i =>
        dsimp only at hdir
        rw [SimpleGraph.pathGraph_adj] at hdir
        change decide (i.val % 2 = 1) ≠ decide (j.val % 2 = 1)
        rcases hdir with hdir | hdir <;> (intro heq; simp only [decide_eq_decide] at heq; omega)
      | inr u' =>
        cases u' with
        | inl _ =>
          change j.val = 0 at hdir
          change true ≠ decide (j.val % 2 = 1)
          simp [hdir]
        | inr _ =>
          change j.val + 1 = 2 * p at hdir
          change false ≠ decide (j.val % 2 = 1)
          have : j.val % 2 = 1 := by omega
          simp [this]
    | inr v' => cases v' <;> cases hdir

private theorem card_true (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    n + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} := by
  intro colr
  let g : (Fin p ⊕ Fin n) → {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true}
    | .inl k => ⟨Sum.inl ⟨2 * k.val + 1, by omega⟩, by
        change decide ((2 * k.val + 1) % 2 = 1) = true
        have : (2 * k.val + 1) % 2 = 1 := by omega
        simp [this]⟩
    | .inr x => ⟨Sum.inr (Sum.inl x), rfl⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        have := congrArg Fin.val (Sum.inl.inj hv)
        dsimp only at this
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr _ => cases hv
    | inr xa =>
      cases b with
      | inl _ => cases hv
      | inr xb => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hv))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

private theorem card_false (n m p : ℕ) :
    let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
      | .inl i => decide (i.val % 2 = 1)
      | .inr (.inl _) => true
      | .inr (.inr _) => false)
    m + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} := by
  intro colr
  let g : (Fin p ⊕ Fin m) → {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false}
    | .inl k => ⟨Sum.inl ⟨2 * k.val, by omega⟩, by
        change decide ((2 * k.val) % 2 = 1) = false
        have : (2 * k.val) % 2 = 0 := by omega
        simp [this]⟩
    | .inr x => ⟨Sum.inr (Sum.inr x), rfl⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        have := congrArg Fin.val (Sum.inl.inj hv)
        dsimp only at this
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr _ => cases hv
    | inr xa =>
      cases b with
      | inl _ => cases hv
      | inr xb => exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hv))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

/-- Two disjoint cliques, both smaller than the tree, contain no copy of it. -/
private theorem no_copy_red (n m p N k : ℕ) (hp : 1 ≤ p)
    (hk1 : k < n + m + 2 * p) (hk2 : N - k < n + m + 2 * p) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (evenLinkedDoubleStar n m p ⊑ G) := by
  intro G ⟨c⟩
  have hconn := eld_connected n m p hp
  have hwalk : ∀ {a b}, (evenLinkedDoubleStar n m p).Walk a b →
      decide ((c a).val < k) = decide ((c b).val < k) := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      exact (c.toHom.map_rel hadj).2.trans ih
  let v0 : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) := Sum.inl ⟨0, by omega⟩
  have hsame : ∀ v, decide ((c v).val < k) = decide ((c v0).val < k) := fun v =>
    let ⟨w⟩ := hconn.preconnected v v0
    hwalk w
  have hcardT : Fintype.card (Fin (2 * p) ⊕ (Fin n ⊕ Fin m)) = n + m + 2 * p := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  by_cases h0 : (c v0).val < k
  · let f : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) → Fin k := fun v =>
      ⟨(c v).val, by
        have hv := hsame v
        simp [h0] at hv
        exact hv⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hv := congrArg Fin.val hab
      change (c a).val = (c b).val at hv
      exact c.injective (Fin.ext hv)
    have hc := Fintype.card_le_of_injective f hf
    rw [hcardT, Fintype.card_fin] at hc
    omega
  · let f : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) → Fin (N - k) := fun v =>
      ⟨(c v).val - k, by
        have hv := hsame v
        simp [h0] at hv
        have := (c v).isLt
        omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 := hsame a
      have h2 := hsame b
      simp [h0] at h1 h2
      have hv := congrArg Fin.val hab
      change (c a).val - k = (c b).val - k at hv
      exact c.injective (Fin.ext (show (c a).val = (c b).val by omega))
    have hc := Fintype.card_le_of_injective f hf
    rw [hcardT, Fintype.card_fin] at hc
    omega

/-- The blue graph `K_{k, N-k}` contains no copy of the tree when neither placement of the
colour classes (sizes `≥ n + p` and `≥ m + p`) fits into the two parts. -/
private theorem no_copy_blue (n m p N k : ℕ) (hp : 1 ≤ p)
    (hpart : (k < n + p ∨ N - k < m + p) ∧ (k < m + p ∨ N - k < n + p)) :
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < k) = decide (v.val < k))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    ¬ (evenLinkedDoubleStar n m p ⊑ Gᶜ) := by
  intro G ⟨c⟩
  let colr := (fun v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) => match v with
    | .inl i => decide (i.val % 2 = 1)
    | .inr (.inl _) => true
    | .inr (.inr _) => false)
  have hcol : ∀ u v, (evenLinkedDoubleStar n m p).Adj u v → colr u ≠ colr v := col_proper n m p
  have htrue : n + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} :=
    card_true n m p
  have hfalse : m + p ≤ Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} :=
    card_false n m p
  have hGc : ∀ u v, (evenLinkedDoubleStar n m p).Adj u v →
      decide ((c u).val < k) ≠ decide ((c v).val < k) := by
    intro u v huv
    have hcadj := c.toHom.map_rel huv
    rw [SimpleGraph.compl_adj] at hcadj
    intro heq
    exact hcadj.2 ⟨hcadj.1, heq⟩
  have hconn := eld_connected n m p hp
  have hwalk : ∀ {a b}, (evenLinkedDoubleStar n m p).Walk a b →
      (decide ((c a).val < k) == colr a) = (decide ((c b).val < k) == colr b) := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have h1 := hcol a b hadj
      have h2 := hGc a b hadj
      have step : (decide ((c a).val < k) == colr a) =
          (decide ((c b).val < k) == colr b) := by
        cases hca : decide ((c a).val < k) <;> cases hcb : decide ((c b).val < k) <;>
        cases hxa : colr a <;> cases hxb : colr b <;>
        (try rw [hxa, hxb] at h1) <;>
        (try rw [hca, hcb] at h2) <;>
        (try first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
      exact step.trans ih
  let v0 : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) := Sum.inl ⟨0, by omega⟩
  have hparity : ∀ v, (decide ((c v).val < k) == colr v) =
      (decide ((c v0).val < k) == colr v0) := fun v =>
    let ⟨w⟩ := hconn.preconnected v v0
    hwalk w
  have hcard_lt : ∀ (b : Bool),
      (∀ v, colr v = b → (c v).val < k) →
      Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} ≤ k := by
    intro b hlt
    let f : {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} → Fin k :=
      fun x => ⟨(c x.val).val, hlt x.val x.property⟩
    have hf : Function.Injective f := by
      intro a b' hab
      have hv := congrArg Fin.val hab
      change (c a.val).val = (c b'.val).val at hv
      exact Subtype.ext (c.injective (Fin.ext hv))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hcard_ge : ∀ (b : Bool),
      (∀ v, colr v = b → k ≤ (c v).val) →
      Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} ≤ N - k := by
    intro b hge
    let f : {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = b} → Fin (N - k) :=
      fun x => ⟨(c x.val).val - k, by
        have := hge x.val x.property
        have := (c x.val).isLt
        omega⟩
    have hf : Function.Injective f := by
      intro a b' hab
      have ha := hge a.val a.property
      have hb' := hge b'.val b'.property
      have hv := congrArg Fin.val hab
      change (c a.val).val - k = (c b'.val).val - k at hv
      exact Subtype.ext (c.injective (Fin.ext (show (c a.val).val = (c b'.val).val by omega)))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  by_cases h0 : decide ((c v0).val < k) = colr v0
  · have hsame : ∀ v, decide ((c v).val < k) = colr v := by
      intro v
      have hv := hparity v
      rw [h0, beq_self_eq_true, beq_iff_eq] at hv
      exact hv
    have hf_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} ≤ N - k :=
      hcard_ge false (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} ≤ k :=
      hcard_lt true (fun v hv => by have := hsame v; rw [hv] at this; simpa using this)
    omega
  · have hdiff : ∀ v, decide ((c v).val < k) = !colr v := by
      intro v
      have hv := hparity v
      have h0f : (decide ((c v0).val < k) == colr v0) = false := by
        cases h1 : decide ((c v0).val < k) <;> cases h2 : colr v0
        · exact absurd (h1.trans h2.symm) h0
        · rfl
        · rfl
        · exact absurd (h1.trans h2.symm) h0
      rw [h0f] at hv
      cases h1 : decide ((c v).val < k) <;> cases h2 : colr v
      · rw [h1, h2] at hv; cases hv
      · rfl
      · rfl
      · rw [h1, h2] at hv; cases hv
    have hf_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = false} ≤ k :=
      hcard_lt false (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    have ht_le : Fintype.card {v : Fin (2 * p) ⊕ (Fin n ⊕ Fin m) // colr v = true} ≤ N - k :=
      hcard_ge true (fun v hv => by have := hdiff v; rw [hv] at this; simpa using this)
    omega

/-- Both Burr lower bounds, for all `n ≥ m ≥ 2` (only `m ≤ n` and `p ≥ 1` are used). -/
theorem ramsey_lower_bound (n m p N : ℕ) (hmn : m ≤ n) (hp : 1 ≤ p)
    (hN : N ∈ ramseyOrders (evenLinkedDoubleStar n m p)) :
    max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) ≤ N := by
  refine max_le ?_ ?_
  · by_contra hlt
    push Not at hlt
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < n + p - 1) = decide (v.val < n + p - 1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_red n m p N (n + p - 1) hp (by omega) (by omega) hred
    · exact no_copy_blue n m p N (n + p - 1) hp ⟨Or.inl (by omega), Or.inr (by omega)⟩ hblue
  · by_contra hlt
    push Not at hlt
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => u ≠ v ∧ (decide (u.val < m + p - 1) = decide (v.val < m + p - 1))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases hN.2 G with hred | hblue
    · exact no_copy_red n m p N (m + p - 1) hp (by omega) (by omega) hred
    · exact no_copy_blue n m p N (m + p - 1) hp ⟨Or.inl (by omega), Or.inl (by omega)⟩ hblue

end OMA.R_ramsey_number_even_linked_double_stars_R1

-- The p = 2 case and conversion from a path with leaves, by @Cameron-Lyons.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/proofs/ramsey-number-even-linked-double-stars.R1.H1.lean (via LTS Wiki)
namespace RamseyELDS
open SimpleGraph
open scoped Classical
open Finset Function Relation
abbrev _G:=SimpleGraph
abbrev _F:=Finset
lemma _dl {α} {s t:_F α} (h:Disjoint s t) {a}:a∈s->a∉t:=fun hx => Finset.disjoint_left.mp h hx
lemma _dlr {α} {s t:_F α} (h:∀ ⦃a⦄, a∈s->a∉t):Disjoint s t:=Finset.disjoint_left.mpr h
lemma _dr {α} {s t:_F α} (h:Disjoint s t) {a}:a∈t->a∉s:=fun hx => Finset.disjoint_right.mp h hx
lemma _me {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s.erase b->a≠b/\a∈s:=mem_erase.mp
lemma _mer {α} [DecidableEq α] {a b:α} {s:_F α}:a≠b/\a∈s->a∈s.erase b:=mem_erase.mpr
lemma _ms {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s \ t->a∈s/\a∉t:=mem_sdiff.mp
lemma _msr {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s/\a∉t->a∈s \ t:=mem_sdiff.mpr
lemma _mi {α} [DecidableEq α] {a b:α} {s:_F α}:a∈insert b s->a=b\/a∈s:=mem_insert.mp
lemma _mio {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s->a∈insert b s:=mem_insert_of_mem
lemma _mis {α} [DecidableEq α] (a:α) (s:_F α):a∈insert a s:=mem_insert_self a s
lemma _mu {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∪t->a∈s\/a∈t:=mem_union.mp
lemma _mul {α} [DecidableEq α] {a:α} {s:_F α} (t:_F α):a∈s->a∈s∪t:=mem_union_left t
lemma _mur {α} [DecidableEq α] {a:α} (s:_F α) {t:_F α}:a∈t->a∈s∪t:=mem_union_right s
lemma _mf {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s.filter p->a∈s/\p a:=mem_filter.mp
lemma _mfr {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s/\p a->a∈s.filter p:=mem_filter.mpr
lemma _mn {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∩t->a∈s/\a∈t:=mem_inter.mp
lemma _mnr {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s/\a∈t->a∈s∩t:=mem_inter.mpr
lemma _mg {α β} [DecidableEq β] {f:α->β} {s:_F α} {b:β}:b∈s.image f->∃ a∈s, f a=b:=mem_image.mp
lemma _mgo {α β} [DecidableEq β] (f:α->β) {s:_F α} {a:α}:a∈s->f a∈s.image f:=mem_image_of_mem f
lemma _ce {α} [DecidableEq α] {s:_F α} {a:α}:a∈s->(s.erase a).card=s.card - 1:=card_erase_of_mem
lemma _csd {α} [DecidableEq α] {s t:_F α}:s⊆t->(t \ s).card+s.card=t.card:=card_sdiff_add_card_eq_card
lemma _cud {α} [DecidableEq α] {s t:_F α}:Disjoint s t->(s∪t).card=s.card+t.card:=card_union_of_disjoint
lemma _esc {α} {s:_F α} {n:ℕ}:n<=s.card->∃ t⊆s, t.card=n:=exists_subset_card_eq
lemma _cp {α} {s:_F α}:0<s.card->s.Nonempty:=card_pos.mp
lemma _clc {α} {s t:_F α}:s⊆t->s.card<=t.card:=card_le_card
lemma _st {α} {s t u:_F α}:s⊆t->t⊆u->s⊆u:=Subset.trans
lemma _es {α} [DecidableEq α] (a:α) (s:_F α):s.erase a⊆s:=erase_subset a s
lemma _ss {α} [DecidableEq α] {s t:_F α}:s \ t⊆s:=sdiff_subset
lemma _cii {α β} [DecidableEq β] (s:_F α) {f:α->β}:Injective f->(s.image f).card=s.card:=card_image_of_injective s
lemma _cin {α} [DecidableEq α] {a:α} {s:_F α}:a∉s->(insert a s).card=s.card+1:=card_insert_of_notMem
def _fe {α:Sort*}:False->α:=False.elim
lemma _fx {n} {a b:Fin n}:a.val=b.val->a=b:=Fin.ext
lemma _nm {a b:ℕ}:a<b->a%b=a:=Nat.mod_eq_of_lt
lemma _nl (a:ℕ) {b:ℕ}:0<b->a%b<b:=Nat.mod_lt a
lemma _la {α} {a:α} {s t:List α}:a∈s++t->a∈s\/a∈t:=List.mem_append.mp
lemma _lc {α} {a b:α} {l:List α}:a∈b::l->a=b\/a∈l:=List.mem_cons.mp
lemma _lf {α} [DecidableEq α] {a:α} {l:List α}:a∈l->a∈l.toFinset:=List.mem_toFinset.mpr
lemma _lfp {α} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset->a∈l:=List.mem_toFinset.mp
lemma _lg {α} {l:List α} {n:ℕ} (h:n<l.length):l[n]'h∈l:=List.getElem_mem h
lemma _cv {n} {a b:Fin n}:a=b->a.val=b.val:=congrArg Fin.val
lemma _isi {α β} [DecidableEq β] {f:α->β} {s:_F α} {t:_F β}:(∀ x∈s, f x∈t)->s.image f⊆t:=image_subset_iff.mpr
lemma _us {α} [DecidableEq α] {s t u:_F α}:s⊆u->t⊆u->s∪t⊆u:=union_subset
lemma _fs {α} (p:α->Prop) [DecidablePred p] (s:_F α):s.filter p⊆s:=filter_subset p s
lemma _sls {α β} [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β] {s:_F α} {f g:α->β}:(∀ i∈s, f i<=g i)->∑ i∈s, f i<=∑ i∈s, g i:=sum_le_sum
noncomputable def _fi {α} {s:_F α} {n:ℕ} (h:s.card=n):Fin n ≃ s:=(Fintype.equivFinOfCardEq (by simp[h])).symm
lemma _dn {c:Prop} [Decidable c] {α:Sort*} {t:c->α} {e:¬c->α} (h:¬c):dite c t e=e h:=dif_neg h
lemma _dp {c:Prop} [Decidable c] {α:Sort*} {t:c->α} {e:¬c->α} (h:c):dite c t e=t h:=dif_pos h
lemma _mc {α} {a b:α} {l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma _mn0 {α} {a:α}:a∉([]:List α):=List.not_mem_nil
lemma _of {a:Prop}:(a\/False) = a:=or_false a
lemma _no {a b:Prop}:¬(a\/b)↔¬a/\¬b:=not_or
lemma _nf:(¬False) = True:=not_false_eq_true
lemma _l0 {α}:([]:List α).length=0:=List.length_nil
lemma _l1 {α} {a:α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma _nd0 {α}:([]:List α).Nodup:=List.nodup_nil
lemma _nd1 {α} {a:α} {l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma _ms0 (n:ℕ):n%n=0:=Nat.mod_self n
lemma _mv {α} [Fintype α] (a:α):a∈(univ:_F α):=mem_univ a
lemma _ip {c:Prop} [Decidable c] {α:Sort*} {t e:α} (h:c):ite c t e=t:=if_pos h
lemma _in {c:Prop} [Decidable c] {α:Sort*} {t e:α} (h:¬c):ite c t e=e:=if_neg h
lemma _ma {α} {a:α} {s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma _ms1 {α} {a b:α}:a∈[b]↔a=b:=List.mem_singleton
lemma _nf0 (n:ℕ):(List.finRange n).Nodup:=List.nodup_finRange n
lemma _tcn {α} [DecidableEq α] {l:List α}:l.Nodup->l.toFinset.card=l.length:=List.toFinset_card_of_nodup
lemma _za (n:ℕ):0+n=n:=Nat.zero_add n
lemma _am (a b:ℕ):(a+b)%b=a%b:=Nat.add_mod_right a b
lemma _mm (a b c:ℕ):(a%b+c)%b=(a+c)%b:=Nat.mod_add_mod a b c
lemma _at (a:Prop):(a/\True) = a:=and_true a
lemma _ta (a:Prop):(True/\a) = a:=true_and a
lemma _sx {α} {p:α->Prop} {a b:Subtype p}:a.1=b.1->a=b:=Subtype.ext
lemma _me0 {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s.erase b↔a≠b/\a∈s:=mem_erase
lemma _ms2 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s \ t↔a∈s/\a∉t:=mem_sdiff
lemma _mf0 {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s.filter p↔a∈s/\p a:=mem_filter
lemma _mn1 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∩t↔a∈s/\a∈t:=mem_inter
lemma _mi0 {α} [DecidableEq α] {a b:α} {s:_F α}:a∈insert b s↔a=b\/a∈s:=mem_insert
lemma _mu0 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∪t↔a∈s\/a∈t:=mem_union
lemma _gm {α β} {f:α->β} {l:List α} {i:ℕ} (h:i<(l.map f).length):(l.map f)[i]'h=f (l[i]'(by simpa using h)):=by simp
lemma _vc {n m:ℕ} (h:n=m) (i:Fin n):(Fin.cast h i).val=i.val:=Fin.val_cast h i
lemma _mm0 {α β} {f:α->β} {l:List α} {b:β}:b∈l.map f↔∃ a∈l, f a=b:=List.mem_map
lemma _la0 {α} {s t:List α}:(s++t).length=s.length+t.length:=List.length_append
lemma _cil {α} [DecidableEq α] (a:α) (s:_F α):(insert a s).card<=s.card+1:=card_insert_le a s
lemma _is {α} [DecidableEq α] {a:α} {s t:_F α}:a∈t->s⊆t->insert a s⊆t:=insert_subset
lemma _isl {α} [DecidableEq α] {s₁ s₂:_F α}:s₁∩s₂⊆s₁:=inter_subset_left
lemma _isr {α} [DecidableEq α] {s₁ s₂:_F α}:s₁∩s₂⊆s₂:=inter_subset_right
lemma _sad {α β} [AddCommMonoid β] {s:_F α} {f g:α->β}:∑ x∈s, (f x+g x)=∑ x∈s, f x+∑ x∈s, g x:=sum_add_distrib
lemma _ese {α} [DecidableEq α] (a:α) {s t:_F α}:s⊆t->s.erase a⊆t.erase a:=erase_subset_erase a
lemma _dil {α} [DecidableEq α] {a:α} {s t:_F α}:Disjoint (insert a s) t↔a∉t/\Disjoint s t:=disjoint_insert_left
lemma _dir {α} [DecidableEq α] {a:α} {s t:_F α}:Disjoint s (insert a t)↔a∉s/\Disjoint s t:=disjoint_insert_right
lemma _dul {α} [DecidableEq α] {s t u:_F α}:Disjoint (s∪t) u↔Disjoint s u/\Disjoint t u:=disjoint_union_left
lemma _dur {α} [DecidableEq α] {s t u:_F α}:Disjoint s (t∪u)↔Disjoint s t/\Disjoint s u:=disjoint_union_right
lemma _ssi {α} {a:α} {s:_F α}:{a}⊆s↔a∈s:=singleton_subset_iff
lemma _mtf {α} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
lemma _fcf (n:ℕ):Fintype.card (Fin n)=n:=Fintype.card_fin n
lemma _sc {α β} [AddCommMonoid β] (s:_F α) (b:β):∑ _∈s, b=s.card • b:=sum_const b
lemma _gz {α} {a:α} {l:List α} (h:0<(a::l).length):(a::l)[0]'h=a:=rfl
lemma _gs {α} (a:α) (l:List α) (i:ℕ) (h:i+1<(a::l).length):(a::l)[i+1]'h=l[i]'(by simpa using h):=rfl
lemma _lr {α} (l:List α):l.reverse.length=l.length:=List.length_reverse
lemma _ld {α} (n:ℕ) (l:List α):(l.drop n).length=l.length - n:=List.length_drop
lemma _ccu {α} [Fintype α]:(univ:_F α).card=Fintype.card α:=card_univ
lemma _cfl {α} (p:α->Prop) [DecidablePred p] (s:_F α):(s.filter p).card=∑ a∈s, if p a then 1 else 0:=card_filter p s
lemma _eqc {α} {s t:_F α}:s⊆t->t.card<=s.card->s=t:=eq_of_subset_of_card_le
lemma _sm (a b:ℕ):a • b=a*b:=smul_eq_mul a b
lemma _alr {a b:ℕ}:a<=b->∀ c, a+c<=b+c:=Nat.add_le_add_right
lemma _sc2 {α β} [AddCommMonoid β] {s t:_F α} {f g:α->β}:s=t->(∀ x∈t, f x=g x)->∑ x∈s, f x=∑ x∈t, g x:=sum_congr
lemma _cme {α} [DecidableEq α] {s:_F α} {a:α}:a∉s->s.erase a=s:=erase_eq_of_notMem
lemma _cil2 {α β} [DecidableEq β] {s:_F α} {f:α->β}:(s.image f).card<=s.card:=card_image_le
lemma _cfn (n:ℕ):(univ:_F (Fin n)).card=n:=card_fin n
lemma _nme {α} [DecidableEq α] (a:α) (s:_F α):a∉s.erase a:=notMem_erase a s
lemma _su {α} [Fintype α] (s:_F α):s⊆univ:=subset_univ s
lemma _ie {α} [DecidableEq α] {s:_F α} {a:α}:a∈s->insert a (s.erase a)=s:=insert_erase
lemma _mfr0 {n:ℕ} (a:Fin n):a∈List.finRange n:=List.mem_finRange a
lemma _am0 (a b n:ℕ):(a+b)%n=(a%n+b%n)%n:=Nat.add_mod a b n
lemma _mm1 (a n:ℕ):a%n%n=a%n:=Nat.mod_mod a n
lemma _fsf {α} (p:α->Prop) [DecidablePred p] {s t:_F α}:s⊆t->s.filter p⊆t.filter p:=filter_subset_filter p
lemma _mg0 {α β} [DecidableEq β] {f:α->β} {s:_F α} {b:β}:b∈s.image f↔∃ a∈s, f a=b:=mem_image
lemma _ms3 {α} [DecidableEq α] {a b:α}:a∈({b}:_F α)↔a=b:=mem_singleton
lemma _olc {α} {s:_F α}:1<s.card↔∃ a∈s, ∃ b∈s, a≠b:=one_lt_card
lemma _mr {α} {a:α} {l:List α}:a∈l.reverse↔a∈l:=List.mem_reverse
lemma _cp0 {α} {s:_F α}:0<s.card↔s.Nonempty:=card_pos
lemma _lt0 {α} [Preorder α] {a b c:α}:a<=b->b<=c->a<=c:=le_trans
lemma _sz (n:ℕ):n - 0=n:=Nat.sub_zero n
lemma _cui {α} [DecidableEq α] (s t:_F α):(s∪t).card+(s∩t).card=s.card+t.card:=card_union_add_card_inter s t
section BasicPlain
variable {V:Type*}
noncomputable def _2 (G:_G V) (S:_F V) (u:V):_F V :=
 S.filter (G.Adj u)
noncomputable def _0 (G:_G V) (S:_F V) (u:V):ℕ :=
 (_2 G S u).card
lemma _1 {G:_G V} {S:_F V} {u v:V} : v∈_2 G S u↔v∈S/\G.Adj u v:=by simp[_2]
lemma _4 {G:_G V} {S:_F V} {u:V} : _2 G S u⊆S :=
 _fs _ _
lemma _o {G:_G V} {S:_F V} {u:V} : u∉_2 G S u:=by simp[_2]
lemma _0H {G:_G V} {S T:_F V} {u:V} (h:S⊆T) : _2 G S u⊆_2 G T u :=
 _fsf _ h
lemma _Y {G:_G V} {S T:_F V} {u:V} (h:S⊆T) : _0 G S u<=_0 G T u :=
 _clc (_0H h)
lemma _0m {G:_G V} {S:_F V} {u:V} : _0 G S u<=S.card :=
 _clc _4
lemma _L (G:_G V) (A B:_F V) : ∑ a∈A,_0 G B a=∑ b∈B,_0 G A b:=by
 simp only[_0,_2,_cfl];rw[sum_comm];refine _sc2 rfl fun b _=>_sc2 rfl fun a _=>?_
 by_cases h : G.Adj a b
 . simp[h,h.symm]
 . have h':¬ G.Adj b a:=fun q=>h q.symm;simp[h,h']
lemma _0C (G:_G V) (S:_F V) (u:V) : _0 Gᶜᶜ S u=_0 G S u:=by simp[_0,_2]
lemma _3 {S:_F V} (h:2<=S.card) : ∃ a∈S,∃ b∈S,a≠b:=by
 obtain ⟨a,z,b,w,q⟩:=Finset.one_lt_card.mp (by omega:1<S.card);exact ⟨a,z,b,w,q⟩
def _E (G:_G V) (n m p:ℕ):Prop :=
 ∃ (hp:1<=p) (P:Fin (2*p)->V) (L0 L1:_F V),
  Injective P /\
  (∀ (i:ℕ) (hi:i+1<2*p),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) /\
  n<=L0.card /\
  m<=L1.card /\
  Disjoint L0 L1 /\
  (∀ i,P i∉L0) /\
  (∀ i,P i∉L1) /\
  (∀ x∈L0,G.Adj (P ⟨0,by omega⟩) x) /\
  (∀ y∈L1,G.Adj (P ⟨2*p - 1,by omega⟩) y)
def _M (G:_G V) (n m p:ℕ):Prop :=
 _E G n m p\/_E Gᶜ n m p
lemma _E.mono {G:_G V} {n n' m m' p:ℕ} (h:_E G n m p) (o:n'<=n) (hm:m'<=m) : _E G n' m' p:=by
 rcases h with ⟨hp,P,L0,L1,w,f,r,q,d,l,z,g,e⟩;exact ⟨hp,P,L0,L1,w,f,_lt0 o r,_lt0 hm q,d,l,z,g,e⟩
lemma _E.symm {G:_G V} {n m p:ℕ} (h:_E G n m p):_E G m n p:=by
 rcases h with ⟨hp,P,L0,L1,hP,r,l,o,q,g,f,h0,h1⟩;let Q:Fin (2*p)->V:=fun i=>P ⟨2*p - 1 - i.val,by omega⟩;refine ⟨hp,Q,L1,L0,?_,?_,o,l,q.symm,?_,?_,?_,?_⟩
 . intro i j e
   have:=hP e
   ext;simp only[Fin.mk.injEq] at this;omega
 . intro i hi;have z:(2*p - 1 - (i+1))+1<2*p:=(by omega);have ha:=r (2*p - 1 - (i+1)) z
   have w:(⟨(2*p - 1 - (i+1))+1,z⟩:Fin (2*p)) =
    ⟨2*p - 1 - i,by omega⟩:=by ext;simp;omega
   rw[w] at ha;exact ha.symm
 . intro i;exact f _
 . intro i;exact g _
 . intro y hy;have w:(⟨2*p - 1 - 0,by omega⟩:Fin (2*p))=⟨2*p - 1,by omega⟩:=by ext;simp
   simpa[Q,w] using h1 y hy
 . intro x d;have w:(⟨2*p - 1 - (2*p - 1),by omega⟩:Fin (2*p))=⟨0,by omega⟩:=by ext;simp
   simpa[Q,w] using h0 x d
lemma _M.of_compl {G:_G V} {n m p:ℕ} (h:_M Gᶜ n m p):_M G n m p:=by
 rcases h with q|z
 . exact Or.inr q
 . rw[compl_compl] at z;exact Or.inl z
lemma _M.symm {G:_G V} {n m p:ℕ} (h:_M G n m p):_M G m n p :=
 h.elim (fun h1=>Or.inl h1.symm) (fun h2=>Or.inr h2.symm)
lemma _E.to_isContained {G:_G V} {n m p:ℕ} (h:_E G n m p):OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar n m p ⊑ G:=by
 rcases h with ⟨hp,P,L0,L1,hP,q2,q7,q6,e,q4,q5,h0,h1⟩;obtain ⟨S0,q,g⟩:=_esc q7;obtain ⟨S1,w,l⟩:=_esc q6;let e0:Fin n ≃ S0:=_fi g;let e1:Fin m ≃ S1:=_fi l
 let f:Fin (2*p) ⊕ (Fin n ⊕ Fin m)->V:=fun x =>
  match x with
  |.inl i=>P i
  |.inr (.inl a)=>(e0 a).1
  |.inr (.inr b)=>(e1 b).1
 have q0:Injective f:=by
  intro x y r;rcases x with i|(a|b)<;>rcases y with j|(a'|b')
  . exact congrArg Sum.inl (hP r)
  . exfalso;change P i=(e0 a').1 at r;exact q4 i (q (r▸(e0 a').2))
  . exfalso;change P i=(e1 b').1 at r;exact q5 i (w (r▸(e1 b').2))
  . exfalso;change (e0 a).1=P j at r;exact q4 j (q (r.symm▸(e0 a).2))
  . change (e0 a).1=(e0 a').1 at r;exact congrArg (fun z=>Sum.inr (Sum.inl z)) (e0.injective (_sx r))
  . exfalso;change (e0 a).1=(e1 b').1 at r;exact _dl e (q (e0 a).2) (w (r▸(e1 b').2))
  . exfalso;change (e1 b).1=P j at r;exact q5 j (w (r.symm▸(e1 b).2))
  . exfalso;change (e1 b).1=(e0 a').1 at r;exact _dl e (q (r▸(e0 a').2)) (w (e1 b).2)
  . change (e1 b).1=(e1 b').1 at r;exact congrArg (fun z=>Sum.inr (Sum.inr z)) (e1.injective (_sx r))
 have d:∀ u v,(OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar n m p).Adj u v->G.Adj (f u) (f v):=by
  intro u v huv;rw[OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar,SimpleGraph.fromRel_adj] at huv
  have q1:∀ x y,(match x,y with
   |Sum.inl i,Sum.inl j=>(pathGraph (2*p)).Adj i j
   |Sum.inl i,Sum.inr (Sum.inl _)=>i.val=0
   |Sum.inl i,Sum.inr (Sum.inr _)=>i.val+1=2*p
   |_,_=>False)->G.Adj (f x) (f y):=by
   intro x y hr;rcases x with i|(a|b)<;>rcases y with j|(a'|b')
   . dsimp only at hr;rw[pathGraph_adj] at hr;rcases hr with h1'|h2'
     . have hi:i.val+1<2*p:=(by omega);have q3:j=⟨i.val+1,hi⟩:=_fx (by dsimp;omega);rw[q3];simpa[f] using q2 i.val hi
     . have hj:j.val+1<2*p:=(by omega);have o:i=⟨j.val+1,hj⟩:=_fx (by dsimp;omega);rw[o];exact (by simpa[f] using q2 j.val hj:G.Adj (P j) (P ⟨j.val+1,hj⟩)).symm
   . dsimp only at hr;have o:i=⟨0,by omega⟩:=_fx hr;rw[o];exact h0 (e0 a').1 (q (e0 a').2)
   . dsimp only at hr;have o:i=⟨2*p - 1,by omega⟩:=_fx (by dsimp;omega);rw[o];exact h1 (e1 b').1 (w (e1 b').2)
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
  rcases huv.2 with r|q8
  . exact q1 u v r
  . exact (q1 v u q8).symm
 exact ⟨⟨⟨f,fun {u v} h=>d u v h⟩,q0⟩⟩
lemma _07 {G:_G V} {n m:ℕ} {v0 v1 v2 v3:V} {L0 L1:_F V} (q4:v0≠v1) (q2:v0≠v2) (q1:v0≠v3) (q3:v1≠v2) (q0:v1≠v3) (d:v2≠v3) (qb:G.Adj v0 v1) (q6:G.Adj v1 v2) (q5:G.Adj v2 v3) (qa:n<=L0.card) (q7:m<=L1.card) (z:Disjoint L0 L1) (o:v0∉L0) (r:v1∉L0) (g:v2∉L0) (l:v3∉L0) (w:v0∉L1) (e:v1∉L1) (h:v2∉L1) (f:v3∉L1) (q9:∀ x∈L0,G.Adj v0 x) (q8:∀ y∈L1,G.Adj v3 y) : _E G n m 2:=by
 let P:Fin (2*2)->V:=fun i =>
  match i.val with
  |0=>v0
  |1=>v1
  |2=>v2
  |_=>v3
 refine ⟨by omega,P,L0,L1,?_,?_,qa,q7,z,?_,?_,?_,?_⟩
 . intro i j q;rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
   interval_cases i<;>interval_cases j<;>simp[P] at q ⊢ <;>
    first|rfl|exact _fe (q4 q)|exact _fe (q2 q)|exact _fe (q1 q)|exact _fe (q3 q)|exact _fe (q0 q)|exact _fe (d q)|exact _fe (q4 q.symm)|exact _fe (q2 q.symm)|exact _fe (q1 q.symm)|exact _fe (q3 q.symm)|exact _fe (q0 q.symm)|exact _fe (d q.symm)
 . intro i hi;have hi':i<3:=by omega
   interval_cases i<;>simp[P,qb,q6,q5]
 . intro ⟨i,hi⟩;interval_cases i<;>simp[P,o,r,g,l]
 . intro ⟨i,hi⟩;interval_cases i<;>simp[P,w,e,h,f]
 . simpa[P] using q9
 . simpa[P] using q8
lemma _7 {G:_G V} {n m:ℕ} {v0 v1 v2 v3 v4 v5:V} {L0 L1:_F V} (g:([v0,v1,v2,v3,v4,v5]:List V).Nodup) (q3:G.Adj v0 v1) (l:G.Adj v1 v2) (o:G.Adj v2 v3) (q2:G.Adj v3 v4) (q0:G.Adj v4 v5) (d:n<=L0.card) (h:m<=L1.card) (q:Disjoint L0 L1) (w:∀ x∈([v0,v1,v2,v3,v4,v5]:List V),x∉L0) (z:∀ x∈([v0,v1,v2,v3,v4,v5]:List V),x∉L1) (f:∀ x∈L0,G.Adj v0 x) (e:∀ y∈L1,G.Adj v5 y) : _E G n m 3:=by
 let L:List V:=[v0,v1,v2,v3,v4,v5];let P:Fin (2*3)->V:=fun i=>L[i.val]'(by simp[L]);refine ⟨by omega,P,L0,L1,?_,?_,d,h,q,?_,?_,?_,?_⟩
 . intro i j q1
   have r:(⟨i.val,by simp[L]⟩:Fin L.length)=⟨j.val,by simp[L]⟩ :=
    (List.nodup_iff_injective_getElem.mp g) q1
   exact _fx (by simpa using _cv r)
 . intro i hi;have hi':i<5:=by omega
   interval_cases i<;>simp[P,L,q3,l,o,q2,q0]
 . intro i;exact w (P i) (_lg _)
 . intro i;exact z (P i) (_lg _)
 . simpa[P,L] using f
 . simpa[P,L] using e
def _0v (G:_G V) (S:_F V) (t m:ℕ):Prop :=
 ∃ (ht:1<=t) (P:Fin t->V) (L:_F V),
  Injective P /\
  (∀ i,P i∈S) /\
  (∀ (i:ℕ) (hi:i+1<t),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) /\
  L⊆S /\
  m<=L.card /\
  (∀ i,P i∉L) /\
  (∀ x∈L,G.Adj (P ⟨0,by omega⟩) x)
def _c (G:_G V) (s t:ℕ):Prop :=
 ∃ (u v:V) (A B:_F V),
  u≠v/\Disjoint A B/\u∉A/\u∉B/\v∉A/\v∉B /\
  A.card=s/\B.card=t /\
  (∀ a∈A,G.Adj u a)/\(∀ b∈B,G.Adj v b)
lemma _c.symm {G:_G V} {s t:ℕ} (h:_c G s t):_c G t s:=by
 rcases h with ⟨u,v,A,B,huv,q,huA,huB,hvA,hvB,w,z,r,o⟩;exact ⟨v,u,B,A,huv.symm,q.symm,hvB,hvA,huB,huA,z,w,o,r⟩
lemma _c.mono {G:_G V} {s s' t t':ℕ} (h:_c G s t) (hs:s'<=s) (ht:t'<=t) : _c G s' t':=by
 rcases h with ⟨u,v,A,B,huv,o,huA,huB,hvA,hvB,hA,hB,g,l⟩;obtain ⟨A',q,r⟩:=_esc (by omega:s'<=A.card);obtain ⟨B',z,w⟩:=_esc (by omega:t'<=B.card);exact ⟨u,v,A',B',huv,o.mono q z,fun h=>huA (q h),fun h=>huB (z h),fun h=>hvA (q h),fun h=>hvB (z h),r,w,fun a h=>g a (q h),fun b h=>l b (z h)⟩
end BasicPlain
section BasicDecEq
variable {V:Type*}
lemma _0E {G:_G V} {S:_F V} {u:V} : _2 G S u⊆S.erase u:=by
 intro v q;rw[_1] at q;exact _mer ⟨(G.ne_of_adj q.2).symm,q.1⟩
lemma _0Q {G:_G V} {S:_F V} {u:V} : _2 Gᶜ S u=(S.erase u) \ _2 G S u:=by
 ext v;simp only[_1,_ms2,_me0,compl_adj];constructor
 . rintro ⟨w,hne,q⟩;exact ⟨⟨hne.symm,w⟩,fun h=>q h.2⟩
 . rintro ⟨⟨hne,w⟩,q⟩;exact ⟨w,hne.symm,fun z=>q ⟨w,z⟩⟩
lemma _00 {G:_G V} {S:_F V} {u:V} : _0 G S u+_0 Gᶜ S u=(S.erase u).card:=by
 unfold _0;rw[_0Q,add_comm];exact _csd _0E
lemma _5 {G:_G V} {S:_F V} {u:V} (q:u∉S) : _0 G S u+_0 Gᶜ S u=S.card:=by rw[_00,_cme q]
lemma _C {G:_G V} {S:_F V} {u:V} (q:u∈S) : _0 G S u+_0 Gᶜ S u=S.card - 1:=by rw[_00,_ce q]
lemma _q {G:_G V} {S T:_F V} {u:V} : _0 G S u<=_0 G (S \ T) u+T.card:=by
 have q:_2 G S u⊆_2 G (S \ T) u∪T:=by
  intro v w;rw[_1] at w
  by_cases z : v∈T
  . exact _mur _ z
  . exact _mul _ (_1.mpr ⟨_msr ⟨w.1,z⟩,w.2⟩)
 calc _0 G S u<=(_2 G (S \ T) u∪T).card:=_clc q
   _ <=_0 G (S \ T) u+T.card:=Finset.card_union_le _ _
lemma _d {G:_G V} {S T:_F V} {u:V} (h:Disjoint S T) : _0 G (S∪T) u=_0 G S u+_0 G T u:=by
 unfold _0 _2;rw[Finset.filter_union,_cud];exact h.mono (_fs _ _) (_fs _ _)
lemma _H {S:_F V} (h:3<=S.card) : ∃ a∈S,∃ b∈S,∃ c∈S,a≠b/\a≠c/\b≠c:=by
 obtain ⟨a,r⟩:=_cp (by omega:0<S.card);have w:2<=(S.erase a).card:=by rw[_ce r];omega
 obtain ⟨b,o,c,z,q⟩:=_3 w;rw[_me0] at o z;exact ⟨a,r,b,o.2,c,z.2,o.1.symm,z.1.symm,q⟩
lemma _P {G:_G V} {S:_F V} {s:ℕ} (q7:∀ v∈S,s<=_0 G S v) {z:V} (hz:z∈S) : ∃ P:Fin (s+1)->V, P ⟨0,by omega⟩=z /\ Injective P /\ (∀ i,P i∈S) /\ (∀ (i:ℕ) (hi:i+1<s+1),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)):=by
 suffices h:∀ k ≤ s,∃ P:Fin (k+1)->V,
  P ⟨0,by omega⟩=z /\
  Injective P /\
  (∀ i,P i∈S) /\
  (∀ (i:ℕ) (hi:i+1<k+1),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) from
  h s le_rfl
 intro k
 induction k with
 |zero =>
  intro _;refine ⟨fun _=>z,rfl,?_,fun _=>hz,fun i hi=>by omega⟩;intro a b _;exact _fx (by omega)
 |succ k ih =>
  intro hk;obtain ⟨P,qb,f,q9,q1⟩:=ih (by omega);let e:_F V:=univ.image P;have q6:e.card=k+1:=(by rw[_cii _ f,_cfn]);let q:V:=P ⟨k,by omega⟩;have d:q∈S:=q9 ⟨k,by omega⟩;have q4:s<=_0 G S q:=q7 q d
  have hne:(_2 G S q \ e).Nonempty:=by
   apply _cp
   have q8:_2 G S q⊆(_2 G S q \ e)∪(e.erase q):=by
    intro w hw
    by_cases g : w∈e
    . refine _mur _ (_mer ⟨?_,g⟩);intro q3;subst q3;exact _o hw
    . exact _mul _ (_msr ⟨hw,g⟩)
   have qa:=_lt0 (_clc q8) (Finset.card_union_le _ _);have o:q∈e:=_mgo P (_mv _);have q5:(e.erase q).card=k:=by rw[_ce o,q6];omega
   unfold _0 at q4;omega
  obtain ⟨w,hw⟩:=hne;rw[_ms2,_1] at hw;have r:∀ i:Fin (k+1),P i≠w:=by intro i q3;exact hw.2 (Finset.mem_image.mpr ⟨i,_mv _,q3⟩)
  let Q:Fin (k+2)->V:=fun i =>
   if l:i.val<k+1 then P ⟨i.val,l⟩ else w
  refine ⟨Q,?_,?_,?_,?_⟩
  . show (if l:0<k+1 then P ⟨0,l⟩ else w)=z;rw[_dp (Nat.zero_lt_succ k)];exact qb
  . intro i j q0
    by_cases hi : i.val<k+1<;>by_cases hj : j.val<k+1
    . simp only[Q,hi,hj,↓reduceDIte] at q0
      have:=f q0;exact _fx (by simpa using _cv this)
    . simp only[Q,hi,hj,↓reduceDIte] at q0;exact _fe (r ⟨i.val,hi⟩ q0)
    . simp only[Q,hi,hj,↓reduceDIte] at q0;exact _fe (r ⟨j.val,hj⟩ q0.symm)
    . exact _fx (by omega)
  . intro i;dsimp only[Q]
    split_ifs with hi
    . exact q9 ⟨i.val,hi⟩
    . exact hw.1.1
  . intro i hi;dsimp only[Q]
    by_cases l : i+1<k+1
    . have hlt':i<k+1:=(by omega);rw[_dp hlt',_dp l];exact q1 i l
    . have qc:i=k:=(by omega);have q2:i<k+1:=(by omega);rw[_dp q2,_dn l];have q3:(⟨i,q2⟩:Fin (k+1))=⟨k,by omega⟩:=_fx qc;rw[q3];exact hw.1.2
lemma _0a {G:_G V} {S:_F V} {t m:ℕ} (ht:2<=t) (qA:t<=m+2) (r:S.card*(m+t - 2)<∑ v∈S,_0 G S v) : _0v G S t m:=by
 suffices q9:∃ H:_F V,H⊆S/\H.Nonempty /\
  (∀ v∈H,t - 1<=_0 G H v) /\
  ∃ z∈H,m+t - 1<=_0 G H z by
  rcases q9 with ⟨H,qb,_,qf,z,qw,qa⟩
  obtain ⟨P,qk,q7,qs,q6⟩:=_P (G:=G) (S:=H)
   (s:=t - 1) qf qw
  let Q:Fin t->V:=fun i=>P ⟨i.val,by omega⟩;let q2:_F V:=univ.image Q
  have g:Injective Q:=fun a b qo=>by
   have:=q7 qo;exact _fx (by simpa using _cv this)
  have q:q2.card=t:=(by rw[_cii _ g,_cfn]);let L:_F V:=_2 G H z \ q2
  have e:z∈q2:=by
   refine Finset.mem_image.mpr ⟨⟨0,by omega⟩,_mv _,?_⟩;simpa[Q] using qk
  have q0:m<=L.card:=by
   have qg:_2 G H z⊆L∪(q2.erase z):=by
    intro w hw
    by_cases ql : w∈q2
    . refine _mur _ (_mer ⟨?_,ql⟩);intro qx;subst qx;exact _o hw
    . exact _mul _ (_msr ⟨hw,ql⟩)
   have h1:=_lt0 (_clc qg) (Finset.card_union_le _ _);have h2:(q2.erase z).card=t - 1:=(by rw[_ce e,q]);unfold _0 at qa;omega
  refine ⟨by omega,Q,L,g,fun i=>qb (qs _),fun i hi=>q6 i (by omega),
   _st _ss (_st _4 qb),
   q0,fun i qq=>(_ms qq).2 (_mgo Q (_mv i)),?_⟩
  intro x hx;have qn:Q ⟨0,by omega⟩=z:=(by simpa[Q] using qk);rw[qn];exact (_1.mp (_ms hx).1).2
 revert S;intro S
 induction hcard:S.card using Nat.strong_induction_on generalizing S with
 |h N ih =>
  intro r
  by_cases q1 : ∀ v∈S,t - 1<=_0 G S v
  . have hne:S.Nonempty:=by
     apply _cp
     by_contra h0;have qp:S.card=0:=(by omega);rw[Finset.card_eq_zero.mp qp] at r;simp at r
    have qm:∃ z∈S,m+t - 1<=_0 G S z:=by
     by_contra qc;push Not at qc
     have qu:∑ v∈S,_0 G S v<=∑ _v∈S,(m+t - 2) :=
      _sls fun v hv=>by have:=qc v hv;omega
     rw[_sc,_sm,hcard] at qu;omega
    exact ⟨S,Finset.Subset.refl _,hne,q1,qm⟩
  . push Not at q1;obtain ⟨w,q5,qh⟩:=q1;let S':=S.erase w;have l:S'.card=N - 1:=(by rw[_ce q5,hcard]);have qj:0<N:=by rw[<- hcard];exact Finset.card_pos.mpr ⟨w,q5⟩
    have q3:∑ v∈S,_0 G S v=∑ v∈S',_0 G S' v+2*_0 G S w:=by
     have h1:_0 G S w+∑ v∈S',_0 G S v=∑ v∈S,_0 G S v :=
      add_sum_erase _ _ q5
     have qe:∑ v∈S',_0 G S v=∑ v∈S',_0 G S' v+_0 G S w:=by
      have qy:∀ v∈S',_0 G S v=_0 G S' v+(if G.Adj v w then 1 else 0):=by
       intro v hv;unfold _0 _2
       have q8:S.filter (G.Adj v) =
        if G.Adj v w then insert w (S'.filter (G.Adj v)) else S'.filter (G.Adj v):=by
        ext x
        by_cases o : G.Adj v w
        . simp only[o,↓reduceIte,_mf0,_mi0,_me0,S'];constructor
          . rintro ⟨d,f⟩
            by_cases qi : x=w
            . exact Or.inl qi
            . exact Or.inr ⟨⟨qi,d⟩,f⟩
          . rintro (rfl|⟨⟨_,d⟩,f⟩)
            . exact ⟨q5,o⟩
            . exact ⟨d,f⟩
        . simp only[o,↓reduceIte,_mf0,_me0,S'];constructor
          . rintro ⟨d,f⟩;refine ⟨⟨?_,d⟩,f⟩;intro rfl;exact o f
          . rintro ⟨⟨_,d⟩,f⟩;exact ⟨d,f⟩
       rw[q8]
       split_ifs with o
       . rw[_cin];simp[S']
       . simp
      rw[_sc2 rfl qy,_sad];congr 1
      have qr:_0 G S w=∑ v∈S',(if G.Adj v w then 1 else 0):=by
       unfold _0 _2;rw[_cfl,<- add_sum_erase _ _ q5];have qc:¬ G.Adj w w:=G.loopless.irrefl w;simp only[qc,↓reduceIte,zero_add];refine _sc2 rfl fun v _=>?_
       by_cases h : G.Adj w v
       . simp[h,h.symm]
       . have h':¬ G.Adj v w:=fun h2=>h h2.symm;simp[h,h']
      exact qr.symm
     omega
    have qz:2*_0 G S w<=m+t - 2:=by omega
    have hsum':(N - 1)*(m+t - 2)<∑ v∈S',_0 G S' v:=by
     have qv:N*(m+t - 2)=(N - 1)*(m+t - 2)+(m+t - 2):=by
      cases N with
      |zero=>omega
      |succ k=>simp[Nat.add_mul]
     omega
    obtain ⟨H,hHS',qd,q4,qt⟩:=ih (N - 1) (by omega) l hsum';exact ⟨H,_st hHS' (_es w S),qd,q4,qt⟩
end BasicDecEq
section DisjointStars
variable {V:Type*} [Fintype V]
lemma _6 {G:_G V} {u:V} : _0 G univ u+_0 Gᶜ univ u=Fintype.card V - 1:=by simpa using _C (G:=G) (S:=univ) (_mv u)
lemma _s {G:_G V} {s t:ℕ} {u v:V} (huv:u≠v) (hu:s<=(_2 G (univ.erase v) u).card) (hv:t<=(_2 G (univ.erase u) v).card) (q1:s+t<=(_2 G (univ.erase v) u∪_2 G (univ.erase u) v).card) : _c G s t:=by
 let Nu:=_2 G (univ.erase v) u;let Nv:=_2 G (univ.erase u) v;let A_only:=Nu \ Nv;let B_only:=Nv \ Nu;let AB:=Nu∩Nv;have q0:Nu=A_only∪AB:=(Finset.sdiff_union_inter Nu Nv).symm
 have d:Nv=B_only∪AB:=by
  have:Nv=(Nv \ Nu)∪(Nv∩Nu):=(Finset.sdiff_union_inter Nv Nu).symm;rw[Finset.inter_comm] at this;exact this
 have o:Disjoint A_only AB:=Finset.disjoint_sdiff_inter Nu Nv
 have g:Disjoint B_only AB:=by
  have:Disjoint (Nv \ Nu) (Nv∩Nu):=Finset.disjoint_sdiff_inter Nv Nu;rw[Finset.inter_comm] at this;exact this
 have w:Disjoint A_only B_only :=
  _dlr fun x qg qh=>(_ms qg).2 (_ms qh).1
 have qc:Nu.card=A_only.card+AB.card:=(by rw[q0,_cud o]);have qa:Nv.card=B_only.card+AB.card:=by rw[d,_cud g]
 have q8:(Nu∪Nv).card=A_only.card+B_only.card+AB.card:=by
  have h1:=_cui Nu Nv;change (Nu∪Nv).card+AB.card=Nu.card+Nv.card at h1;omega
 have hu':s<=Nu.card:=hu;have hv':t<=Nv.card:=hv;have hunion':s+t<=(Nu∪Nv).card:=q1;let a1:=min s A_only.card;let a2:=s - a1;let b1:=min t B_only.card;let b2:=t - b1;have qf:a1<=A_only.card:=Nat.min_le_right _ _;have qe:b1<=B_only.card:=Nat.min_le_right _ _;have qb:a2+b2<=AB.card:=(by omega);obtain ⟨A1,e,q4⟩:=_esc qf;obtain ⟨B1,f,q5⟩:=_esc qe;obtain ⟨C,q7,qd⟩:=_esc qb;obtain ⟨A2,q2,q6⟩:=_esc (by omega:a2<=C.card);let B2:=C \ A2
 have q3:B2.card=b2:=by
  have hs:=_csd q2;change B2.card+A2.card=C.card at hs;omega
 let A:=A1∪A2;let B:=B1∪B2;have q:A2⊆AB:=_st q2 q7;have z:B2⊆AB:=_st _ss q7;have r:A⊆Nu:=by rw[q0];exact Finset.union_subset_union e q
 have l:B⊆Nv:=by rw[d];exact Finset.union_subset_union f z
 have hAcard:A.card=s:=by rw[_cud (o.mono e q),q4,q6];omega
 have hBcard:B.card=t:=by rw[_cud (g.mono f z),q5,q3];omega
 have q9:Disjoint A B:=by
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,Finset.disjoint_union_right.mpr ?_⟩
  . exact ⟨w.mono e f,o.mono e z⟩
  . exact ⟨g.symm.mono q f,Finset.disjoint_sdiff⟩
 refine ⟨u,v,A,B,huv,q9,?_,?_,?_,?_,hAcard,hBcard,?_,?_⟩
 . intro h;exact _o (r h)
 . intro h;exact (_me (_1.mp (l h)).1).1 rfl
 . intro h;exact (_me (_1.mp (r h)).1).1 rfl
 . intro h;exact _o (l h)
 . intro a ha;exact (_1.mp (r ha)).2
 . intro b hb;exact (_1.mp (l hb)).2
lemma _Z {G:_G V} {u v:V} (huv:u≠v) : (_2 Gᶜ (univ.erase v) u∪_2 Gᶜ (univ.erase u) v).card + (_2 G univ u∩_2 G univ v).card=Fintype.card V - 2:=by
 let W:=(univ.erase u).erase v
 have z:W.card=Fintype.card V - 2:=by
  rw[_ce (_mer ⟨huv.symm,_mv v⟩),_ce (_mv u),_ccu];omega
 let U:=_2 Gᶜ (univ.erase v) u∪_2 Gᶜ (univ.erase u) v;let I:=_2 G univ u∩_2 G univ v
 have r:U⊆W:=by
  intro x hx;rcases _mu hx with e|d
  . rw[_1] at e;exact _mer ⟨(_me e.1).1,_mer ⟨(Gᶜ.ne_of_adj e.2).symm,_mv x⟩⟩
  . rw[_1] at d;exact _mer ⟨(Gᶜ.ne_of_adj d.2).symm,_mer ⟨(_me d.1).1,_mv x⟩⟩
 have h:I=W \ U:=by
  ext x;simp only[I,W,U,_mn1,_ms2,_mu0,_me0,_1,_mv,_at,_ta,compl_adj];constructor
  . rintro ⟨f,g⟩;have l:x≠u:=(G.ne_of_adj f).symm;have o:x≠v:=(G.ne_of_adj g).symm;refine ⟨⟨o,l⟩,?_⟩
    rintro (⟨_,_,q⟩|⟨_,_,q⟩)
    . exact q f
    . exact q g
  . rintro ⟨⟨o,l⟩,w⟩;constructor
    . by_contra q;exact w (Or.inl ⟨o,l.symm,q⟩)
    . by_contra q;exact w (Or.inr ⟨l,o.symm,q⟩)
 change U.card+I.card=Fintype.card V - 2;rw[h,add_comm,_csd r,z]
lemma _f {G:_G V} {s t:ℕ} {u v:V} (huv:u≠v) (q:¬ G.Adj u v) (e:s<=_0 G univ u) (d:t<=_0 G univ v) (w:s+t<=_0 G univ u+_0 G (univ \ _2 G univ u) v) : _c G s t:=by
 have h1:_2 G (univ.erase v) u=_2 G univ u:=by
  ext x;simp only[_1,_me0,_mv,_at,_ta];exact ⟨fun h=>h.2,fun h=>⟨fun o=>q (o▸h),h⟩⟩
 have h2:_2 G (univ.erase u) v=_2 G univ v:=by
  ext x;simp only[_1,_me0,_mv,_at,_ta];exact ⟨fun h=>h.2,fun h=>⟨fun l=>q (l▸h).symm,h⟩⟩
 apply _s huv
 . rw[h1];exact e
 . rw[h2];exact d
 . rw[h1,h2]
   have z:Disjoint (_2 G univ u)
    (_2 G (univ \ _2 G univ u) v) :=
    _dlr fun x g f =>
     (_ms (_1.mp f).1).2 g
   have r:_2 G univ u∪_2 G (univ \ _2 G univ u) v ⊆
    _2 G univ u∪_2 G univ v :=
    Finset.union_subset_union_right (_0H (_su _))
   calc s+t<=(_2 G univ u).card +
           (_2 G (univ \ _2 G univ u) v).card:=w
     _ =(_2 G univ u∪_2 G (univ \ _2 G univ u) v).card :=
           (_cud z).symm
     _ <=(_2 G univ u∪_2 G univ v).card:=_clc r
lemma _I {G:_G V} {s t:ℕ} {u v:V} (z:G.Adj u v) (hs:s+1<=_0 G univ u) (ht:t+1<=_0 G univ v) (o:s+t+2<=_0 G univ u + _0 G (univ \ _2 G univ u) v) : _c G s t:=by
 have huv:u≠v:=G.ne_of_adj z;have h1:_2 G (univ.erase v) u=(_2 G univ u).erase v:=by ext x;simp[_1]
 have h2:_2 G (univ.erase u) v=(_2 G univ v).erase u:=by ext x;simp[_1]
 have q:v∈_2 G univ u:=_1.mpr ⟨_mv v,z⟩;have r:u∈_2 G univ v:=_1.mpr ⟨_mv u,z.symm⟩;apply _s huv
 . rw[h1,_ce q];unfold _0 at hs;omega
 . rw[h2,_ce r];unfold _0 at ht;omega
 . rw[h1,h2];let R':=(_2 G univ u).erase v;let Bv:=(_2 G (univ \ _2 G univ u) v).erase u
   have l:Disjoint R' Bv :=
    _dlr fun x d q0 =>
     (_ms (_1.mp (_me q0).2).1).2
      (_me d).2
   have e:R'∪Bv⊆(_2 G univ u).erase v∪(_2 G univ v).erase u:=by
    refine Finset.union_subset_union_right fun x hx=>?_;rw[_me0] at hx ⊢;exact ⟨hx.1,_0H (_su _) hx.2⟩
   have w:u∈_2 G (univ \ _2 G univ u) v :=
    _1.mpr ⟨_msr ⟨_mv u,_o⟩,z.symm⟩
   have g:R'.card=_0 G univ u - 1:=_ce q
   have h:Bv.card=_0 G (univ \ _2 G univ u) v - 1 :=
    _ce w
   have f:1<=_0 G (univ \ _2 G univ u) v :=
    Finset.card_pos.mpr ⟨u,w⟩
   have hsum':s+t<=R'.card+Bv.card:=by omega
   calc s+t<=R'.card+Bv.card:=hsum'
     _ =(R'∪Bv).card:=(_cud l).symm
     _ <=((_2 G univ u).erase v∪(_2 G univ v).erase u).card :=
           _clc e
lemma _V {H:_G V} {u v:V} : _0 H univ u - 1<=(_2 H (univ.erase v) u).card:=by
 have q:_2 H univ u⊆insert v (_2 H (univ.erase v) u):=by
  intro x w;by_cases z : x=v
  . exact z▸_mis _ _
  . exact _mio (_1.mpr ⟨_mer ⟨z,_mv x⟩,(_1.mp w).2⟩)
 have:=_lt0 (_clc q) (_cil _ _);unfold _0;omega
lemma _0P {H:_G V} {s t:ℕ} {u:V} (ht:1<=t) (qr:t<=s) (hN2:s+2*t<=Fintype.card V) (qs:s+t+3<=Fintype.card V) (q9:¬ _c H s t) (qg:¬ _c Hᶜ s t) (qe:s+t+1<=_0 H univ u):False:=by
 set N:=Fintype.card V;set Δ:=_0 H univ u;let R:=_2 H univ u;let B:=_2 Hᶜ univ u
 have l:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases q5 : x=u
  . subst q5;simp
  . simp[q5,Ne.symm q5]
 have z:∀ w∈R,_0 H univ w<=t:=by
  intro w hw
  by_contra qn;have qa:H.Adj u w:=(_1.mp hw).2
  have h1:1<=_0 H (univ \ _2 H univ u) w :=
   Finset.card_pos.mpr ⟨u,_1.mpr ⟨_msr ⟨_mv u,_o⟩,qa.symm⟩⟩
  exact q9 (_I qa (by omega) (by omega) (by omega))
 have q3:∀ v∈B,_0 H univ v<=t - 1:=by
  intro v hv
  by_contra qn;have g:Hᶜ.Adj u v:=(_1.mp hv).2;exact q9 (_f g.1 g.2 (by omega) (by omega) (by omega))
 obtain ⟨v1,o⟩:=_cp (by change 0<Δ;omega:0<R.card)
 have q:∀ v2∈R,v1≠v2 ->
  N - s - t - 1<=(_2 H univ v1∩_2 H univ v2).card:=by
  intro v2 qd hne
  by_contra qp;have ql:N - 1 - t<=_0 Hᶜ univ v1:=by have:=_6 (G:=H) (u:=v1);have:=z v1 o;omega
  have qj:N - 1 - t<=_0 Hᶜ univ v2:=by have:=_6 (G:=H) (u:=v2);have:=z v2 qd;omega
  have h1:s<=(_2 Hᶜ (univ.erase v2) v1).card:=by have:=_V (H:=Hᶜ) (u:=v1) (v:=v2);omega
  have h2:t<=(_2 Hᶜ (univ.erase v1) v2).card:=by have:=_V (H:=Hᶜ) (u:=v2) (v:=v1);omega
  have hu:=_Z (G:=H) hne;exact qg (_s hne h1 h2 (by omega))
 let S:=(_2 H univ v1).erase u
 have r:u∈_2 H univ v1 :=
  _1.mpr ⟨_mv u,(_1.mp o).2.symm⟩
 have q2:S.card<=t - 1:=by
  rw[_ce r]
  have:=z v1 o;unfold _0 at this;omega
 have d:∑ w∈S,_0 H (R.erase v1) w<=S.card*(t - 2):=by
  calc ∑ w∈S,_0 H (R.erase v1) w
     <=∑ _w∈S,(t - 2):=by
        refine _sls fun w hw=>?_;have qb:H.Adj v1 w:=(_1.mp (_me hw).2).2;have qi:w≠u:=(_me hw).1
        have q0:_2 H (R.erase v1) w⊆(_2 H univ w).erase v1:=fun x hx=>by
          rw[_1,_me0] at hx;exact _mer ⟨hx.1.1,_1.mpr ⟨_mv x,hx.2⟩⟩
        have h:v1∈_2 H univ w:=_1.mpr ⟨_mv v1,qb.symm⟩
        by_cases qc : w∈R
        . have q8:u∈(_2 H univ w).erase v1 :=
            _mer ⟨H.ne_of_adj (_1.mp o).2,_1.mpr ⟨_mv u,(_1.mp qc).2.symm⟩⟩
          have q7:_2 H (R.erase v1) w⊆((_2 H univ w).erase v1).erase u:=fun x hx=>by
            refine _mer ⟨?_,q0 hx⟩;intro q5;subst q5;exact _o (_me (_1.mp hx).1).2
          have q4:=_clc q7;rw[_ce q8,_ce h] at q4
          have:=z w qc;unfold _0 at this ⊢;omega
        . have qm:w∈B:=by
            have:w∈insert u B:=by rw[<- l];exact _msr ⟨_mv w,qc⟩
            exact (_mi this).resolve_left qi
          have q4:=_clc q0;rw[_ce h] at q4
          have:=q3 w qm;unfold _0 at this ⊢;omega
    _ =S.card*(t - 2):=by rw[_sc,_sm]
 have q6:((R.erase v1) \ S).card*(N - s - t - 2)<=∑ v2∈R.erase v1,_0 H S v2:=by
  calc ((R.erase v1) \ S).card*(N - s - t - 2)
     =∑ _v2∈(R.erase v1) \ S,(N - s - t - 2):=by rw[_sc,_sm]
    _ <=∑ v2∈(R.erase v1) \ S,_0 H S v2:=by
        refine _sls fun v2 q1=>?_;rw[_ms2,_me0] at q1;have qk:=q v2 q1.1.2 q1.1.1.symm
        have q0:(_2 H univ v1∩_2 H univ v2).erase u⊆_2 H S v2:=fun x hx=>by
          rw[_me0,_mn1] at hx;exact _1.mpr ⟨_mer ⟨hx.1,hx.2.1⟩,(_1.mp hx.2.2).2⟩
        have e:u∈_2 H univ v1∩_2 H univ v2 :=
          _mnr ⟨r,_1.mpr ⟨_mv u,(_1.mp q1.1.2).2.symm⟩⟩
        have q4:=_clc q0;rw[_ce e] at q4;unfold _0;omega
    _ <=∑ v2∈R.erase v1,_0 H S v2:=Finset.sum_le_sum_of_subset _ss
 have qh:=_L H (R.erase v1) S
 have f:s+1<=((R.erase v1) \ S).card:=by
  have h1:(R.erase v1).card=Δ - 1:=_ce o;have h2:=Finset.card_sdiff_add_card_inter (R.erase v1) S;have h3:((R.erase v1)∩S).card<=S.card:=_clc _isr;omega
 by_cases qq : t=1
 . obtain ⟨v2,q1⟩:=_cp (by rw[_ce o];change 0<Δ - 1;omega:0<(R.erase v1).card);rw[_me0] at q1;have qk:=q v2 q1.2 q1.1.symm
   have q4:(_2 H univ v1∩_2 H univ v2).card<=_0 H univ v1 :=
    _clc _isl
   have:=z v1 o;omega
 . by_cases qo : t=2
   . have h2:t - 2=0:=(by omega);rw[h2,mul_zero] at d
     have h3:(s+1)*1<=((R.erase v1) \ S).card*(N - s - t - 2) :=
      Nat.mul_le_mul f (by omega)
     omega
   . have qf:1<=t - 2:=by omega
     have h1:(s+1)*(t - 2)<=((R.erase v1) \ S).card*(N - s - t - 2) :=
      Nat.mul_le_mul f (by omega)
     have h2:S.card*(t - 2)<=(t - 1)*(t - 2):=Nat.mul_le_mul_right _ q2;have h4:s+1<=t - 1:=Nat.le_of_mul_le_mul_right (by omega) qf;omega
lemma _0M {H:_G V} {s t:ℕ} {u:V} (ht:1<=t) (qv:t<=s) (hN2:s+2*t<=Fintype.card V) (qw:s+t+3<=Fintype.card V) (q6:¬ _c H s t) (q8:¬ _c Hᶜ s t) (q0:∀ v:V,_0 H univ v<=_0 H univ u /\ _0 Hᶜ univ v<=_0 H univ u) (qh:_0 H univ u=s+t):False:=by
 set N:=Fintype.card V;let R:=_2 H univ u;let B:=_2 Hᶜ univ u
 have hBcard:B.card=N - 1 - (s+t):=by
  have:=_6 (G:=H) (u:=u);change _0 H univ u+B.card=N - 1 at this;omega
 have l:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qb : x=u
  . subst qb;simp
  . simp[qb,Ne.symm qb]
 have f:∀ v∈B,_0 H univ v<=t - 1:=by
  intro v hv
  by_contra qp;have g:Hᶜ.Adj u v:=(_1.mp hv).2;exact q6 (_f g.1 g.2 (by omega) (by omega) (by omega))
 obtain ⟨v0,o⟩:=_cp (by omega:0<B.card)
 have qk:N=s+2*t:=by
  have h1:=_6 (G:=H) (u:=v0);have h2:=f v0 o;have h3:=(q0 v0).2;omega
 have qu:3<=t:=(by omega);have q4:B.card=t - 1:=by omega
 have q:∀ v∈B,_0 H univ v=t - 1/\_0 Hᶜ univ v=s+t:=by
  intro v hv;have h1:=_6 (G:=H) (u:=v);have h2:=f v hv;have h3:=(q0 v).2;omega
 have z:∀ v∈B,∀ w,H.Adj v w->_0 H univ w=s+t:=by
  intro v hv w q2
  have qr:_0 Hᶜ univ w<=t - 1:=by
   by_contra qp;have qq:_0 Hᶜ univ v=s+t:=(q v hv).2;exact q8 (_f (G:=Hᶜ) (H.ne_of_adj q2) (fun h=>h.2 q2) (by omega) (by omega) (by omega))
  have h1:=_6 (G:=H) (u:=w);have h2:=(q0 w).1;omega
 have r:∀ v∈B,_2 H univ v⊆R:=by
  intro v hv w hw;have q2:H.Adj v w:=(_1.mp hw).2;have qs:=z v hv w q2
  by_contra qn;have d:w∈insert u B:=by rw[<- l];exact _msr ⟨_mv w,qn⟩
  rcases _mi d with rfl|qo
  . exact (_1.mp hv).2.2 q2.symm
  . have:=(q w qo).1;omega
 have q5:∀ v1∈B,∀ v2∈B,_2 H univ v1=_2 H univ v2:=by
  intro v1 ql v2 qm
  by_cases hne : v1=v2
  . rw[hne]
  . have h1:s<=(_2 Hᶜ (univ.erase v2) v1).card:=by
     have:=_V (H:=Hᶜ) (u:=v1) (v:=v2)
     have:=(q v1 ql).2;omega
    have h2:t<=(_2 Hᶜ (univ.erase v1) v2).card:=by
     have:=_V (H:=Hᶜ) (u:=v2) (v:=v1)
     have:=(q v2 qm).2;omega
    have qg:t - 1<=(_2 H univ v1∩_2 H univ v2).card:=by
     by_contra qt;have hu:=_Z (G:=H) hne;exact q8 (_s hne h1 h2 (by omega))
    have qf:(_2 H univ v1).card=t - 1:=(q v1 ql).1;have qi:(_2 H univ v2).card=t - 1:=(q v2 qm).1
    have qd:_2 H univ v1∩_2 H univ v2=_2 H univ v1 :=
     _eqc _isl (by omega)
    have qc:_2 H univ v1∩_2 H univ v2=_2 H univ v2 :=
     _eqc _isr (by omega)
    rw[<- qd,qc]
 obtain ⟨w1,qe⟩:=_cp
  (by change 0<_0 H univ v0;rw[(q v0 o).1];omega :
   0<(_2 H univ v0).card)
 have q7:w1∈R:=r v0 o qe;have q9:_0 H univ w1=s+t:=z v0 o w1 (_1.mp qe).2
 have qa:t<=_0 H (univ \ _2 H univ u) w1:=by
  have qj:insert u B⊆_2 H (univ \ R) w1:=by
   refine _is ?_ fun v hvB=>?_
   . exact _1.mpr ⟨_msr ⟨_mv u,_o⟩,(_1.mp q7).2.symm⟩
   . have q1:w1∈_2 H univ v:=by rw[<- q5 v0 o v hvB];exact qe
     have e:v∉R:=fun h=>(_1.mp hvB).2.2 (_1.mp h).2;exact _1.mpr ⟨_msr ⟨_mv v,e⟩,(_1.mp q1).2.symm⟩
  have q3:=_clc qj;rw[_cin _o,q4] at q3;change t<=(_2 H (univ \ R) w1).card;omega
 exact q6 ((_I (s:=t) (t:=s) (_1.mp q7).2 (by omega) (by omega) (by omega)).symm)
lemma _0D {H:_G V} {t:ℕ} {u:V} (qU:3<=t) (hN:Fintype.card V=4*t - 1) (qz:¬ _c H (2*t - 1) t) (qw:¬ _c Hᶜ (2*t - 1) t) (qk:∀ v:V,_0 H univ v<=2*t/\_0 Hᶜ univ v<=2*t) (hΔ:_0 H univ u=2*t) (qp:∀ v∈_2 Hᶜ univ u,_0 H (_2 Hᶜ univ u) v<=t - 2) (q4:∀ v∈_2 Hᶜ univ u,t<=_0 H (_2 H univ u) v) (q6:∀ w∈_2 H univ u,_0 H (_2 Hᶜ univ u) w<=t - 1):False:=by
 let R:=_2 H univ u;let B:=_2 Hᶜ univ u;have qa:R.card=2*t:=hΔ
 have qf:B.card=2*t - 2:=by
  have:=_6 (G:=H) (u:=u);change R.card+B.card=Fintype.card V - 1 at this;omega
 have r:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qH : x=u
  . subst qH;simp
  . simp[qH,Ne.symm qH]
 have qM:=_L H B R
 have qC:(2*t - 2)*t<=∑ v∈B,_0 H R v:=by
  calc (2*t - 2)*t=B.card*t:=by rw[qf]
    _ =∑ _v∈B,t:=by rw[_sc,_sm]
    _ <=∑ v∈B,_0 H R v:=_sls q4
 have qB:∑ w∈R,_0 H B w<=2*t*(t - 1):=by
  calc ∑ w∈R,_0 H B w<=∑ _w∈R,(t - 1):=_sls q6
    _ =R.card*(t - 1):=by rw[_sc,_sm]
    _ =2*t*(t - 1):=by rw[qa]
 have qA:(2*t - 2)*t=2*t*(t - 1):=by
  have:2*t - 2=2*(t - 1):=by omega
  rw[this];ring
 have q9:∀ w∈R,_0 H B w=t - 1:=fun w hw=>by
  by_contra hne
  have z:∑ x∈R,_0 H B x<∑ _x∈R,(t - 1) :=
   Finset.sum_lt_sum q6 ⟨w,hw,lt_of_le_of_ne (q6 w hw) hne⟩
  rw[_sc,_sm,qa] at z;omega
 have q:∀ v∈B,_0 H R v=t/\_0 H B v=t - 2 /\
  _0 H univ v=2*t - 2/\_0 Hᶜ univ v=2*t:=by
  intro v hv
  have qT:_0 H R v=t:=by
   by_contra hne
   have z:∑ _x∈B,t<∑ x∈B,_0 H R x :=
    Finset.sum_lt_sum q4 ⟨v,hv,lt_of_le_of_ne (q4 v hv) (Ne.symm hne)⟩
   rw[_sc,_sm,qf] at z;omega
  have qe:_0 H univ v=_0 H R v+_0 H B v:=by
   have l:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have qg:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
   rw[l,_d qg];congr 1;unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact _fe ((_1.mp hv).2.2 h2.symm)
     . exact ⟨hx,h2⟩
   . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
  have h1:_0 H B v<=t - 2:=qp v hv;have h2:=_6 (G:=H) (u:=v);have h3:=(qk v).2;omega
 have q1:∀ w∈R,_0 H univ w=_0 H R w+_0 H B w+1:=by
  intro w hw;have l:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have qg:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
  rw[l,_d qg];have qd:H.Adj u w:=(_1.mp hw).2
  have qK:_2 H (insert u B) w=insert u (_2 H B w):=by
   ext x;simp only[_1,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact Or.inl rfl
     . exact Or.inr ⟨hx,h2⟩
   . rintro (rfl|⟨hx,h2⟩)
     . exact ⟨Or.inl rfl,qd.symm⟩
     . exact ⟨Or.inr hx,h2⟩
  have qs:_0 H (insert u B) w=_0 H B w+1:=by
   unfold _0;rw[qK,_cin (fun h=>_o (_4 h))]
  omega
 have q0:∀ w∈R,2*t - 1<=_0 H univ w:=by
  intro w hw
  by_contra qS;have qd:H.Adj u w:=(_1.mp hw).2;have qx:2*t<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);omega
  have qj:w∉B:=fun h=>(_1.mp h).2.2 qd
  have qn:_0 Hᶜ B w=t - 1:=by
   have h1:=_5 (G:=H) (S:=B) qj;have h2:=q9 w hw;omega
  have qi:t+1<=_0 Hᶜ (univ \ B) w:=by
   have l:univ=B∪(univ \ B) :=
    (Finset.union_sdiff_of_subset (_su B)).symm
   have qe:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);rw[<- l] at qe;omega
  exact qw ((_f (G:=Hᶜ) (s:=t) (t:=2*t - 1) (H.ne_of_adj qd) (fun h=>h.2 qd) (by change t<=B.card;omega) (by omega) (by change t+(2*t - 1)<=B.card+_0 Hᶜ (univ \ B) w;omega)).symm)
 have o:∀ w∈R,_0 H R w<=t:=fun w hw=>by
  have:=q1 w hw;have:=(qk w).1;have:=q9 w hw;omega
 have d:∀ v∈B,∀ w∈R,
  t - 1<=(_2 H univ v∩_2 H univ w).card:=by
  intro v hv w hw;have hne:v≠w:=by intro qL;subst qL;exact (_1.mp hv).2.2 (_1.mp hw).2
  by_cases ql : H.Adj v w
  . by_contra qS
    have q8:_2 Hᶜ (univ.erase w) v=_2 Hᶜ univ v:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>h.2 (qu▸ql),h⟩⟩
    have q5:_2 Hᶜ (univ.erase v) w=_2 Hᶜ univ w:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>h.2 (qv▸ql.symm),h⟩⟩
    have h1:2*t - 1<=(_2 Hᶜ (univ.erase w) v).card:=by rw[q8];have:=(q v hv).2.2.2;unfold _0 at this;omega
    have h2:t<=(_2 Hᶜ (univ.erase v) w).card:=by
     rw[q5];have h3:=_6 (G:=H) (u:=w);have h4:=(qk w).1;change _0 H univ w+(_2 Hᶜ univ w).card=Fintype.card V - 1 at h3;omega
    have hu:=_Z (G:=H) hne;exact qw (_s hne h1 h2 (by omega))
  . have q8:_2 H (univ.erase v) w=_2 H univ w:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>ql (qv▸h).symm,h⟩⟩
    have q5:_2 H (univ.erase w) v=_2 H univ v:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>ql (qu▸h),h⟩⟩
    have qb:(_2 H univ w∪_2 H univ v).card<=3*t - 2:=by
     by_contra qR;have h1:2*t - 1<=(_2 H (univ.erase v) w).card:=by rw[q8];exact q0 w hw
     have h2:t<=(_2 H (univ.erase w) v).card:=by rw[q5];have:=(q v hv).2.2.1;unfold _0 at this;omega
     exact qz (_s hne.symm h1 h2 (by rw[q8,q5];omega))
    have qJ:=_cui (_2 H univ v) (_2 H univ w);rw[Finset.union_comm] at qJ;have qI:=q0 w hw;have qG:=(q v hv).2.2.1;unfold _0 at qI qG;omega
 have q2:∀ v∈B,
  ∑ w∈R,(_2 H univ v∩_2 H univ w).card =
  ∑ x∈_2 H univ v,_0 H R x:=by
  intro v _
  have h1:∀ w∈R,(_2 H univ v∩_2 H univ w).card =
   _0 H (_2 H univ v) w:=fun w _=>by
   unfold _0 _2;congr 1;ext x;simp
  rw[_sc2 rfl h1];exact _L H R (_2 H univ v)
 have e:∀ v∈B,
  _2 H univ v=_2 H R v∪_2 H B v/\Disjoint (_2 H R v) (_2 H B v):=by
  intro v hv;refine ⟨?_,_dlr fun x qQ qD => (_1.mp (_4 qD)).2.2 (_1.mp (_4 qQ)).2⟩;ext x;simp only[_1,_mv,_ta,_mu0];constructor
  . intro qr
    by_cases qN : x∈R
    . exact Or.inl ⟨qN,qr⟩
    . have qq:x∈insert u B:=by rw[<- r];exact _msr ⟨_mv x,qN⟩
      rcases _mi qq with rfl|qD
      . exact _fe ((_1.mp hv).2.2 qr.symm)
      . exact Or.inr ⟨qD,qr⟩
  . rintro (⟨_,qr⟩|⟨_,qr⟩)<;>exact qr
 have f:∀ w∈R,_0 H univ w=2*t:=by
  intro w qh;obtain ⟨v,hv⟩:=_cp (by rw[show (_2 H B w).card=t - 1 from q9 w qh];omega);rw[_1] at hv;have qc:w∈_2 H R v:=_1.mpr ⟨qh,hv.2.symm⟩
  have qy:2*t*(t - 1)<=∑ x∈_2 H univ v,_0 H R x:=by
   rw[<- q2 v hv.1]
   calc 2*t*(t - 1)=R.card*(t - 1):=by rw[qa]
     _ =∑ _x∈R,(t - 1):=by rw[_sc,_sm]
     _ <=_:=_sls fun x hx=>d v hv.1 x hx
  rcases e v hv.1 with ⟨q7,g⟩;rw[q7,Finset.sum_union g] at qy
  have qo:∑ x∈_2 H B v,_0 H R x=(t - 2)*t:=by
   rw[_sc2 rfl fun x hx=>(q x (_4 hx)).1,_sc,_sm];change _0 H B v*t=(t - 2)*t;rw[(q v hv.1).2.1]
  rw[qo] at qy
  have qF:_0 H R w=t:=by
   by_contra hne
   have z:∑ x∈_2 H R v,_0 H R x<∑ _x∈_2 H R v,t :=
    Finset.sum_lt_sum (fun x hx=>o x (_4 hx))
     ⟨w,qc,lt_of_le_of_ne (o w qh) hne⟩
   rw[_sc,_sm] at z;change ∑ x∈_2 H R v,_0 H R x<_0 H R v*t at z;rw[(q v hv.1).1] at z
   have qO:2*t*(t - 1)=(t - 2)*t+t*t:=by
    have h1:2*(t - 1)=(t - 2)+t:=by omega
    calc 2*t*(t - 1)=t*(2*(t - 1)):=by ring
      _ =t*((t - 2)+t):=by rw[h1]
      _ =(t - 2)*t+t*t:=by ring
   omega
  have:=q1 w qh;have:=q9 w qh;omega
 obtain ⟨v,hvB⟩:=_cp (by omega:0<B.card)
 have q3:∀ w∈R \ _2 H R v,
  t<=(_2 H univ v∩_2 H univ w).card:=by
  intro w hw;rw[_ms2] at hw;have qh:=hw.1;have ql:¬ H.Adj v w:=fun h=>hw.2 (_1.mpr ⟨qh,h⟩);have hne:v≠w:=by intro qL;subst qL;exact (_1.mp hvB).2.2 (_1.mp qh).2
  have q8:_2 H (univ.erase v) w=_2 H univ w:=by
   ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>ql (qv▸h).symm,h⟩⟩
  have q5:_2 H (univ.erase w) v=_2 H univ v:=by
   ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>ql (qu▸h),h⟩⟩
  have qb:(_2 H univ w∪_2 H univ v).card<=3*t - 2:=by
   by_contra qR;have h1:2*t - 1<=(_2 H (univ.erase v) w).card:=by rw[q8];have:=f w qh;unfold _0 at this;omega
   have h2:t<=(_2 H (univ.erase w) v).card:=by rw[q5];have:=(q v hvB).2.2.1;unfold _0 at this;omega
   exact qz (_s hne.symm h1 h2 (by rw[q8,q5];omega))
  have qJ:=_cui (_2 H univ v) (_2 H univ w);rw[Finset.union_comm] at qJ;have qI:=f w qh;have qG:=(q v hvB).2.2.1;unfold _0 at qI qG;omega
 have qE:t*(t - 1)+t*t<=∑ w∈R,(_2 H univ v∩_2 H univ w).card:=by
  have qt:R=_2 H R v∪(R \ _2 H R v):=(Finset.union_sdiff_of_subset _4).symm;rw[qt,Finset.sum_union Finset.disjoint_sdiff]
  have h1:t*(t - 1)<=∑ w∈_2 H R v,(_2 H univ v∩_2 H univ w).card:=by
   calc t*(t - 1)=_0 H R v*(t - 1):=by rw[(q v hvB).1]
     _ =∑ _w∈_2 H R v,(t - 1):=by rw[_sc,_sm];rfl
     _ <=_:=_sls fun w hw=>d v hvB w (_4 hw)
  have h2:t*t<=∑ w∈R \ _2 H R v,(_2 H univ v∩_2 H univ w).card:=by
   have hs:=_csd (_4 (G:=H) (S:=R) (u:=v))
   have qm:(R \ _2 H R v).card=t:=by
    change (R \ _2 H R v).card+_0 H R v=R.card at hs;rw[(q v hvB).1,qa] at hs;omega
   calc t*t=(R \ _2 H R v).card*t:=by rw[qm]
     _ =∑ _w∈R \ _2 H R v,t:=by rw[_sc,_sm]
     _ <=_:=_sls q3
  omega
 have qP:∑ x∈_2 H univ v,_0 H R x<=(t - 2)*t+t*t:=by
  rcases e v hvB with ⟨q7,g⟩;rw[q7,Finset.sum_union g]
  have h1:∑ x∈_2 H R v,_0 H R x<=t*t:=by
   calc ∑ x∈_2 H R v,_0 H R x<=∑ _x∈_2 H R v,t :=
         _sls fun x hx=>o x (_4 hx)
     _ =_0 H R v*t:=by rw[_sc,_sm];rfl
     _ =t*t:=by rw[(q v hvB).1]
  have h2:∑ x∈_2 H B v,_0 H R x<=(t - 2)*t:=by
   calc ∑ x∈_2 H B v,_0 H R x<=∑ _x∈_2 H B v,t :=
         _sls fun x hx=>le_of_eq (q x (_4 hx)).1
     _ =_0 H B v*t:=by rw[_sc,_sm];rfl
     _ =(t - 2)*t:=by rw[(q v hvB).2.1]
  omega
 rw[q2 v hvB] at qE
 have:(t - 2)*t<t*(t - 1):=by rw[mul_comm];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
 omega
theorem _08 (G:_G V) {s t:ℕ} (ht:1<=t) (qG:t<=s) (hN1:2*s+1<=Fintype.card V) (hN2:s+2*t<=Fintype.card V) (qJ:s+t+3<=Fintype.card V) : _c G s t\/_c Gᶜ s t:=by
 by_contra qE;push Not at qE;rcases qE with ⟨q3,q1⟩;set N:=Fintype.card V
 have:Nonempty V:=Fintype.card_pos_iff.mp (by omega:0<N)
 suffices qc:∀ (H:_G V),
  ¬ _c H s t->¬ _c Hᶜ s t ->
  (∃ u:V,∀ v:V,_0 H univ v<=_0 H univ u /\
   _0 Hᶜ univ v<=_0 H univ u)->False by
  obtain ⟨u,_,q6⟩:=Finset.exists_max_image univ
   (fun v=>max (_0 G univ v) (_0 Gᶜ univ v)) Finset.univ_nonempty
  by_cases qx : _0 Gᶜ univ u<=_0 G univ u
  . refine qc G q3 q1 ⟨u,fun v=>?_⟩;have hv:=q6 v (_mv v);rw[max_eq_left qx] at hv;exact ⟨_lt0 (le_max_left _ _) hv,_lt0 (le_max_right _ _) hv⟩
  . refine qc Gᶜ q1 (by simpa using q3) ⟨u,fun v=>?_⟩;have hv:=q6 v (_mv v);have qn:_0 G univ u<=_0 Gᶜ univ u:=(by omega);rw[max_eq_right qn] at hv;rw[_0C];exact ⟨_lt0 (le_max_right _ _) hv,_lt0 (le_max_left _ _) hv⟩
 intro H q3 q1 ⟨u,hmax⟩;set Δ:=_0 H univ u;have hΔ_ge:s<=Δ:=by have:=_6 (G:=H) (u:=u);have:=(hmax u).2;omega
 by_cases qj : s+t+1<=Δ
 . exact _0P ht qG hN2 qJ q3 q1 qj
 by_cases qk : Δ=s+t
 . exact _0M ht qG hN2 qJ q3 q1 hmax qk
 let R:=_2 H univ u;let B:=_2 Hᶜ univ u;have qv:R.card=Δ:=rfl
 have hBcard:B.card=N - 1 - Δ:=by
  have:=_6 (G:=H) (u:=u);change R.card+B.card=N - 1 at this;omega
 have r:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qg : x=u
  . subst qg;simp
  . simp[qg,Ne.symm qg]
 set k:=Δ - s;have qK:k<=t - 1:=(by omega);have hΔ_eq:Δ=s+k:=(by omega);set X:=N - s - t;have k1:t<=X:=(by omega);have qW:s<=X+t - 1:=(by omega);have qO:3<=X:=(by omega);have qm:B.card=X+t - 1 - k:=by omega
 have q5:∀ v∈B,B.card<=_0 H univ v:=fun v _=>by
  have:=_6 (G:=H) (u:=v);have:=(hmax v).2;omega
 have q0:∀ v∈B,_0 H B v<=t - k - 1:=by
  intro v hv
  by_contra qB;have q8:Hᶜ.Adj u v:=(_1.mp hv).2
  have k4:_0 H B v<=_0 H (univ \ _2 H univ u) v :=
   _Y (by change B⊆univ \ R;rw[r];exact Finset.subset_insert u B)
  have k7:=q5 v hv;exact q3 (_f q8.1 q8.2 (by omega) (by omega) (by omega))
 have f:∀ v∈B,X<=_0 H R v:=by
  intro v hv
  have g:_0 H univ v=_0 H R v+_0 H B v:=by
   have z:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have q7:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
   rw[z,_d q7];congr 1;unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact _fe ((_1.mp hv).2.2 h2.symm)
     . exact ⟨hx,h2⟩
   . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
  have:=q5 v hv;have:=q0 v hv;omega
 have q:∀ w∈R,_0 H B w<=t - k:=by
  intro w hw;have l:H.Adj u w:=(_1.mp hw).2;have qy:B.card<=_0 H univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).2;omega
  by_cases qR : k=0
  . by_contra qB;have qD:B.card<=s:=by have:=(hmax u).2;change B.card<=Δ at this;omega
    have qF:B.card=s:=(by omega);have qI:N=2*s+1:=(by omega);have o:w∉B:=fun h=>(_1.mp h).2.2 l;have q2:s<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).1;omega
    have q4:_0 Hᶜ B w=s - _0 H B w:=by have:=_5 (G:=H) (S:=B) o;omega
    have e:_0 H B w<=_0 Hᶜ (univ \ _2 Hᶜ univ u) w:=by
     have z:univ=B∪(univ \ B) :=
      (Finset.union_sdiff_of_subset (_su B)).symm
     have g:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);have qQ:=_0m (G:=H) (S:=B) (u:=w);rw[<- z] at g;change _0 H B w<=_0 Hᶜ (univ \ B) w;omega
    exact q1 (_f (G:=Hᶜ) (H.ne_of_adj l) (fun h=>h.2 l) (by change s<=B.card;omega) (by omega) (by change s+t<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega))
  by_cases qa : t+1<=_0 H univ w
  . by_contra qB
    have qP:_0 H (univ \ _2 H univ u) w=_0 H B w+1:=by
     change _0 H (univ \ R) w=_0 H B w+1;rw[r]
     have h1:_2 H (insert u B) w=insert u (_2 H B w):=by
      ext x;simp only[_1,_mi0];constructor
      . rintro ⟨rfl|hx,h2⟩
        . exact Or.inl rfl
        . exact Or.inr ⟨hx,h2⟩
      . rintro (rfl|⟨hx,h2⟩)
        . exact ⟨Or.inl rfl,l.symm⟩
        . exact ⟨Or.inr hx,h2⟩
     unfold _0;rw[h1,_cin (fun h=>_o (_4 h))]
    have ql:_0 H univ u=s+k:=by change R.card=s+k;omega
    have qo:t - k+1<=_0 H B w:=(by omega);exact q3 (_I l (by omega) qa (by omega))
  . have qC:_0 H univ w=t:=(by omega);have q2:_0 Hᶜ univ w=s+t - 1:=by have:=_6 (G:=H) (u:=w);omega
    have qt:_0 Hᶜ R w<=s - 1:=by
     by_contra qB
     have qA:R⊆univ \ _2 Hᶜ univ u:=fun x hx =>
      _msr ⟨_mv x,fun qr=>(_1.mp qr).2.2 (_1.mp hx).2⟩
     have k4:=_Y (G:=Hᶜ) (u:=w) qA;exact q1 ((_f (G:=Hᶜ) (s:=t) (t:=s) (H.ne_of_adj l) (fun h=>h.2 l) (by change t<=B.card;omega) (by omega) (by change t+s<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega)).symm)
    have qu:_0 Hᶜ B w=t:=by
     have z:univ=B∪insert u R:=by
      ext x;by_cases qg : x=u
      . subst qg;simp
      . by_cases qM : H.Adj u x
        . simp[R,_1,qM]
        . simp[B,_1,compl_adj,qg,Ne.symm qg,qM]
     have q7:Disjoint B (insert u R) :=
      _dlr fun x qr k0=>by
       rcases _mi k0 with rfl|h
       . exact _o qr
       . exact (_1.mp qr).2.2 (_1.mp h).2
     have g:=_d (G:=Hᶜ) (u:=w) q7;rw[<- z] at g
     have k8:_0 Hᶜ (insert u R) w=_0 Hᶜ R w:=by
      unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
      . rintro ⟨rfl|hx,h2⟩
        . exact _fe (h2.2 l.symm)
        . exact ⟨hx,h2⟩
      . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
     have qQ:=_0m (G:=Hᶜ) (S:=B) (u:=w);omega
    have o:w∉B:=fun h=>(_1.mp h).2.2 l;have qY:=_5 (G:=H) (S:=B) o;omega
 have qZ:B.card*X<=∑ v∈B,_0 H R v:=by
  calc B.card*X=∑ _v∈B,X:=by rw[_sc,_sm]
    _ <=∑ v∈B,_0 H R v:=_sls f
 have qX:∑ w∈R,_0 H B w<=R.card*(t - k):=by
  calc ∑ w∈R,_0 H B w<=∑ _w∈R,(t - k):=_sls q
    _ =R.card*(t - k):=by rw[_sc,_sm]
 have qH:=_L H B R;set d:=t - k;have k5:k+d=t:=(by omega);have k9:1<=d:=by omega
 have qh:X=t/\s=2*t - 1/\N=4*t - 1/\(k=0\/k=1):=by
  have qe:(B.card:ℤ)*(X:ℤ)<=(R.card:ℤ)*(d:ℤ):=(by exact_mod_cast (show B.card*X<=R.card*d by omega));have qS:(B.card:ℤ)=(X:ℤ)+(d:ℤ) - 1:=(by omega);have k2:(R.card:ℤ)=(s:ℤ)+(k:ℤ):=(by omega);rw[qS,k2] at qe;have qU:(d:ℤ)=(t:ℤ) - (k:ℤ):=by omega
  have qs :
   ((X:ℤ)+(d:ℤ) - 1)*(X:ℤ) - ((s:ℤ)+(k:ℤ))*(d:ℤ) =
   ((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ) +
   ((X:ℤ) - (t:ℤ))*((X:ℤ) - (t:ℤ)) +
   (2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ)) +
   (k:ℤ)*((k:ℤ) - 1):=by rw[qU];ring
  have qT:(0:ℤ)<=((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ):=mul_nonneg (by omega) (by omega);have qN:(0:ℤ)<=((X:ℤ) - (t:ℤ))*((X:ℤ) - (t:ℤ)):=mul_self_nonneg _;have qV:(0:ℤ)<=(2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ)):=mul_nonneg (by omega) (by omega)
  have k3:(0:ℤ)<=(k:ℤ)*((k:ℤ) - 1):=by
   rcases k with _|k'
   . norm_num
   . exact mul_nonneg (by omega) (by omega)
  have qf:X=t:=by
   have h0:(2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ))=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2<;>omega
  have qd:s=2*t - 1:=by
   have h0:((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ)=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2<;>omega
  have qw:k=0\/k=1:=by
   have h0:(k:ℤ)*((k:ℤ) - 1)=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2
   . left;omega
   . right;omega
  exact ⟨qf,qd,by omega,qw⟩
 rcases qh with ⟨qf,qd,qz,qR|k6⟩
 .
  have qp:d=t:=(by omega);have qi:B.card=R.card:=(by omega);have qq:∑ w∈R,_0 H B w=R.card*t:=by rw[qi,qf] at qZ;rw[qp] at qX;omega
  have hR_toB':∀ w∈R,_0 H B w<=t:=fun w hw=>by
   have:=q w hw;omega
  have qb:∀ w∈R,_0 H B w=t:=fun w hw=>by
   by_contra hne
   have q9:∑ x∈R,_0 H B x<∑ _x∈R,t :=
    Finset.sum_lt_sum hR_toB' ⟨w,hw,lt_of_le_of_ne (hR_toB' w hw) hne⟩
   rw[_sc,_sm] at q9;omega
  obtain ⟨w,qL⟩:=_cp (by omega:0<R.card);have l:H.Adj u w:=(_1.mp qL).2;have q2:s<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).1;omega
  have o:w∉B:=fun h=>(_1.mp h).2.2 l
  have q4:_0 Hᶜ B w=t - 1:=by
   have:=_5 (G:=H) (S:=B) o
   have:=qb w qL;omega
  have e:t<=_0 Hᶜ (univ \ _2 Hᶜ univ u) w:=by
   have z:univ=B∪(univ \ B) :=
    (Finset.union_sdiff_of_subset (_su B)).symm
   have g:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);rw[<- z] at g;change t<=_0 Hᶜ (univ \ B) w;omega
  exact q1 (_f (G:=Hᶜ) (H.ne_of_adj l) (fun h=>h.2 l) (by change s<=B.card;omega) (by omega) (by change s+t<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega))
 .
  have hmax':∀ v:V,_0 H univ v<=2*t/\_0 Hᶜ univ v<=2*t:=by intro v;have:=hmax v;omega
  have hΔ2t:_0 H univ u=2*t:=by omega
  have hB_inB':∀ v∈_2 Hᶜ univ u,_0 H (_2 Hᶜ univ u) v<=t - 2:=fun v hv=>by
   change _0 H B v<=t - 2;have:=q0 v hv;omega
  have hB_toR':∀ v∈_2 Hᶜ univ u,t<=_0 H (_2 H univ u) v:=fun v hv=>by
   change t<=_0 H R v;have:=f v hv;omega
  have hR_toB':∀ w∈_2 H univ u,_0 H (_2 Hᶜ univ u) w<=t - 1:=fun w hw=>by
   change _0 H B w<=t - 1;have:=q w hw;omega
  subst qd;exact _0D (by omega) qz q3 q1 hmax' hΔ2t hB_inB' hB_toR' hR_toB'
end DisjointStars
section BaseP2
variable {V:Type*} [Fintype V]
theorem _0S (G:_G V) {n m:ℕ} (hm:2<=m) (hmn:m<=n) (hN1:2*n+3<=Fintype.card V) (hN2:n+2*m+5<=Fintype.card V) : _M G n m 2:=by
 let s:=max (n+1) (m+2);let t:=min (n+1) (m+2);have qd:=_08 G (s:=s) (t:=t) (by omega) min_le_max (by omega) (by omega) (by omega)
 suffices q8:∀ H:_G V,
  _c H (n+1) (m+2)->_M H n m 2 by
  have q2:∀ H:_G V,_c H s t->_c H (n+1) (m+2):=by
   intro H hH
   by_cases ql : n+1<=m+2
   . rw[show s=m+2 from max_eq_right ql,show t=n+1 from min_eq_left ql] at hH;exact hH.symm
   . rw[show s=n+1 from max_eq_left (by omega),show t=m+2 from min_eq_right (by omega)] at hH;exact hH
  rcases qd with hR|hB
  . exact q8 G (q2 G hR)
  . exact (q8 Gᶜ (q2 Gᶜ hB)).of_compl
 intro H ⟨u,v,A,B,huv,hAB,huA,huB,hvA,hvB,hAcard,hBcard,haA,hbB⟩;let W:=univ \ (({u,v}:_F V)∪A∪B)
 have qj:m<=W.card:=by
  have qg:(({u,v}:_F V)∪A∪B).card<=n+m+5:=by
   calc (({u,v}:_F V)∪A∪B).card
      <=(({u,v}:_F V)∪A).card+B.card:=Finset.card_union_le _ _
     _ <=({u,v}:_F V).card+A.card+B.card:=by have:=Finset.card_union_le ({u,v}:_F V) A;omega
     _ <=2+(n+1)+(m+2):=by have:=_cil u ({v}:_F V);simp at this;omega
     _ =n+m+5:=by omega
  have q4:=_csd (_su (({u,v}:_F V)∪A∪B));rw[_ccu] at q4;change W.card+(({u,v}:_F V)∪A∪B).card=Fintype.card V at q4;omega
 by_cases q0 : ∃ a∈A,∃ b∈B,H.Adj a b
 . rcases q0 with ⟨a,ha,b,hb,qm⟩
   left
   refine _07 (v0:=u) (v1:=a) (v2:=b) (v3:=v) (L0:=A.erase a) (L1:=B.erase b) (fun h=>huA (h▸ha)) (fun h=>huB (h▸hb)) huv (H.ne_of_adj qm) (fun h=>hvA (h.symm▸ha)) (fun h=>hvB (h.symm▸hb))
    (haA a ha) qm (hbB b hb).symm
    (by rw[_ce ha,hAcard];omega)
    (by rw[_ce hb,hBcard];omega)
    (hAB.mono (_es _ _) (_es _ _))
    (fun h=>huA (_me h).2) (_nme a A)
    (fun h=>_dl hAB (_me h).2 hb)
    (fun h=>hvA (_me h).2)
    (fun h=>huB (_me h).2)
    (fun h=>_dl hAB ha (_me h).2)
    (_nme b B) (fun h=>hvB (_me h).2)
    (fun x hx=>haA x (_me hx).2)
    (fun y hy=>hbB y (_me hy).2)
 . push Not at q0
   have q:∀ a∈A,∀ b∈B,Hᶜ.Adj a b:=fun a ha b hb =>
    ⟨fun h=>_dl hAB ha (h▸hb),q0 a ha b hb⟩
   by_cases f : ∃ b1∈B,∃ x∈insert u W,Hᶜ.Adj b1 x
   . rcases f with ⟨b1,d,x,hx,qh⟩
     obtain ⟨b2,w⟩:=_cp (by rw[_ce d,hBcard];omega :
      0<(B.erase b1).card)
     rw[_me0] at w;obtain ⟨a1,q9,a2,qa,qf⟩:=_3 (by omega:2<=A.card)
     have o:x∉A:=by
      rcases _mi hx with rfl|qi
      . exact huA
      . intro h;exact (_ms qi).2 (_mul _ (_mur _ h))
     have r:x∉B:=by
      rcases _mi hx with rfl|qi
      . exact huB
      . intro h;exact (_ms qi).2 (_mur _ h)
     let L0:=insert x ((A.erase a1).erase a2);let L1:=(B.erase b1).erase b2;have qc:a2∈A.erase a1:=_mer ⟨qf.symm,qa⟩;have q6:n<=L0.card:=by rw[_cin (fun h=>o (_me (_me h).2).2),_ce qc,_ce q9,hAcard];omega
     have l:m<=L1.card:=by rw[_ce (_mer ⟨w.1,w.2⟩),_ce d,hBcard];omega
     have q7:Disjoint L0 L1:=by
      refine Finset.disjoint_insert_left.mpr ⟨fun h=>r (_me (_me h).2).2,?_⟩;exact hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))
     right
     refine _07 (v0:=b1) (v1:=a1) (v2:=b2) (v3:=a2) (L0:=L0) (L1:=L1) (fun h=>_dl hAB (h▸q9) d)
      w.1.symm
      (fun h=>_dl hAB (h▸qa) d)
      (fun h=>_dl hAB q9 (h▸w.2))
      qf
      (fun h=>_dl hAB (h▸qa) w.2)
      (q a1 q9 b1 d).symm (q a1 q9 b2 w.2) (q a2 qa b2 w.2).symm
      q6 l q7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     . intro h;rcases _mi h with h1|h2
       . exact r (h1▸d)
       . exact _dl hAB (_me (_me h2).2).2 d
     . intro h;rcases _mi h with h1|h2
       . exact o (h1▸q9)
       . exact (_me (_me h2).2).1 rfl
     . intro h;rcases _mi h with h1|h2
       . exact r (h1▸w.2)
       . exact _dl hAB (_me (_me h2).2).2 w.2
     . intro h;rcases _mi h with h1|h2
       . exact o (h1▸qa)
       . exact (_me h2).1 rfl
     . intro h;exact (_me (_me h).2).1 rfl
     . intro h;exact _dl hAB q9 (_me (_me h).2).2
     . intro h;exact (_me h).1 rfl
     . intro h;exact _dl hAB qa (_me (_me h).2).2
     . intro z hz;rcases _mi hz with rfl|qp
       . exact qh
       . exact (q z (_me (_me qp).2).2 b1 d).symm
     . intro y hy;exact q a2 qa y (_me (_me hy).2).2
   . push Not at f
     have g:∀ b∈B,∀ x∈insert u W,H.Adj b x:=by
      intro b hb x hx
      have hne:b≠x:=by
       intro rfl;rcases _mi hx with h1|h2
       . exact huB (h1▸hb)
       . exact (_ms h2).2 (_mur _ hb)
      by_contra qn;exact f b hb x hx ⟨hne,qn⟩
     obtain ⟨w1,qb⟩:=_cp (by omega:0<W.card);obtain ⟨b1,d,b2,w,qk⟩:=_3 (by omega:2<=B.card)
     have q3:w1∉A:=fun h =>
      (_ms qb).2 (_mul _ (_mur _ h))
     have e:w1∉B:=fun h =>
      (_ms qb).2 (_mur _ h)
     have qe:u≠w1:=fun h =>
      (_ms qb).2 (_mul _ (_mul _ (h▸_mis u _)))
     have q1:v∉W:=fun h =>
      (_ms h).2 (_mul _ (_mul _ (_mio (Finset.mem_singleton_self v))))
     let L1:=insert v (W.erase w1);have l:m<=L1.card:=by rw[_cin (fun h=>q1 (_me h).2),_ce qb];omega
     have q5:Disjoint A L1:=by
      refine Finset.disjoint_insert_right.mpr ⟨hvA,_dlr fun a ha hw=>?_⟩;exact (_ms (_me hw).2).2 (_mul _ (_mur _ ha))
     left
     refine _07 (v0:=u) (v1:=b1) (v2:=w1) (v3:=b2) (L0:=A) (L1:=L1) (fun h=>huB (h▸d)) qe (fun h=>huB (h▸w)) (fun h=>e (h▸d)) qk (fun h=>e (h▸w))
      (g b1 d u (_mis u W)).symm
      (g b1 d w1 (_mio qb))
      (g b2 w w1 (_mio qb)).symm
      (by omega) l q5
      huA (fun h=>_dl hAB h d) q3
      (fun h=>_dl hAB h w)
      (fun h=>by
       rcases _mi h with h1|h2
       . exact huv h1
       . exact (_ms (_me h2).2).2
          (_mul _ (_mul _ (_mis u _))))
      (fun h=>by
       rcases _mi h with h1|h2
       . exact hvB (h1▸d)
       . exact (_ms (_me h2).2).2 (_mur _ d))
      (fun h=>by
       rcases _mi h with h1|h2
       . exact q1 (h1▸qb)
       . exact (_me h2).1 rfl)
      (fun h=>by
       rcases _mi h with h1|h2
       . exact hvB (h1▸w)
       . exact (_ms (_me h2).2).2 (_mur _ w))
      haA
      (fun y hy=>by
       rcases _mi hy with rfl|qo
       . exact (hbB b2 w).symm
       . exact g b2 w y (_mio (_me qo).2))
end BaseP2

end RamseyELDS

-- Cycles with pendant leaves, path operations and the two-row contraction
-- from @mariebks' proof of the odd-linked theorem, PR #281313.
-- Source: https://github.com/mariebks/open-math-agents/blob/1ae3f293b1e2e40ad2359ed0b5825b50b7b947d2/proofs/ramsey-number-odd-linked-double-stars.lean
-- The path and leaf-count predicates below are adapted to even order.
/-!
Simple paths and their cyclic order on a prescribed finite vertex set.
The relation can describe oriented edges, either color of a complete graph,
or just the edges between the two parts of a bipartite graph.
-/

namespace Pendant

open Finset
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {s t : Finset V} {a b c d x y : V}

/-- A nonempty simple path with vertex set exactly s, first vertex a, last vertex b. -/
inductive Arc (E : V → V → Prop) : Finset V → V → V → Prop
  | point (a : V) : Arc E {a} a a
  | cons {a b c : V} {s : Finset V} (ha : a ∉ s) (e : E a b)
      (p : Arc E s b c) : Arc E (insert a s) a c

def Circuit (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ a b : V, Arc E s a b ∧ E b a

namespace Arc

theorem first (p : Arc E s a b) : a ∈ s := by
  cases p with
  | point => simp
  | cons => exact mem_insert_self ..

theorem last (p : Arc E s a b) : b ∈ s := by
  induction p with
  | point => simp
  | cons _ _ _ ih => exact mem_insert_of_mem ih

theorem weaken (p : Arc E s a b) (h : ∀ x ∈ s, ∀ y ∈ s, E x y → F x y) :
    Arc F s a b := by
  induction p with
  | point => exact .point _
  | @cons a b c s ha e p ih =>
      exact .cons ha (h a (mem_insert_self ..) b (mem_insert_of_mem p.first) e)
        (ih (fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)))

theorem glue (p : Arc E s a b) (q : Arc E t c d) (h : Disjoint s t) (e : E b c) :
    Arc E (s ∪ t) a d := by
  induction p with
  | point =>
    rw [singleton_union]
    exact .cons (disjoint_singleton_left.mp h) e q
  | @cons u v w s hu huv p ih =>
    have hd := disjoint_insert_left.mp h
    rw [insert_union]
    exact .cons (by simpa [hu] using hd.1) huv (ih hd.2 e)

theorem snoc (p : Arc E s a b) (hx : x ∉ s) (e : E b x) :
    Arc E (insert x s) a x := by
  simpa using p.glue (.point x) (by simpa using hx) e

theorem flip (p : Arc E s a b) (h : ∀ ⦃x y⦄, E x y → E y x) : Arc E s b a := by
  induction p with
  | point => exact .point _
  | cons hx e _ ih => exact ih.snoc hx (h e)

theorem cut (p : Arc E s a b) (hx : x ∈ s) (hxb : x ≠ b) :
    ∃ l r : Finset V, ∃ y : V, s = l ∪ r ∧ Disjoint l r ∧
      Arc E l a x ∧ E x y ∧ Arc E r y b := by
  induction p with
  | point => exact (hxb (mem_singleton.mp hx)).elim
  | @cons u v w t hu e p ih =>
    rcases mem_insert.mp hx with h | h
    · subst x
      exact ⟨{u},t,v,by simp,by simpa using hu,.point u,e,p⟩
    obtain ⟨l,r,y,ht,hd,pl,he,pr⟩ := ih h hxb
    subst t
    rw [mem_union,not_or] at hu
    exact ⟨insert u l,r,y,by rw [insert_union],disjoint_insert_left.mpr ⟨hu.2,hd⟩,
      .cons hu.1 e pl,he,pr⟩

theorem uncons (p : Arc E s a b) (h : a ≠ b) :
    ∃ t : Finset V, ∃ y : V, s = insert a t ∧ a ∉ t ∧ E a y ∧ Arc E t y b := by
  cases p with
  | point => exact (h rfl).elim
  | cons ha e q => exact ⟨_,_,rfl,ha,e,q⟩

theorem card_one (p : Arc E s a a) : s.card = 1 := by
  cases p with
  | point => simp
  | cons ha _ q => exact (ha q.last).elim

/-- Record a successor at every vertex, including the edge following the path. -/
theorem record (p : Arc E s a b) (h : E b c) :
    ∃ f : V → V, f b = c ∧ Arc (fun x y => f x = y ∧ E x y) s a b := by
  induction p with
  | point => exact ⟨fun _ => c, rfl, .point _⟩
  | @cons u v w t hu e q ih =>
    obtain ⟨f,hf,pf⟩ := ih h
    refine ⟨fun x => if x = u then v else f x, ?_, .cons hu ⟨by simp,e⟩ ?_⟩
    · simpa [show w ≠ u from ne_of_mem_of_not_mem q.last hu] using hf
    · apply pf.weaken
      intro i hi j _ hij
      simpa [show i ≠ u from ne_of_mem_of_not_mem hi hu] using hij

end Arc

/-- A directed tour. The path can be read starting immediately after any given vertex. -/
structure Tour (E : V → V → Prop) (s : Finset V) (f : V → V) : Prop where
  edge : ∀ x ∈ s, E x (f x)
  run : ∀ x ∈ s, Arc (fun i j => f i = j ∧ E i j) s (f x) x

theorem Circuit.orient (p : Circuit E s) : ∃ f, Tour E s f := by
  obtain ⟨a,b,q,e⟩ := p
  obtain ⟨f,hf,pf⟩ := q.record e
  have steps (x : V) (hx : x ∈ s) :
      E x (f x) ∧ Arc (fun i j => f i = j ∧ E i j) s (f x) x := by
    by_cases hb : x = b
    · subst x
      rw [hf]
      exact ⟨e,pf⟩
    obtain ⟨l,r,y,hs,hd,pl,⟨hy,he⟩,pr⟩ := pf.cut hx hb
    rw [hy,hs,union_comm]
    exact ⟨he,pr.glue pl hd.symm ⟨hf,e⟩⟩
  exact ⟨f,fun x hx => (steps x hx).1,fun x hx => (steps x hx).2⟩

theorem Circuit.weaken (p : Circuit E s) (h : ∀ x ∈ s, ∀ y ∈ s, E x y → F x y) :
    Circuit F s := by
  obtain ⟨u,v,q,e⟩ := p
  exact ⟨u,v,q.weaken h,h v q.last u q.first e⟩

namespace Tour
variable {f : V → V}

theorem step (p : Tour E s f) (hx : x ∈ s) : f x ∈ s := (p.run x hx).first

theorem path (p : Tour E s f) (hx : x ∈ s) : Arc E s (f x) x :=
  (p.run x hx).weaken fun _ _ _ _ h => h.2

theorem pieces (p : Tour E s f) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∃ l r : Finset V, s = l ∪ r ∧ Disjoint l r ∧ Arc E l (f x) y ∧ Arc E r (f y) x := by
  obtain ⟨l,r,z,hs,hd,pl,⟨hz,_⟩,pr⟩ := (p.run x hx).cut hy (Ne.symm hne)
  subst z
  exact ⟨l,r,hs,hd,pl.weaken (fun _ _ _ _ h => h.2),pr.weaken (fun _ _ _ _ h => h.2)⟩

theorem inj (p : Tour E s f) : Set.InjOn f ↑s := by
  intro u hu v hv h
  by_contra hne
  obtain ⟨l,r,_,hd,pl,pr⟩ := p.pieces hu hv hne
  exact disjoint_left.mp hd pl.first (h.symm ▸ pr.first : f u ∈ r)

theorem full (p : Tour E s f) : s.image f = s :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => p.step h)
    (card_image_of_injOn p.inj).ge

theorem prev (p : Tour E s f) (hx : x ∈ s) : ∃ y ∈ s, f y = x :=
  mem_image.mp (show x ∈ s.image f by rw [p.full]; exact hx)

theorem fixedFree (p : Tour E s f) (hc : 1 < s.card) (hx : x ∈ s) : f x ≠ x := by
  intro h
  have q := p.path hx
  rw [h] at q
  exact (ne_of_gt hc) q.card_one

end Tour
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
    {a b c d x y : V}

theorem circuit4 (h : ({a,b,c,d} : Finset V).card = 4)
    (hab : E a b) (hbc : E b c) (hcd : E c d) (hda : E d a) :
    Circuit E {a,b,c,d} := by
  have hb : ({b,c,d} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  have ha : a ∉ ({b,c,d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm] at h
    omega
  rw [card_insert_of_notMem ha] at h
  have hbb : b ∉ ({c,d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm] at h
    have h2 : ({c,d} : Finset V).card ≤ 2 := card_le_two
    omega
  rw [card_insert_of_notMem hbb] at h
  have hcc : c ∉ ({d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm, card_singleton] at h
    omega
  exact ⟨a,d,.cons ha hab (.cons hbb hbc (.cons hcc hcd (.point _))),hda⟩

namespace Tour
variable {f : V → V}

theorem across (p : Tour E s f) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hxa : E x a) (hay : E a y) (hfb : E (f x) b) (hbf : E b (f y)) :
    Circuit E (insert a (insert b s)) := by
  obtain ⟨l,r,he,hd,pl,pr⟩ := p.pieces hx hy hne
  subst s
  rw [mem_union,not_or] at ha hb
  have u := pl.snoc ha.1 (sym hay)
  have v := (pr.flip sym).snoc hb.2 (sym hbf)
  have huv : Disjoint (insert a l) (insert b r) := by
    simp [disjoint_insert_left,disjoint_insert_right,ha.2,hb.1,Ne.symm hab,hd]
  have q := u.glue v huv (sym hxa)
  rw [insert_union,union_insert] at q
  exact ⟨_,_,q,sym hfb⟩

theorem separate (p : Tour E s f) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hxa : E x a) (ha' : E a (f x)) (hyb : E y b) (hb' : E b (f y)) :
    Circuit E (insert a (insert b s)) := by
  obtain ⟨l,r,he,hd,pl,pr⟩ := p.pieces hx hy hne
  subst s
  rw [mem_union,not_or] at ha hb
  have u := Arc.cons ha.1 ha' pl
  have v := Arc.cons hb.2 hb' pr
  have huv : Disjoint (insert a l) (insert b r) := by
    simp [disjoint_insert_left,disjoint_insert_right,ha.2,hb.1,Ne.symm hab,hd]
  have q := u.glue v huv hyb
  rw [insert_union,union_insert] at q
  exact ⟨_,_,q,hxa⟩

theorem extend (p : Tour E s f) (hx : x ∈ s)
    (ha : a ∉ s) (hb : b ∉ s) (hne : a ≠ b)
    (hxa : E x a) (hab : E a b) (hbf : E b (f x)) :
    Circuit E (insert a (insert b s)) :=
  ⟨a,x,.cons (by simp [ha,hne]) hab (.cons hb hbf (p.path hx)),hxa⟩

theorem skip (p : Tour E s f) (h : 1 < s.card) (hx : x ∈ s) :
    Arc E (s.erase (f x)) (f (f x)) x := by
  have hne : f x ≠ x := p.fixedFree h hx
  obtain ⟨t,z,hs,hz,⟨hff,_⟩,q⟩ := (p.run x hx).uncons hne
  rw [hs,erase_insert hz,hff]
  exact q.weaken (fun _ _ _ _ e => e.2)

theorem replace (p : Tour E s f) (h : 1 < s.card) (hx : x ∈ s)
    (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : E x a) (eab : E a b) (ebc : E b c) (ecf : E c (f (f x))) :
    Circuit E (insert a (insert b (insert c (s.erase (f x))))) := by
  exact ⟨a,x,.cons (by simp [hab,hac,ha]) eab
    (.cons (by simp [hbc,hb]) ebc (.cons (by simp [hc]) ecf (p.skip h hx))),hxa⟩

/-- The tail of a tour starting at a given point. -/
theorem fromOrigin (p : Tour E s f) (hx : x ∈ s) :
    ∃ b, Arc E s x b ∧ E b x := by
  obtain ⟨b,hb,rfl⟩ := p.prev hx
  exact ⟨b,p.path hb,p.edge b hb⟩

end Tour
end Pendant

namespace Pendant

open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t w : Finset V}
    {a b c d x y : V} {k : ℕ}

open scoped Classical in
noncomputable def nbr (E : V → V → Prop) (a : V) (s : Finset V) : Finset V :=
  s.filter (E a)

omit [DecidableEq V] in
@[simp] theorem mem_nbr : b ∈ nbr E a s ↔ b ∈ s ∧ E a b := by
  classical
  simp [nbr]

omit [DecidableEq V] in
theorem nbr_sub : nbr E a s ⊆ s := fun _ h => (mem_nbr.mp h).1

omit [DecidableEq V] in
theorem nbr_mono (h : s ⊆ t) : nbr E a s ⊆ nbr E a t :=
  fun _ hu => mem_nbr.mpr ⟨h (mem_nbr.mp hu).1,(mem_nbr.mp hu).2⟩

theorem nbr_union : nbr E a (s ∪ t) = nbr E a s ∪ nbr E a t := by
  ext i
  simp only [mem_nbr,mem_union]
  tauto

theorem nbr_sdiff : nbr E a (s \ t) = nbr E a s \ t := by
  ext i
  simp only [mem_nbr,mem_sdiff]
  tauto

theorem nbr_parts (h : t ⊆ s) :
    (nbr E a (s \ t)).card + (nbr E a t).card = (nbr E a s).card := by
  have q : Disjoint (nbr E a (s \ t)) (nbr E a t) :=
    Disjoint.mono nbr_sub nbr_sub sdiff_disjoint
  rw [← card_union_of_disjoint q,← nbr_union,sdiff_union_of_subset h]

omit [DecidableEq V] in
theorem nbr_bound : (nbr E a s).card ≤ s.card := card_le_card nbr_sub

theorem nbr_remainder (h : t ⊆ s) (hh : k ≤ (nbr E a s).card) :
    k ≤ (nbr E a (s \ t)).card + t.card :=
  hh.trans (by rw [← nbr_parts h]; exact Nat.add_le_add_left nbr_bound _)

omit [DecidableEq V] in
theorem nbr_complement (E : V → V → Prop) (a : V) (s : Finset V) :
    (nbr E a s).card + (nbr (fun i j => ¬ E i j) a s).card = s.card := by
  classical
  simpa [nbr] using (card_filter_add_card_filter_not (s := s) (E a))

theorem union_lower (hs : s ⊆ w) (ht : t ⊆ w) :
    s.card + t.card ≤ w.card + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset hs ht)) _

theorem common (h : s.card + 2 ≤ k+k)
    (ha : k ≤ (nbr E a s).card) (hb : k ≤ (nbr E b s).card) :
    1 < (nbr E a s ∩ nbr E b s).card := by
  have q := union_lower (s:=nbr E a s) (t:=nbr E b s) (w:=s) nbr_sub nbr_sub
  omega

theorem pick_different (h : 1 < s.card) (a : V) : ∃ b ∈ s, b ≠ a := by
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp h
  by_cases he : b = a
  · exact ⟨c,hc,he ▸ Ne.symm hbc⟩
  exact ⟨b,hb,he⟩

theorem disjoint_quota (T : V → Finset V) (h : s.Nonempty) (hk : 1 ≤ k)
    (hsub : ∀ x ∈ s, T x ⊆ w) (hsize : ∀ x ∈ s, k ≤ (T x).card)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (T x) (T y)) :
    s.card + k ≤ w.card + 1 := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact (not_nonempty_empty h).elim
  | @insert x s hx ih =>
    have h0 := hsub x (mem_insert_self ..)
    have h1 := hsize x (mem_insert_self ..)
    rw [card_insert_of_notMem hx]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [card_empty]
      have := card_le_card h0
      omega
    have hs' : ∀ y ∈ s, T y ⊆ w \ T x := by
      intro y hy z hz
      exact mem_sdiff.mpr ⟨hsub y (mem_insert_of_mem hy) hz,
        fun hz' => disjoint_left.mp
          (hd x (mem_insert_self ..) y (mem_insert_of_mem hy) (ne_of_mem_of_not_mem hy hx).symm) hz' hz⟩
    have hb := ih hs hs' (fun y hy => hsize y (mem_insert_of_mem hy))
      (fun y hy z hz => hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    have := card_sdiff_add_card_eq_card h0
    omega

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

/-- Symmetric relation obtained by keeping just the specified cross edges. -/
def Cross (E : V → V → Prop) (X Y : Finset V) (x y : V) : Prop :=
  (x ∈ X ∧ y ∈ Y ∧ E x y) ∨ (y ∈ X ∧ x ∈ Y ∧ E y x)

omit [DecidableEq V] in
theorem Cross.symm (e : Cross E X Y x y) : Cross E X Y y x := Or.comm.mp e

omit [DecidableEq V] in
theorem Cross.left (h : x ∈ X) (h' : y ∈ Y) (e : E x y) : Cross E X Y x y :=
  Or.inl ⟨h,h',e⟩

omit [DecidableEq V] in
theorem Cross.right (h : x ∈ X) (h' : y ∈ Y) (e : E x y) : Cross E X Y y x :=
  Or.inr ⟨h,h',e⟩

theorem Tour.colStep (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (ht : T ⊆ Y) (hy : y ∈ T) : f y ∈ U := by
  have hy' := mem_union_right U hy
  rcases p.edge y hy' with ⟨ha,_⟩|⟨ha,_⟩
  · exact (disjoint_left.mp h ha (ht hy)).elim
  exact (mem_union.mp (p.step hy')).resolve_right fun h' => disjoint_left.mp h ha (ht h')

theorem Tour.rowStep (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (hu : U ⊆ X) (hx : x ∈ U) : f x ∈ T := by
  have hx' := mem_union_left T hx
  rcases p.edge x hx' with ⟨_,ha,_⟩|⟨_,ha,_⟩
  · exact (mem_union.mp (p.step hx')).resolve_left fun h' => disjoint_left.mp h (hu h') ha
  exact (disjoint_left.mp h (hu hx) ha).elim

theorem Tour.colPrev (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (ht : T ⊆ Y) (hy : y ∈ T) : ∃ a ∈ U, f a = y := by
  obtain ⟨a,ha,he⟩ := p.prev (mem_union_right U hy)
  refine ⟨a,(mem_union.mp ha).resolve_right ?_,he⟩
  intro ha'
  rw [← he] at hy
  rcases p.edge a ha with hh|hh
  · exact disjoint_left.mp h hh.1 (ht ha')
  exact disjoint_left.mp h hh.1 (ht hy)

namespace Jackson

def Cover (E : V → V → Prop) (X Y U : Finset V) : Prop :=
  ∃ T ⊆ Y, T.card = U.card ∧ Circuit (Cross E X Y) (U ∪ T)

theorem start (h : Disjoint X Y) (hu : U ⊆ X) (hu2 : U.card = 2)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    Cover E X Y U := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hu2
  subst U
  have ha := hu (mem_insert_self ..)
  have hb := hu (by simp : b ∈ ({a,b} : Finset V))
  obtain ⟨c,hc,d,hdd,hcd⟩ := one_lt_card.mp (common hy (hd a ha) (hd b hb))
  simp only [mem_inter,mem_nbr] at hc hdd
  have ht : ({c,d} : Finset V) ⊆ Y := by
    exact insert_subset hc.1.1 (singleton_subset_iff.mpr hdd.1.1)
  have ht2 : ({c,d} : Finset V).card = 2 := by simp [hcd]
  have hc4 : (({a,b} : Finset V) ∪ {c,d}).card = 4 := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h),hu2,ht2]
  have he : ({a,b} : Finset V) ∪ {c,d} = {a,c,b,d} := by
    ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto
  refine ⟨{c,d},ht,ht2.trans hu2.symm,?_⟩
  rw [he] at hc4 ⊢
  exact circuit4 hc4 (.left ha hc.1.1 hc.1.2) (.right hb hc.2.1 hc.2.2)
    (.left hb hdd.2.1 hdd.2.2) (.right ha hdd.1.1 hdd.1.2)

theorem no_contact (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (hn : ¬(nbr E x T).Nonempty) : Cover E X Y (insert x U) := by
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,_,_,_⟩ := one_lt_card.mp (common hy (hd x hx) (hd a ha))
  obtain ⟨d,hdd,hdc⟩ := pick_different (common hy (hd x hx) (hd _ hb)) c
  simp only [mem_inter,mem_nbr] at hc hdd
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',hc.1.2⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',hdd.1.2⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc.1.1))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd.1.1))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc.1.1)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd.1.1)
  have q := p.replace hs hah nc nx nd hxc.symm hdc.symm hxd
    (.left ha hc.2.1 hc.2.2) (.right hx hc.1.1 hc.1.2)
    (.left hx hdd.1.1 hdd.1.2) (.right hb hdd.2.1 hdd.2.2)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc.1.1 (insert_subset hdd.1.1 (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

end Jackson
end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

namespace Jackson

theorem add_row (ht : T ⊆ Y) (htc : T.card = U.card) (hxu : x ∉ U)
    (hy : y ∈ Y \ T) (q : Circuit (Cross E X Y) (insert x (insert y (U ∪ T)))) :
    Cover E X Y (insert x U) := by
  have h := mem_sdiff.mp hy
  refine ⟨insert y T,insert_subset h.1 ht,?_,?_⟩
  · rw [card_insert_of_notMem h.2,card_insert_of_notMem hxu,htc]
  rw [insert_union,union_insert]
  exact q

theorem enlarge (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (huk : U.card < k) (htc : T.card = U.card)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f) :
    Cover E X Y (insert x U) := by
  by_cases hn : (nbr E x T).Nonempty
  · by_contra hfail
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : k - T.card ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count := disjoint_quota G hn (show 1 ≤ k - T.card by omega) hs hsize hdis
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    omega
  exact no_contact h hu ht hu2 htc hy hd hx hxu p hn

theorem cover (h : Disjoint X Y) (hu : U ⊆ X) (hu2 : 2 ≤ U.card) (huk : U.card ≤ k)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    Cover E X Y U := by
  induction U using Finset.induction_on with
  | empty => simp at hu2
  | @insert x U hxu ih =>
    rcases hu2.eq_or_lt with h2|hgt
    · exact start h hu h2.symm hy hd
    have hu' : U ⊆ X := Subset.trans (subset_insert ..) hu
    rw [card_insert_of_notMem hxu] at hgt huk
    obtain ⟨T,ht,htc,q⟩ := ih hu' (by omega) (by omega)
    obtain ⟨f,p⟩ := q.orient
    exact enlarge h hu' ht (by omega) (by omega) htc hy hd
      (hu (mem_insert_self ..)) hxu p

end Jackson

/-- Jackson's bipartite cycle theorem, in the range used here. -/
theorem jackson (sym : ∀ ⦃a b⦄, E a b → E b a) (h : Disjoint X Y)
    (h2 : 2 ≤ X.card) (hk : X.card ≤ k) (hy : Y.card + 2 ≤ k+k)
    (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    ∃ T ⊆ Y, T.card = X.card ∧ Circuit E (X ∪ T) := by
  obtain ⟨T,ht,htc,q⟩ := Jackson.cover h (Subset.refl X) h2 hk hy hd
  refine ⟨T,ht,htc,q.weaken ?_⟩
  intro i _ j _ e
  exact e.elim (fun h' => h'.2.2) (fun h' => sym h'.2.2)

end Pendant

namespace Pendant
open Finset

/-- Only colors of pairs of distinct vertices will matter. -/
structure Paint (V : Type) where
  col : V → V → Bool
  swap : ∀ a b, col a b = col b a

variable {V : Type} {p : Paint V} {c : Bool} {x y : V}

def Paint.E (p : Paint V) (c : Bool) (x y : V) : Prop := p.col x y = c

theorem Paint.sym (p : Paint V) (c : Bool) ⦃x y : V⦄ (h : p.E c x y) : p.E c y x :=
  (p.swap y x).trans h

theorem Paint.opp (p : Paint V) (c : Bool) (x y : V) : p.E (!c) x y ↔ ¬ p.E c x y := by
  unfold Paint.E
  cases c <;> cases p.col x y <;> decide

variable [DecidableEq V] {S A B : Finset V} {n : ℕ}

omit [DecidableEq V] in
theorem Paint.split (p : Paint V) (c : Bool) (x : V) (A : Finset V) :
    (nbr (p.E c) x A).card + (nbr (p.E (!c)) x A).card = A.card := by
  have he : nbr (p.E (!c)) x A = nbr (fun i j => ¬ p.E c i j) x A := by
    ext i; simp only [mem_nbr,p.opp]
  rw [he]
  exact nbr_complement _ _ _

def HasCycle (E : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ∃ A ⊆ S, A.card = n ∧ Circuit E A

def ForcesCycle (p : Paint V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ c, HasCycle (p.E c) S n

theorem hasCycle4 {E : V → V → Prop} {a b d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (eab : E a b) (ebd : E b d) (ede : E d e) (eea : E e a) : HasCycle E S 4 := by
  have hc : ({a,b,d,e} : Finset V).card = 4 := by simp [hab,had,hae,hbd,hbe,hde]
  exact ⟨_,insert_subset ha (insert_subset hb (insert_subset hd
    (singleton_subset_iff.mpr he))),hc,circuit4 hc eab ebd ede eea⟩

theorem monoTriangle (p : Paint V) (hs : 6 ≤ S.card) :
    ∃ c, ∃ T ⊆ S, T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → p.E c a b := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have ha : ∃ c, 3 ≤ (nbr (p.E c) x (S.erase x)).card := by
    have h := p.split false x (S.erase x)
    rw [card_erase_of_mem hx] at h
    by_cases hb : 3 ≤ (nbr (p.E false) x (S.erase x)).card
    · exact ⟨false,hb⟩
    exact ⟨!false,by omega⟩
  obtain ⟨c,hc⟩ := ha
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq hc
  have ht' : T ⊆ S := Subset.trans ht (Subset.trans nbr_sub (erase_subset ..))
  by_cases h : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ p.E c a b
  · obtain ⟨a,ha,b,hb,hab,e⟩ := h
    obtain ⟨hx',exa⟩ := mem_nbr.mp (ht ha)
    obtain ⟨hx'',exb⟩ := mem_nbr.mp (ht hb)
    have hxa := (mem_erase.mp hx').1.symm
    have hxb := (mem_erase.mp hx'').1.symm
    refine ⟨c,{x,a,b},insert_subset hx (insert_subset (ht' ha)
      (singleton_subset_iff.mpr (ht' hb))),by simp [hxa,hxb,hab],?_⟩
    intro i hi j hj he
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (he rfl).elim | assumption | apply p.sym; assumption
  exact ⟨!c,T,ht',ht3,fun a ha b hb hab =>
    (p.opp c a b).mpr (fun e => h ⟨a,ha,b,hb,hab,e⟩)⟩

theorem twoOutside (h : ¬ ForcesCycle p S 4) (hs : A ⊆ S)
    (hx : x ∈ S \ A) (hy : y ∈ S \ A) (hxy : x ≠ y) (c : Bool) :
    (nbr (p.E c) x A ∩ nbr (p.E c) y A).card ≤ 1 := by
  by_contra! hc
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  simp only [mem_inter,mem_nbr] at ha hb
  obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
  obtain ⟨hys,hya⟩ := mem_sdiff.mp hy
  exact h ⟨c,hasCycle4 hxs (hs ha.1.1) hys (hs hb.1.1)
    (ne_of_mem_of_not_mem ha.1.1 hxa).symm hxy (ne_of_mem_of_not_mem hb.1.1 hxa).symm
    (ne_of_mem_of_not_mem ha.1.1 hya) hab (ne_of_mem_of_not_mem hb.1.1 hya).symm
    ha.1.2 (p.sym c ha.2.2) hb.2.2 (p.sym c hb.1.2)⟩

theorem cycleFour (p : Paint V) (hs : 6 ≤ S.card) : ForcesCycle p S 4 := by
  by_contra h
  obtain ⟨c,A,ha,h3,htri⟩ := monoTriangle p hs
  have many (x) (hx : x ∈ S \ A) : 2 ≤ (nbr (p.E (!c)) x A).card := by
    have hc := p.split c x A
    by_contra! hf
    obtain ⟨a,haa,b,hb,hab⟩ := one_lt_card.mp (show 1 < (nbr (p.E c) x A).card by omega)
    obtain ⟨haA,exa⟩ := mem_nbr.mp haa
    obtain ⟨hbA,exb⟩ := mem_nbr.mp hb
    have hsub := insert_subset haA (singleton_subset_iff.mpr hbA)
    have hpos := card_sdiff_add_card_eq_card hsub
    rw [card_pair hab] at hpos
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (A \ {a,b}).card by omega)
    obtain ⟨hdA,hda⟩ := mem_sdiff.mp hd
    simp only [mem_insert,mem_singleton,not_or] at hda
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    exact h ⟨c,hasCycle4 hxs (ha haA) (ha hdA) (ha hbA)
      (ne_of_mem_of_not_mem haA hxa).symm (ne_of_mem_of_not_mem hdA hxa).symm
      (ne_of_mem_of_not_mem hbA hxa).symm (Ne.symm hda.1) hab hda.2 exa
      (htri _ haA _ hdA (Ne.symm hda.1)) (htri _ hdA _ hbA hda.2) (p.sym c exb)⟩
  have sep (x) (hx : x ∈ S \ A) (y) (hy : y ∈ S \ A) (hxy : x ≠ y) :
      ∃ a ∈ A, p.E c x a ∧ p.E (!c) y a := by
    by_contra hf
    have hsub : nbr (p.E (!c)) y A ⊆ nbr (p.E (!c)) x A ∩ nbr (p.E (!c)) y A := by
      intro i hi
      have hm := mem_nbr.mp hi
      exact mem_inter.mpr ⟨mem_nbr.mpr ⟨hm.1,(p.opp c _ _).mpr
        (fun e => hf ⟨_,hm.1,e,hm.2⟩)⟩,hi⟩
    exact (show ¬ (2:ℕ) ≤ 1 by decide)
      ((many y hy).trans ((card_le_card hsub).trans (twoOutside h ha hx hy hxy (!c))))
  have blue (x) (hx : x ∈ S \ A) (y) (hy : y ∈ S \ A) (hxy : x ≠ y) : p.E (!c) x y := by
    rw [p.opp]
    intro e
    obtain ⟨a,haA,exa,_⟩ := sep x hx y hy hxy
    obtain ⟨b,hbA,eyb,exb⟩ := sep y hy x hx hxy.symm
    have hab : a ≠ b := by
      intro he; subst b; exact (p.opp c _ _).mp exb exa
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    obtain ⟨hys,hya⟩ := mem_sdiff.mp hy
    exact h ⟨c,hasCycle4 hxs (ha haA) (ha hbA) hys (ne_of_mem_of_not_mem haA hxa).symm
      (ne_of_mem_of_not_mem hbA hxa).symm hxy hab (ne_of_mem_of_not_mem haA hya)
      (ne_of_mem_of_not_mem hbA hya) exa (htri a haA b hbA hab) (p.sym c eyb) (p.sym c e)⟩
  have hc := card_sdiff_add_card_eq_card ha
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq (show 3 ≤ (S \ A).card by omega)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht3
  have hx := ht (mem_insert_self ..)
  have hy := ht (by simp : y ∈ ({x,y,z} : Finset V))
  have hz := ht (by simp : z ∈ ({x,y,z} : Finset V))
  have hj := union_lower (s:=nbr (p.E (!c)) x A) (t:=nbr (p.E (!c)) y A)
    (w:=A) nbr_sub nbr_sub
  have := many x hx
  have := many y hy
  obtain ⟨a,haa⟩ := card_pos.mp (show 0 < (nbr (p.E (!c)) x A ∩
    nbr (p.E (!c)) y A).card by omega)
  simp only [mem_inter,mem_nbr] at haa
  have ne (b) (hb : b ∈ S \ A) : a ≠ b := ne_of_mem_of_not_mem haa.1.1 (mem_sdiff.mp hb).2
  exact h ⟨!c,hasCycle4 (ha haa.1.1) (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1
    (mem_sdiff.mp hy).1 (ne x hx) (ne z hz) (ne y hy) hxz hxy hyz.symm
    (p.sym _ haa.1.2) (blue x hx z hz hxz) (blue z hz y hy hyz.symm) haa.2.2⟩

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {p : Paint V} {S C X Y : Finset V}
    {k l : ℕ} {c : Bool} {x : V}

/-- A monochromatic cycle, a chosen vertex on it, and at least l same-color
neighbors off the cycle. -/
def Found (p : Paint V) (S : Finset V) (k l : ℕ) : Prop :=
  ∃ c, ∃ C ⊆ S, C.card = 2*k ∧ Circuit (p.E c) C ∧
    ∃ x ∈ C, l ≤ (nbr (p.E c) x (S \ C)).card

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

theorem Tour.twoSteps (t : Tour E C f) (hc : 2 < C.card) (ha : a ∈ C) :
    f (f a) ≠ a := by
  intro h
  have q := t.skip (by omega) ha
  rw [h] at q
  have hq := q.card_one
  rw [card_erase_of_mem (t.step ha)] at hq
  omega

theorem Arc.closed (q : Arc E C a b) (h : a ∈ A)
    (hstep : ∀ i ∈ A, ∀ j, E i j → j ∈ A) : C ⊆ A := by
  induction q with
  | point => exact singleton_subset_iff.mpr h
  | cons _ e _ ih => exact insert_subset h (ih (hstep _ h _ e))

theorem Tour.closed (t : Tour E C f) (ha : a ∈ C) (h : a ∈ A)
    (hstep : ∀ i ∈ A, f i ∈ A) : C ⊆ A :=
  (t.run a ha).closed (hstep _ h) (fun i hi _ e => e.1 ▸ hstep i hi)

theorem Tour.threeSteps (t : Tour E C f) (hc : 3 < C.card) (ha : a ∈ C) :
    f (f (f a)) ≠ a := by
  intro h
  have hsub : C ⊆ {a,f a,f (f a)} := by
    apply t.closed ha (mem_insert_self ..)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [h]
  exact (Nat.not_le_of_gt hc) ((card_le_card hsub).trans card_le_three)

theorem crossing (p : Paint V) (c : Bool) (ha : A ⊆ S) (hb : B ⊆ S)
    (hab : Disjoint A B) (h2 : 2 ≤ A.card) (he : A.card = r)
    (hbound : B.card + 2 ≤ r+r) (hd : ∀ a ∈ A, r ≤ (nbr (p.E c) a B).card) :
    ForcesCycle p S (2*r) := by
  obtain ⟨T,ht,htc,q⟩ := jackson (p.sym c) hab h2 he.le hbound hd
  refine ⟨c,_,union_subset ha (Subset.trans ht hb),?_,q⟩
  rw [card_union_of_disjoint (Disjoint.mono_right ht hab),htc,he]
  omega

/-- Data in one step of the even-cycle induction, assuming failure at the longer length. -/
structure Blocked (p : Paint V) (c : Bool) (S C Z : Finset V) (f : V → V) (r : ℕ) : Prop where
  tour : Tour (p.E c) C f
  subset : C ⊆ S
  outside : Z ⊆ S
  apart : Disjoint C Z
  size : C.card = 2*r
  extra : Z.card = r+3
  small : 2 ≤ r
  bad : ¬ ForcesCycle p S (2*(r+1))

namespace Blocked
variable (h : Blocked p c S C Z f r)
include h

theorem out (hx : x ∈ Z) : x ∉ C := disjoint_right.mp h.apart hx

theorem forbid (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (hc : Circuit (p.E c) (insert u (insert v C))) : False := by
  apply h.bad
  refine ⟨c,_,insert_subset (h.outside hu) (insert_subset (h.outside hv) h.subset),?_,hc⟩
  rw [card_insert_of_notMem (by simp [hne,h.out hu]),card_insert_of_notMem (h.out hv),h.size]
  omega

theorem insert2 (ha : a ∈ C) (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ea : p.E c u a) (euv : p.E c u v) (eb : p.E c v (f a)) : False :=
  h.forbid hu hv hne (h.tour.extend ha (h.out hu) (h.out hv) hne (p.sym c ea) euv eb)

theorem shift (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ha : a ∈ C) (hb : b ∈ C)
    (ea : p.E c u a) (ea' : p.E c v (f a))
    (eb : p.E c u b) (eb' : p.E c v (f b)) : a = b := by
  by_contra hn
  exact h.forbid hu hv hne (h.tour.across (p.sym c) ha hb hn (h.out hu) (h.out hv)
    hne (p.sym c ea) eb (p.sym c ea') eb')

theorem twinInsert (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ha : a ∈ C) (hb : b ∈ C)
    (ea : p.E c u a) (ea' : p.E c u (f a))
    (eb : p.E c v b) (eb' : p.E c v (f b)) : a = b := by
  by_contra hn
  exact h.forbid hu hv hne (h.tour.separate ha hb hn (h.out hu) (h.out hv)
    hne (p.sym c ea) ea' (p.sym c eb) eb')

theorem gapTwo (ha : a ∈ C) (hu : u ∈ Z) (hx : x ∈ Z) (hv : v ∈ Z)
    (hux : u ≠ x) (huv : u ≠ v) (hxv : x ≠ v)
    (ea : p.E c u a) (eux : p.E c x u) (exv : p.E c x v)
    (eb : p.E c v (f (f a))) : False := by
  have hc := h.size
  have hr := h.small
  have q := h.tour.replace (by omega) ha (h.out hu) (h.out hx) (h.out hv)
    hux huv hxv (p.sym c ea) (p.sym c eux) exv eb
  apply h.bad
  refine ⟨c,_,insert_subset (h.outside hu) (insert_subset (h.outside hx)
    (insert_subset (h.outside hv) (Subset.trans (erase_subset ..) h.subset))),?_,q⟩
  rw [card_insert_of_notMem (by simp [hux,huv,h.out hu]),
    card_insert_of_notMem (by simp [hxv,h.out hx]),card_insert_of_notMem (by simp [h.out hv]),
    card_erase_of_mem (h.tour.step ha)]
  omega

theorem threeHigh :
    ∃ H ⊆ Z, 3 ≤ H.card ∧ ∀ x ∈ H, r ≤ (nbr (p.E c) x C).card := by
  classical
  let W := Z.filter fun x => r+1 ≤ (nbr (p.E (!c)) x C).card
  have hw : W ⊆ Z := filter_subset ..
  have hc := h.size
  have hr := h.small
  have low : W.card ≤ r := by
    by_contra! hl
    obtain ⟨A,ha,he⟩ := exists_subset_card_eq (show r+1 ≤ W.card by omega)
    have hsub := Subset.trans ha hw
    apply h.bad
    exact crossing p (!c) (Subset.trans hsub h.outside) h.subset
      (Disjoint.mono_left hsub h.apart.symm) (by omega) he (by omega)
      (fun x hx => (mem_filter.mp (ha hx)).2)
  have := h.extra
  refine ⟨Z \ W,sdiff_subset,by rw [card_sdiff_of_subset hw]; omega,?_⟩
  intro x hx
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hx
  have hf : ¬r+1 ≤ (nbr (p.E (!c)) x C).card := fun he => hn (mem_filter.mpr ⟨hz,he⟩)
  have := p.split c x C
  omega

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B H : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

omit [DecidableEq V] in
theorem sameKind (P : V → Prop) (h : 3 ≤ H.card) :
    ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ((P u ∧ P v) ∨ (¬P u ∧ ¬P v)) := by
  classical
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq h
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp htc
  have hi := ht (mem_insert_self ..)
  have hj := ht (by simp : j ∈ ({i,j,k} : Finset V))
  have hk := ht (by simp : k ∈ ({i,j,k} : Finset V))
  by_cases pi : P i
  · by_cases pj : P j
    · exact ⟨i,hi,j,hj,hij,.inl ⟨pi,pj⟩⟩
    by_cases pk : P k
    · exact ⟨i,hi,k,hk,hik,.inl ⟨pi,pk⟩⟩
    exact ⟨j,hj,k,hk,hjk,.inr ⟨pj,pk⟩⟩
  by_cases pj : P j
  · by_cases pk : P k
    · exact ⟨j,hj,k,hk,hjk,.inl ⟨pj,pk⟩⟩
    exact ⟨i,hi,k,hk,hik,.inr ⟨pi,pk⟩⟩
  exact ⟨i,hi,j,hj,hij,.inr ⟨pi,pj⟩⟩

structure Twins (p : Paint V) (c : Bool) (C Z : Finset V) (f : V → V) (r : ℕ)
    (u v : V) (A : Finset V) : Prop where
  left : u ∈ Z
  right : v ∈ Z
  ne : u ≠ v
  sub : A ⊆ C
  size : A.card = r
  onL : ∀ a ∈ C, p.E c u a ↔ a ∈ A
  onR : ∀ a ∈ C, p.E c v a ↔ a ∈ A
  rare : (A ∩ A.image f).card ≤ 1

namespace Blocked

variable (h : Blocked p c S C Z f r)
include h

theorem imageIn (ha : A ⊆ C) : A.image f ⊆ C :=
  image_subset_iff.mpr fun _ hi => h.tour.step (ha hi)

theorem imageSize (ha : A ⊆ C) : (A.image f).card = A.card :=
  card_image_of_injOn (fun _ hi _ hj => h.tour.inj (ha hi) (ha hj))

theorem halfBound (ha : A ⊆ C) (hrare : (A ∩ A.image f).card ≤ 1) : A.card ≤ r := by
  have h1 := union_lower ha (h.imageIn ha)
  rw [h.imageSize ha,h.size] at h1
  omega

theorem alternating (ha : A ⊆ C) (hc : r ≤ A.card) (hi : ∀ a ∈ A, f a ∉ A) :
    ∀ a ∈ C, f a ∈ A ↔ a ∉ A := by
  have he : A.image f = C \ A := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a,haa,rfl⟩ := mem_image.mp hb
      exact mem_sdiff.mpr ⟨h.tour.step (ha haa),hi a haa⟩
    rw [h.imageSize ha,card_sdiff_of_subset ha,h.size]
    omega
  intro i hic
  refine ⟨fun hf him => hi i him hf,?_⟩
  intro hn
  by_contra hf
  have hm : f i ∈ A.image f := he.symm ▸ (mem_sdiff.mpr ⟨h.tour.step hic,hf⟩ : f i ∈ C \ A)
  obtain ⟨j,hj,hij⟩ := mem_image.mp hm
  exact hn (h.tour.inj (ha hj) hic hij ▸ hj)

theorem twin_independent (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (huc : r ≤ (nbr (p.E c) u C).card) (hvc : r ≤ (nbr (p.E c) v C).card)
    (hui : ¬ ∃ a ∈ C, p.E c u a ∧ p.E c u (f a))
    (hvi : ¬ ∃ a ∈ C, p.E c v a ∧ p.E c v (f a)) :
    ∃ A, Twins p c C Z f r u v A := by
  let A := nbr (p.E c) u C
  let B := nbr (p.E c) v C
  have ha : A ⊆ C := nbr_sub
  have hb : B ⊆ C := nbr_sub
  have ia : ∀ a ∈ A, f a ∉ A := fun a hi hj =>
    hui ⟨a,ha hi,(mem_nbr.mp hi).2,(mem_nbr.mp hj).2⟩
  have ib : ∀ b ∈ B, f b ∉ B := fun b hi hj =>
    hvi ⟨b,hb hi,(mem_nbr.mp hi).2,(mem_nbr.mp hj).2⟩
  have hrare : (A ∩ A.image f).card ≤ 1 := by
    have hd : Disjoint A (A.image f) := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      exact ia j hj hi
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
    decide
  have hc : A.card = r := le_antisymm (h.halfBound ha hrare) huc
  have hab : A ⊆ B := by
    intro i hi
    by_contra hn
    have hf := (h.alternating hb hvc ib i (ha hi)).mpr hn
    have ha' := (h.alternating ha huc ia (f i) (h.tour.step (ha hi))).mpr (ia _ hi)
    have hb' := (h.alternating hb hvc ib (f (f i)) (ha ha')).mpr (ib _ hf)
    have hs := h.size
    have ht := h.small
    exact h.tour.twoSteps (by omega) (ha hi) (h.shift hu hv hne (ha hi) (ha ha')
      (mem_nbr.mp hi).2 (mem_nbr.mp hf).2 (mem_nbr.mp ha').2 (mem_nbr.mp hb').2).symm
  have he : A = B := by
    apply eq_of_subset_of_card_le hab
    have hdis : Disjoint B (B.image f) := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      exact ib j hj hi
    rw [hc]
    exact h.halfBound hb (by simp [disjoint_iff_inter_eq_empty.mp hdis])
  refine ⟨A,hu,hv,hne,ha,hc,?_,?_,hrare⟩
  · intro i hi; simp [A,hi]
  · intro i hi; rw [he]; simp [B,hi]

theorem twin_adjacent (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (huc : r ≤ (nbr (p.E c) u C).card) (hvc : r ≤ (nbr (p.E c) v C).card)
    (hui : ∃ a ∈ C, p.E c u a ∧ p.E c u (f a))
    (hvi : ∃ a ∈ C, p.E c v a ∧ p.E c v (f a)) :
    ∃ A, Twins p c C Z f r u v A := by
  obtain ⟨i,hi,eu,eu'⟩ := hui
  obtain ⟨j,hj,ev,ev'⟩ := hvi
  have hij := h.twinInsert hu hv hne hi hj eu eu' ev ev'
  subst j
  let A := nbr (p.E c) u C ∪ nbr (p.E c) v C
  have ha : A ⊆ C := union_subset nbr_sub nbr_sub
  have hrare : (A ∩ A.image f).card ≤ 1 := by
    haveI : Nonempty V := ⟨i⟩
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨f i,?_⟩
    intro z hz
    obtain ⟨hz',hi'⟩ := mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi'
    have hw' := ha hw
    suffices eq : w = i by simp [eq]
    rcases mem_union.mp hw with hw|hw <;> rcases mem_union.mp hz' with hz'|hz'
    · exact h.twinInsert hu hv hne hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 ev ev'
    · exact h.shift hu hv hne hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 eu ev'
    · exact h.shift hv hu hne.symm hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 ev eu'
    · exact h.twinInsert hv hu hne.symm hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 eu eu'
  have hc := h.halfBound ha hrare
  have hlu : nbr (p.E c) u C = A :=
    eq_of_subset_of_card_le subset_union_left (hc.trans huc)
  have hlv : nbr (p.E c) v C = A :=
    eq_of_subset_of_card_le subset_union_right (hc.trans hvc)
  refine ⟨A,hu,hv,hne,ha,le_antisymm hc (by rw [← hlu]; exact huc),?_,?_,hrare⟩
  · intro z hz; rw [← hlu]; simp [hz]
  · intro z hz; rw [← hlv]; simp [hz]

theorem twins : ∃ u v A, Twins p c C Z f r u v A := by
  obtain ⟨H,hs,hc,hh⟩ := h.threeHigh
  obtain ⟨u,hu,v,hv,hn,hx⟩ := sameKind (fun x => ∃ a ∈ C, p.E c x a ∧ p.E c x (f a)) hc
  refine ⟨u,v,?_⟩
  rcases hx with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact h.twin_adjacent (hs hu) (hs hv) hn (hh _ hu) (hh _ hv) hi hj
  exact h.twin_independent (hs hu) (hs hv) hn (hh _ hu) (hh _ hv) hi hj

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

theorem hexagon {E : V → V → Prop} {i j l d e g : V}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hd' : d ∈ B) (he : e ∈ B) (hg : g ∈ B) (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (eid : E i d) (edj : E d j) (eje : E j e) (eel : E e l) (elg : E l g) (egi : E g i) :
    HasCycle E S 6 := by
  have hn (s) (hs : s ∈ A) (t) (ht : t ∈ B) : s ≠ t :=
    ne_of_mem_of_not_mem hs (disjoint_right.mp hd ht)
  have h1 := hn i hi d hd'
  have h2 := hn i hi e he
  have h3 := hn i hi g hg
  have h4 := (hn j hj d hd').symm
  have h5 := hn j hj e he
  have h6 := hn j hj g hg
  have h7 := (hn l hl d hd').symm
  have h8 := (hn l hl e he).symm
  have h9 := hn l hl g hg
  refine ⟨{i,d,j,e,l,g},insert_subset (ha hi) (insert_subset (hb hd')
    (insert_subset (ha hj) (insert_subset (hb he)
    (insert_subset (ha hl) (singleton_subset_iff.mpr (hb hg)))))),?_,i,g,?_,egi⟩
  · simp [hij,hil,hjl,hde,hdg,heg,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact .cons (by simp [h1,h2,h3,hij,hil]) eid
    (.cons (by simp [h4,h7,hde,hdg]) edj
    (.cons (by simp [h5,h6,hjl]) eje
    (.cons (by simp [h8,heg]) eel (.cons (by simp [h9]) elg (.point _)))))

namespace Blocked
variable (h : Blocked p c S C Z f r) (t : Twins p c C Z f r u v A)
include h t

theorem spacing (hn : ∀ i ∈ A, f (f i) ∉ A) :
    r = 2 ∧ ∃ i ∈ A, f i ∈ A := by
  let B := A.image f
  have hB := h.imageIn t.sub
  have hC : A ∪ B.image f = C := by
    have hd : Disjoint A (B.image f) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hn i hi hz
    apply eq_of_subset_of_card_le (union_subset t.sub (h.imageIn hB))
    rw [card_union_of_disjoint hd,h.imageSize hB,h.imageSize t.sub,h.size,t.size]
    omega
  have hm : B ⊆ (A ∩ B) ∪ (A ∩ B).image f := by
    intro z hz
    have hzC := hB hz
    rw [← hC] at hzC
    rcases mem_union.mp hzC with hzA|hzF
    · exact mem_union_left _ (mem_inter.mpr ⟨hzA,hz⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hzF
    obtain ⟨j,hj,hij⟩ := mem_image.mp hz
    have he : j = i := h.tour.inj (t.sub hj) (hB hi) hij
    subst j
    exact mem_union_right _ (mem_image_of_mem f (mem_inter.mpr ⟨hj,hi⟩))
  have hle := (card_le_card hm).trans (card_union_le ..)
  have hc : B.card = r := (h.imageSize t.sub).trans t.size
  have hi : ((A ∩ B).image f).card ≤ (A ∩ B).card := card_image_le
  have hr : (A ∩ B).card ≤ 1 := t.rare
  have := h.small
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxb
  exact ⟨by omega,i,hi,hxa⟩

theorem exceptional (hr : r = 2) (ha : a ∈ A) (hb : f a ∈ A)
    (hx : x ∈ Z) (hxu : x ≠ u) (hxv : x ≠ v)
    (exu : p.E c x u) (exv : p.E c x v) : False := by
  subst r
  have hc : C.card = 4 := h.size
  have hca := t.sub ha
  have hcb := t.sub hb
  have hcc := h.tour.step hcb
  have hcd := h.tour.step hcc
  have hab := (h.tour.fixedFree (by omega) hca).symm
  have hac := (h.tour.twoSteps (by omega) hca).symm
  have had := (h.tour.threeSteps (by omega) hca).symm
  have hbc := (h.tour.fixedFree (by omega) hcb).symm
  have hbd := (h.tour.twoSteps (by omega) hcb).symm
  have hcd' := (h.tour.fixedFree (by omega) hcc).symm
  have hfull : ({a,f a,f (f a),f (f (f a))} : Finset V) = C := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hca (insert_subset hcb
        (insert_subset hcc (singleton_subset_iff.mpr hcd)))
    simp [hc,hab,hac,had,hbc,hbd,hcd']
  have hlast : f (f (f (f a))) = a := by
    have h4 := h.tour.step hcd
    rw [← hfull] at h4
    simp only [mem_insert,mem_singleton] at h4
    rcases h4 with he|he|he|he
    · exact he
    · exact (had (h.tour.inj hcd hca he).symm).elim
    · exact (hbd (h.tour.inj hcd hcb he).symm).elim
    exact (hcd' (h.tour.inj hcd hcc he).symm).elim
  have hA : ({a,f a} : Finset V) = A :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair hab,t.size])
  have eua := (t.onL _ hca).mpr ha
  have eub := (t.onL _ hcb).mpr hb
  have evb := (t.onR _ hcb).mpr hb
  have euc : p.E (!c) u (f (f a)) := by
    rw [p.opp,t.onL _ hcc,← hA]; simp [hac.symm,hbc.symm]
  have eud : p.E (!c) u (f (f (f a))) := by
    rw [p.opp,t.onL _ hcd,← hA]; simp [had.symm,hbd.symm]
  have exa : p.E (!c) x a := (p.opp _ _ _).mpr
    fun he => h.insert2 hca hx t.left hxu he exu eub
  have exb : p.E (!c) x (f a) := (p.opp _ _ _).mpr
    fun he => h.insert2 hca t.left hx hxu.symm eua (p.sym _ exu) he
  have exc : p.E (!c) x (f (f a)) := (p.opp _ _ _).mpr
    fun he => h.insert2 hcb t.left hx hxu.symm eub (p.sym _ exu) he
  have exd : p.E (!c) x (f (f (f a))) := (p.opp _ _ _).mpr
    fun he => h.insert2 hcd hx t.left hxu he exu (hlast.symm ▸ eua)
  have hthree : ({u,v,x} : Finset V).card ≤ 3 := card_le_three
  have := h.extra
  have hsub := insert_subset t.left (insert_subset t.right (singleton_subset_iff.mpr hx))
  have := card_sdiff_add_card_eq_card hsub
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Z \ {u,v,x}).card by omega)
  obtain ⟨hwz,hne⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at hne
  have hwu : w ≠ u := hne.1
  have hwv : w ≠ v := hne.2.1
  have hwx : w ≠ x := hne.2.2
  by_cases hw1 : p.E c w a ∧ p.E c w (f a)
  · have hdis : Disjoint (insert x C) ({u,v,w} : Finset V) := by
      rw [disjoint_insert_left]
      exact ⟨by simp [hxu,hxv,hwx.symm],Disjoint.mono_right
        (insert_subset t.left (insert_subset t.right (singleton_subset_iff.mpr hwz))) h.apart⟩
    exact h.bad ⟨c,hexagon (insert_subset (h.outside hx) h.subset)
      (insert_subset (h.outside t.left) (insert_subset (h.outside t.right)
        (singleton_subset_iff.mpr (h.outside hwz)))) hdis (mem_insert_of_mem hca)
      (mem_insert_self ..) (mem_insert_of_mem hcb) (ne_of_mem_of_not_mem hca (h.out hx))
      hab (ne_of_mem_of_not_mem hcb (h.out hx)).symm (mem_insert_self ..)
      (by simp : v ∈ ({u,v,w} : Finset V)) (by simp : w ∈ ({u,v,w} : Finset V))
      t.ne hwu.symm hwv.symm (p.sym c eua) (p.sym c exu) exv evb (p.sym c hw1.2) hw1.1⟩
  have hα : ∃ i, (i = a ∨ i = f a) ∧ p.E (!c) w i := by
    by_cases hi : p.E c w a
    · exact ⟨_,.inr rfl,(p.opp _ _ _).mpr (fun he => hw1 ⟨hi,he⟩)⟩
    exact ⟨_,.inl rfl,(p.opp _ _ _).mpr hi⟩
  have hγ : ∃ j l, ((j = f (f a) ∧ l = f (f (f a))) ∨
      (j = f (f (f a)) ∧ l = f (f a))) ∧ p.E (!c) w j := by
    by_cases hi : p.E c w (f (f a))
    · refine ⟨_,_,.inr ⟨rfl,rfl⟩,(p.opp _ _ _).mpr ?_⟩
      exact fun he => hac (h.twinInsert t.left hwz hwu.symm hca hcc eua eub hi he)
    exact ⟨_,_,.inl ⟨rfl,rfl⟩,(p.opp _ _ _).mpr hi⟩
  obtain ⟨i,hi,ewi⟩ := hα
  obtain ⟨j,l,hjl,ewj⟩ := hγ
  have aux : i ∈ C ∧ j ∈ C ∧ l ∈ C ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ p.E (!c) x i ∧
      p.E (!c) u j ∧ p.E (!c) u l ∧ p.E (!c) x l := by
    rcases hi with rfl|rfl <;> rcases hjl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [hca,hcb,hcc,hcd,hac,had,hbc,hbd,hcd',hcd'.symm,exa,exb,exc,exd,euc,eud]
  obtain ⟨hi',hj',hl',hij,hil,hjl',exi,euj,eul,exl⟩ := aux
  exact h.bad ⟨!c,hexagon h.outside h.subset h.apart.symm hx hwz t.left hwx.symm hxu hwu
    hi' hj' hl' hij hil hjl' exi (p.sym _ ewi) ewj (p.sym _ euj) eul (p.sym _ exl)⟩

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

namespace Blocked
variable (h : Blocked p c S C Z f r) (t : Twins p c C Z f r u v A)
include h t

theorem notBoth (hx : x ∈ Z) (hxu : x ≠ u) (hxv : x ≠ v)
    (exu : p.E c x u) (exv : p.E c x v) : False := by
  have hn (a) (ha : a ∈ A) (hb : f (f a) ∈ A) : False :=
    h.gapTwo (t.sub ha) t.left hx t.right hxu.symm t.ne hxv
      ((t.onL _ (t.sub ha)).mpr ha) exu exv ((t.onR _ (t.sub hb)).mpr hb)
  obtain ⟨hr,i,hi,hfi⟩ := h.spacing t hn
  exact h.exceptional t hr hi hfi hx hxu hxv exu exv

theorem few (hx : x ∈ Z \ {u,v}) :
    (nbr (p.E c) x (insert u (insert v (A.image f)))).card ≤ 1 := by
  obtain ⟨hxz,hxn⟩ := mem_sdiff.mp hx
  simp only [mem_insert,mem_singleton,not_or] at hxn
  have hxu : x ≠ u := hxn.1
  have hxv : x ≠ v := hxn.2
  have test (y) (hy : y ∈ A.image f) (hyx : p.E c x y) : ¬p.E c x u ∧ ¬p.E c x v := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have he := t.sub ha
    exact ⟨fun e => h.insert2 he t.left hxz hxu.symm ((t.onL a he).mpr ha) (p.sym _ e) hyx,
      fun e => h.insert2 he t.right hxz hxv.symm ((t.onR a he).mpr ha) (p.sym _ e) hyx⟩
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_nbr,mem_insert] at hi hj
  obtain ⟨hi,ei⟩ := hi
  obtain ⟨hj,ej⟩ := hj
  rcases hi with rfl|rfl|hi <;> rcases hj with rfl|rfl|hj
  · rfl
  · exact (h.notBoth t hxz hxu hxv ei ej).elim
  · exact ((test _ hj ej).1 ei).elim
  · exact (h.notBoth t hxz hxu hxv ej ei).elim
  · rfl
  · exact ((test _ hj ej).2 ei).elim
  · exact ((test _ hi ei).1 ej).elim
  · exact ((test _ hi ei).2 ej).elim
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact congrArg f (h.shift t.left hxz hxu.symm (t.sub ha) (t.sub hb)
    ((t.onL _ (t.sub ha)).mpr ha) ei ((t.onL _ (t.sub hb)).mpr hb) ej)

theorem impossible : False := by
  let X := Z \ {u,v}
  let Y := insert u (insert v (A.image f))
  have hx : X ⊆ S := Subset.trans sdiff_subset h.outside
  have hb := h.imageIn t.sub
  have hy : Y ⊆ S := insert_subset (h.outside t.left)
    (insert_subset (h.outside t.right) (Subset.trans hb h.subset))
  have hxy : Disjoint X Y := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
    simp only [Y,mem_insert] at hj
    simp only [mem_insert,mem_singleton] at hno
    exact hj.elim (fun e => hno (.inl e)) (fun e => e.elim (fun a => hno (.inr a))
      (fun he => h.out hi (hb he)))
  have hr := h.small
  have hxc : X.card = r+1 := by
    have hsub := insert_subset t.left (singleton_subset_iff.mpr t.right)
    dsimp [X]
    rw [card_sdiff_of_subset hsub,card_pair t.ne,h.extra]
    omega
  have hn (i) (hi : i ∈ Z) : i ∉ A.image f := fun hh => h.out hi (hb hh)
  have hyc : Y.card = r+2 := by
    dsimp [Y]
    rw [card_insert_of_notMem (by simp [t.ne,hn _ t.left]),
      card_insert_of_notMem (hn _ t.right),h.imageSize t.sub,t.size]
  apply h.bad
  apply crossing p (!c) hx hy hxy (by omega) hxc (by omega)
  intro i hi
  have hf : (nbr (p.E c) i Y).card ≤ 1 := h.few t hi
  have hs := p.split c i Y
  omega

end Blocked

/-- The sufficient bound R(C_(2k)) ≤ 3k. -/
theorem even_cycle (p : Paint V) (hr : 2 ≤ r) (hs : 3*r ≤ S.card) :
    ForcesCycle p S (2*r) := by
  induction r,hr using Nat.le_induction with
  | base => exact cycleFour p hs
  | succ r hr ih =>
    by_contra bad
    obtain ⟨c,C,hc,hcr,q⟩ := ih (by omega)
    obtain ⟨f,t⟩ := q.orient
    have he := card_sdiff_add_card_eq_card hc
    obtain ⟨Z,hz,hzr⟩ := exists_subset_card_eq (show r+3 ≤ (S \ C).card by omega)
    have h : Blocked p c S C Z f r := ⟨t,hc,Subset.trans hz sdiff_subset,
      Disjoint.mono_right hz sdiff_disjoint.symm,hcr,hzr,hr,bad⟩
    obtain ⟨u,v,A,tw⟩ := h.twins
    exact h.impossible tw

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {p : Paint V} {S C X Y : Finset V}
    {k l : ℕ} {c : Bool} {x : V}

structure Avoids (p : Paint V) (S : Finset V) (k l : ℕ) : Prop where
  length : 3 ≤ k
  leaves : 1 ≤ l
  few : l < k
  size : S.card + 1 = 3*k+l
  bad : ¬ Found p S k l

namespace Avoids
variable (h : Avoids p S k l)
include h

theorem sparse (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C) (hx : x ∈ C) :
    (nbr (p.E c) x (S \ C)).card < l :=
  Nat.lt_of_not_le (fun he => h.bad ⟨c,C,hC,hc,q,x,hx,he⟩)

theorem second (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hX : X ⊆ C) (hs : X.card = k) :
    ∃ Y ⊆ S \ C, Y.card = k ∧ Circuit (p.E (!c)) (X ∪ Y) := by
  have hz := card_sdiff_add_card_eq_card hC
  have := h.few
  have := h.size
  have := h.length
  have hdis : Disjoint X (S \ C) := Disjoint.mono_left hX sdiff_disjoint.symm
  have hn (a) (ha : a ∈ X) : k ≤ (nbr (p.E (!c)) a (S \ C)).card := by
    have := h.sparse hC hc q (hX ha)
    have := p.split c a (S \ C)
    omega
  obtain ⟨Y,hY,hy,qq⟩ := jackson (p.sym (!c)) hdis (by omega) hs.le (by omega) hn
  exact ⟨Y,hY,hy.trans hs,qq⟩

theorem exterior (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hX : X ⊆ C) (hs : X.card = k) (hx : x ∈ X) :
    (nbr (p.E (!c)) x (C \ X)).card ≤ (nbr (p.E c) x (S \ C)).card := by
  obtain ⟨Y,hY,hy,qq⟩ := h.second hC hc q hX hs
  have hcY : Disjoint C Y := Disjoint.mono_right hY sdiff_disjoint.symm
  have hus : X ∪ Y ⊆ S :=
    union_subset (Subset.trans hX hC) (Subset.trans hY sdiff_subset)
  have huc : (X ∪ Y).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono_left hX hcY),hs,hy]
    omega
  have hb := h.sparse hus huc qq (mem_union_left Y hx)
  have hsub : (C \ X) ∪ ((S \ C) \ Y) ⊆ S \ (X ∪ Y) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    rcases hi with ⟨hi,hn⟩|⟨⟨hi,hn⟩,hy'⟩
    · exact ⟨hC hi,not_or.mpr ⟨hn,disjoint_left.mp hcY hi⟩⟩
    exact ⟨hi,not_or.mpr ⟨fun h' => hn (hX h'),hy'⟩⟩
  have hlt := (card_le_card (nbr_mono (E:=p.E (!c)) (a:=x) hsub)).trans_lt hb
  have hdis : Disjoint (C \ X) ((S \ C) \ Y) :=
    Disjoint.mono sdiff_subset sdiff_subset sdiff_disjoint.symm
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hdis)] at hlt
  have := h.size
  have := card_sdiff_add_card_eq_card hC
  have := p.split c x (S \ C)
  have := nbr_parts (E:=p.E (!c)) (a:=x) hY
  have := nbr_bound (E:=p.E (!c)) (a:=x) (s:=Y)
  omega

theorem inside (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hx : x ∈ C) :
    (nbr (p.E (!c)) x (C.erase x)).card ≤ (nbr (p.E c) x (S \ C)).card := by
  by_contra! ho
  have := h.sparse hC hc q hx
  have := h.few
  have := h.length
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq
    (show (nbr (p.E c) x (S \ C)).card+1 ≤ (nbr (p.E (!c)) x (C.erase x)).card by omega)
  have he : k ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨D,hD,hD',hdk⟩ := exists_subsuperset_card_eq (Subset.trans hU nbr_sub)
    (show U.card ≤ k by omega) he
  have hdC := Subset.trans hD' (erase_subset ..)
  have hsc : (C \ D).card = k := by rw [card_sdiff_of_subset hdC,hc,hdk]; omega
  have hmx : x ∈ C \ D := mem_sdiff.mpr ⟨hx,fun he' => (mem_erase.mp (hD' he')).1 rfl⟩
  have hj := h.exterior hC hc q sdiff_subset hsc hmx
  have hsub : U ⊆ nbr (p.E (!c)) x (C \ (C \ D)) := by
    intro i hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hdC (hD hi),
      fun hh => (mem_sdiff.mp hh).2 (hD hi)⟩,(mem_nbr.mp (hU hi)).2⟩
  have := (card_le_card hsub).trans hj
  omega

theorem degree (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C) (hx : x ∈ C) :
    2*k ≤ (nbr (p.E c) x (S.erase x)).card + 1 := by
  have hh := h.inside hC hc q hx
  have hd : Disjoint (C.erase x) (S \ C) :=
    Disjoint.mono_left (erase_subset ..) sdiff_disjoint.symm
  have hsub : (C.erase x) ∪ (S \ C) ⊆ S.erase x := by
    intro y hy
    simp only [mem_union,mem_erase,mem_sdiff] at hy ⊢
    rcases hy with ⟨hn,hy⟩|⟨hy,hn⟩
    · exact ⟨hn,hC hy⟩
    exact ⟨ne_of_mem_of_not_mem hx hn |>.symm,hy⟩
  have hm := card_le_card (nbr_mono (E:=p.E c) (a:=x) hsub)
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd)] at hm
  have := p.split c x (C.erase x)
  rw [card_erase_of_mem hx] at this
  omega

theorem false_of_avoids : False := by
  have := h.length
  have := h.leaves
  have := h.few
  have := h.size
  obtain ⟨d,C,hC,hc,q⟩ := even_cycle (S:=S) p (r:=k) (by omega) (by omega)
  obtain ⟨U,hU,huk⟩ := exists_subset_card_eq (show k ≤ C.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨Y,hY,hy,qq⟩ := h.second hC hc q hU huk
  have hus : U ∪ Y ⊆ S :=
    union_subset (Subset.trans hU hC) (Subset.trans hY sdiff_subset)
  have huc : (U ∪ Y).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono hU hY sdiff_disjoint.symm),huk,hy]
    omega
  have hred := h.degree hC hc q (hU ha)
  have hblue := h.degree hus huc qq (mem_union_left Y ha)
  have hs := p.split d a (S.erase a)
  rw [card_erase_of_mem (hC (hU ha))] at hs
  omega

end Avoids

theorem upper_bound (p : Paint V) (hk : 3 ≤ k) (hl : 1 ≤ l) (hlt : l < k)
    (hs : S.card + 1 = 3*k+l) : Found p S k l :=
  Classical.byContradiction (fun hn => Avoids.false_of_avoids
    (⟨hk,hl,hlt,hs,hn⟩ : Avoids p S k l))

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T : Finset V} {x y a b z u : V} {l : ℕ} {f : V → V}

/-- Cut two directed edges. Join their starts through a new two-vertex path,
and join their ends directly, reversing one of the two old paths. -/
theorem Tour.around (p : Tour E U f) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b)
    (hya : E y a) (e : E a b) (hbz : E b z) (hf : E (f y) (f z)) :
    Circuit E (insert a (insert b U)) := by
  obtain ⟨s,t,ht,hd,ps,pt⟩ := p.pieces hy hz hne
  subst U
  rw [mem_union,not_or] at ha hb
  have q := (ps.snoc hb.1 (sym hbz)).snoc
    (show a ∉ insert b s by simp [hab,ha.1]) (sym e)
  have hdis : Disjoint (insert a (insert b s)) t :=
    disjoint_insert_left.mpr ⟨ha.2,disjoint_insert_left.mpr ⟨hb.2,hd⟩⟩
  have r := q.glue (pt.flip sym) hdis (sym hya)
  rw [insert_union,insert_union] at r
  exact ⟨_,_,r,sym hf⟩

theorem Tour.substitute (p : Tour E U f) (h : 1 < U.card) (hy : y ∈ U)
    (hx : x ∉ U) (ey : E y x) (ef : E x (f (f y))) :
    Circuit E (insert x (U.erase (f y))) :=
  ⟨x,y,.cons (by simp [hx]) ef (p.skip h hy),ey⟩

theorem quota_two (G : V → Finset V) (h : T.Nonempty) (hl : 2 ≤ l)
    (hs : ∀ i ∈ T, G i ⊆ U) (hc : ∀ i ∈ T, l ≤ (G i).card)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i) (G j)) :
    T.card + T.card + l ≤ U.card + 2 := by
  induction T using Finset.induction_on generalizing U with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a T ha ih =>
    have h0 := hs a (mem_insert_self ..)
    have h1 := hc a (mem_insert_self ..)
    rw [card_insert_of_notMem ha]
    rcases T.eq_empty_or_nonempty with rfl|ht
    · rw [card_empty]
      have := card_le_card h0
      omega
    have sub (i) (hi : i ∈ T) : G i ⊆ U \ G a := by
      intro v hv
      exact mem_sdiff.mpr ⟨hs i (mem_insert_of_mem hi) hv,fun h' =>
        disjoint_left.mp (hd a (mem_insert_self ..) i (mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm) h' hv⟩
    have := ih ht sub (fun i hi => hc i (mem_insert_of_mem hi))
      (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have := card_sdiff_add_card_eq_card h0
    omega

namespace Jackson

def Varied (E : V → V → Prop) (U Y : Finset V) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, nbr E a Y ≠ nbr E b Y

omit [DecidableEq V] in
theorem Varied.mono {T : Finset V} (h : Varied E U Y) (hs : U ⊆ T) : Varied E T Y := by
  obtain ⟨a,ha,b,hb,hne⟩ := h
  exact ⟨a,hs ha,b,hs hb,hne⟩

/-- If all outside contacts of the new row are unusable by the old rows
and the new row sees just one cycle column, the old rows all agree. -/
theorem rigid (ht : T ⊆ Y) (hy : Y.card + 1 = l+l) (hu : U ⊆ X)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (h1 : (nbr E x T).card ≤ 1)
    (hn : ∀ a ∈ U, ∀ b ∈ Y \ T, E x b → ¬ E a b) : ¬ Varied E U Y := by
  have hc := nbr_parts (E:=E) (a:=x) ht
  have hsub : nbr E x (Y \ T) ⊆ Y := Subset.trans nbr_sub sdiff_subset
  have he := card_sdiff_add_card_eq_card hsub
  have same (a) (ha : a ∈ U) : nbr E a Y = Y \ nbr E x (Y \ T) := by
    apply eq_of_subset_of_card_le
    · intro b hb
      exact mem_sdiff.mpr ⟨nbr_sub hb,fun h => hn a ha b (nbr_sub h)
        (mem_nbr.mp h).2 (mem_nbr.mp hb).2⟩
    have := hd _ (hu ha)
    have := hd _ hx
    omega
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((same a ha).trans (same b hb).symm)

end Jackson
end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

namespace Jackson

theorem enlarge_contact (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (huk : U.card + 2 ≤ k) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (hv : Varied E U Y) (hn : (nbr E x T).Nonempty) :
    Cover E X Y (insert x U) := by
    by_contra hfail
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : k - T.card ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count := quota_two G hn (show 2 ≤ k - T.card by omega) hs hsize hdis
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    have h1 : (nbr E x T).card ≤ 1 := by omega
    obtain ⟨c,hc⟩ := hn
    obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
    have ha := hu (p.colStep h ht hct)
    have hcsub : T ⊆ nbr E (f c) Y := by
      have hupper := card_le_card (hs c hc)
      have := nbr_parts (E:=E) (a:=f c) ht
      have := hd _ ha
      have := nbr_bound (E:=E) (a:=f c) (s:=T)
      dsimp [G] at hupper
      have eq := eq_of_subset_of_card_le (show nbr E (f c) T ⊆ T from nbr_sub)
        (by omega)
      exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)
    apply rigid ht hy hu hd hx h1 _ hv
    intro a hau z hz exz eaz
    have hzY := (mem_sdiff.mp hz).1
    have hfa := p.rowStep h hu hau
    have hne : c ≠ a := (ne_of_mem_of_not_mem (hu hau)
      (disjoint_right.mp h (ht hct))).symm
    apply hfail
    apply add_row ht htc hxu hz
    exact p.around (fun _ _ e => e.symm) (mem_union_right _ hct)
      (mem_union_left _ hau) hne nx (outside _ hz)
      (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
      (.left hx hzY exz) (.right (hu hau) hzY eaz)
      (.left ha (ht hfa) (mem_nbr.mp (hcsub hfa)).2)

theorem overlap (hy : Y.card + 1 = k+k)
    (hx : k ≤ (nbr E x Y).card) (hu : k ≤ (nbr E u Y).card) :
    ∃ c ∈ Y, E x c ∧ E u c := by
  have := union_lower (s:=nbr E x Y) (t:=nbr E u Y) (w:=Y) nbr_sub nbr_sub
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (nbr E x Y ∩ nbr E u Y).card)
  simp only [mem_inter,mem_nbr] at hc
  exact ⟨c,hc.1.1,hc.1.2,hc.2.2⟩

theorem enlarge_varied (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (huk : U.card + 2 ≤ k) (hv : Varied E U Y) : Cover E X Y (insert x U) := by
  by_cases hn : (nbr E x T).Nonempty
  · exact enlarge_contact h hu ht huk htc hy hd hx hxu p hv hn
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,exc,eac⟩ := overlap hy (hd x hx) (hd a ha)
  obtain ⟨d,hdd,exd,ebd⟩ := overlap hy (hd x hx) (hd _ hb)
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',exc⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',exd⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd)
  by_cases hdc : d = c
  · subst d
    have q := p.substitute hs hah nc (.left ha hc eac) (.right hb hc ebd)
    have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
    have he : insert c ((U ∪ T).erase (f a)) = U ∪ insert c (T.erase (f a)) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu]
      tauto
    rw [he] at q
    obtain ⟨g,r⟩ := q.orient
    have hsub := insert_subset hc (Subset.trans (erase_subset (f a) T) ht)
    have hnum : (insert c (T.erase (f a))).card = U.card := by
      rw [card_insert_of_notMem (by simp [hct]),card_erase_of_mem hyt]
      omega
    exact enlarge_contact h hu hsub huk hnum hy hd hx hxu r hv
      ⟨c,mem_nbr.mpr ⟨mem_insert_self ..,exc⟩⟩
  have q := p.replace hs hah nc nx nd hxc.symm (Ne.symm hdc) hxd
    (.left ha hc eac) (.right hx hc exc)
    (.left hx hdd exd) (.right hb hdd ebd)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc (insert_subset hdd (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T A B : Finset V} {x y u v t : V} {k l : ℕ}

namespace Jackson

theorem start_pair (h : Disjoint X Y) (ha : x ∈ X) (hb : y ∈ X) (hab : x ≠ y)
    (hc : 1 < (nbr E x Y ∩ nbr E y Y).card) : Cover E X Y {x,y} := by
  have hu := insert_subset ha (singleton_subset_iff.mpr hb)
  have hu2 := card_pair hab
  obtain ⟨c,hc,d,hdd,hcd⟩ := one_lt_card.mp hc
  simp only [mem_inter,mem_nbr] at hc hdd
  have ht : ({c,d} : Finset V) ⊆ Y := by
    exact insert_subset hc.1.1 (singleton_subset_iff.mpr hdd.1.1)
  have ht2 : ({c,d} : Finset V).card = 2 := by simp [hcd]
  have hc4 : (({x,y} : Finset V) ∪ {c,d}).card = 4 := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h),hu2,ht2]
  have he : ({x,y} : Finset V) ∪ {c,d} = {x,c,y,d} := by
    ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto
  refine ⟨{c,d},ht,ht2.trans hu2.symm,?_⟩
  rw [he] at hc4 ⊢
  exact circuit4 hc4 (.left ha hc.1.1 hc.1.2) (.right hb hc.2.1 hc.2.2)
    (.left hb hdd.2.1 hdd.2.2) (.right ha hdd.1.1 hdd.1.2)

theorem grow (h : Disjoint X Y) (hk : X.card < l) (hy : Y.card + 1 = l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hu : U ⊆ X) (hu2 : 2 ≤ U.card) (hv : Varied E U Y)
    (q : Cover E X Y U) (ht : T ⊆ X) : Cover E X Y (T ∪ U) := by
  induction T using Finset.induction_on with
  | empty => simpa using q
  | @insert a T ha ih =>
    have hT := Subset.trans (subset_insert a T) ht
    have g := ih hT
    rw [insert_union]
    by_cases hau : a ∈ T ∪ U
    · rwa [insert_eq_of_mem hau]
    have haX := ht (mem_insert_self ..)
    have hg := union_subset hT hu
    have hg' := card_le_card (insert_subset haX hg)
    rw [card_insert_of_notMem hau] at hg'
    obtain ⟨Z,hz,hzc,hq⟩ := g
    obtain ⟨f,p⟩ := hq.orient
    have hus : U ⊆ T ∪ U := subset_union_right
    exact enlarge_varied h hg hz (hu2.trans (card_le_card hus)) hzc hy hd haX hau p
      (by omega) (hv.mono hus)

theorem bad_pair (h : Disjoint X Y) (hk : X.card < l) (hy : Y.card + 1 = l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hn : ¬ Cover E X Y X) (ha : x ∈ X) (hb : y ∈ X)
    (hne : nbr E x Y ≠ nbr E y Y) : (nbr E x Y ∩ nbr E y Y).card ≤ 1 := by
  by_contra! hc
  have hxy : x ≠ y := fun he => hne (he ▸ rfl)
  have sub := insert_subset ha (singleton_subset_iff.mpr hb)
  have q := start_pair h ha hb hxy hc
  have g := grow h hk hy hd sub (card_pair hxy).ge
    ⟨x,mem_insert_self ..,y,by simp,hne⟩ q (Subset.refl X)
  rw [union_eq_left.mpr sub] at g
  exact hn g

theorem identical (h : Disjoint X Y) (h2 : 2 ≤ X.card) (hk : X.card ≤ l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hcon : ¬ Varied E X Y) :
    Cover E X Y X := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨B,hb,hl⟩ := exists_subset_card_eq (hd a ha)
  have hs := Subset.trans hb nbr_sub
  have hed (x) (hx : x ∈ X) : l ≤ (nbr E x B).card := by
    have he : nbr E x Y = nbr E a Y := Classical.byContradiction
      (fun h' => hcon ⟨x,hx,a,ha,h'⟩)
    have hb' : B ⊆ nbr E x B := by
      intro z hz
      exact mem_nbr.mpr ⟨hz,(mem_nbr.mp (show z ∈ nbr E x Y by rw [he]; exact hb hz)).2⟩
    exact hl.ge.trans (card_le_card hb')
  obtain ⟨T,ht,htc,q⟩ := cover (Disjoint.mono_right hs h) (Subset.refl X) h2 hk
    (by omega) hed
  refine ⟨T,Subset.trans ht hs,htc,q.weaken ?_⟩
  intro i _ j _ e
  rcases e with ⟨hi,hj,e⟩|⟨hj,hi,e⟩
  · exact .left hi (hs hj) e
  exact .right hj (hs hi) e

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem Arc.orientClosing (q : Arc E U a b) (e : E b a) : ∃ f, f b = a ∧ Tour E U f := by
  obtain ⟨f,hf,pf⟩ := q.record e
  have steps (x : V) (hx : x ∈ U) :
      E x (f x) ∧ Arc (fun i j => f i = j ∧ E i j) U (f x) x := by
    by_cases hb : x = b
    · subst x
      rw [hf]
      exact ⟨e,pf⟩
    obtain ⟨l,r,y,hs,hd,pl,⟨hy,he⟩,pr⟩ := pf.cut hx hb
    rw [hy,hs,union_comm]
    exact ⟨he,pr.glue pl hd.symm ⟨hf,e⟩⟩
  exact ⟨f,hf,fun x hx => (steps x hx).1,fun x hx => (steps x hx).2⟩

theorem Tour.redirect (p : Tour E U f) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z) (e : E y z) (h : E (f y) (f z)) :
    ∃ g, g y = z ∧ Tour E U g := by
  obtain ⟨L,R,eq,hd,q,r⟩ := p.pieces hy hz hne
  have u := (q.flip sym).glue r hd h
  rw [← eq] at u
  exact u.orientClosing e

/-- If there are precisely as many available places as nonempty disjoint
bins, every bin has size one. -/
theorem bins (G : V → Finset V) (hc : R.card ≤ D.card)
    (hs : ∀ i ∈ D, G i ⊆ R) (hn : ∀ i ∈ D, 1 ≤ (G i).card)
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (G i) (G j)) (hz : z ∈ D) :
    (G z).card = 1 := by
  have ht := card_sdiff_add_card_eq_card (hs z hz)
  have hz' := hn z hz
  have he := card_erase_of_mem hz
  rcases (D.erase z).eq_empty_or_nonempty with h0|h0
  · rw [h0,card_empty] at he
    have := card_pos.mpr (show D.Nonempty from ⟨z,hz⟩)
    omega
  have sub (i) (hi : i ∈ D.erase z) : G i ⊆ R \ G z := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact fun j hj => mem_sdiff.mpr ⟨hs _ hi hj,disjoint_left.mp (hd _ hi _ hz hne) hj⟩
  have := disjoint_quota G h0 (show 1 ≤ 1 from le_rfl) sub (fun i hi => hn _ (mem_erase.mp hi).2)
    (fun i hi j hj => hd i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  omega

namespace Jackson

/-- When r=k−1, failure of insertion forces each marked row to see
every old column. This holds for every orientation and every reordering
which is still a cycle. -/
theorem marked (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hc : y ∈ nbr E x T) : T ⊆ nbr E (f y) Y := by
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : 1 ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    have hb := bins G (by omega : W.card ≤ (nbr E x T).card) hs hsize hdis hc
    have ha := hu (p.colStep h ht (mem_nbr.mp hc).1)
    have := hd _ ha
    have := nbr_parts (E:=E) (a:=f y) ht
    dsimp [G] at hb
    have eq := eq_of_subset_of_card_le (show nbr E (f y) T ⊆ T from nbr_sub) (by omega)
    exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)

/-- No outside column can be used by both x and an old row. -/
theorem privateNew (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) : ∀ a ∈ U, ∀ z ∈ Y \ T, E x z → ¬ E a z := by
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    obtain ⟨c,hc⟩ := hn
    have hcsub := marked h hu ht htc hk hy hd hx hxu p hfail hc
    obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
    have ha := hu (p.colStep h ht hct)
    intro a hau z hz exz eaz
    have hzY := (mem_sdiff.mp hz).1
    have hfa := p.rowStep h hu hau
    have hne : c ≠ a := (ne_of_mem_of_not_mem (hu hau)
      (disjoint_right.mp h (ht hct))).symm
    apply hfail
    apply add_row ht htc hxu hz
    exact p.around (fun _ _ e => e.symm) (mem_union_right _ hct)
      (mem_union_left _ hau) hne nx (outside _ hz)
      (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
      (.left hx hzY exz) (.right (hu hau) hzY eaz)
      (.left ha (ht hfa) (mem_nbr.mp (hcsub hfa)).2)

theorem allOld (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) (ha : a ∈ U) : T ⊆ nbr E a Y := by
  obtain ⟨c,hc,hxc,hac⟩ := overlap hy (hd _ hx) (hd _ (hu ha))
  have hct : c ∈ T := Classical.byContradiction fun h' =>
    privateNew h hu ht htc hk hy hd hx hxu p hfail hn _ ha c (mem_sdiff.mpr ⟨hc,h'⟩) hxc hac
  have hm := mem_nbr.mpr (show c ∈ T ∧ E x c from ⟨hct,hxc⟩)
  have full := marked h hu ht htc hk hy hd hx hxu p hfail hm
  have hfa := p.rowStep h hu ha
  have hne := ne_of_mem_of_not_mem hc (disjoint_left.mp h (hu ha))
  obtain ⟨g,hg,r⟩ := p.redirect (fun _ _ e => e.symm) (mem_union_right _ hct)
    (mem_union_left _ ha) hne (.right (hu ha) hc hac)
    (.left (hu (p.colStep h ht hct)) (ht hfa) (mem_nbr.mp (full hfa)).2)
  rw [← hg]
  exact marked h hu ht htc hk hy hd hx hxu r hfail hm

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

theorem rowPath (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint P A)
    (hp : P.card = A.card + 1) (he : ∀ i ∈ P, ∀ j ∈ A, E i j) (hx : x ∈ P) :
    ∃ y ∈ P, Arc E (P ∪ A) x y := by
  induction A using Finset.induction_on generalizing P x with
  | empty =>
    obtain ⟨y,hy⟩ := card_eq_one.mp (by simpa using hp)
    subst P
    have := mem_singleton.mp hx
    subst y
    exact ⟨x,hx,by rw [union_empty]; exact .point _⟩
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hp
    have hd' := disjoint_insert_right.mp hd
    have hc : (P.erase x).card = A.card + 1 := by rw [card_erase_of_mem hx]; omega
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (P.erase x).card)
    obtain ⟨y,hy,q⟩ := ih (Disjoint.mono_left (erase_subset x P) hd'.2) hc
      (fun i hi j hj => he i (mem_erase.mp hi).2 j (mem_insert_of_mem hj)) hb
    have hxA := disjoint_left.mp hd hx
    have hxA' := disjoint_left.mp hd'.2 hx
    have ha' : a ∉ P.erase x ∪ A := by simp [ha,hd'.1]
    have eq : P ∪ insert a A = insert x (insert a (P.erase x ∪ A)) := by
      rw [← union_insert,← insert_union,insert_erase hx]
    refine ⟨y,(mem_erase.mp hy).2,?_⟩
    rw [eq]
    exact .cons (by simpa [hxA'] using hxA) (he _ hx _ (mem_insert_self ..))
      (.cons ha' (sym (he _ (mem_erase.mp hb).2 _ (mem_insert_self ..))) q)

theorem gridCycle (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint P A)
    (hp : P.card = A.card) (he : ∀ i ∈ P, ∀ j ∈ A, E i j) (hn : P.Nonempty) :
    Circuit E (P ∪ A) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,ha⟩ := card_pos.mp (hp ▸ card_pos.mpr ⟨x,hx⟩ : 0 < A.card)
  have hc : P.card = (A.erase a).card + 1 := by
    have := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨y,hy,q⟩ := rowPath sym (Disjoint.mono_right (erase_subset a A) hd) hc
    (fun i hi j hj => he _ hi _ (mem_erase.mp hj).2) hx
  have hna := disjoint_right.mp hd ha
  have r := q.snoc (show a ∉ P ∪ A.erase a by simp [hna]) (he y hy a ha)
  rw [← union_insert,insert_erase ha] at r
  exact ⟨x,a,r,sym (he x hx a ha)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

/-- Cycle insertion in a complete bipartite grid via two outside
vertices, each having two neighbors on the opposite side. -/
theorem twoLinks (sym : ∀ ⦃i j⦄, E i j → E j i)
    (h : Disjoint U T) (hc : U.card = T.card) (he : ∀ i ∈ U, ∀ j ∈ T, E i j)
    (hx : x ∉ U ∪ T) (hz : z ∉ U ∪ T) (hne : x ≠ z)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (eza : E z a) (ezb : E z b)
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (exu : E x u) (exv : E x v) :
    Circuit E (insert x (insert z (U ∪ T))) := by
  let L := U.erase a
  let R := T \ {u,v}
  have hl : L ⊆ U := erase_subset ..
  have hr : R ⊆ T := sdiff_subset
  have hs : L.card = R.card + 1 := by
    have := card_sdiff_add_card_eq_card (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [card_pair huv] at this
    dsimp [L,R]
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨w,hw,q⟩ := rowPath sym (Disjoint.mono hl hr h) hs
    (fun i hi j hj => he i (hl hi) j (hr hj)) (show b ∈ L from mem_erase.mpr ⟨hab.symm,hb⟩)
  have hna : a ∉ L ∪ R :=
    fun hh => (mem_union.mp hh).elim (fun h' => (mem_erase.mp h').1 rfl)
      (fun h' => disjoint_left.mp h ha (hr h'))
  have out (i) (hi : i ∈ T) (h' : i = u ∨ i = v) : i ∉ insert a (L ∪ R) := by
    intro hm
    rcases mem_insert.mp hm with hm|hm
    · exact ne_of_mem_of_not_mem ha (disjoint_right.mp h hi) hm.symm
    rcases mem_union.mp hm with hm|hm
    · exact disjoint_right.mp h hi (hl hm)
    exact (mem_sdiff.mp hm).2 (by simpa using h')
  have hnu := out u hu (.inl rfl)
  have hnv := out v hv (.inr rfl)
  have inc := union_subset_union hl hr
  have hxv : x ≠ v := (ne_of_mem_of_not_mem (mem_union_right U hv) hx).symm
  have hzu : z ≠ u := (ne_of_mem_of_not_mem (mem_union_right U hu) hz).symm
  have hzv : z ≠ v := (ne_of_mem_of_not_mem (mem_union_right U hv) hz).symm
  have hz' : z ∉ insert a (L ∪ R) := fun hm => hz
    ((insert_subset (mem_union_left T ha) inc) hm)
  have hnz : z ∉ L ∪ R := fun h' => hz (inc h')
  have pa : a ≠ z := ne_of_mem_of_not_mem (mem_union_left T ha) hz
  have f := Arc.cons (show a ∉ insert z (L ∪ R) from fun h' =>
    (mem_insert.mp h').elim pa hna) (sym eza) (Arc.cons hnz ezb q)
  have un : u ∉ insert a (insert z (L ∪ R)) := by
    rw [insert_comm]
    exact fun hm => (mem_insert.mp hm).elim hzu.symm hnu
  have q1 := f.snoc un (he _ (hl hw) _ hu)
  have eq : insert u (insert a (insert z (L ∪ R))) =
      insert z (U ∪ (T.erase v)) := by
    have eqT : insert u R = T.erase v := by
      ext i
      simp only [mem_insert,mem_sdiff,mem_singleton,mem_erase,R]
      by_cases hi : i = u
      · subst i; simp [hu,huv]
      tauto
    rw [← eqT,union_insert,show U ∪ R = insert a (L ∪ R) by rw [← insert_union,show insert a L = U from insert_erase ha]]
    rw [insert_comm a z,insert_comm u z]
  rw [eq] at q1
  have noV : v ∉ insert z (U ∪ T.erase v) := by simp [hzv.symm,disjoint_right.mp h hv]
  have q2 := q1.snoc (show x ∉ insert z (U ∪ T.erase v) from fun h' =>
    (mem_insert.mp h').elim hne (fun hh => hx (union_subset_union (Subset.refl U)
      (erase_subset ..) hh))) (sym exu)
  have q3 := q2.snoc (show v ∉ insert x (insert z (U ∪ T.erase v)) from
    fun hm => (mem_insert.mp hm).elim hxv.symm noV) exv
  rw [insert_comm v x,insert_comm v z,← union_insert,insert_erase hv] at q3
  exact ⟨a,v,q3,sym (he _ ha _ hv)⟩

/-- Equal-sized row and column parts with a complete common core, and
one further private column for each row. -/
structure Petals (E : V → V → Prop) (X Y T : Finset V) (k : ℕ) : Prop where
  size : X.card = k
  core : T ⊆ Y
  length : T.card + 1 = k
  extras : (Y \ T).card = k
  full : ∀ i ∈ X, T ⊆ nbr E i Y
  one : ∀ i ∈ X, (nbr E i (Y \ T)).card = 1
  apart : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (nbr E i (Y \ T)) (nbr E j (Y \ T))

namespace Jackson

theorem separated (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hx : x ∈ X) (hxu : x ∉ U)
    (hfail : ¬ Cover E X Y (insert x U))
    (h2 : 1 < (nbr E x T).card) (ho : ∀ a ∈ U, T ⊆ nbr E a Y)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    Disjoint (nbr E a (Y \ T)) (nbr E b (Y \ T)) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨u,hu',v,hv',hn⟩ := one_lt_card.mp h2
  obtain ⟨hut,hxu'⟩ := mem_nbr.mp hu'
  obtain ⟨hvt,hxv⟩ := mem_nbr.mp hv'
  obtain ⟨hzy,eaz⟩ := mem_nbr.mp hz
  have hzY := (mem_sdiff.mp hzy).1
  have hnX := disjoint_right.mp h hzY
  have hxY := disjoint_left.mp h hx
  have hnz : z ∉ U ∪ T := fun hi =>
    (mem_union.mp hi).elim (fun h' => hnX (hu h')) (mem_sdiff.mp hzy).2
  have hnx : x ∉ U ∪ T := fun hi =>
    (mem_union.mp hi).elim hxu (fun h' => hxY (ht h'))
  have he (i) (hi : i ∈ U) (j) (hj : j ∈ T) : Cross E X Y i j :=
    .left (hu hi) (ht hj) (mem_nbr.mp (ho i hi hj)).2
  apply hfail
  apply add_row ht htc hxu hzy
  exact twoLinks (fun _ _ e => e.symm) (Disjoint.mono hu ht h) htc.symm he hnx hnz
    (ne_of_mem_of_not_mem hx hnX) ha hb hab (.right (hu ha) hzY eaz)
    (.right (hu hb) hzY (mem_nbr.mp hz').2)
    hut hvt hn (.left hx (ht hut) hxu') (.left hx (ht hvt) hxv)

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Jackson

theorem bloom (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) (hv : Varied E U Y) : Petals E (insert x U) Y T k := by
  have priv := privateNew h hu ht htc hk hy hd hx hxu p hfail hn
  have ho (a) (ha : a ∈ U) := allOld h hu ht htc hk hy hd hx hxu p hfail hn ha
  have h2 : 1 < (nbr E x T).card := Nat.lt_of_not_ge (fun hle => rigid ht hy hu hd hx hle priv hv)
  let G := fun a => nbr E a (Y \ T)
  have hs : (insert x U).card = k := by rw [card_insert_of_notMem hxu]; omega
  have hj : (Y \ T).card = k := by rw [card_sdiff_of_subset ht]; omega
  have hr := insert_subset hx hu
  have dis (a) (ha : a ∈ U) : Disjoint (G x) (G a) := by
    rw [disjoint_left]
    exact fun z hz hz' => priv _ ha _ (nbr_sub hz) (mem_nbr.mp hz).2 (mem_nbr.mp hz').2
  have pair (a) (ha : a ∈ insert x U) (b) (hb : b ∈ insert x U) (hne : a ≠ b) :
      Disjoint (G a) (G b) := by
    rcases mem_insert.mp ha with he|ha <;> rcases mem_insert.mp hb with hf|hb
    · exact (hne (he.trans hf.symm)).elim
    · subst a; exact dis _ hb
    · subst b; exact (dis _ ha).symm
    exact separated h hu ht htc hx hxu hfail h2 ho ha hb hne
  have non (i) (hi : i ∈ insert x U) : 1 ≤ (G i).card := by
    have := nbr_remainder ht (hd i (hr hi))
    dsimp [G]; omega
  have one := fun a (ha : a ∈ insert x U) =>
    bins G (show (Y \ T).card ≤ (insert x U).card by omega) (fun _ _ => nbr_sub) non pair ha
  refine ⟨hs,ht,hk,hj,?_,one,pair⟩
  intro i hi
  have hi' := one i hi
  dsimp [G] at hi'
  have := nbr_parts (E:=E) (a:=i) ht
  have := hd _ (hr hi)
  have eq := eq_of_subset_of_card_le (show nbr E i T ⊆ T from nbr_sub) (by omega)
  exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)

theorem flower (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (huk : U.card + 1 = k) (hv : Varied E U Y)
    (hfail : ¬ Cover E X Y (insert x U)) : ∃ R, Petals E (insert x U) Y R k := by
  by_cases hn : (nbr E x T).Nonempty
  · exact ⟨T,bloom h hu ht htc (by omega) hy hd hx hxu p hfail hn hv⟩
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,exc,eac⟩ := overlap hy (hd x hx) (hd a ha)
  obtain ⟨d,hdd,exd,ebd⟩ := overlap hy (hd x hx) (hd _ hb)
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',exc⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',exd⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd)
  by_cases hdc : d = c
  · subst d
    have q := p.substitute hs hah nc (.left ha hc eac) (.right hb hc ebd)
    have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
    have he : insert c ((U ∪ T).erase (f a)) = U ∪ insert c (T.erase (f a)) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu]
      tauto
    rw [he] at q
    obtain ⟨g,r⟩ := q.orient
    have hsub := insert_subset hc (Subset.trans (erase_subset (f a) T) ht)
    have hnum : (insert c (T.erase (f a))).card = U.card := by
      rw [card_insert_of_notMem (by simp [hct]),card_erase_of_mem hyt]
      omega
    exact ⟨_,bloom h hu hsub hnum (by omega) hy hd hx hxu r hfail
      ⟨c,mem_nbr.mpr ⟨mem_insert_self ..,exc⟩⟩ hv⟩
  have q := p.replace hs hah nc nx nd hxc.symm (Ne.symm hdc) hxd
    (.left ha hc eac) (.right hx hc exc)
    (.left hx hdd exd) (.right hb hdd ebd)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  exfalso
  apply hfail
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc (insert_subset hdd (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

theorem criticalPair (h : Disjoint X Y) (h3 : 3 ≤ X.card) (hk : X.card ≤ l)
    (hy : Y.card+1=l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hn : ¬ Cover E X Y X) (hf : ∀ T, ¬ Petals E X Y T l)
    (ha : a ∈ X) (hb : b ∈ X) (hne : nbr E a Y ≠ nbr E b Y) :
    (nbr E a Y ∩ nbr E b Y).card ≤ 1 := by
  rcases hk.eq_or_lt with hEq|hLt
  · by_contra! hc
    have hab : a ≠ b := fun e => hne (e ▸ rfl)
    have hs := insert_subset ha (singleton_subset_iff.mpr hb)
    have hnum := card_sdiff_add_card_eq_card hs
    rw [card_pair hab] at hnum
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (X \ {a,b}).card)
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    let U := X.erase x
    have heq : insert x U = X := insert_erase hx
    have hu : U ⊆ X := erase_subset ..
    have hu2 : U.card + 1 = X.card := by
      dsimp [U]; rw [card_erase_of_mem hx]; omega
    have hsub : ({a,b} : Finset V) ⊆ U := fun i hi =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hnot,hs hi⟩
    have hv : Varied E {a,b} Y := ⟨a,mem_insert_self ..,b,by simp,hne⟩
    have haU := hsub (mem_insert_self ..)
    have hbU := hsub (by simp : b ∈ ({a,b} : Finset V))
    have hcross := Disjoint.mono_left hu h
    have g := grow hcross (by omega : U.card < l) hy (fun i hi => hd _ (hu hi)) hsub
      (card_pair hab).ge hv (start_pair hcross haU hbU hab hc) (Subset.refl U)
    rw [union_eq_left.mpr hsub] at g
    obtain ⟨T,ht,htc,q⟩ := g
    obtain ⟨f,p⟩ := q.orient
    have hp : Tour (Cross E X Y) (U ∪ T) f := by
      have inc (i j) (e : Cross E U Y i j) : Cross E X Y i j :=
        e.elim (fun he => .left (hu he.1) he.2.1 he.2.2)
          (fun he => .right (hu he.1) he.2.1 he.2.2)
      exact ⟨fun i hi => inc _ _ (p.edge i hi),
        fun i hi => (p.run i hi).weaken (fun _ _ _ _ he => ⟨he.1,inc _ _ he.2⟩)⟩
    have hfail : ¬ Cover E X Y (insert x U) := by rwa [heq]
    obtain ⟨R,r⟩ := flower h hu ht (by omega) htc hy hd hx (by simp [U]) hp
      (by omega) (hv.mono hsub) hfail
    rw [heq] at r
    exact hf R r
  exact bad_pair h hLt hy hd hn ha hb hne

end Jackson

namespace Petals
variable (g : Petals E X Y T k)
include g

theorem count (ha : a ∈ X) : (nbr E a Y).card = k := by
  have eq : nbr E a T = T := Subset.antisymm nbr_sub
    (fun i hi => mem_nbr.mpr ⟨hi,(mem_nbr.mp (g.full _ ha hi)).2⟩)
  rw [← nbr_parts g.core,eq,g.one _ ha,Nat.add_comm,g.length]

theorem edge (ha : a ∈ X) (ht : t ∈ T) : E a t := (mem_nbr.mp (g.full _ ha ht)).2

theorem owner (hz : z ∈ Y \ T) : ∃ i ∈ X, E i z := by
  by_contra! hn
  have sub (i) (hi : i ∈ X) : nbr E i (Y \ T) ⊆ (Y \ T).erase z := by
    intro j hj
    exact mem_erase.mpr ⟨fun he => hn _ hi (he ▸ (mem_nbr.mp hj).2),nbr_sub hj⟩
  have := card_pos.mpr (show (Y \ T).Nonempty from ⟨z,hz⟩)
  have := g.extras
  have := g.size
  have := card_erase_of_mem hz
  have := disjoint_quota (fun i => nbr E i (Y \ T))
    (card_pos.mp (by omega : 0 < X.card)) (show 1 ≤ 1 from le_rfl)
    sub (fun i hi => (g.one _ hi).ge) g.apart
  omega

end Petals
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T A B P Q : Finset V} {x y u v t : V} {k l : ℕ}

/-- Two row classes, with complementary private sets of columns and one
shared column. The first row class can be specified by naming one row. -/
structure Fork (E : V → V → Prop) (X Y P Q A B : Finset V) (t : V) (l : ℕ) : Prop where
  rows : P ∪ Q = X
  apart : Disjoint P Q
  np : P.Nonempty
  nq : Q.Nonempty
  cols : insert t (A ∪ B) = Y
  sep : Disjoint A B
  ta : t ∉ A
  tb : t ∉ B
  ca : A.card + 1 = l
  cb : B.card + 1 = l
  pa : ∀ i ∈ P, nbr E i Y = insert t A
  qb : ∀ i ∈ Q, nbr E i Y = insert t B

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem flip : Fork E X Y Q P B A t l :=
  ⟨(union_comm ..).trans g.rows,g.apart.symm,g.nq,g.np,by rw [union_comm,g.cols],
    g.sep.symm,g.tb,g.ta,g.cb,g.ca,g.qb,g.pa⟩

theorem psub : P ⊆ X := g.rows ▸ subset_union_left
theorem asub : A ⊆ Y := by rw [← g.cols]; exact Subset.trans subset_union_left (subset_insert ..)
theorem tin : t ∈ Y := by rw [← g.cols]; exact mem_insert_self ..
theorem rnum : P.card + Q.card = X.card := by rw [← card_union_of_disjoint g.apart,g.rows]
theorem p_edge (hx : x ∈ P) (hy : y ∈ A) : E x y :=
  (mem_nbr.mp (show y ∈ nbr E x Y by rw [g.pa _ hx]; exact mem_insert_of_mem hy)).2
theorem bridge (hx : x ∈ P) : E x t :=
  (mem_nbr.mp (show t ∈ nbr E x Y by rw [g.pa _ hx]; exact mem_insert_self ..)).2

theorem missing (hx : x ∈ P) (hy : y ∈ B) : ¬ E x y := by
  intro e
  have h := mem_nbr.mpr (show y ∈ Y ∧ E x y from ⟨g.flip.asub hy,e⟩)
  rw [g.pa x hx] at h
  exact disjoint_right.mp g.sep hy ((mem_insert.mp h).resolve_left (ne_of_mem_of_not_mem hy g.tb))

theorem count (hx : x ∈ P) : (nbr E x Y).card = l := by
  rw [g.pa _ hx,card_insert_of_notMem g.ta,g.ca]

end Fork

namespace Jackson

/-- If no k-subset of the rows through x can be covered, any pair of
distinct neighborhoods covers all columns and has just one column in common. -/
theorem exclusive (h : Disjoint X Y) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card)
    (hy : Y.card + 1 = l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Cover E U Y U)
    (hf : ∀ U ⊆ X, U.card = k → x ∈ U → ∀ T, ¬ Petals E U Y T l)
    (ha : u ∈ X) (hb : v ∈ X) (hne : nbr E u Y ≠ nbr E v Y) :
    (nbr E u Y ∩ nbr E v Y).card = 1 ∧
    nbr E u Y ∪ nbr E v Y = Y ∧ (nbr E u Y).card = l := by
  have hp := insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb))
  have hsize : ({x,u,v} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  obtain ⟨D,hD,hsD,he⟩ := exists_subsuperset_card_eq hp (hsize.trans h3) hs
  have hh := criticalPair (Disjoint.mono_left hsD h) (by omega) (by omega : D.card ≤ l) hy
    (fun a h' => hd a (hsD h')) (hn D hsD he (hD (mem_insert_self ..)))
    (hf D hsD he (hD (mem_insert_self ..)))
    (hD (by simp : u ∈ ({x,u,v} : Finset V))) (hD (by simp : v ∈ ({x,u,v} : Finset V))) hne
  have hc := card_union_add_card_inter (nbr E u Y) (nbr E v Y)
  have hu := hd _ ha
  have hv := hd _ hb
  have hm := union_subset (show nbr E u Y ⊆ Y from nbr_sub) (show nbr E v Y ⊆ Y from nbr_sub)
  have := card_le_card hm
  exact ⟨by omega,eq_of_subset_of_card_le hm (by omega),by omega⟩

theorem threshold (h : Disjoint X Y) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card)
    (hy : Y.card + 1 = l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Cover E U Y U)
    (hf : ∀ U ⊆ X, U.card = k → x ∈ U → ∀ T, ¬ Petals E U Y T l) :
    ∃ P Q A B t, Fork E X Y P Q A B t l ∧ x ∈ P := by
  classical
  have diff : ∃ y ∈ X, nbr E x Y ≠ nbr E y Y := by
    by_contra! hsame
    obtain ⟨D,hxD,hD,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (by simp; omega : ({x} : Finset V).card ≤ k) hs
    apply hn D hD he (singleton_subset_iff.mp hxD)
    apply identical (Disjoint.mono_left hD h) (by omega) (show D.card ≤ l by omega)
      (fun a ha => hd a (hD ha))
    rintro ⟨a,ha,b,hb,hne⟩
    exact hne ((hsame a (hD ha)).symm.trans (hsame b (hD hb)))
  obtain ⟨y,hyX,hne⟩ := diff
  have pair := fun {i j : V} (hi : i ∈ X) (hj : j ∈ X) (hne' : nbr E i Y ≠ nbr E j Y) =>
    exclusive h h3 hk hs hy hd hx hn hf hi hj hne'
  obtain ⟨hi,hu,hca⟩ := pair hx hyX hne
  have hcb := (pair hyX hx hne.symm).2.2
  obtain ⟨t,ht⟩ := card_eq_one.mp hi
  obtain ⟨hta,htb⟩ := mem_inter.mp (show t ∈ nbr E x Y ∩ nbr E y Y by rw [ht]; simp)
  let P := X.filter fun i => nbr E i Y = nbr E x Y
  let Q := X \ P
  let A := (nbr E x Y).erase t
  let B := (nbr E y Y).erase t
  have hxP : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
  have hyQ : y ∈ Q := mem_sdiff.mpr ⟨hyX,fun h' => hne (mem_filter.mp h').2.symm⟩
  have eqA : insert t A = nbr E x Y := insert_erase hta
  have eqB : insert t B = nbr E y Y := insert_erase htb
  have cols : insert t (A ∪ B) = Y := by
    calc
      _ = insert t A ∪ insert t B := by ext z; simp only [mem_insert,mem_union]; tauto
      _ = Y := by rw [eqA,eqB,hu]
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    have hm := mem_inter.mpr ⟨(mem_erase.mp hz).2,(mem_erase.mp hz').2⟩
    rw [ht] at hm
    exact (mem_erase.mp hz).1 (mem_singleton.mp hm)
  have sizeB : B.card + 1 = l := by rw [← hcb,← eqB,card_insert_of_notMem (by simp [B])]
  refine ⟨P,Q,A,B,t,⟨union_sdiff_of_subset (filter_subset ..),sdiff_disjoint.symm,
    ⟨x,hxP⟩,⟨y,hyQ⟩,cols,dis,by simp [A],by simp [B],?_,sizeB,?_,?_⟩,hxP⟩
  · rw [← hca,← eqA,card_insert_of_notMem (by simp [A])]
  · exact fun i h' => (mem_filter.mp h').2.trans eqA.symm
  intro i hi'
  obtain ⟨hiX,hiP⟩ := mem_sdiff.mp hi'
  have hix : nbr E x Y ≠ nbr E i Y := fun he => hiP (mem_filter.mpr ⟨hiX,he.symm⟩)
  have cover := (pair hx hiX hix).2.1
  rw [eqB]
  by_contra hiy
  have count := (pair hiX hyX hiy).1
  have sub : B ⊆ nbr E i Y ∩ nbr E y Y := by
    intro z h'
    have hz := (mem_erase.mp h').2
    have hm : z ∈ nbr E x Y ∪ nbr E i Y := by rw [cover]; exact nbr_sub hz
    refine mem_inter.mpr ⟨(mem_union.mp hm).resolve_left ?_,hz⟩
    intro hh
    have hh' := mem_inter.mpr ⟨hh,hz⟩
    rw [ht] at hh'
    exact (mem_erase.mp h').1 (mem_singleton.mp hh')
  have := card_le_card sub
  omega

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem pathBetween (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X T)
    (hn : X.card = T.card+1) (he : ∀ i ∈ X, ∀ j ∈ T, E i j)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) : Arc E (X ∪ T) a b := by
  have h2 := one_lt_card.mpr (show ∃ i ∈ X, ∃ j ∈ X, i ≠ j from ⟨a,ha,b,hb,hab⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
  have hc : (X.erase b).card = (T.erase z).card + 1 := by
    rw [card_erase_of_mem hb,card_erase_of_mem hz]
    omega
  obtain ⟨i,hi,q⟩ := rowPath sym (Disjoint.mono (erase_subset ..) (erase_subset ..) hd)
    hc (fun i hi j hj => he _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2)
    (mem_erase.mpr ⟨hab,ha⟩)
  have hzb := ne_of_mem_of_not_mem hz (disjoint_left.mp hd hb)
  have hnx := disjoint_right.mp hd hz
  have hnt := disjoint_left.mp hd hb
  have r := q.snoc (show z ∉ X.erase b ∪ T.erase z by simp [hnx])
    (he _ (mem_erase.mp hi).2 _ hz)
  have s := r.snoc (show b ∉ insert z (X.erase b ∪ T.erase z) by simp [hzb.symm,hnt])
    (sym (he _ hb _ hz))
  rwa [← union_insert,insert_erase hz,← insert_union,insert_erase hb] at s

/-- Replace a missing edge in a complete balanced grid by a route
with the two specified neighbors of the exceptional vertex. -/
theorem gridWithOne (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X T)
    (hn : X.card = T.card) (hx : x ∈ X)
    (he : ∀ i ∈ X, i ≠ x → ∀ j ∈ T, E i j)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (ea : E x a) (eb : E x b) :
    Circuit E (X ∪ T) := by
  have hc : T.card = (X.erase x).card + 1 := by
    have := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
    rw [card_erase_of_mem hx]; omega
  have d := Disjoint.mono_right (erase_subset x X) hd.symm
  have q := pathBetween sym d hc (fun i hi j hj =>
    sym (he j (mem_erase.mp hj).2 (mem_erase.mp hj).1 i hi)) ha hb hab
  have hnx := disjoint_left.mp hd hx
  have r := Arc.cons (show x ∉ T ∪ X.erase x by simp [hnx]) ea q
  rw [← union_insert,insert_erase hx,union_comm] at r
  exact ⟨x,b,r,sym eb⟩

theorem withTwo (ha : a ∈ X) (hb : b ∈ X) (h2 : 2 ≤ k) (hk : k ≤ X.card) :
    ∃ U ⊆ X, U.card = k ∧ a ∈ U ∧ b ∈ U := by
  obtain ⟨U,hU,hu,hc⟩ := exists_subsuperset_card_eq (insert_subset ha (singleton_subset_iff.mpr hb))
    (card_le_two.trans h2) hk
  exact ⟨U,hu,hc,hU (mem_insert_self ..),hU (by simp)⟩

theorem withThree (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (h3 : 3 ≤ k) (hk : k ≤ X.card) :
    ∃ U ⊆ X, U.card = k ∧ a ∈ U ∧ b ∈ U ∧ x ∈ U := by
  have hc : ({a,b,x} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  obtain ⟨U,hU,hu,hs⟩ := exists_subsuperset_card_eq
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hx))) (hc.trans h3) hk
  exact ⟨U,hu,hs,hU (mem_insert_self ..),hU (by simp),hU (by simp)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem Arc.closeThree (q : Arc E D x y) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (ha : a ∉ D) (hb : b ∉ D) (hu : u ∉ D)
    (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (exa : E x a) (eyb : E y b) (eua : E u a) (eub : E u b) :
    Circuit E (insert u (insert a (insert b D))) := by
  have r := q.snoc hb eyb
  exact ⟨u,b,.cons (by simp [hau.symm,hbu.symm,hu]) eua
    (.cons (by simp [hab,ha]) (sym exa) r),sym eub⟩

namespace Petals
variable (g : Petals E X Y T k)
include g

theorem unique (ha : a ∈ X) (hu : u ∈ Y \ T) (hv : v ∈ Y \ T)
    (ea : E a u) (eb : E a v) : u = v := by
  by_contra hne
  have hh := one_lt_card.mpr (show ∃ i ∈ nbr E a (Y \ T), ∃ j ∈ nbr E a (Y \ T), i ≠ j
    from ⟨u,mem_nbr.mpr ⟨hu,ea⟩,v,mem_nbr.mpr ⟨hv,eb⟩,hne⟩)
  rw [g.one _ ha] at hh
  omega

theorem mixed (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hx : x ∈ X) (hz : z ∈ T) (hu : u ∉ X) (huy : u ∉ Y)
    (hw : w ∈ T) (euw : E u w) (ha : a ∈ Y \ T) (eua : E u a) :
    ∃ D ⊆ insert u (X ∪ Y), D.card = 2*k ∧ Circuit E D ∧ x ∈ D ∧ z ∈ D := by
  obtain ⟨i,hi,ei⟩ := g.owner ha
  have := g.size
  have := g.length
  obtain ⟨P,hP,hc,hxP,hiP⟩ := withTwo hx hi (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨j,hj,hji⟩ := pick_different (by omega : 1 < P.card) i
  have hly := Subset.trans (erase_subset w T) g.core
  have sep := Disjoint.mono hP hly hd
  have hn : P.card = (T.erase w).card+1 := by rw [card_erase_of_mem hw]; omega
  have q := pathBetween sym sep hn (fun a ha b hb => g.edge (hP ha) (mem_erase.mp hb).2) hj hiP hji
  have hwY := g.core hw
  obtain ⟨haY,haT⟩ := mem_sdiff.mp ha
  have hwP := disjoint_right.mp (Disjoint.mono_left hP hd) hwY
  have haP := disjoint_right.mp (Disjoint.mono_left hP hd) haY
  have nm : w ∉ P ∪ T.erase w := by simp [hwP]
  have na : a ∉ P ∪ T.erase w := by simp [haP,haT]
  have nu : u ∉ P ∪ T.erase w := fun hh => (mem_union.mp hh).elim
    (fun h' => hu (hP h')) (fun h' => huy (hly h'))
  have hwa := ne_of_mem_of_not_mem hw haT
  have hwu := ne_of_mem_of_not_mem hwY huy
  have hau := ne_of_mem_of_not_mem haY huy
  have cyc := q.closeThree sym nm na nu hwa hwu hau (g.edge (hP hj) hw) ei euw eua
  rw [insert_comm w a,← union_insert,insert_erase hw] at cyc
  have sub := insert_subset (mem_union_right X haY) (union_subset_union hP g.core)
  refine ⟨_,insert_subset_insert u sub,?_,cyc,?_,?_⟩
  · have hno : u ∉ X ∪ Y := fun h' => (mem_union.mp h').elim hu huy
    rw [card_insert_of_notMem (fun hi => hno (sub hi)),card_insert_of_notMem (by simp [haP,haT]),
      card_union_of_disjoint (Disjoint.mono hP g.core hd)]
    omega
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hxP))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hz))

theorem extra (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hx : x ∈ X) (hz : z ∈ T) (hu : u ∉ X) (huy : u ∉ Y)
    (hdg : k ≤ (nbr E u Y).card) :
    ∃ D ⊆ insert u (X ∪ Y), D.card = 2*k ∧ Circuit E D ∧ x ∈ D ∧ z ∈ D := by
  have hc := g.length
  have hs := g.size
  have := nbr_parts (E:=E) (a:=u) g.core
  have := nbr_bound (E:=E) (a:=u) (s:=T)
  by_cases h : (nbr E u T).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nbr E u (Y \ T)).card)
    exact g.mixed sym hd hk hx hz hu huy (nbr_sub hw) (mem_nbr.mp hw).2
      (nbr_sub ha) (mem_nbr.mp ha).2
  have zero : (nbr E u T).card = 0 := Nat.eq_zero_of_not_pos (fun h' => h (card_pos.mp h'))
  have := g.extras
  have full := eq_of_subset_of_card_le
    (show nbr E u (Y \ T) ⊆ Y \ T from nbr_sub) (by omega)
  obtain ⟨i,hi,hix⟩ := pick_different (by omega : 1 < X.card) x
  obtain ⟨a,ha'⟩ := card_pos.mp (by rw [g.one _ hi]; decide : 0 < (nbr E i (Y \ T)).card)
  obtain ⟨b,hb'⟩ := card_pos.mp (by rw [g.one _ hx]; decide : 0 < (nbr E x (Y \ T)).card)
  obtain ⟨ha,ei⟩ := mem_nbr.mp ha'
  obtain ⟨hb,ej⟩ := mem_nbr.mp hb'
  have eua := (mem_nbr.mp (show a ∈ nbr E u (Y \ T) by rw [full]; exact ha)).2
  have eub := (mem_nbr.mp (show b ∈ nbr E u (Y \ T) by rw [full]; exact hb)).2
  have hab := ne_of_mem_of_not_mem ha' (disjoint_right.mp (g.apart _ hi _ hx hix) hb')
  obtain ⟨P,hP,hp,hiP,hxP⟩ := withTwo hi hx (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨L,hzL',hL,hl⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (by rw [card_singleton]; omega : ({z} : Finset V).card ≤ k-2) (by omega)
  have hzL := singleton_subset_iff.mp hzL'
  have hly := Subset.trans hL g.core
  have sep := Disjoint.mono hP hly hd
  have q := pathBetween sym sep (by omega) (fun i hi j hj => g.edge (hP hi) (hL hj))
    hiP hxP hix
  have miss (i) (hi : i ∈ Y \ T) : i ∉ P ∪ L :=
    fun hm => (mem_union.mp hm).elim
      (fun h' => disjoint_left.mp hd (hP h') (mem_sdiff.mp hi).1)
      (fun h' => (mem_sdiff.mp hi).2 (hL h'))
  have hnu : u ∉ P ∪ L := fun hm => (mem_union.mp hm).elim (fun h' => hu (hP h'))
    (fun h' => huy (hly h'))
  have hau := ne_of_mem_of_not_mem (mem_sdiff.mp ha).1 huy
  have hbu := ne_of_mem_of_not_mem (mem_sdiff.mp hb).1 huy
  have r := q.closeThree sym (miss _ ha) (miss _ hb) hnu hab hau hbu ei ej eua eub
  have inc := insert_subset (mem_union_right X (mem_sdiff.mp ha).1)
    (insert_subset (mem_union_right X (mem_sdiff.mp hb).1) (union_subset_union hP hly))
  refine ⟨_,insert_subset_insert u inc,?_,r,?_,?_⟩
  · rw [card_insert_of_notMem (fun hm => (mem_insert.mp hm).elim hau.symm
       (fun h' => (mem_insert.mp h').elim hbu.symm hnu)),
       card_insert_of_notMem (fun hm => (mem_insert.mp hm).elim hab (miss _ ha)),
       card_insert_of_notMem (miss _ hb),card_union_of_disjoint sep]
    omega
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hxP)))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hzL)))

end Petals
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem restrict (hs : D ⊆ X) (hp : (P ∩ D).Nonempty) (hq : (Q ∩ D).Nonempty) :
    Fork E D Y (P ∩ D) (Q ∩ D) A B t l := by
  have hr : P ∩ D ∪ Q ∩ D = D := by
    rw [← union_inter_distrib_right,g.rows,inter_eq_right.mpr hs]
  exact ⟨hr,Disjoint.mono inter_subset_left inter_subset_left g.apart,hp,hq,
    g.cols,g.sep,g.ta,g.tb,g.ca,g.cb,fun i hi => g.pa i (mem_inter.mp hi).1,
    fun i hi => g.qb i (mem_inter.mp hi).1⟩

theorem strand (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (hs : R ⊆ A) (hc : P.card ≤ R.card + 1) :
    ∃ J ⊆ R, J.card + 1 = P.card ∧ ∃ u ∈ P, Arc E (P ∪ J) x u := by
  have := card_pos.mpr g.np
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (by omega : P.card - 1 ≤ R.card)
  have hja := Subset.trans hJ hs
  have hnum : P.card = J.card + 1 := by omega
  exact ⟨J,hJ,hnum.symm,rowPath sym
    (Disjoint.mono g.psub (Subset.trans hja g.asub) hd) hnum
    (fun i hi j hj' => g.p_edge hi (hja hj')) hx⟩

theorem blocks (hd : Disjoint X Y) (ha : R ⊆ A) (hb : T ⊆ B) :
    Disjoint (P ∪ R) (Q ∪ T) :=
  disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨g.apart,Disjoint.mono g.psub (Subset.trans hb g.flip.asub) hd⟩,
     disjoint_union_right.mpr ⟨(Disjoint.mono g.flip.psub (Subset.trans ha g.asub) hd).symm,
       Disjoint.mono ha hb g.sep⟩⟩

/-- Two alternating paths joined at the unique shared column. -/
theorem joined (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (hy : y ∈ Q) (ha : R ⊆ A) (hb : T ⊆ B)
    (hc : P.card ≤ R.card + 1) (he : Q.card ≤ T.card + 1) :
    ∃ J ⊆ R, ∃ L ⊆ T, (insert t (J ∪ L)).card + 1 = X.card ∧
      Arc E (X ∪ insert t (J ∪ L)) x y := by
  obtain ⟨J,hJ,hj,u,hu,q⟩ := g.strand sym hd hx ha hc
  obtain ⟨L,hL,hl,v,hv,r⟩ := g.flip.strand sym hd hy hb he
  have hja := Subset.trans hJ ha
  have hlb := Subset.trans hL hb
  have hp := disjoint_right.mp hd g.tin
  have htj : t ∉ J := fun hm => g.ta (hja hm)
  have htl : t ∉ L := fun hm => g.tb (hlb hm)
  have htP : t ∉ P := fun hm => hp (g.psub hm)
  have htQ : t ∉ Q := fun hm => hp (g.flip.psub hm)
  have s := q.snoc (show t ∉ P ∪ J by simp [htj,htP]) (g.bridge hu)
  have d := disjoint_insert_left.mpr
    ⟨show t ∉ Q ∪ L by simp [htQ,htl],g.blocks hd hja hlb⟩
  have f := s.glue (r.flip sym) d (sym (g.flip.bridge hv))
  refine ⟨J,hJ,L,hL,?_,?_⟩
  · rw [card_insert_of_notMem (by simp [htj,htl]),
      card_union_of_disjoint (Disjoint.mono hja hlb g.sep)]
    have := g.rnum
    omega
  have eq : insert t (P ∪ J) ∪ (Q ∪ L) = X ∪ insert t (J ∪ L) := by
    rw [← g.rows,insert_union,union_insert,union_union_union_comm]
  rwa [eq] at f

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

def OnLoop (E : V → V → Prop) (S : Finset V) (n : ℕ) (z : V) : Prop :=
  ∃ C ⊆ S, C.card = n ∧ Circuit E C ∧ z ∈ C

def TwoEdges (E : V → V → Prop) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ u ∈ A, ∃ v ∈ B, a ≠ u ∧ b ≠ v ∧ E a b ∧ E u v

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem flanked (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (ha : a ∈ A) (hu : u ∈ A) (hne : a ≠ u) (hc : P.card + 1 ≤ A.card) :
    ∃ J ⊆ A, J.card = P.card + 1 ∧ a ∈ J ∧ Arc E (P ∪ J) a u := by
  obtain ⟨x,hx⟩ := g.np
  have hsz := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hu))
  rw [card_pair hne] at hsz
  obtain ⟨J,hJ,hj,w,hw,q⟩ := g.strand sym hd hx
    (sdiff_subset : A \ {a,u} ⊆ A) (by omega)
  have haJ : a ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (by simp)
  have huJ : u ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (by simp)
  have haP := disjoint_right.mp (Disjoint.mono g.psub g.asub hd) ha
  have huP := disjoint_right.mp (Disjoint.mono g.psub g.asub hd) hu
  refine ⟨insert a (insert u J),insert_subset ha (insert_subset hu (Subset.trans hJ sdiff_subset)),
    ?_,mem_insert_self ..,?_⟩
  · rw [card_insert_of_notMem (by simp [hne,haJ]),card_insert_of_notMem huJ]; omega
  rw [union_insert,union_insert]
  exact .cons (by simp [hne,haP,haJ]) (sym (g.p_edge hx ha))
    (q.snoc (by simp [huP,huJ]) (g.p_edge hw hu))

/-- Two disjoint edges between the private column sets close a cycle
with two more columns than rows. -/
theorem matching (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hm : TwoEdges E A B) :
    ∃ J ⊆ Y, J.card = X.card + 2 ∧ (J ∩ B).Nonempty ∧ Circuit E (X ∪ J) := by
  obtain ⟨a,ha,b,hb,u,hu,v,hv,hau,hbv,eab,euv⟩ := hm
  have := g.rnum
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := g.ca
  have := g.cb
  obtain ⟨J,hJ,hj,_,q⟩ := g.flanked sym hd ha hu hau (by omega)
  obtain ⟨K,hK,hk,hbk,r⟩ := g.flip.flanked sym hd hb hv hbv (by omega)
  have w := q.glue (r.flip sym) (g.blocks hd hJ hK) euv
  refine ⟨J ∪ K,union_subset (Subset.trans hJ g.asub) (Subset.trans hK g.flip.asub),
    ?_,⟨b,mem_inter.mpr ⟨mem_union_right _ hbk,hb⟩⟩,?_⟩
  · rw [card_union_of_disjoint (Disjoint.mono hJ hK g.sep)]
    omega
  rw [union_union_union_comm,g.rows] at w
  exact ⟨a,b,w,sym eab⟩

theorem single (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card ≤ l) (hx : x ∈ P) (hy : y ∈ Q) (hu : u ∉ X) (huy : u ∉ Y)
    (ex : E x u) (ey : E y u) :
    ∃ J ⊆ insert u Y, J.card = X.card ∧ Circuit E (X ∪ J) := by
  have := g.rnum
  have := g.ca
  have := g.cb
  obtain ⟨J,hJ,K,hK,hc,q⟩ :=
    g.joined sym hd hx hy (Subset.refl A) (Subset.refl B) (by omega) (by omega)
  have sub : insert t (J ∪ K) ⊆ Y := insert_subset g.tin
    (union_subset (Subset.trans hJ g.asub) (Subset.trans hK g.flip.asub))
  have hn : u ∉ insert t (J ∪ K) := fun hh => huy (sub hh)
  refine ⟨insert u (insert t (J ∪ K)),insert_subset_insert u sub,?_,?_⟩
  · rw [card_insert_of_notMem hn,hc]
  rw [union_insert]
  exact ⟨u,y,.cons (fun h => (mem_union.mp h).elim hu hn) (sym ex) q,ey⟩

/-- A row outside the selected set which hits both private blocks
can close a cycle through the shared column. -/
theorem extraRow (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hu : u ∉ X) (huy : u ∉ Y)
    (ha : a ∈ A) (hb : b ∈ B) (ea : E u a) (eb : E u b) :
    OnLoop E (insert u (X ∪ Y)) (2*(X.card+1)) t := by
  have := g.rnum
  have := g.ca
  have := g.cb
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := card_erase_of_mem ha
  have := card_erase_of_mem hb
  obtain ⟨x,hx⟩ := g.np
  obtain ⟨y,hy⟩ := g.nq
  obtain ⟨J,hJ,K,hK,hc,q⟩ :=
    g.joined sym hd hx hy (erase_subset a A) (erase_subset b B) (by omega) (by omega)
  let F := insert t (J ∪ K)
  have hja := Subset.trans hJ (erase_subset ..)
  have hkb := Subset.trans hK (erase_subset ..)
  have sub : F ⊆ Y := insert_subset g.tin
    (union_subset (Subset.trans hja g.asub) (Subset.trans hkb g.flip.asub))
  have haY := g.asub ha
  have hbY := g.flip.asub hb
  have haK : a ∉ K := fun h' => disjoint_left.mp g.sep ha (hkb h')
  have hbJ : b ∉ J := fun h' => disjoint_right.mp g.sep hb (hja h')
  have haJ : a ∉ J := fun h' => (mem_erase.mp (hJ h')).1 rfl
  have hbK : b ∉ K := fun h' => (mem_erase.mp (hK h')).1 rfl
  have hnA : a ∉ X ∪ F := by
    simp [F,disjoint_right.mp hd haY,ne_of_mem_of_not_mem ha g.ta,haK,haJ]
  have hnB : b ∉ X ∪ F := by
    simp [F,disjoint_right.mp hd hbY,ne_of_mem_of_not_mem hb g.tb,hbJ,hbK]
  have hnU : u ∉ X ∪ F := fun hh => huy (sub ((mem_union.mp hh).resolve_left hu))
  have hab := ne_of_mem_of_not_mem ha (disjoint_right.mp g.sep hb)
  have hau := ne_of_mem_of_not_mem haY huy
  have hub := (ne_of_mem_of_not_mem hbY huy).symm
  have ns : a ∉ insert u (insert b (X ∪ F)) := by simp [hau,hab,hnA]
  have nt : u ∉ insert b (X ∪ F) := by simp [hub,hnU]
  refine ⟨insert a (insert u (insert b (X ∪ F))),?_,?_,?_,?_⟩
  · apply insert_subset (mem_insert_of_mem (mem_union_right _ haY))
    apply insert_subset (mem_insert_self ..)
    apply insert_subset (mem_insert_of_mem (mem_union_right _ hbY))
    exact Subset.trans (union_subset_union (Subset.refl _) sub) (subset_insert ..)
  · change F.card + 1 = X.card at hc
    rw [card_insert_of_notMem ns,card_insert_of_notMem nt,card_insert_of_notMem hnB,
      card_union_of_disjoint (Disjoint.mono_right sub hd)]
    omega
  · exact ⟨a,u,.cons ns (sym (g.p_edge hx ha)) ((q.snoc hnB (g.flip.p_edge hy hb)).snoc nt
      (sym eb)),ea⟩
  · simp [F]

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

theorem OnLoop.mono (h : OnLoop E S k x) (hs : S ⊆ R) : OnLoop E R k x := by
  obtain ⟨C,hC,hc,q,hx⟩ := h
  exact ⟨C,Subset.trans hC hs,hc,q,hx⟩

theorem Jackson.Cover.circuit (h : Jackson.Cover E X Y X)
    (sym : ∀ ⦃i j⦄, E i j → E j i) :
    ∃ T ⊆ Y, T.card = X.card ∧ Circuit E (X ∪ T) := by
  obtain ⟨T,ht,hc,q⟩ := h
  exact ⟨T,ht,hc,q.weaken (fun _ _ _ _ e =>
    e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2))⟩

/-- A column incident with every selected row may be substituted for
any other column on an alternating cycle. -/
theorem Jackson.Cover.through (h : Jackson.Cover E X Y X)
    (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y) (hs : 1 ≤ X.card)
    (ht : t ∈ Y) (he : ∀ i ∈ X, E i t) : OnLoop E (X ∪ Y) (2*X.card) t := by
  obtain ⟨Z,hZ,hz,q⟩ := h
  have sc : X ∪ Z ⊆ X ∪ Y := union_subset_union (Subset.refl X) hZ
  have hc : (X ∪ Z).card = 2*X.card := by
    rw [card_union_of_disjoint (Disjoint.mono_right hZ hd)]
    omega
  by_cases hn : t ∈ X ∪ Z
  · exact ⟨_,sc,hc,q.weaken (fun _ _ _ _ e =>
      e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2)),hn⟩
  obtain ⟨a,ha⟩ := card_pos.mp hs
  obtain ⟨f,p⟩ := q.orient
  have hfa := p.rowStep hd (Subset.refl X) ha
  have hf := p.colStep hd hZ hfa
  have r := p.substitute (by omega) (mem_union_left Z ha) hn
    (.left ha ht (he _ ha)) (.right hf ht (he _ hf))
  refine ⟨_,insert_subset (mem_union_right _ ht) (Subset.trans (erase_subset ..) sc),?_,
    r.weaken (fun _ _ _ _ e => e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2)),
    mem_insert_self ..⟩
  rw [card_insert_of_notMem (by simp [hn]),card_erase_of_mem (mem_union_right _ hfa)]
  omega

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem trim (hx : x ∈ P) (h2 : 2 ≤ k) (hs : k ≤ X.card) :
    ∃ D ⊆ X, D.card = k ∧ x ∈ D ∧ Fork E D Y (P ∩ D) (Q ∩ D) A B t l := by
  obtain ⟨y,hy⟩ := g.nq
  have hsub := insert_subset (g.psub hx) (singleton_subset_iff.mpr (g.flip.psub hy))
  obtain ⟨D,hD,hDX,hd⟩ := exists_subsuperset_card_eq hsub (card_le_two.trans h2) hs
  have hxD := hD (mem_insert_self ..)
  have hyD := hD (by simp : y ∈ ({x,y} : Finset V))
  exact ⟨D,hDX,hd,hxD,g.restrict hDX ⟨x,mem_inter.mpr ⟨hx,hxD⟩⟩
    ⟨y,mem_inter.mpr ⟨hy,hyD⟩⟩⟩

theorem shortCycle (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card) (hm : TwoEdges E A B) :
    ∃ D ⊆ X, D.card + 1 = k ∧ x ∈ D ∧ ∃ J ⊆ Y, J.card = k+1 ∧
      (J ∩ B).Nonempty ∧ Circuit E (D ∪ J) := by
  obtain ⟨D,hD,hc,hxD,r⟩ := g.trim hx (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨J,hJ,hj,hn,q⟩ := r.matching sym (Disjoint.mono_left hD hd) (by omega) hm
  exact ⟨D,hD,by omega,hxD,J,hJ,by omega,hn,q⟩

theorem rowBound (h2 : 2 ≤ k) (hk : k ≤ l)
    (hd : Disjoint X Y) (hx : x ∈ P)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Jackson.Cover E U Y U) :
    P.card < k := by
  by_contra! hc
  obtain ⟨D,hxD,hD,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; omega) hc
  have hs := Subset.trans hD g.psub
  apply hn _ hs he (singleton_subset_iff.mp hxD)
  apply Jackson.identical (Disjoint.mono_left hs hd) (by omega) (he.le.trans hk)
  · exact fun _ hi => (g.count (hD hi)).ge
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((g.pa a (hD ha)).trans (g.pa b (hD hb)).symm)

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

variable {p : Paint V} {c : Bool}

/-- If a bipartite graph has no pair of disjoint edges, deleting a
single vertex is enough to remove all its edges. -/
theorem starCut (ha : A.Nonempty) (hb : B.Nonempty) (hn : ¬ TwoEdges E A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ i ∈ A.erase a, ∀ j ∈ B.erase b, ¬ E i j := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, E a b
  · obtain ⟨a,haa,b,hbb,e⟩ := h
    refine ⟨a,haa,b,hbb,?_⟩
    intro i hi j hj e'
    exact hn ⟨a,haa,b,hbb,i,(mem_erase.mp hi).2,j,(mem_erase.mp hj).2,
      (mem_erase.mp hi).1.symm,(mem_erase.mp hj).1.symm,e,e'⟩
  obtain ⟨a,haa⟩ := ha
  obtain ⟨b,hbb⟩ := hb
  exact ⟨a,haa,b,hbb,fun i hi j hj e =>
    h ⟨i,(mem_erase.mp hi).2,j,(mem_erase.mp hj).2,e⟩⟩

omit [DecidableEq V] in
theorem sameEnd (ha : 1 < A.card) (hn : ¬ TwoEdges E A B)
    (he : ∀ i ∈ A, ∃ j ∈ B, E i j) :
    ∃ b ∈ B, ∀ i ∈ A, ∀ j ∈ B, E i j ↔ j = b := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp ha
  obtain ⟨b,hb,eub⟩ := he _ hu
  obtain ⟨a,haa,eva⟩ := he _ hv
  have hab : b = a := Classical.byContradiction
    (fun h' => hn ⟨u,hu,b,hb,v,hv,a,haa,huv,h',eub,eva⟩)
  subst a
  have unique (i) (hi : i ∈ A) (j) (hj : j ∈ B) (e : E i j) : j = b := by
    by_contra hne
    by_cases hiu : i = u
    · subst i
      exact hn ⟨u,hu,j,hj,v,hv,b,hb,huv,hne,e,eva⟩
    exact hn ⟨i,hi,j,hj,u,hu,b,hb,hiu,hne,e,eub⟩
  refine ⟨b,hb,fun i hi j hj => ⟨unique _ hi _ hj,?_⟩⟩
  rintro rfl
  obtain ⟨v,hv,ev⟩ := he _ hi
  exact unique _ hi _ hv ev ▸ ev

omit [DecidableEq V] in
theorem Paint.rev (p : Paint V) (c : Bool) (i j : V) :
    p.E c i j ↔ ¬ p.E (!c) i j := by rw [p.opp,not_not]

namespace Fork
variable (g : Fork (p.E (!c)) X Y P Q A B t l)
include g

theorem opposite (hx : x ∈ P) (hy : y ∈ B) : p.E c x y :=
  (p.rev c x y).mpr (g.missing hx hy)

/-- In the absence of two disjoint edges of the fork color, a single
edge of the original color crossing row classes yields a complete grid. -/
theorem gridAcross (hd : Disjoint X Y) (hx : x ∈ P) (hy : y ∈ Q)
    (hk : 2 ≤ k) (hl : k < l) (e : p.E c x y) (hn : ¬ TwoEdges (p.E (!c)) A B) :
    ∃ R ⊆ A, ∃ T ⊆ B, R.card + 1 = k ∧ T.card + 1 = k ∧
      Circuit (p.E c) (insert x R ∪ insert y T) := by
  have ca := g.ca
  have cb := g.cb
  obtain ⟨a,ha,b,hb,hcut⟩ := starCut (card_pos.mp (by omega : 0 < A.card))
    (card_pos.mp (by omega : 0 < B.card)) hn
  have := card_erase_of_mem ha
  have := card_erase_of_mem hb
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (by omega : k-1 ≤ (A.erase a).card)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : k-1 ≤ (B.erase b).card)
  have hra := Subset.trans hR (erase_subset ..)
  have htb := Subset.trans hT (erase_subset ..)
  have hxy := ne_of_mem_of_not_mem hx (disjoint_right.mp g.apart hy)
  have hxr := disjoint_left.mp hd (g.psub hx)
  have hyt := disjoint_left.mp hd (g.flip.psub hy)
  have hrY := Subset.trans hra g.asub
  have htY := Subset.trans htb g.flip.asub
  have hm : Disjoint (insert x R) (insert y T) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hi => (mem_insert.mp hi).elim hxy (fun h' => hxr (htY h')),
      fun hi => hyt (hrY hi),Disjoint.mono hra htb g.sep⟩
  refine ⟨R,hra,T,htb,by omega,by omega,gridCycle (p.sym _) hm ?_ ?_ (insert_nonempty ..)⟩
  · rw [card_insert_of_notMem (fun h' => hxr (hrY h')),
      card_insert_of_notMem (fun h' => hyt (htY h')),hr,ht]
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · exact e
  · exact g.opposite hx (htb hj)
  · exact p.sym _ (g.flip.opposite hy (hra hi))
  exact (p.rev _ _ _).mpr (hcut i (hR hi) j (hT hj))

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

structure Denied (p : Paint V) (S : Finset V) (k l : ℕ) : Prop where
  length : 3 ≤ k
  large : k ≤ l
  size : S.card + 1 = 2*k+2*l
  bad : ¬ Found p S k l

structure RingOn (p : Paint V) (c : Bool) (S C : Finset V) (k : ℕ) : Prop where
  sub : C ⊆ S
  card : C.card = 2*k
  circuit : Circuit (p.E c) C

namespace Denied
variable (h : Denied p S k l)
include h

theorem sparse (g : RingOn p c S C k) (hx : x ∈ C) :
    (nbr (p.E c) x (S \ C)).card < l :=
  Nat.lt_of_not_le fun hh => h.bad ⟨c,C,g.sub,g.card,g.circuit,x,hx,hh⟩

theorem out (g : RingOn p c S C k) : (S \ C).card + 1 = l+l := by
  have := h.size
  have := g.card
  have := card_sdiff_add_card_eq_card g.sub
  omega

theorem many (g : RingOn p c S C k) (x) (hx : x ∈ C) :
    l ≤ (nbr (p.E (!c)) x (S \ C)).card := by
  have := h.sparse g hx
  have := p.split c x (S \ C)
  have := h.out g
  omega

theorem fromLeaves (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (hd : Disjoint C W) (he : ∀ i ∈ W, p.E c x i) (hc : l ≤ W.card) : False := by
  have sub : W ⊆ nbr (p.E c) x (S \ C) := fun i hi =>
    mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hw hi,disjoint_right.mp hd hi⟩,he i hi⟩
  exact (h.sparse g hx).not_ge (hc.trans (card_le_card sub))

/-- Count leaves from a proposed supply W, after deducting every
cycle vertex except a known disjoint subset. -/
theorem budget (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (he : ∀ i ∈ W, p.E c x i) (hd : D ⊆ C) (hs : Disjoint D W) :
    W.card + D.card < 2*k+l := by
  have sub : W \ C ⊆ nbr (p.E c) x (S \ C) := by
    intro i hi
    obtain ⟨hiw,hic⟩ := mem_sdiff.mp hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hw hiw,hic⟩,he i hiw⟩
  have hu := (card_le_card sub).trans_lt (h.sparse g hx)
  have hh : W ∩ C ⊆ C \ D := fun i hi => mem_sdiff.mpr
    ⟨(mem_inter.mp hi).2,disjoint_right.mp hs (mem_inter.mp hi).1⟩
  have := card_le_card hh
  have := card_sdiff_add_card_eq_card hd
  have := card_sdiff_add_card_inter W C
  have := g.card
  omega

theorem pressure (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (he : ∀ i ∈ W, p.E c x i) (hnum : k+l ≤ W.card) (hd : D ⊆ C)
    (hs : Disjoint D W) (hc : k ≤ D.card) : False := by
  have := h.budget g hx hw he hd hs
  omega

end Denied

theorem ringUnion (h : X ⊆ S) (ht : T ⊆ S) (hd : Disjoint X T)
    (hc : X.card + T.card = 2*k) (q : Circuit (p.E c) (X ∪ T)) :
    RingOn p c S (X ∪ T) k :=
  ⟨union_subset h ht,(card_union_of_disjoint hd).trans hc,q⟩

omit [DecidableEq V] in
theorem inNbr (h : W ⊆ nbr E x S) : ∀ i ∈ W, E x i :=
  fun _ hi => (mem_nbr.mp (h hi)).2

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

/-- Every subset of a path's vertex set closed under forward
edges contains the entire path once it contains the first vertex. -/
theorem Arc.propagate (q : Arc E C x y) (hx : x ∈ D)
    (h : ∀ i ∈ D, ∀ j ∈ C, E i j → j ∈ D) : C ⊆ D := by
  induction q with
  | point => exact singleton_subset_iff.mpr hx
  | @cons a b c s _ e p ih =>
    exact insert_subset hx (ih (h a hx b (mem_insert_of_mem p.first) e)
      (fun i hi j hj => h i hi j (mem_insert_of_mem hj)))

theorem Circuit.exit (q : Circuit E C) (hx : x ∈ X) (hs : X ⊆ C) (hh : X.card < C.card) :
    ∃ i ∈ X, ∃ j ∈ C, j ∉ X ∧ E i j := by
  by_contra hn
  obtain ⟨f,p⟩ := q.orient
  obtain ⟨b,r,_⟩ := p.fromOrigin (hs hx)
  apply hh.not_ge
  apply card_le_card
  exact r.propagate hx (fun i hi j hj e =>
    Classical.byContradiction (fun h' => hn ⟨i,hi,j,hj,h',e⟩))

def Rooted (E : V → V → Prop) (X : Finset V) (x : V) : Prop :=
  ∀ D : Finset V, x ∈ D → (∀ i ∈ D, ∀ j ∈ X, E i j → j ∈ D) → X ⊆ D

theorem Rooted.add (h : Rooted E X x) (hi : a ∈ X) (he : E a b) :
    Rooted E (insert b X) x := by
  intro D hx hc
  have sub := h _ hx (fun i hi j hj => hc i hi j (mem_insert_of_mem hj))
  exact insert_subset (hc _ (sub hi) _ (mem_insert_self ..) he) sub

theorem Rooted.crossing (h : Rooted E X x) (hx : x ∈ P)
    (hr : P ∪ Q = X) (hd : Disjoint P Q) (hn : Q.Nonempty) :
    ∃ i ∈ P, ∃ j ∈ Q, E i j := by
  by_contra he
  have sub : X ⊆ P := by
    apply h _ hx
    intro i hi j hj e
    rw [← hr] at hj
    exact (mem_union.mp hj).resolve_right fun h' => he ⟨i,hi,j,h',e⟩
  obtain ⟨y,hy⟩ := hn
  exact disjoint_right.mp hd hy (sub (by rw [← hr]; exact mem_union_right _ hy))

theorem Circuit.grow (q : Circuit E C) (hx : x ∈ X) (hs : X ⊆ C)
    (hr : Rooted E X x) (hk : X.card ≤ k) (hc : k ≤ C.card) :
    ∃ D ⊆ C, X ⊆ D ∧ D.card = k ∧ Rooted E D x := by
  suffices aux : ∀ n : ℕ, ∀ A ⊆ C, x ∈ A → Rooted E A x → A.card + n = k →
      ∃ D ⊆ C, A ⊆ D ∧ D.card = k ∧ Rooted E D x from
    aux (k-X.card) X hs hx hr (by omega)
  intro n
  induction n with
  | zero =>
    intro A ha _ h m
    exact ⟨A,ha,Subset.refl A,by omega,h⟩
  | succ n ih =>
    intro A ha hx' h m
    obtain ⟨i,hi,j,hj,hja,e⟩ := q.exit hx' ha (by omega)
    obtain ⟨D,hD,hsD,he,hd⟩ := ih (insert j A) (insert_subset hj ha) (mem_insert_of_mem hx')
      (h.add hi e) (by rw [card_insert_of_notMem hja]; omega)
    exact ⟨D,hD,Subset.trans (subset_insert ..) hsD,he,hd⟩

/-- Grow the star at x until exactly k vertices have been selected. -/
theorem RingOn.half (g : RingOn p c S C k) (hx : x ∈ C)
    (hh : k ≤ (nbr (p.E (!c)) x (C.erase x)).card) :
    ∃ X ⊆ C, X.card = k ∧ x ∈ X ∧ Rooted (p.E c) X x ∧
      ∀ i ∈ C \ X, p.E (!c) x i := by
  let R := nbr (p.E c) x (C.erase x)
  have hsub : insert x R ⊆ C :=
    insert_subset hx (Subset.trans nbr_sub (erase_subset ..))
  have hsize : (insert x R).card ≤ k := by
    have := p.split c x (C.erase x)
    rw [card_erase_of_mem hx,g.card] at this
    have := card_insert_le x R
    dsimp [R] at *
    have := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
    have := g.card
    omega
  have hr : Rooted (p.E c) (insert x R) x := by
    intro D hD hc
    exact insert_subset hD (fun i hi => hc _ hD _ (mem_insert_of_mem hi) (mem_nbr.mp hi).2)
  obtain ⟨X,hX,hS,he,hh'⟩ := g.circuit.grow (mem_insert_self ..) hsub hr hsize
    (by rw [g.card]; omega)
  have hxX := hS (mem_insert_self ..)
  refine ⟨X,hX,he,hxX,hh',?_⟩
  intro i hi
  obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
  exact (p.opp c _ _).mpr (fun e => hni (hS (mem_insert_of_mem (mem_nbr.mpr
    ⟨mem_erase.mpr ⟨(ne_of_mem_of_not_mem hxX hni).symm,hi⟩,e⟩))))

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

/-- The half of a monochromatic cycle containing the proposed root,
when all remaining cycle vertices have the other color to the root. -/
structure Half (p : Paint V) (c : Bool) (S C X : Finset V) (k : ℕ) (x : V) : Prop where
  ring : RingOn p c S C k
  sub : X ⊆ C
  size : X.card = k
  center : x ∈ X
  reach : Rooted (p.E c) X x
  edges : ∀ i ∈ C \ X, p.E (!c) x i

namespace Half
variable (r : Half p c S C X k x)
include r

theorem inside : X ⊆ S := Subset.trans r.sub r.ring.sub
theorem sep : Disjoint X (S \ C) := Disjoint.mono_left r.sub sdiff_disjoint.symm
theorem wcard : (C \ X).card = k := by
  have := card_sdiff_add_card_eq_card r.sub
  have := r.ring.card
  have := r.size
  omega

variable (h : Denied p S k l)
include h

theorem supply : k+l ≤ (nbr (p.E (!c)) x (S \ X)).card := by
  let M := nbr (p.E (!c)) x (S \ C)
  have hd : Disjoint (C \ X) M := Disjoint.mono sdiff_subset nbr_sub sdiff_disjoint.symm
  have hs : (C \ X) ∪ M ⊆ nbr (p.E (!c)) x (S \ X) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨r.ring.sub (mem_sdiff.mp hi).1,
        (mem_sdiff.mp hi).2⟩,r.edges _ hi⟩
    obtain ⟨hi',e⟩ := mem_nbr.mp hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi').1,
      fun h' => (mem_sdiff.mp hi').2 (r.sub h')⟩,e⟩
  apply le_trans _ (card_le_card hs)
  rw [card_union_of_disjoint hd,r.wcard]
  exact Nat.add_le_add_left (h.many r.ring _ (r.sub r.center)) _

theorem impossible (q : RingOn p (!c) S D k) (hxD : x ∈ D)
    (ht : T ⊆ D) (hc : k ≤ T.card) (he : ∀ i ∈ T, i ∈ X ∨ ¬ p.E (!c) x i) : False := by
  apply h.pressure q hxD (Subset.trans nbr_sub sdiff_subset) (inNbr (Subset.refl _))
    (r.supply h) ht _ hc
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨hm,ei⟩ := mem_nbr.mp hi'
  exact (he _ hi).elim (mem_sdiff.mp hm).2 (fun hn => hn ei)

theorem whole (hj : T ⊆ S) (hd : Disjoint X T) (hc : T.card = k)
    (q : Circuit (p.E (!c)) (X ∪ T)) : False := by
  have := r.size
  have g := ringUnion r.inside hj hd (by omega : X.card+T.card = 2*k) q
  exact r.impossible h g (mem_union_left _ r.center) subset_union_left r.size.ge
    (fun _ hi => .inl hi)

variable (g : Fork (p.E (!c)) X (S \ C) P Q A B t l) (hx : x ∈ P)
include g hx

theorem noMatch : ¬ TwoEdges (p.E (!c)) A B := by
  intro hm
  have := h.length
  obtain ⟨D,hD,hc,hxd,J,hJ,hj,⟨b,hb⟩,q⟩ :=
    g.shortCycle (p.sym _) r.sep hx (by omega) h.large r.size.ge hm
  have hd := Disjoint.mono hD hJ r.sep
  have hr := ringUnion (Subset.trans hD r.inside) (Subset.trans hJ sdiff_subset)
    hd (by omega : D.card + J.card = 2*k) q
  obtain ⟨hbJ,hbB⟩ := mem_inter.mp hb
  have hbD := disjoint_right.mp hd hbJ
  apply r.impossible h hr (mem_union_left _ hxd)
    (insert_subset (mem_union_right D hbJ) subset_union_left)
    (by rw [card_insert_of_notMem hbD,hc])
  intro i hi
  rcases mem_insert.mp hi with h'|hi
  · subst i
    exact .inr (g.missing hx hbB)
  exact .inl (hD hi)

theorem farEdge (hy : y ∈ Q) (hu : u ∈ C \ X) : p.E c y u := by
  apply (p.rev _ _ _).mpr
  intro e
  have hnu := (mem_sdiff.mp hu).2
  have huc : u ∉ S \ C := fun h' => (mem_sdiff.mp h').2 (mem_sdiff.mp hu).1
  obtain ⟨J,hJ,hj,q⟩ := g.single (p.sym _) r.sep (r.size.le.trans h.large)
    hx hy hnu huc (r.edges _ hu) e
  have hjs := Subset.trans hJ (insert_subset (r.ring.sub (mem_sdiff.mp hu).1) sdiff_subset)
  have hd := Disjoint.mono_right hJ (disjoint_insert_right.mpr ⟨hnu,r.sep⟩)
  exact r.whole h hjs hd (hj.trans r.size) q

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {U L : Finset V}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
    (g : Petals (p.E (!c)) X (S \ C) T l)
include r h g

theorem redColumns (hy : y ∈ X.erase x) (hu : u ∈ C \ X) : p.E c y u := by
  apply (p.rev _ _ _).mpr
  intro e
  have hk := r.size
  have hl := g.size
  have := g.length
  have hd := Disjoint.mono_right g.core r.sep
  have q := pathBetween (p.sym _) hd (by omega) (fun i hi j hj => g.edge hi hj)
    r.center (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  obtain ⟨huc,hux⟩ := mem_sdiff.mp hu
  have hut : u ∉ T := fun hi => (mem_sdiff.mp (g.core hi)).2 huc
  have hu' : u ∉ X ∪ T := fun hi => (mem_union.mp hi).elim hux hut
  have path := q.snoc hu' e
  rw [← union_insert] at path
  exact r.whole h (insert_subset (r.ring.sub huc) (Subset.trans g.core sdiff_subset))
    (disjoint_insert_right.mpr ⟨hux,hd⟩) (by rw [card_insert_of_notMem hut]; omega)
    ⟨x,u,path,p.sym _ (r.edges _ hu)⟩

theorem noPetals : False := by
  let Z := (S \ C) \ T
  have hz : Z ⊆ S \ C := sdiff_subset
  have hs := r.size
  have hl := g.size
  have hk := h.length
  have hw := r.wcard
  have he := card_erase_of_mem r.center
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (X.erase x).card)
  have haX := (mem_erase.mp ha).2
  have hbX := (mem_erase.mp hb).2
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [g.one _ haX]; omega : 0 < (nbr (p.E (!c)) a Z).card)
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [g.one _ hbX]; omega : 0 < (nbr (p.E (!c)) b Z).card)
  have huZ := nbr_sub hu
  have hvZ := nbr_sub hv
  have huv := ne_of_mem_of_not_mem hu (disjoint_right.mp (g.apart _ haX _ hbX hab) hv)
  have miss (i) (hi : i ∈ X) (j) (hj : j ∈ X) (hij : i ≠ j)
      (z) (hzz : z ∈ nbr (p.E (!c)) j Z) : p.E c i z :=
    (p.rev _ _ _).mpr fun e => disjoint_right.mp (g.apart _ hi _ hj hij) hzz
      (mem_nbr.mpr ⟨nbr_sub hzz,e⟩)
  obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq (by omega : k-2 ≤ (C \ X).card)
  have hdis : Disjoint X L := Disjoint.mono_right hL sdiff_disjoint.symm
  have hdl := Disjoint.mono_left (erase_subset x X) hdis
  have q := pathBetween (p.sym c) hdl (by omega)
    (fun i hi j hj => r.redColumns h g hi (hL hj)) ha hb hab
  have hxc := r.sub r.center
  have hxl := disjoint_left.mp hdis r.center
  have hn : x ∉ X.erase x ∪ L := by simp [hxl]
  have sub := union_subset (Subset.trans (erase_subset x X) r.sub) (Subset.trans hL sdiff_subset)
  have hnu := (mem_sdiff.mp (hz huZ)).2
  have hnv := (mem_sdiff.mp (hz hvZ)).2
  have nU : u ∉ X.erase x ∪ L := fun hh => hnu (sub hh)
  have nV : v ∉ X.erase x ∪ L := fun hh => hnv (sub hh)
  have nux := (ne_of_mem_of_not_mem hxc hnu).symm
  have nvx := (ne_of_mem_of_not_mem hxc hnv).symm
  have cyc := q.closeThree (p.sym _) nV nU hn huv.symm nvx nux
    (miss _ haX _ hbX hab _ hv) (miss _ hbX _ haX hab.symm _ hu)
    (miss _ r.center _ hbX (mem_erase.mp hb).1.symm _ hv)
    (miss _ r.center _ haX (mem_erase.mp ha).1.symm _ hu)
  rw [insert_comm x v,insert_comm x u,← insert_union,insert_erase r.center] at cyc
  have hinc := union_subset r.sub (Subset.trans hL sdiff_subset)
  have hnu' : u ∉ X ∪ L := fun hi => hnu (hinc hi)
  have hnv' : v ∉ X ∪ L := fun hi => hnv (hinc hi)
  have rg : RingOn p c S (insert v (insert u (X ∪ L))) k := by
    refine ⟨insert_subset (mem_sdiff.mp (hz hvZ)).1 (insert_subset (mem_sdiff.mp (hz huZ)).1
      (Subset.trans hinc r.ring.sub)),?_,cyc⟩
    rw [card_insert_of_notMem (fun hi => (mem_insert.mp hi).elim huv.symm hnv'),
      card_insert_of_notMem hnu',card_union_of_disjoint hdis]
    omega
  have supply := union_subset (Subset.trans (sdiff_subset : C \ X ⊆ C) r.ring.sub)
    (Subset.trans (erase_subset u Z) (Subset.trans hz sdiff_subset))
  have supplyEdge (i) (hi : i ∈ (C \ X) ∪ Z.erase u) : p.E c a i := by
    rcases mem_union.mp hi with hi|hi
    · exact r.redColumns h g ha hi
    exact (p.rev _ _ _).mpr fun ei => (mem_erase.mp hi).1
      (g.unique haX (mem_erase.mp hi).2 huZ ei (mem_nbr.mp hu).2)
  have du : Disjoint (insert u X) ((C \ X) ∪ Z.erase u) := by
    rw [disjoint_insert_left,disjoint_union_right]
    exact ⟨fun hi => (mem_union.mp hi).elim (fun hh => hnu (mem_sdiff.mp hh).1)
        (fun hh => (mem_erase.mp hh).1 rfl),sdiff_disjoint.symm,
      Disjoint.mono r.sub (Subset.trans (erase_subset ..) hz) sdiff_disjoint.symm⟩
  have hbudget := h.budget rg
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ haX))) supply supplyEdge
    (Subset.trans (insert_subset_insert u (subset_union_left : X ⊆ X ∪ L)) (subset_insert v _)) du
  have hdz := Disjoint.mono (sdiff_subset : C \ X ⊆ C)
    (Subset.trans (erase_subset u Z) hz) sdiff_disjoint.symm
  have huX : u ∉ X := fun h' => hnu (r.sub h')
  rw [card_union_of_disjoint hdz,card_insert_of_notMem huX,card_erase_of_mem huZ] at hbudget
  have hznum : Z.card = l := g.extras
  omega

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
include r h

theorem obstruction :
    ∃ P Q A B t, Fork (p.E (!c)) X (S \ C) P Q A B t l ∧ x ∈ P := by
  have := r.size
  have := h.length
  apply Jackson.threshold r.sep (by omega) h.large r.size.ge (h.out r.ring)
    (fun i hi => h.many r.ring i (r.sub hi)) r.center
  case hf =>
    intro D hD hd _ T ht
    have he := eq_of_subset_of_card_le hD (by omega)
    subst D
    exact r.noPetals h ht
  intro D hD hd _ q
  have he := eq_of_subset_of_card_le hD (by omega)
  subst D
  obtain ⟨J,hJ,hj,q⟩ := q.circuit (p.sym _)
  exact r.whole h (Subset.trans hJ sdiff_subset) (Disjoint.mono_right hJ r.sep)
    (hj.trans r.size) q

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

/-- A cross edge and an extra point joining x to a different point of
the second private class can be used instead of a matching. -/
theorem spare (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hx : x ∈ P) (ha : a ∈ A) (hb : b ∈ B) (hv : v ∈ B) (hbv : b ≠ v)
    (hw : w ∉ X) (hwy : w ∉ Y) (eab : E a b) (exw : E x w) (ewv : E w v) :
    ∃ J ⊆ insert w Y, J.card = X.card + 2 ∧ v ∈ J ∧ Circuit E (X ∪ J) := by
  have := g.rnum
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := g.ca
  have := g.cb
  have := card_erase_of_mem ha
  obtain ⟨J,hJ,hj,u,hu,q⟩ :=
    g.strand sym hd hx (erase_subset a A) (by omega)
  obtain ⟨L,hL,hl,hvL,r⟩ := g.flip.flanked sym hd hv hb hbv.symm (by omega)
  have hja := Subset.trans hJ (erase_subset ..)
  have naJ : a ∉ J := fun hm => (mem_erase.mp (hJ hm)).1 rfl
  have haY := g.asub ha
  have haP := disjoint_right.mp (Disjoint.mono_left g.psub hd) haY
  have q' := q.snoc (show a ∉ P ∪ J by simp [haP,naJ]) (g.p_edge hu ha)
  rw [← union_insert] at q'
  have haJ := insert_subset ha hja
  have d := g.blocks hd haJ hL
  have p := q'.glue (r.flip sym) d eab
  rw [union_union_union_comm,g.rows] at p
  have hsub := union_subset (Subset.trans haJ g.asub) (Subset.trans hL g.flip.asub)
  have hn : w ∉ insert a J ∪ L := fun hi => hwy (hsub hi)
  refine ⟨insert w (insert a J ∪ L),insert_subset_insert w hsub,?_,
    mem_insert_of_mem (mem_union_right _ hvL),?_⟩
  · rw [card_insert_of_notMem hn,card_union_of_disjoint (Disjoint.mono haJ hL g.sep),
      card_insert_of_notMem naJ]
    omega
  rw [union_insert]
  exact ⟨w,v,.cons (fun hi => (mem_union.mp hi).elim hw hn) (sym exw) p,sym ewv⟩

end Fork

theorem starDirection (hn : ¬ TwoEdges E A B) :
    (∃ a ∈ A, ∀ i ∈ A, i ≠ a → ∀ j ∈ B, ¬ E i j) ∨
    (∀ i ∈ A, ∀ j ∈ B, ¬ E i j) ∨
    (∃ b ∈ B, ∀ j ∈ B, j ≠ b → ∀ i ∈ A, ¬ E i j) := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, E a b
  case neg => exact .inr (.inl (fun i hi j hj e => h ⟨i,hi,j,hj,e⟩))
  obtain ⟨a,ha,b,hb,e⟩ := h
  by_cases hs : ∃ i ∈ A, i ≠ a ∧ ∃ j ∈ B, E i j
  case neg =>
    exact .inl ⟨a,ha,fun i hi hne j hj e' => hs ⟨i,hi,hne,j,hj,e'⟩⟩
  obtain ⟨u,hu,hua,v,hv,f⟩ := hs
  have hvb : v = b := Classical.byContradiction
    (fun h' => hn ⟨u,hu,v,hv,a,ha,b,hb,hua,h',f,e⟩)
  subst v
  refine .inr (.inr ⟨b,hb,?_⟩)
  intro j hj hne i hi e'
  by_cases he : i = a
  · subst i; exact hn ⟨u,hu,b,hb,a,ha,j,hj,hua,hne.symm,f,e'⟩
  exact hn ⟨i,hi,j,hj,a,ha,b,hb,he,hne,e',e⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Fork

variable (g : Fork (p.E (!c)) X Y P Q A B t l)
include g

theorem crossSep (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) :
    Disjoint (insert a A) (insert b B) := by
  have hab := ne_of_mem_of_not_mem ha (disjoint_right.mp g.apart hb)
  have haB := disjoint_left.mp (Disjoint.mono g.psub g.flip.asub hd) ha
  have hbA := disjoint_left.mp (Disjoint.mono g.flip.psub g.asub hd) hb
  exact disjoint_insert_left.mpr ⟨by simp [hab,haB],disjoint_insert_right.mpr ⟨hbA,g.sep⟩⟩

theorem acrossOne (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) (e : p.E c a b)
    (hu : u ∈ A) (hv : v ∈ B) (euv : p.E c u v)
    (hn : ∀ i ∈ A, i ≠ u → ∀ j ∈ B, ¬ p.E (!c) i j) :
    Circuit (p.E c) (insert a A ∪ insert b B) := by
  have haA := disjoint_left.mp (Disjoint.mono g.psub g.asub hd) ha
  have hbB := disjoint_left.mp (Disjoint.mono g.flip.psub g.flip.asub hd) hb
  have hsize : (insert a A).card = (insert b B).card := by
    rw [card_insert_of_notMem haA,card_insert_of_notMem hbB,g.ca,g.cb]
  apply gridWithOne (p.sym _) (g.crossSep hd ha hb) hsize (mem_insert_of_mem hu) _
    (mem_insert_self ..) (mem_insert_of_mem hv) (ne_of_mem_of_not_mem hv hbB).symm
    (p.sym _ (g.flip.opposite hb hu)) euv
  intro i hi hne j hj
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · exact e
  · exact g.opposite ha hj
  · exact p.sym _ (g.flip.opposite hb hi)
  exact (p.rev _ _ _).mpr (hn i hi hne j hj)

theorem repairedGrid (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) (e : p.E c a b)
    (hm : ¬ TwoEdges (p.E (!c)) A B) (hs : 2 ≤ l)
    (hu : ∀ i ∈ A, ∃ j ∈ B, p.E c i j) (hv : ∀ j ∈ B, ∃ i ∈ A, p.E c i j) :
    Circuit (p.E c) (insert a A ∪ insert b B) := by
  rcases starDirection hm with ⟨u,huA,hn⟩|hn|⟨v,hvB,hn⟩
  · obtain ⟨v,hvB,ev⟩ := hu _ huA
    exact g.acrossOne hd ha hb e huA hvB ev hn
  · have := g.ca
    obtain ⟨u,huA⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨v,hvB,ev⟩ := hu _ huA
    exact g.acrossOne hd ha hb e huA hvB ev (fun i hi _ => hn i hi)
  obtain ⟨u,huA,eu⟩ := hv _ hvB
  rw [union_comm]
  exact g.flip.acrossOne hd hb ha (p.sym _ e) hvB huA (p.sym _ eu)
    (fun j hj hne i hi e' => hn j hj hne i hi (p.sym _ e'))

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {w : V}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k k)
    (g : Fork (p.E (!c)) X (S \ C) P Q A B t k) (hx : x ∈ P)
include r h g hx

theorem forceRed (hu : u ∈ A) (hv : v ∈ B) (e : p.E (!c) u v) (hw : w ∈ C \ X)
    (hb : b ∈ B) (hbv : b ≠ v) : p.E c w b := by
  apply (p.rev c w b).mpr
  intro ew
  have := h.length
  have := r.size
  obtain ⟨D,hD,hc,hxd,gd⟩ := g.trim hx (by omega : 2 ≤ k-1) (by omega)
  have hwD : w ∉ D := fun hi => (mem_sdiff.mp hw).2 (hD hi)
  have hwY : w ∉ S \ C := fun hi => (mem_sdiff.mp hi).2 (mem_sdiff.mp hw).1
  obtain ⟨J,hJ,hj,hbJ,q⟩ := gd.spare (p.sym _) (Disjoint.mono_left hD r.sep) (by omega)
    (mem_inter.mpr ⟨hx,hxd⟩) hu hv hb hbv.symm hwD hwY e (r.edges w hw) ew
  have hd : Disjoint D J := Disjoint.mono_right hJ
    (disjoint_insert_right.mpr ⟨hwD,Disjoint.mono_left hD r.sep⟩)
  have hs := Subset.trans hJ (insert_subset (r.ring.sub (mem_sdiff.mp hw).1) sdiff_subset)
  have rg := ringUnion (Subset.trans hD r.inside) hs hd (by omega : D.card+J.card=2*k) q
  apply r.impossible h rg (mem_union_left _ hxd)
    (insert_subset (mem_union_right D hbJ) subset_union_left)
    (by rw [card_insert_of_notMem (disjoint_right.mp hd hbJ)]; omega)
  intro i hi
  rcases mem_insert.mp hi with he|hi
  · subst i; exact .inr (g.missing hx hb)
  exact .inl (hD hi)

theorem leftUniversal (ha : a ∈ P) (hy : y ∈ Q) (eay : p.E c a y)
    (hu : u ∈ A) (hblue : ∀ j ∈ B, p.E (!c) u j) : False := by
  have hk := h.length
  have ca := g.ca
  have cb := g.cb
  have hw := r.wcard
  obtain ⟨w,hwX⟩ := card_pos.mp (by omega : 0 < (C \ X).card)
  have red (j) (hj : j ∈ B) : p.E c w j := by
    obtain ⟨v,hv,hvj⟩ := pick_different (by omega : 1 < B.card) j
    exact r.forceRed h g hx hu hv (hblue _ hv) hwX hj hvj.symm
  have hxa := g.psub ha
  have hxy := g.flip.psub hy
  have has := r.inside hxa
  have hys := r.inside hxy
  have haC := r.sub hxa
  have hyC := r.sub hxy
  have hws := r.ring.sub (mem_sdiff.mp hwX).1
  have hwa := (mem_sdiff.mp hwX).1
  have hwn := (mem_sdiff.mp hwX).2
  have hna : a ∉ A := fun h' => (mem_sdiff.mp (g.asub h')).2 haC
  have hnb : y ∉ B := fun h' => (mem_sdiff.mp (g.flip.asub h')).2 hyC
  have hwA : w ∉ A := fun h' => (mem_sdiff.mp (g.asub h')).2 hwa
  have hwB : w ∉ B := fun h' => (mem_sdiff.mp (g.flip.asub h')).2 hwa
  have hne := ne_of_mem_of_not_mem hxa hwn
  have newA := insert_subset hws (Subset.trans (erase_subset u A) (Subset.trans g.asub sdiff_subset))
  have key : Disjoint (insert w (A.erase u)) (insert y B) := by
    rw [disjoint_insert_left]
    exact ⟨fun hh => (mem_insert.mp hh).elim (ne_of_mem_of_not_mem hxy hwn).symm hwB,
      Disjoint.mono_left (Subset.trans (erase_subset ..) (subset_insert a A))
        (g.crossSep r.sep ha hy)⟩
  have sep := disjoint_insert_left.mpr
    ⟨disjoint_left.mp (g.crossSep r.sep ha hy) (mem_insert_self ..),key⟩
  have hN : (insert a (insert w (A.erase u))).card = k := by
    rw [card_insert_of_notMem (by simp [hne,hna]),card_insert_of_notMem (by simp [hwA]),
      card_erase_of_mem hu]
    omega
  have hM : (insert y B).card = k := by rw [card_insert_of_notMem hnb,cb]
  have ed (i) (hi : i ∈ insert a (insert w (A.erase u)))
      (j) (hj : j ∈ insert y B) : p.E c i j := by
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · exact eay
      exact g.opposite ha hj
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · exact p.sym c (r.farEdge h g hx hy hwX)
      exact red _ hj
    obtain ⟨hiu,hi⟩ := mem_erase.mp hi
    rcases mem_insert.mp hj with rfl|hj
    · exact p.sym c (g.flip.opposite hy hi)
    obtain ⟨v,hv,hvj⟩ := pick_different (by omega : 1 < B.card) j
    exact (p.rev c i j).mpr fun e => r.noMatch h g hx
      ⟨i,hi,j,hj,u,hu,v,hv,hiu,hvj.symm,e,hblue v hv⟩
  have q := gridCycle (p.sym _) sep (hN.trans hM.symm) ed (insert_nonempty ..)
  have rg := ringUnion (insert_subset has newA)
    (insert_subset hys (Subset.trans g.flip.asub sdiff_subset))
    sep (by rw [hN,hM]; omega : (insert a (insert w (A.erase u))).card +
      (insert y B).card = 2*k) q
  let L := (C \ X) ∪ insert a A
  have ls : L ⊆ S := union_subset (Subset.trans sdiff_subset r.ring.sub)
    (insert_subset has (Subset.trans g.asub sdiff_subset))
  have le (i) (hi : i ∈ L) : p.E c y i := by
    rcases mem_union.mp hi with hi|hi
    · exact r.farEdge h g hx hy hi
    rcases mem_insert.mp hi with rfl|hi
    · exact p.sym _ eay
    exact g.flip.opposite hy hi
  have hdis : Disjoint (C \ X) (insert a A) :=
    disjoint_insert_right.mpr ⟨fun hh => (mem_sdiff.mp hh).2 hxa,
      Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm⟩
  have ld : Disjoint (insert y B) L := by
    apply disjoint_union_right.mpr
    exact ⟨disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 hxy,
      Disjoint.mono g.flip.asub sdiff_subset sdiff_disjoint⟩,(g.crossSep r.sep ha hy).symm⟩
  apply h.pressure rg (mem_union_right _ (mem_insert_self ..)) ls le _ subset_union_right ld hM.ge
  dsimp [L]
  rw [card_union_of_disjoint hdis,card_insert_of_notMem hna]
  omega

theorem singletonQ (hv : v ∈ B) (hblue : ∀ i ∈ A, p.E (!c) i v)
    (hq : Q.card = 1) : False := by
  have := g.rnum
  have := g.ca
  have := r.size
  have := h.length
  have hs : (insert t A).card = k := by rw [card_insert_of_notMem g.ta,g.ca]
  have hvZ := g.flip.asub hv
  have hvP := disjoint_right.mp (Disjoint.mono_left g.psub r.sep) hvZ
  have hqsz : (insert v P).card = k := by rw [card_insert_of_notMem hvP]; omega
  have inc := insert_subset g.tin g.asub
  have htv := (ne_of_mem_of_not_mem hv g.tb).symm
  have hvA := disjoint_right.mp g.sep hv
  have d : Disjoint (insert t A) (insert v P) := disjoint_insert_right.mpr
    ⟨by simp [htv.symm,hvA],(Disjoint.mono g.psub inc r.sep).symm⟩
  obtain ⟨b,hb,hbx⟩ := pick_different (by omega : 1 < P.card) x
  have red (i) (hi : i ∈ insert t A) (hne : i ≠ t) (j) (hj : j ∈ insert v P) :
      p.E (!c) i j := by
    have hiA := (mem_insert.mp hi).resolve_left hne
    rcases mem_insert.mp hj with rfl|hj
    · exact hblue _ hiA
    exact p.sym _ (g.p_edge hj hiA)
  have q := gridWithOne (p.sym _) d (hs.trans hqsz.symm) (mem_insert_self ..) red
    (mem_insert_of_mem hb) (mem_insert_of_mem hx) hbx (p.sym _ (g.bridge hb)) (p.sym _ (g.bridge hx))
  have rg := ringUnion (Subset.trans inc sdiff_subset)
    (insert_subset (mem_sdiff.mp hvZ).1 (Subset.trans g.psub r.inside))
    d (by omega : (insert t A).card+(insert v P).card=2*k) q
  apply r.impossible h rg (mem_union_right _ (mem_insert_of_mem hx)) subset_union_right hqsz.ge
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact .inr (g.missing hx hv)
  exact .inl (g.psub hi)

theorem rightUniversal (ha : a ∈ P) (hy : y ∈ Q) (eay : p.E c a y)
    (hv : v ∈ B) (hblue : ∀ i ∈ A, p.E (!c) i v) : False := by
  have hk := h.length
  have ca := g.ca
  have cb := g.cb
  have := card_pos.mpr g.nq
  by_cases hq : Q.card = 1
  · exact r.singletonQ h g hx hv hblue hq
  obtain ⟨z,hz,hzy⟩ := pick_different (by omega : 1 < Q.card) y
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < A.card)
  have haX := g.psub ha
  have hyX := g.flip.psub hy
  have hzX := g.flip.psub hz
  have hza := ne_of_mem_of_not_mem hz (disjoint_left.mp g.apart ha)
  have hyB := disjoint_left.mp (Disjoint.mono_right g.flip.asub r.sep) hyX
  have hzB := disjoint_left.mp (Disjoint.mono_right g.flip.asub r.sep) hzX
  have hyW : y ∉ C \ X := fun hh => (mem_sdiff.mp hh).2 hyX
  have hzW : z ∉ C \ X := fun hh => (mem_sdiff.mp hh).2 hzX
  let D := insert z (insert y (B.erase v))
  have sub : D ⊆ S := insert_subset (r.inside hzX) (insert_subset (r.inside hyX)
    (Subset.trans (erase_subset ..) (Subset.trans g.flip.asub sdiff_subset)))
  have dc : D.card = k := by
    dsimp [D]
    rw [card_insert_of_notMem (by simp [hzy,hzB]),card_insert_of_notMem (by simp [hyB]),
      card_erase_of_mem hv]
    omega
  have dw : Disjoint D (C \ X) := disjoint_insert_left.mpr ⟨hzW,
    disjoint_insert_left.mpr ⟨hyW,Disjoint.mono (Subset.trans (erase_subset ..) g.flip.asub)
      sdiff_subset sdiff_disjoint⟩⟩
  have ed (i) (hi : i ∈ D) (w) (hw : w ∈ C \ X) : p.E c i w := by
    rcases mem_insert.mp hi with rfl|hi
    · exact r.farEdge h g hx hz hw
    rcases mem_insert.mp hi with rfl|hi
    · exact r.farEdge h g hx hy hw
    exact p.sym _ (r.forceRed h g hx hu hv (hblue _ hu) hw (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  have hyD : y ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have q := gridCycle (p.sym _) dw (dc.trans r.wcard.symm) ed ⟨y,hyD⟩
  have rg := ringUnion sub (Subset.trans sdiff_subset r.ring.sub) dw
    (by rw [dc,r.wcard]; omega : D.card+(C \ X).card=2*k) q
  have haA := disjoint_left.mp (Disjoint.mono_right g.asub r.sep) haX
  have hzA := disjoint_left.mp (Disjoint.mono_right g.asub r.sep) hzX
  have hAB := (g.crossSep r.sep ha hy).symm
  have dd : Disjoint D (insert a A) :=
    disjoint_insert_left.mpr ⟨by simp [hza,hzA], Disjoint.mono_left
      (insert_subset_insert y (erase_subset ..)) hAB⟩
  have wd : Disjoint (C \ X) (insert a A) := disjoint_insert_right.mpr
    ⟨fun hh => (mem_sdiff.mp hh).2 haX,Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm⟩
  apply h.fromLeaves rg (mem_union_left _ hyD)
    (insert_subset (r.inside haX) (Subset.trans g.asub sdiff_subset))
    (disjoint_union_left.mpr ⟨dd,wd⟩) _ (by rw [card_insert_of_notMem haA,ca])
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact p.sym _ eay
  exact g.flip.opposite hy hi

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
include r h

variable (g : Fork (p.E (!c)) X (S \ C) P Q A B t l) (hx : x ∈ P)
include g hx

theorem contradiction : False := by
  obtain ⟨a,ha,y,hy,e⟩ := r.reach.crossing hx g.rows g.apart g.nq
  have := h.length
  have grid : ∃ R ⊆ A, ∃ T ⊆ B, R.card + 1 = k ∧ T.card + 1 = k ∧
      Circuit (p.E c) (insert a R ∪ insert y T) := by
    rcases h.large.eq_or_lt with hEq|hLt
    · subst l
      have left (i) (hi : i ∈ A) : ∃ j ∈ B, p.E c i j := by
        by_contra! hn
        exact r.leftUniversal h g hx ha hy e hi (fun j hj => (p.opp c _ _).mpr (hn j hj))
      have right (j) (hj : j ∈ B) : ∃ i ∈ A, p.E c i j := by
        by_contra! hn
        exact r.rightUniversal h g hx ha hy e hj (fun i hi => (p.opp c _ _).mpr (hn i hi))
      exact ⟨A,Subset.refl A,B,Subset.refl B,g.ca,g.cb,
        g.repairedGrid r.sep ha hy e (r.noMatch h g hx) (by omega) left right⟩
    exact g.gridAcross r.sep ha hy (by omega) hLt e (r.noMatch h g hx)
  obtain ⟨R,hR,T,hT,hr,ht,q⟩ := grid
  have hrc := Subset.trans hR g.asub
  have htc := Subset.trans hT g.flip.asub
  have haX := g.psub ha
  have hyX := g.flip.psub hy
  have haC := r.sub haX
  have hyC := r.sub hyX
  have hni : a ∉ R := fun hi => (mem_sdiff.mp (hrc hi)).2 haC
  have hnj : y ∉ T := fun hi => (mem_sdiff.mp (htc hi)).2 hyC
  have hsep : Disjoint (insert a R) (insert y T) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hi => (mem_insert.mp hi).elim
      (ne_of_mem_of_not_mem ha (disjoint_right.mp g.apart hy))
      (fun hh => (mem_sdiff.mp (htc hh)).2 haC),
      fun hi => (mem_sdiff.mp (hrc hi)).2 hyC,Disjoint.mono hR hT g.sep⟩
  have hg := ringUnion (insert_subset (r.inside haX) (Subset.trans hrc sdiff_subset))
    (insert_subset (r.inside hyX) (Subset.trans htc sdiff_subset)) hsep
    (by rw [card_insert_of_notMem hni,card_insert_of_notMem hnj]; omega :
      (insert a R).card + (insert y T).card = 2*k) q
  have wa : Disjoint (C \ X) A := Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm
  have ws := union_subset (Subset.trans (sdiff_subset : C \ X ⊆ C) r.ring.sub)
    (Subset.trans (sdiff_subset : A \ R ⊆ A) (Subset.trans g.asub sdiff_subset))
  apply h.fromLeaves hg (mem_union_right _ (mem_insert_self ..)) ws
  · rw [disjoint_left]
    intro i hi hw
    rcases mem_union.mp hw with hw|hw
    · have aux (j) (hj : j ∈ X) (U : Finset V) (hu : U ⊆ S \ C) : i ∉ insert j U := by
        intro hz
        rcases mem_insert.mp hz with h'|hz
        · subst i; exact (mem_sdiff.mp hw).2 hj
        exact (mem_sdiff.mp (hu hz)).2 (mem_sdiff.mp hw).1
      exact (mem_union.mp hi).elim (aux a haX R hrc) (aux y hyX T htc)
    obtain ⟨hiA,hiR⟩ := mem_sdiff.mp hw
    have hiC := (mem_sdiff.mp (g.asub hiA)).2
    rcases mem_union.mp hi with hi|hi
    · exact (mem_insert.mp hi).elim (ne_of_mem_of_not_mem haC hiC).symm hiR
    exact (mem_insert.mp hi).elim (ne_of_mem_of_not_mem hyC hiC).symm
      (fun hh => disjoint_left.mp g.sep hiA (hT hh))
  · intro i hi
    exact (mem_union.mp hi).elim (r.farEdge h g hx hy)
      (fun hh => g.flip.opposite hy (mem_sdiff.mp hh).1)
  rw [card_union_of_disjoint (Disjoint.mono_right sdiff_subset wa),r.wcard]
  have := g.ca
  have := card_sdiff_add_card_eq_card hR
  omega

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem nbr_erase_parts (hs : C ⊆ S) (hx : x ∈ C) :
    (nbr E x (S \ C)).card + (nbr E x (C.erase x)).card =
      (nbr E x (S.erase x)).card := by
  have hd : Disjoint (S \ C) (C.erase x) := Disjoint.mono_right (erase_subset ..) sdiff_disjoint
  have ee : (S \ C) ∪ C.erase x = S.erase x := by
    ext y
    simp only [mem_union,mem_erase,mem_sdiff]
    by_cases h : y = x
    · subst y; simp [hx]
    by_cases hy : y ∈ C
    · simp [hy,hs hy,h]
    simp [hy,h]
  rw [← card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd),← nbr_union,ee]

namespace Denied
variable (h : Denied p S k l)
include h

theorem internal (g : RingOn p c S C k) (hx : x ∈ C) :
    (nbr (p.E (!c)) x (C.erase x)).card < k := by
  by_contra! hn
  obtain ⟨D,hD,hd,hxD,hr,he⟩ := g.half hx hn
  have r : Half p c S C D k x := ⟨g,hD,hd,hxD,hr,he⟩
  obtain ⟨P,Q,A,B,t,fg,hp⟩ := r.obstruction h
  exact r.contradiction h fg hp

theorem sameSide (g : RingOn p c S C k) (hx : x ∈ C) :
    k ≤ (nbr (p.E c) x (C.erase x)).card := by
  have := h.internal g hx
  have hc := p.split c x (C.erase x)
  rw [card_erase_of_mem hx,g.card] at hc
  have := h.length
  omega

/-- Each cycle vertex has at least half its incident edges in the color
of that cycle. -/
theorem degree (g : RingOn p c S C k) (hx : x ∈ C) :
    k+l-1 ≤ (nbr (p.E c) x (S.erase x)).card := by
  have hlen := h.length
  have hlarge := h.large
  by_contra! hn
  have hc := p.split c x (S.erase x)
  rw [card_erase_of_mem (g.sub hx)] at hc
  have htotal := h.size
  have hdeg : k+l ≤ (nbr (p.E (!c)) x (S.erase x)).card := by omega
  have hmore : l < (nbr (p.E (!c)) x (S \ C)).card := by
    have := h.internal g hx
    have := nbr_erase_parts (E:=p.E (!c)) g.sub hx
    omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq (show k-1 ≤ (nbr (p.E c) x (C.erase x)).card
    from (Nat.sub_le ..).trans (h.sameSide g hx))
  have hdc := Subset.trans hD (Subset.trans nbr_sub (erase_subset ..))
  have hnd : x ∉ D := fun hi => (mem_erase.mp (mem_nbr.mp (hD hi)).1).1 rfl
  let U := insert x D
  have hu : U ⊆ C := insert_subset hx hdc
  have hxu : x ∈ U := mem_insert_self ..
  have hus : U.card = k := by
    dsimp [U]; rw [card_insert_of_notMem hnd,hd]; omega
  have hs : Disjoint U (S \ C) := Disjoint.mono_left hu sdiff_disjoint.symm
  have hsep : Disjoint U (nbr (p.E (!c)) x (S.erase x)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨hj,e⟩ := mem_nbr.mp hj
    rcases mem_insert.mp hi with he|hi
    · exact (mem_erase.mp hj).1 he
    exact (p.opp c _ _).mp e (mem_nbr.mp (hD hi)).2
  have hf (T : Finset V) (ht : T ⊆ U) (hc : T.card = k) (_ : x ∈ T) :
      ¬ Jackson.Cover (p.E (!c)) T (S \ C) T := by
    have heq := eq_of_subset_of_card_le ht (by omega)
    subst T
    intro hcov
    obtain ⟨Z,hZ,hz,q⟩ := hcov.circuit (p.sym _)
    have r := ringUnion (Subset.trans hu g.sub) (Subset.trans hZ sdiff_subset)
      (Disjoint.mono_right hZ hs) (by omega : U.card + Z.card = 2*k) q
    exact h.pressure r (mem_union_left _ hxu) (Subset.trans nbr_sub (erase_subset ..))
      (inNbr (Subset.refl _)) hdeg subset_union_left hsep hus.ge
  have nf (D : Finset V) (_ : D ⊆ U) (_ : D.card = k) (hxD : x ∈ D) (T) :
      ¬ Petals (p.E (!c)) D (S \ C) T l :=
    fun g' => hmore.ne (g'.count hxD).symm
  obtain ⟨P,Q,A,B,t,fg,hp⟩ :=
    Jackson.threshold hs (by omega) h.large hus.ge (h.out g)
      (fun i hi => h.many g i (hu hi)) hxu hf nf
  exact hmore.ne (fg.count hp).symm

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

/-- Complete a partial path of rows by the remaining rows and columns.
The remaining columns outnumber the remaining rows by one. -/
theorem aroundRows (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X A)
    (he : ∀ i ∈ X, ∀ j ∈ A, E i j) (hs : X.card = A.card + 2)
    (hr : R ⊆ X) (ht : T ⊆ A) (hc : R.card = T.card + 3)
    (ha : a ∈ R) (hb : b ∈ R) (q : Arc E (R ∪ T) a b) :
    Circuit E (X ∪ A) := by
  have h1 := card_sdiff_add_card_eq_card ht
  have h2 := card_sdiff_add_card_eq_card hr
  have hsize : (A \ T).card = (X \ R).card + 1 := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (A \ T).card)
  have d := Disjoint.mono (sdiff_subset : A \ T ⊆ A)
    (sdiff_subset : X \ R ⊆ X) hd.symm
  obtain ⟨v,hv,r⟩ := rowPath sym d hsize
    (fun i hi j hj => sym (he _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hi).1)) hu
  have sep : Disjoint (R ∪ T) ((A \ T) ∪ (X \ R)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨Disjoint.mono hr sdiff_subset hd,sdiff_disjoint.symm⟩,
      ⟨sdiff_disjoint.symm,Disjoint.mono ht sdiff_subset hd.symm⟩⟩
  have f := q.glue r sep (he _ (hr hb) _ (mem_sdiff.mp hu).1)
  rw [union_comm (A \ T),union_union_union_comm,
    union_sdiff_of_subset hr,union_sdiff_of_subset ht] at f
  exact ⟨a,v,f,sym (he _ (hr ha) _ (mem_sdiff.mp hv).1)⟩

theorem wedgeRows (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X A)
    (he : ∀ i ∈ X, ∀ j ∈ A, E i j) (hs : X.card = A.card + 2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : z ∈ X) (hab : a ≠ b) (haz : a ≠ z)
    (hbz : b ≠ z) (eab : E a b) (ebz : E b z) : Circuit E (X ∪ A) := by
  have sub := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have q : Arc E {a,b,z} a z :=
    .cons (by simp [hab,haz]) eab (.cons (by simp [hbz]) ebz (.point z))
  exact aroundRows sym hd he hs sub (empty_subset _)
    (by simp [hab,haz,hbz]) (mem_insert_self ..) (by simp : z ∈ ({a,b,z} : Finset V)) (by simpa using q)

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem viaEdge (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hl : k ≤ l) (hc : k ≤ Q.card) (hx : x ∈ P)
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (eab : E a b)
    (hu : u ∈ A) (hv : v ∈ B) (euv : E u v) :
    OnLoop E (X ∪ Y) (2*k) x := by
  have := g.cb
  have := card_erase_of_mem ha
  have := card_erase_of_mem hv
  have hb' := mem_erase.mpr (show b ≠ a ∧ b ∈ Q from ⟨hab.symm,hb⟩)
  obtain ⟨D,hbD,hD,hcD⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hb')
    (by rw [card_singleton]; omega : ({b} : Finset V).card ≤ k-2) (by omega)
  obtain ⟨R,hR,hcR⟩ := exists_subset_card_eq (by omega : k-3 ≤ (B.erase v).card)
  have hdq := Subset.trans hD (erase_subset ..)
  have hrb := Subset.trans hR (erase_subset ..)
  have hdx := Subset.trans hdq g.flip.psub
  have hry := Subset.trans hrb g.flip.asub
  have hp := Disjoint.mono hdx hry hd
  obtain ⟨w,hw,q⟩ := rowPath sym hp (by omega)
    (fun i hi j hj => g.flip.p_edge (hdq hi) (hrb hj)) (singleton_subset_iff.mp hbD)
  have haD : a ∉ D := fun hh => (mem_erase.mp (hD hh)).1 rfl
  have hvR : v ∉ R := fun hh => (mem_erase.mp (hR hh)).1 rfl
  have hax := g.flip.psub ha
  have hxx := g.psub hx
  have huy := g.asub hu
  have hvy := g.flip.asub hv
  have hty := g.tin
  have htx := disjoint_right.mp hd hty
  have htR : t ∉ R := fun hh => g.tb (hrb hh)
  have htD : t ∉ D := fun hh => htx (hdx hh)
  have ht : t ∉ D ∪ R := by simp [htD,htR]
  have ha' : a ∉ insert t (D ∪ R) := by
    have haR := disjoint_left.mp (Disjoint.mono_right hry hd) hax
    simp [ne_of_mem_of_not_mem hax htx,haD,haR]
  have hv' : v ∉ insert a (insert t (D ∪ R)) := by
    have hvD := disjoint_right.mp (Disjoint.mono_left hdx hd) hvy
    simp [ne_of_mem_of_not_mem hvy (disjoint_left.mp hd hax),ne_of_mem_of_not_mem hv g.tb,hvD,hvR]
  have hu' : u ∉ insert v (insert a (insert t (D ∪ R))) := by
    have huD := disjoint_right.mp (Disjoint.mono_left hdx hd) huy
    have huR := disjoint_left.mp (Disjoint.mono_right hrb g.sep) hu
    simp [ne_of_mem_of_not_mem hu (disjoint_right.mp g.sep hv),
      ne_of_mem_of_not_mem huy (disjoint_left.mp hd hax),ne_of_mem_of_not_mem hu g.ta,huD,huR]
  have hx' : x ∉ insert u (insert v (insert a (insert t (D ∪ R)))) := by
    have hxD := disjoint_left.mp (Disjoint.mono_right hdq g.apart) hx
    have hxR := disjoint_left.mp (Disjoint.mono_right hry hd) hxx
    simp [ne_of_mem_of_not_mem hxx (disjoint_right.mp hd huy),
      ne_of_mem_of_not_mem hxx (disjoint_right.mp hd hvy),
      ne_of_mem_of_not_mem hx (disjoint_right.mp g.apart ha),
      ne_of_mem_of_not_mem hxx htx,hxD,hxR]
  have path := Arc.cons hx' (g.p_edge hx hu)
    (Arc.cons hu' euv (Arc.cons hv' (sym (g.flip.p_edge ha hv))
      (Arc.cons ha' eab (q.snoc ht (g.flip.bridge (hdq hw))))))
  have inc := insert_subset (mem_union_left Y hxx)
    (insert_subset (mem_union_right X huy) (insert_subset (mem_union_right X hvy)
      (insert_subset (mem_union_left Y hax) (insert_subset (mem_union_right X hty)
        (union_subset_union hdx hry)))))
  refine ⟨_,inc,?_,⟨x,t,path,sym (g.bridge hx)⟩,mem_insert_self ..⟩
  rw [card_insert_of_notMem hx',card_insert_of_notMem hu',card_insert_of_notMem hv',
    card_insert_of_notMem ha',card_insert_of_notMem ht,card_union_of_disjoint hp]
  omega

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem selectAround (ha : a ∈ A) (hk : 1 ≤ k) (hc : k ≤ A.card) :
    ∃ D ⊆ A, D.card = k ∧ a ∈ D := by
  obtain ⟨D,hD,hA,hd⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha)
    (by rwa [card_singleton]) hc
  exact ⟨D,hA,hd,singleton_subset_iff.mp hD⟩

namespace Denied
variable (h : Denied p S k l) (r : RingOn p c S C k)
include h r

theorem extraCycle (hd : D ⊆ C) (hk : D.card = k) (hx : x ∈ D)
    (g : Petals (p.E (!c)) D (S \ C) T l) (hz : z ∈ T) :
    OnLoop (p.E (!c)) S (2*k) z ∧ OnLoop (p.E (!c)) S (2*k) x := by
  have := g.size
  have := h.length
  have := r.card
  have := card_sdiff_add_card_eq_card hd
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (C \ D).card)
  obtain ⟨huC,huD⟩ := mem_sdiff.mp hu
  obtain ⟨L,hL,hl,q,hxL,hzL⟩ := g.extra (p.sym _) (Disjoint.mono_left hd sdiff_disjoint.symm)
    (by omega) hx hz huD (fun he => (mem_sdiff.mp he).2 huC) (h.many r _ huC)
  have inc := Subset.trans hL
    (insert_subset (r.sub huC) (union_subset (Subset.trans hd r.sub) sdiff_subset))
  exact ⟨⟨_,inc,by omega,q,hzL⟩,⟨_,inc,by omega,q,hxL⟩⟩

theorem bluePair (g : Fork (p.E (!c)) C (S \ C) P Q A B t l) (hx : x ∈ P)
    (hp : P.card < k) (hq : k ≤ Q.card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ p.E (!c) a b := by
  have hk := h.length
  have hl := h.large
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  have someRed : ∃ a ∈ Q, p.E c x a := by
    by_contra! hn
    have sub : Q ⊆ nbr (p.E (!c)) x (C.erase x) := fun i hi =>
      mem_nbr.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hi (disjoint_left.mp g.apart hx),
        g.flip.psub hi⟩,(p.opp c _ _).mpr (hn _ hi)⟩
    exact (h.internal r (g.psub hx)).not_ge (hq.trans (card_le_card sub))
  obtain ⟨a,ha,e⟩ := someRed
  obtain ⟨D,hD,hd,hda⟩ := selectAround ha (by omega : 1 ≤ k) hq
  have hs : (insert t B).card = l := by rw [card_insert_of_notMem g.tb,g.cb]
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq (by omega : k ≤ (insert t B).card)
  have hdC := Subset.trans hD g.flip.psub
  have hlZ := Subset.trans hL (insert_subset g.tin g.flip.asub)
  have ds := Disjoint.mono hdC hlZ sep
  have ed (i) (hi : i ∈ D) (j) (hj : j ∈ L) : p.E (!c) i j :=
    (mem_nbr.mp (show j ∈ nbr (p.E (!c)) i (S \ C) by rw [g.qb _ (hD hi)]; exact hL hj)).2
  have q := gridCycle (p.sym _) ds (hd.trans hc.symm) ed ⟨a,hda⟩
  have rg := ringUnion (Subset.trans hdC r.sub) (Subset.trans hlZ sdiff_subset) ds
    (by omega : D.card+L.card=2*k) q
  have de := h.degree rg (mem_union_left _ hda)
  have ca := nbr_erase_parts (E:=p.E (!c)) r.sub (g.flip.psub ha)
  have co := g.flip.count ha
  by_contra hn
  have sub : nbr (p.E (!c)) a (C.erase a) ⊆ P.erase x := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_nbr.mp hi
    obtain ⟨hia,hi⟩ := mem_erase.mp hi
    have hix : i ≠ x := by
      intro he
      subst i
      exact (p.opp c _ _).mp (p.sym _ hi') e
    rw [← g.rows] at hi
    exact mem_erase.mpr ⟨hix,(mem_union.mp hi).resolve_right
      (fun hh => hn ⟨a,ha,i,hh,hia.symm,hi'⟩)⟩
  have := card_le_card sub
  have := card_erase_of_mem hx
  have := card_pos.mpr g.np
  omega

theorem forkAbsurd (g : Fork (p.E (!c)) C (S \ C) P Q A B t l) (hx : x ∈ P)
    (hp : P.card < k) (hn : ¬ OnLoop (p.E (!c)) S (2*k) x) : False := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  have := g.rnum
  have hq : k ≤ Q.card := by omega
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  obtain ⟨a,ha,b,hb,hab,eab⟩ := h.bluePair r g hx hp hq
  have red (u) (hu : u ∈ A) (v) (hv : v ∈ B) : p.E c u v := by
    apply (p.rev _ _ _).mpr
    intro e
    have cyc := g.viaEdge (p.sym _) sep hk hl hq hx ha hb hab eab hu hv e
    exact hn (cyc.mono (union_subset r.sub sdiff_subset))
  have ca := g.ca
  have cb := g.cb
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < B.card)
  have hvn := g.flip.asub hv
  have hvQ := disjoint_right.mp (Disjoint.mono_left g.flip.psub sep) hvn
  obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq (by omega : k-1 ≤ A.card)
  have hcL : L.card + 1 = k := by omega
  have hsep : Disjoint (insert v Q) L := disjoint_insert_left.mpr
    ⟨fun h' => disjoint_right.mp g.sep hv (hL h'),
      Disjoint.mono g.flip.psub (Subset.trans hL g.asub) sep⟩
  have he (i) (hi : i ∈ insert v Q) (j) (hj : j ∈ L) : p.E c i j := by
    rcases mem_insert.mp hi with he|hi
    · subst i
      exact p.sym _ (red _ (hL hj) _ hv)
    exact g.flip.opposite hi (hL hj)
  have cross : ∃ y ∈ Q, p.E (!c) x y := by
    by_contra! allRed
    have hxC := g.psub hx
    have nx := disjoint_left.mp g.apart hx
    have hxA := disjoint_left.mp (Disjoint.mono_right g.asub sep) hxC
    have hxL : x ∉ L := fun h' => hxA (hL h')
    have sizeX : (insert x L).card = k := by rw [card_insert_of_notMem hxL,hcL]
    obtain ⟨D,hD,hd⟩ := exists_subset_card_eq hq
    have ds : Disjoint (insert x L) Q := disjoint_insert_left.mpr
      ⟨nx,Disjoint.mono (Subset.trans hL g.asub) g.flip.psub sep.symm⟩
    have ds' := Disjoint.mono_right hD ds
    have ed (i) (hi : i ∈ insert x L) (j) (hj : j ∈ D) : p.E c i j := by
      rcases mem_insert.mp hi with he|hi
      · subst i; exact (p.rev _ _ _).mpr (allRed _ (hD hj))
      exact p.sym _ (g.flip.opposite (hD hj) (hL hi))
    have q := gridCycle (p.sym _) ds' (sizeX.trans hd.symm) ed (insert_nonempty ..)
    have rg := ringUnion
      (insert_subset (r.sub hxC) (Subset.trans hL (Subset.trans g.asub sdiff_subset)))
      (Subset.trans hD (Subset.trans g.flip.psub r.sub)) ds'
      (by omega : (insert x L).card+D.card=2*k) q
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
    have sub := union_subset (Subset.trans g.flip.psub r.sub) (Subset.trans g.flip.asub sdiff_subset)
    have leaf (i) (hi : i ∈ Q ∪ B) : p.E c u i := (mem_union.mp hi).elim
      (fun h' => p.sym _ (g.flip.opposite h' (hL hu))) (fun h' => red _ (hL hu) _ h')
    have dx : Disjoint (insert x L) (Q ∪ B) := disjoint_union_right.mpr
      ⟨ds,disjoint_insert_left.mpr
        ⟨disjoint_left.mp (Disjoint.mono_right g.flip.asub sep) hxC,
         Disjoint.mono_left hL g.sep⟩⟩
    have hsum := h.budget rg (mem_union_left _ (mem_insert_of_mem hu)) sub leaf subset_union_left dx
    rw [card_union_of_disjoint (Disjoint.mono g.flip.psub g.flip.asub sep)] at hsum
    omega
  obtain ⟨y,hy,ey⟩ := cross
  let F := nbr (p.E c) y (C.erase y)
  have hF : k ≤ F.card := h.sameSide r (g.flip.psub hy)
  have subF : F ⊆ (P.erase x) ∪ (F ∩ Q) := by
    intro i hi
    obtain ⟨hm,e⟩ := mem_nbr.mp hi
    have hix : i ≠ x := by
      intro heq; subst i; exact (p.opp _ _ _).mp ey (p.sym _ e)
    have hiC := (mem_erase.mp hm).2
    rw [← g.rows] at hiC
    rcases mem_union.mp hiC with hiP|hiQ
    · exact mem_union_left _ (mem_erase.mpr ⟨hix,hiP⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,hiQ⟩)
  have nn := (card_le_card subF).trans (card_union_le ..)
  rw [card_erase_of_mem hx] at nn
  have := card_pos.mpr g.np
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < (F ∩ Q).card)
  obtain ⟨hif,hiq⟩ := mem_inter.mp hi
  obtain ⟨hjf,hjq⟩ := mem_inter.mp hj
  obtain ⟨D,hD,hd,hiD,hyD,hjD⟩ := withThree hiq hy hjq hk hq
  have hn : v ∉ D := fun hi => hvQ (hD hi)
  have hs : (insert v D).card = L.card+2 := by rw [card_insert_of_notMem hn]; omega
  have hsub := insert_subset_insert v hD
  have q := wedgeRows (p.sym c) (Disjoint.mono_left hsub hsep) (fun i hi => he _ (hsub hi)) hs
    (mem_insert_of_mem hiD) (mem_insert_of_mem hyD) (mem_insert_of_mem hjD)
    (mem_erase.mp (nbr_sub hif)).1 hij (mem_erase.mp (nbr_sub hjf)).1.symm
    (p.sym c (mem_nbr.mp hif).2) (mem_nbr.mp hjf).2
  have hvD : v ∉ D := fun hi => hvQ (hD hi)
  have hdt := Disjoint.mono_left (insert_subset_insert v hD) hsep
  have hsD := insert_subset (mem_sdiff.mp hvn).1 (Subset.trans hD (Subset.trans g.flip.psub r.sub))
  have hsL := Subset.trans hL (Subset.trans g.asub sdiff_subset)
  have rg := ringUnion hsD hsL hdt
    (by rw [card_insert_of_notMem hvD]; omega : (insert v D).card+L.card=2*k) q
  have hv' : v ∈ insert v D ∪ L := mem_union_left _ (mem_insert_self ..)
  have sub : D ⊆ nbr (p.E (!c)) v ((insert v D ∪ L).erase v) :=
    fun i hi => mem_nbr.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hvD,
      mem_union_left _ (mem_insert_of_mem hi)⟩,p.sym _ (g.flip.p_edge (hD hi) hv)⟩
  exact (h.internal rg hv').not_ge (hd.ge.trans (card_le_card sub))

theorem dual (hx : x ∈ C) : OnLoop (p.E (!c)) S (2*k) x := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  by_contra hn
  have fail (U : Finset V) (hu : U ⊆ C) (hk : U.card = k) (hxu : x ∈ U) :
      ¬ Jackson.Cover (p.E (!c)) U (S \ C) U := by
    intro q
    obtain ⟨T,ht,he,qt⟩ := q.circuit (p.sym _)
    have rg := ringUnion (Subset.trans hu r.sub) (Subset.trans ht sdiff_subset)
      (Disjoint.mono hu ht sdiff_disjoint.symm) (by omega : U.card+T.card=2*k) qt
    exact hn ⟨_,rg.sub,rg.card,rg.circuit,mem_union_left _ hxu⟩
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  have nf (D : Finset V) (hD : D ⊆ C) (hd : D.card = k) (hxD : x ∈ D) T
      (g : Petals (p.E (!c)) D (S \ C) T l) : False := by
    have := g.length
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
    exact hn (h.extraCycle r hD hd hxD g hz).2
  obtain ⟨P,Q,A,B,t,g,hp⟩ := Jackson.threshold sep (by omega) hl (by omega)
    (h.out r) (h.many r) hx fail nf
  have hpnum := g.rowBound (by omega) hl sep hp fail
  exact h.forkAbsurd r g hp hpnum hn

theorem balanced (hx : x ∈ C) (e : Bool) : (nbr (p.E e) x (S.erase x)).card = k+l-1 := by
  have hc := h.degree r hx
  obtain ⟨D,hD,hd,q,hdx⟩ := h.dual r hx
  have hb := h.degree (show RingOn p (!c) S D k from ⟨hD,hd,q⟩) hdx
  have hs := p.split c x (S.erase x)
  rw [card_erase_of_mem (r.sub hx)] at hs
  have := h.size
  have := h.length
  rcases (show e = c ∨ e = !c by cases e <;> cases c <;> decide) with he|he <;>
    rw [he] <;> omega

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Denied
variable (h : Denied p S k l) (r : RingOn p c S C k)
include h r

theorem outerHalf (hz : z ∈ S \ C) (hn : ¬ OnLoop (p.E c) S (2*k) z) :
    k ≤ (nbr (p.E (!c)) z C).card := by
  obtain ⟨f,q⟩ := r.circuit.orient
  have hc := r.card
  have hk := h.length
  have hzC := (mem_sdiff.mp hz).2
  let F := fun i => f (f i)
  have sub : (nbr (p.E c) z C).image F ⊆ nbr (p.E (!c)) z C := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨hi,e⟩ := mem_nbr.mp hi
    refine mem_nbr.mpr ⟨q.step (q.step hi),(p.opp _ _ _).mpr ?_⟩
    intro e'
    have w := q.substitute (by omega) hi hzC (p.sym _ e) e'
    apply hn
    refine ⟨_,insert_subset (mem_sdiff.mp hz).1 (Subset.trans (erase_subset ..) r.sub),?_,
      w,mem_insert_self ..⟩
    rw [card_insert_of_notMem (by simp [hzC]),card_erase_of_mem (q.step hi)]
    omega
  have inj : Set.InjOn F ↑(nbr (p.E c) z C) := by
    intro a ha b hb he
    have ha' := nbr_sub (show a ∈ nbr (p.E c) z C from ha)
    have hb' := nbr_sub (show b ∈ nbr (p.E c) z C from hb)
    exact q.inj ha' hb' (q.inj (q.step ha') (q.step hb') he)
  have hle := card_le_card sub
  rw [card_image_of_injOn inj] at hle
  have := p.split c z C
  omega

theorem coverVertex (hz : z ∈ S \ C) (hn : ¬ OnLoop (p.E c) S (2*k) z) :
    OnLoop (p.E (!c)) S (2*k) z := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  let W := nbr (p.E (!c)) z C
  let Z := S \ C
  have ww : W ⊆ C := nbr_sub
  have hd : Disjoint W Z := Disjoint.mono_left ww sdiff_disjoint.symm
  have hw : k ≤ W.card := h.outerHalf r hz hn
  have touch (a) (ha : a ∈ W) : p.E (!c) a z := p.sym _ (mem_nbr.mp ha).2
  by_contra fail
  have none (D : Finset V) (hD : D ⊆ W) (hdc : D.card = k) :
      ¬ Jackson.Cover (p.E (!c)) D Z D := by
    intro q
    have qa := q.through (p.sym _) (Disjoint.mono_left hD hd) (by omega) hz
      (fun a ha => touch _ (hD ha))
    rw [hdc] at qa
    exact fail (qa.mono (union_subset (Subset.trans hD (Subset.trans ww r.sub)) sdiff_subset))
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < W.card)
  have no (u) (D : Finset V) (hD : D ⊆ W) (he : D.card = k) (_ : u ∈ D) :=
    none D hD he
  have nf (D : Finset V) (hD : D ⊆ W) (he : D.card = k) (hxD : x ∈ D) (T)
      (fg : Petals (p.E (!c)) D Z T l) : False := by
    have hz' : z ∈ T := by
      by_contra hh
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < D.card)
      have hm (i) (hi : i ∈ D) : z ∈ nbr (p.E (!c)) i (Z \ T) :=
        mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hz,hh⟩,touch _ (hD hi)⟩
      exact disjoint_left.mp (fg.apart _ ha _ hb hab) (hm _ ha) (hm _ hb)
    exact fail (h.extraCycle r (Subset.trans hD ww) he hxD fg hz').1
  obtain ⟨P,Q,A,B,t,g,hp⟩ := Jackson.threshold hd (by omega) hl hw (h.out r)
    (fun a ha => h.many r a (ww ha)) hx (no x) nf
  obtain ⟨y,hy⟩ := g.nq
  have hpc := g.rowBound (by omega) hl hd hp (no x)
  have hqc := g.flip.rowBound (by omega) hl hd hy (no y)
  have hzT : z = t := by
    have ha : z ∈ nbr (p.E (!c)) x Z := mem_nbr.mpr ⟨hz,touch _ hx⟩
    have hb : z ∈ nbr (p.E (!c)) y Z := mem_nbr.mpr ⟨hz,touch _ (g.flip.psub hy)⟩
    rw [g.pa _ hp] at ha
    rw [g.qb _ hy] at hb
    by_contra hne
    exact disjoint_left.mp g.sep ((mem_insert.mp ha).resolve_left hne)
      ((mem_insert.mp hb).resolve_left hne)
  have := g.rnum
  have := card_sdiff_add_card_eq_card ww
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (C \ W).card)
  obtain ⟨huC,huW⟩ := mem_sdiff.mp hu
  have huZ : u ∉ Z := fun h' => (mem_sdiff.mp h').2 huC
  have miss : ¬ p.E (!c) u t := by
    rw [← hzT]
    exact fun e => huW (mem_nbr.mpr ⟨huC,p.sym _ e⟩)
  have big : l ≤ (nbr (p.E (!c)) u Z).card := h.many r u huC
  have see (R T : Finset V) (hZ : insert t (R ∪ T) = Z) (hT : T.card+1 = l) :
      ∃ a ∈ R, p.E (!c) u a := by
    by_contra! hnone
    have sub : nbr (p.E (!c)) u Z ⊆ T := by
      intro i hi
      obtain ⟨hiz,ei⟩ := mem_nbr.mp hi
      rw [← hZ] at hiz
      rcases mem_insert.mp hiz with he|hi
      · subst i; exact (miss ei).elim
      exact (mem_union.mp hi).resolve_left (fun h' => hnone i h' ei)
    have := card_le_card sub
    omega
  obtain ⟨a,ha,ea⟩ := see _ _ g.cols g.cb
  obtain ⟨b,hb,eb⟩ := see _ _ g.flip.cols g.ca
  obtain ⟨D,hD,hnum,_,gd⟩ := g.trim hp (by omega : 2 ≤ k-1) (by omega)
  have q := gd.extraRow (p.sym _) (Disjoint.mono_left hD hd) (by omega)
    (fun hh => huW (hD hh)) huZ ha hb ea eb
  rw [show D.card+1=k by omega,← hzT] at q
  exact fail (q.mono (insert_subset (r.sub huC)
    (union_subset (Subset.trans hD (Subset.trans ww r.sub)) sdiff_subset)))

theorem regular (hz : z ∈ S) (e : Bool) : (nbr (p.E e) z (S.erase z)).card = k+l-1 := by
  by_cases hzC : z ∈ C
  · exact h.balanced r hzC e
  have aux (d : Bool) (q : OnLoop (p.E d) S (2*k) z) :
      (nbr (p.E e) z (S.erase z)).card = k+l-1 := by
    obtain ⟨D,hD,hd,q,hzD⟩ := q
    exact h.balanced (show RingOn p d S D k from ⟨hD,hd,q⟩) hzD e
  by_cases hn : OnLoop (p.E c) S (2*k) z
  · exact aux _ hn
  exact aux _ (h.coverVertex r (mem_sdiff.mpr ⟨hz,hzC⟩) hn)

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- A bounded nonempty set of natural numbers contains its maximum. -/
theorem bestBelow (P : ℕ → Prop) (hn : ∃ i, P i) (hb : ∀ i, P i → i ≤ n) :
    ∃ i, P i ∧ ∀ j, P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,hi,fun j hj => (hb j hj).trans (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,hb⟩
    apply ih
    intro i hi
    have := hb _ hi
    have : i ≠ n+1 := fun e => h (e ▸ hi)
    omega

theorem nbr_insert_le (E : V → V → Prop) (a u : V) (U : Finset V) :
    (nbr E a (insert u U)).card ≤ (nbr E a U).card + 1 := by
  have sub : nbr E a (insert u U) ⊆ insert u (nbr E a U) := by
    intro i hi
    obtain ⟨hm,e⟩ := mem_nbr.mp hi
    exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun h' => mem_nbr.mpr ⟨h',e⟩)
  exact (card_le_card sub).trans (card_insert_le ..)

theorem nbr_insert_no (e : ¬ E z x) : nbr E z (insert x U) = nbr E z U := by
  ext i
  simp only [mem_nbr,mem_insert]
  constructor
  · rintro ⟨h|h,ei⟩
    · subst i; exact (e ei).elim
    exact ⟨h,ei⟩
  exact fun h => ⟨Or.inr h.1,h.2⟩

theorem nbr_erase_no (e : ¬ E z x) : nbr E z (U.erase x) = nbr E z U := by
  ext i
  simp only [mem_nbr,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => e (he ▸ h.2),h.1⟩,h.2⟩⟩

theorem Arc.prefixOf (q : Arc E U x y) (hn : 1 ≤ n) (hs : n ≤ U.card) :
    ∃ T ⊆ U, T.card = n ∧ ∃ a ∈ T, Arc E T x a := by
  induction q generalizing n with
  | point =>
    rw [card_singleton] at hs
    exact ⟨_,Subset.refl _,by rw [card_singleton]; omega,_,mem_singleton_self _,.point _⟩
  | @cons a b c s ha e q ih =>
    rw [card_insert_of_notMem ha] at hs
    by_cases h : n = 1
    · exact ⟨{a},singleton_subset_iff.mpr (mem_insert_self ..),by simp [h],a,by simp,.point a⟩
    obtain ⟨T,hT,ht,u,hu,r⟩ := ih (by omega : 1 ≤ n-1) (by omega)
    have haT : a ∉ T := fun h' => ha (hT h')
    exact ⟨insert a T,insert_subset_insert a hT,by rw [card_insert_of_notMem haT]; omega,
      u,mem_insert_of_mem hu,.cons haT e r⟩

/-- Charge a contact of z at an edge's start and a contact of w at its end.
At most one may occur on each directed edge. -/
theorem Arc.edgeCount (q : Arc E U x y)
    (h : ∀ L R a b, U = L ∪ R → Disjoint L R → Arc E L x a → E a b → Arc E R b y →
      E z a → ¬ E w b) :
    (nbr E z (U.erase y)).card + (nbr E w (U.erase x)).card + 1 ≤ U.card := by
  induction q with
  | point => simp [nbr]
  | @cons a b c s ha e q ih =>
    have hfirst := h {a} s a b (by simp) (by simpa using ha) (.point a) e q
    have htail : (nbr E z (s.erase c)).card + (nbr E w (s.erase b)).card + 1 ≤ s.card := by
      apply ih
      intro L R i j hs hd u f v
      have han : a ∉ L ∪ R := hs ▸ ha
      rw [mem_union,not_or] at han
      exact h (insert a L) R i j (by rw [insert_union,hs])
        (disjoint_insert_left.mpr ⟨han.2,hd⟩) (.cons han.1 e u) f v
    have hac := (ne_of_mem_of_not_mem q.last ha).symm
    have heq : (insert a s).erase c = insert a (s.erase c) := by
      ext i
      simp only [mem_erase,mem_insert]
      by_cases hi : i = a
      · subst i; simp [hac]
      tauto
    rw [heq,erase_insert ha,card_insert_of_notMem ha]
    by_cases hza : E z a
    · have hh := nbr_erase_no (U:=s) (hfirst hza)
      rw [hh] at htail
      have := nbr_insert_le E z a (s.erase c)
      omega
    rw [nbr_insert_no hza]
    have hh := nbr_insert_le E w b (s.erase b)
    rw [insert_erase q.first] at hh
    omega

structure Longest (E : V → V → Prop) (B T : Finset V) (x y : V) : Prop where
  sub : T ⊆ B
  run : Arc E T x y
  max : ∀ U ⊆ B, ∀ a b, Arc E U a b → U.card ≤ T.card

theorem longest (E : V → V → Prop) (h : B.Nonempty) :
    ∃ T x y, Longest E B T x y := by
  let F := fun n => ∃ T ⊆ B, T.card = n ∧ ∃ x y, Arc E T x y
  obtain ⟨i,hi⟩ := h
  have hn : ∃ n, F n :=
    ⟨1,{i},singleton_subset_iff.mpr hi,card_singleton _,i,i,.point i⟩
  have bound (n) (hf : F n) : n ≤ B.card := by
    obtain ⟨T,hT,rfl,_⟩ := hf
    exact card_le_card hT
  obtain ⟨n,⟨T,hT,rfl,x,y,q⟩,hmax⟩ := bestBelow F hn bound
  exact ⟨T,x,y,hT,q,fun U hU a b r => hmax _ ⟨U,hU,rfl,a,b,r⟩⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

namespace Longest
variable (q : Longest E B T x y)
include q

theorem pos : 0 < T.card := card_pos.mpr ⟨x,q.run.first⟩
theorem front : x ∈ B := q.sub q.run.first
theorem back : y ∈ B := q.sub q.run.last
theorem reverse (sym : ∀ ⦃a b⦄, E a b → E b a) : Longest E B T y x :=
  ⟨q.sub,q.run.flip sym,q.max⟩

theorem noLonger (hz : z ∈ B \ T) (g : Arc E (insert z T) a b) : False := by
  have := q.max _ (insert_subset (mem_sdiff.mp hz).1 q.sub) a b g
  rw [card_insert_of_notMem (mem_sdiff.mp hz).2] at this
  omega

theorem noTip (hz : z ∈ B \ T) : ¬ E z x :=
  fun e => q.noLonger hz (.cons (mem_sdiff.mp hz).2 e q.run)

theorem confined (sym : ∀ ⦃a b⦄, E a b → E b a) :
    nbr E x B = nbr E x T := by
  refine Subset.antisymm ?_ (nbr_mono q.sub)
  intro z hz
  obtain ⟨h,e⟩ := mem_nbr.mp hz
  exact mem_nbr.mpr ⟨Classical.byContradiction
    (fun hh => q.noTip (mem_sdiff.mpr ⟨h,hh⟩) (sym e)),e⟩

theorem count (sym : ∀ ⦃a b⦄, E a b → E b a) (irr : ∀ a, ¬ E a a) :
    (nbr E x B).card + 1 ≤ T.card := by
  rw [q.confined sym,← nbr_erase_no (irr x)]
  have hn := nbr_bound (E:=E) (a:=x) (s:=T.erase x)
  rw [card_erase_of_mem q.run.first] at hn
  have := q.pos
  omega

theorem half (sym : ∀ ⦃a b⦄, E a b → E b a) (hz : z ∈ B \ T) :
    2 * (nbr E z T).card + 1 ≤ T.card := by
  have step (L R : Finset V) (a b : V) (hs : T = L ∪ R) (hd : Disjoint L R)
      (u : Arc E L x a) (_ : E a b) (v : Arc E R b y) (e : E z a) (f : E z b) : False := by
    have hn := (mem_sdiff.mp hz).2
    rw [hs,mem_union,not_or] at hn
    have r := (u.snoc hn.1 (sym e)).glue v (disjoint_insert_left.mpr ⟨hn.2,hd⟩) f
    rw [insert_union,← hs] at r
    exact q.noLonger hz r
  have hc := q.run.edgeCount step
  rw [nbr_erase_no ((q.reverse sym).noTip hz),nbr_erase_no (q.noTip hz)] at hc
  omega

theorem joint (sym : ∀ ⦃a b⦄, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (hz : z ∈ B \ T) :
    (nbr E z T).card + (nbr E x B).card + 1 ≤ T.card := by
  have step (L R : Finset V) (a b : V) (hs : T = L ∪ R) (hd : Disjoint L R)
      (u : Arc E L x a) (_ : E a b) (v : Arc E R b y) (e : E z a) (f : E x b) : False := by
    have r := (u.flip sym).glue v hd f
    rw [← hs] at r
    exact q.noLonger hz (.cons (mem_sdiff.mp hz).2 e r)
  have hc := q.run.edgeCount step
  rw [nbr_erase_no ((q.reverse sym).noTip hz),nbr_erase_no (irr x),← q.confined sym] at hc
  exact hc

end Longest

/-- What the two neighborhoods of a vertex in a balanced coloring give. -/
structure Sides (E : V → V → Prop) (A B : Finset V) (d : ℕ) : Prop where
  sym : ∀ ⦃a b⦄, E a b → E b a
  irr : ∀ a, ¬ E a a
  sep : Disjoint A B
  sizeA : A.card = d
  sizeB : B.card = d
  degree : ∀ i ∈ B, (nbr E i A).card + (nbr E i B).card = d
  strong : ∃ i ∈ B, 2 ≤ (nbr E i B).card
  avoids : ∀ a ∈ A, ∃ i ∈ B, ¬ E i a

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

theorem getFresh (h : R.card < T.card) : ∃ i ∈ T, i ∉ R := by
  by_contra! hn
  exact h.not_ge (card_le_card (show T ⊆ R from fun i => hn i))

theorem outsideUnion (hd : Disjoint U T) :
    (nbr E a (U ∪ T)).card = (nbr E a U).card + (nbr E a T).card := by
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd)]

theorem outsideParts (hs : U ⊆ B) :
    (nbr E a B).card = (nbr E a U).card + (nbr E a (B \ U)).card := by
  rw [Nat.add_comm ((nbr E a U).card), nbr_parts hs]

theorem nbr_proper (irr : ∀ i, ¬ E i i) (hx : x ∈ U) :
    (nbr E x U).card + 1 ≤ U.card := by
  have hn := nbr_bound (E:=E) (a:=x) (s:=U.erase x)
  rw [nbr_erase_no (irr x),card_erase_of_mem hx] at hn
  have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
  omega

/-- An internal path is ready if it has two distinct outside neighbors
for its ends and will close at the prescribed length. -/
def Ready (E : V → V → Prop) (A B : Finset V) (k : ℕ) : Prop :=
  ∃ U ⊆ B, ∃ J ⊆ A, U.card + J.card + 3 = 2*k ∧ J.card + 3 ≤ k ∧
  ∃ x y, Arc E (U ∪ J) x y ∧
  ∃ a ∈ A \ J, ∃ b ∈ A \ J, a ≠ b ∧ E x a ∧ E y b

theorem completePath (h : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j)
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) : Arc E U x y := by
  have sub := insert_subset hx (singleton_subset_iff.mpr hy)
  suffices aux : ∀ T ⊆ U, {x,y} ⊆ T → Arc E T x y by
    exact aux U (Subset.refl _) sub
  intro T ht hxy
  suffices go : ∀ n, ∀ S ⊆ U, S.card ≤ n → ∀ a ∈ S, y ∈ S → a ≠ y → Arc E S a y by
    exact go T.card T ht le_rfl x (hxy (mem_insert_self ..)) (hxy (by simp)) hne
  intro n
  induction n with
  | zero =>
    intro S _ hs a ha
    have := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    omega
  | succ n ih =>
    intro S hs hc a ha hy' hay
    have hb := card_erase_of_mem ha
    have hc' : (S.erase a).card ≤ n := by omega
    have hm : y ∈ S.erase a := mem_erase.mpr ⟨hay.symm,hy'⟩
    rw [← insert_erase ha]
    by_cases hh : 1 < (S.erase a).card
    · obtain ⟨b,hb',hby⟩ := pick_different hh y
      have e := h a (hs ha) b (hs (mem_erase.mp hb').2) (mem_erase.mp hb').1.symm
      exact .cons (by simp) e
        (ih _ (Subset.trans (erase_subset ..) hs) hc' b hb' hm hby)
    have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega)
    rw [← heq]
    exact .cons (by simp [hay]) (h a (hs ha) y hy hay) (.point _)

namespace Sides
variable (s : Sides E A B d)
include s

theorem outer (hi : x ∈ B) : 1 ≤ (nbr E x A).card := by
  have := nbr_proper s.irr hi
  have := s.degree _ hi
  have := s.sizeB
  omega

theorem together (hi : x ∈ B) (hj : y ∈ B) :
    d ≤ (nbr E x B).card + (nbr E y B).card + (nbr E x A ∩ nbr E y A).card := by
  have := union_lower (s:=nbr E x A) (t:=nbr E y A) (w:=A) nbr_sub nbr_sub
  have := s.sizeA
  have := s.degree _ hi
  have := s.degree _ hj
  omega

theorem universal (hi : x ∈ B) (hx : (nbr E x A).card ≤ 1)
    (hy : y ∈ B) (hne : x ≠ y) : E x y := by
  have hh : nbr E x B = B.erase x := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ha,e⟩ := mem_nbr.mp ha
      exact mem_erase.mpr ⟨fun h => s.irr x (h ▸ e),ha⟩
    rw [card_erase_of_mem hi,s.sizeB]
    have := s.degree _ hi
    omega
  exact (mem_nbr.mp (show y ∈ nbr E x B by rw [hh]; exact mem_erase.mpr ⟨hne.symm,hy⟩)).2

theorem slice (hk : 3 ≤ k) (ht : T ⊆ B) (q : Arc E T x y) (hn : 2*k ≤ T.card+3)
    (hx : 1 < (nbr E x A).card) : Ready E A B k := by
  obtain ⟨U,hU,hc,b,hb,r⟩ := q.prefixOf (by omega : 1 ≤ 2*k-3) (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (s.outer (ht (hU hb)))
  obtain ⟨u,hu,huv⟩ := pick_different hx v
  exact ⟨U,Subset.trans hU ht,∅,empty_subset _,by rw [card_empty]; omega,by simp; omega,
    x,b,by rw [union_empty]; exact r,u,by simpa using nbr_sub hu,
    v,by simpa using nbr_sub hv,huv,(mem_nbr.mp hu).2,(mem_nbr.mp hv).2⟩

theorem cliqueCase (hk : 3 ≤ k) (hd : 2*k ≤ d+1)
    (hall : ∀ i ∈ B, (nbr E i A).card ≤ 1) : Ready E A B k := by
  have := s.sizeB
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨a,ha⟩ := card_pos.mp (s.outer hx)
  obtain ⟨y,hy,hey⟩ := s.avoids _ (nbr_sub ha)
  obtain ⟨b,hb⟩ := card_pos.mp (s.outer hy)
  have hxy : x ≠ y := fun he => hey (he ▸ (mem_nbr.mp ha).2)
  have hab : a ≠ b := fun he => hey (he.symm ▸ (mem_nbr.mp hb).2)
  obtain ⟨D,hD,hs,hd⟩ := exists_subsuperset_card_eq (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair hxy]; omega : ({x,y} : Finset V).card ≤ 2*k-3) (by omega)
  have r := completePath
    (fun i hi j hj e => s.universal (hs hi) (hall i (hs hi)) (hs hj) e)
    (hD (mem_insert_self ..)) (hD (by simp)) hxy
  exact ⟨D,hs,∅,empty_subset _,by rw [card_empty]; omega,by simp; omega,
    x,y,by rw [union_empty]; exact r,a,by simpa using nbr_sub ha,
    b,by simpa using nbr_sub hb,hab,(mem_nbr.mp ha).2,(mem_nbr.mp hb).2⟩

theorem longCase (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (q : Longest E B T x y)
    (hc : 2*k ≤ T.card+3) : Ready E A B k := by
  by_cases hx : 1 < (nbr E x A).card
  · exact s.slice hk q.sub q.run hc hx
  by_cases hy : 1 < (nbr E y A).card
  · exact s.slice hk q.sub (q.run.flip s.sym) hc hy
  have heq : T = B := by
    apply eq_of_subset_of_card_le q.sub
    have := q.count s.sym s.irr
    have := s.degree _ q.front
    have := s.sizeB
    omega
  subst T
  have hne : y ≠ x := by
    intro h
    subst y
    have := q.run.card_one
    omega
  have cyc : Circuit E B := ⟨x,y,q.run,s.universal q.back (by omega) q.front hne⟩
  obtain ⟨f,p⟩ := cyc.orient
  by_cases h : ∃ a ∈ B, 1 < (nbr E a A).card
  · obtain ⟨a,ha,ha'⟩ := h
    obtain ⟨b,r,_⟩ := p.fromOrigin ha
    exact s.slice hk (Subset.refl B) r hc ha'
  exact s.cliqueCase hk hd (fun i hi => Nat.le_of_not_gt (fun he => h ⟨i,hi,he⟩))

end Sides
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- A greedy prefix of m paths, with their connectors still free to be
chosen. The first edge x,w remains fixed to allow a one-vertex trim. -/
structure Chain (E : V → V → Prop) (A B U : Finset V) (d m : ℕ) (x w y : V) : Prop where
  sub : U ⊆ B
  pos : 1 ≤ m
  many : m+1 ≤ U.card
  extra : m+2 ≤ U.card
  start : x ∈ U
  next : w ∈ U
  last : y ∈ U
  first : E x w
  small : (nbr E x B).card + 1 ≤ U.card
  half : ∀ z ∈ B \ U, 2 * (nbr E z U).card + m ≤ U.card
  pair : ∀ z ∈ B \ U, (nbr E z U).card + (nbr E y B).card + m ≤ U.card
  link : ∀ R : Finset V, R.card + U.card ≤ d+1 →
    ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (U.erase x ∪ J) w y

namespace Sides
variable (s : Sides E A B d)
include s

theorem initial (q : Longest E B U x y) : ∃ w, Chain E A B U d 1 x w y := by
  obtain ⟨i,hi,hcount⟩ := s.strong
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcount
  obtain ⟨ha,eia⟩ := mem_nbr.mp ha
  obtain ⟨hb,eib⟩ := mem_nbr.mp hb
  have hai : a ≠ i := by intro h; subst a; exact s.irr _ eia
  have hib : i ≠ b := by intro h; subst b; exact s.irr _ eib
  have path : Arc E {a,i,b} a b := .cons (by simp [hai,hab]) (s.sym eia)
    (.cons (by simp [hib]) eib (.point b))
  have big := q.max _ (insert_subset ha (insert_subset hi (singleton_subset_iff.mpr hb))) a b path
  rw [show ({a,i,b} : Finset V).card = 3 by simp [hai,hab,hib]] at big
  have hh := q.count s.sym s.irr
  have hne : x ≠ y := by
    intro he
    subst y
    have := q.run.card_one
    omega
  obtain ⟨L,w,he,hx,e,r⟩ := q.run.uncons hne
  have hw : w ∈ U := by rw [he]; exact mem_insert_of_mem r.first
  refine ⟨w,q.sub,le_rfl,by omega,by omega,q.run.first,hw,q.run.last,e,hh,
    fun _ hz => q.half s.sym hz,
    fun _ hz => (q.reverse s.sym).joint s.sym s.irr hz,?_⟩
  intro R _
  exact ⟨∅,empty_subset _,by simp,by rw [he,erase_insert hx,union_empty]; exact r⟩

end Sides

namespace Chain
variable (g : Chain E A B U d m x w y)
include g

theorem firstB : x ∈ B := g.sub g.start
theorem nextB : w ∈ B := g.sub g.next
theorem lastB : y ∈ B := g.sub g.last

theorem run (s : Sides E A B d) (hR : R.card + U.card ≤ d+1) :
    ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (U ∪ J) x y := by
  obtain ⟨J,hJ,hj,r⟩ := g.link R hR
  have hn : x ∉ J := fun hi => disjoint_right.mp s.sep g.firstB (mem_sdiff.mp (hJ hi)).1
  have q := Arc.cons (show x ∉ U.erase x ∪ J by simp [hn]) g.first r
  rw [← insert_union,insert_erase g.start] at q
  exact ⟨J,hJ,hj,q⟩

theorem nextDisjoint (q : Longest E (B \ U) T a b) : Disjoint U T :=
  Disjoint.mono_right q.sub sdiff_disjoint.symm

variable (s : Sides E A B d) (q : Longest E (B \ U) T a b)
include s q

theorem contacts : d + m + 1 ≤
    (nbr E y A ∩ nbr E a A).card + U.card + T.card := by
  have := s.together g.lastB (mem_sdiff.mp q.front).1
  have := g.pair _ q.front
  have := q.count s.sym s.irr
  have := outsideParts (E:=E) (a:=a) g.sub
  omega

theorem futureCount : d + m + 2 ≤ (nbr E a A).card + U.card + T.card := by
  have := s.degree _ (mem_sdiff.mp q.front).1
  have := g.half _ q.front
  have := g.many
  have := q.count s.sym s.irr
  have := outsideParts (E:=E) (a:=a) g.sub
  omega

theorem linkNext (hR : R.card + (U ∪ T).card ≤ d+1) :
    ∃ L ⊆ A \ R, L.card + 1 = m+1 ∧ Arc E ((U ∪ T).erase x ∪ L) w b := by
  have hdt := g.nextDisjoint q
  rw [card_union_of_disjoint hdt] at hR
  have := g.contacts s q
  have := g.pos
  have := q.pos
  obtain ⟨u,hu,huR⟩ := getFresh (by omega :
    R.card < (nbr E y A ∩ nbr E a A).card)
  obtain ⟨hyu,hau⟩ := mem_inter.mp hu
  have huA := nbr_sub hyu
  have := card_insert_le u R
  obtain ⟨J,hJ,hj,r⟩ := g.link (insert u R) (by omega)
  have hja := Subset.trans hJ sdiff_subset
  have huJ : u ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (mem_insert_self ..)
  have huB := disjoint_left.mp s.sep huA
  have huU : u ∉ U := fun h' => huB (g.sub h')
  have htb := Subset.trans q.sub sdiff_subset
  have xt := disjoint_left.mp hdt g.start
  have ht : Disjoint (insert u (U.erase x ∪ J)) T := by
    rw [disjoint_insert_left,disjoint_union_left]
    exact ⟨fun h' => huB (htb h'),Disjoint.mono_left (erase_subset ..) hdt,
      Disjoint.mono hja htb s.sep⟩
  have e := r.snoc (show u ∉ U.erase x ∪ J by simp [huU,huJ]) (mem_nbr.mp hyu).2
  have f := e.glue q.run ht (s.sym (mem_nbr.mp hau).2)
  refine ⟨insert u J,?_,by rw [card_insert_of_notMem huJ,hj],?_⟩
  · intro i hi
    rcases mem_insert.mp hi with he|hi
    · subst i; exact mem_sdiff.mpr ⟨huA,huR⟩
    exact mem_sdiff.mpr ⟨hja hi,fun h' => (mem_sdiff.mp (hJ hi)).2 (mem_insert_of_mem h')⟩
  have eq : insert u (U.erase x ∪ J) ∪ T = (U ∪ T).erase x ∪ insert u J := by
    ext i
    simp only [mem_union,mem_insert,mem_erase]
    by_cases hix : i = x
    · subst i; simp [xt,or_comm]
    tauto
  rwa [eq] at f

theorem extend : Chain E A B (U ∪ T) d (m+1) x w b := by
  have hdt := g.nextDisjoint q
  have hc := card_union_of_disjoint hdt
  have := g.extra
  have := q.pos
  have := g.small
  refine ⟨union_subset g.sub (Subset.trans q.sub sdiff_subset),by omega,by omega,
    by omega,mem_union_left _ g.start,mem_union_left _ g.next,mem_union_right _ q.run.last,
    g.first,by omega,?_,?_,fun _ hR => g.linkNext s q hR⟩
  · intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    rw [mem_union,not_or] at hn
    have hzu := mem_sdiff.mpr ⟨hz,hn.1⟩
    have := g.half _ hzu
    have := q.half s.sym (mem_sdiff.mpr ⟨hzu,hn.2⟩)
    rw [outsideUnion hdt]
    omega
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  rw [mem_union,not_or] at hn
  have hzu := mem_sdiff.mpr ⟨hz,hn.1⟩
  have := g.half _ hzu
  have := g.half _ q.back
  have := (q.reverse s.sym).joint s.sym s.irr (mem_sdiff.mpr ⟨hzu,hn.2⟩)
  rw [outsideUnion hdt,outsideParts (a:=b) g.sub]
  omega

end Chain
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

theorem reserveThree (hu : U.Nonempty) (hv : 2 ≤ T.card) (hw : 3 ≤ W.card) :
    ∃ i ∈ U, ∃ j ∈ T, ∃ r ∈ W, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj,hji⟩ := pick_different hv i
  obtain ⟨r,hr,hn⟩ := getFresh (show ({i,j} : Finset V).card < W.card from
    card_le_two.trans_lt hw)
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨i,hi,j,hj,r,hr,hji.symm,Ne.symm hn.1,Ne.symm hn.2⟩

theorem orderThree (hu : U.Nonempty) (hv : 2 ≤ T.card) (hw : W.Nonempty)
    (hl : 3 ≤ U.card ∨ 3 ≤ W.card) :
    ∃ i ∈ U, ∃ j ∈ T, ∃ r ∈ W, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  rcases hl with hl|hl
  · obtain ⟨r,hr,j,hj,i,hi,hrj,hri,hji⟩ := reserveThree hw hv hl
    exact ⟨i,hi,j,hj,r,hr,hji.symm,hri.symm,hrj.symm⟩
  exact reserveThree hu hv hl

namespace Chain
variable (g : Chain E A B U d m x w y) (s : Sides E A B d)
    (q : Longest E (B \ U) T a b)
include g s q

/-- Reserve the two exterior neighbors and the last connector. Only
then choose the remaining connectors within the earlier prefix. -/
theorem solve (hd : 2*k ≤ d+1) (hm : m+3 ≤ k) (hu : U.card+m+3 ≤ 2*k)
    (hp : P ⊆ U) (hr : D ⊆ T) (hsize : P.card + D.card + m + 3 = 2*k)
    (hi : u ∈ B) (tail : Arc E D a v)
    (rich : 3 ≤ (nbr E u A).card ∨ 3 ≤ (nbr E v A).card)
    (go : ∀ R : Finset V, R.card + U.card ≤ d+1 →
      ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (P ∪ J) u y) : Ready E A B k := by
  have htb := Subset.trans q.sub sdiff_subset
  have hdb := Subset.trans hr htb
  have hpb := Subset.trans hp g.sub
  have hdt := g.nextDisjoint q
  have hut := card_le_card (union_subset g.sub htb)
  rw [card_union_of_disjoint hdt,s.sizeB] at hut
  have := g.pos
  have := g.contacts s q
  obtain ⟨i,hi',j,hj',r,hr',hij,hir,hjr⟩ := orderThree (card_pos.mp (s.outer hi))
    (by omega : 2 ≤ (nbr E y A ∩ nbr E a A).card)
    (card_pos.mp (s.outer (hdb tail.last))) rich
  obtain ⟨hiA,eui⟩ := mem_nbr.mp hi'
  obtain ⟨hrA,evr⟩ := mem_nbr.mp hr'
  obtain ⟨hyj,haj⟩ := mem_inter.mp hj'
  obtain ⟨hjA,eyj⟩ := mem_nbr.mp hyj
  have h3 : ({i,j,r} : Finset V).card = 3 := by simp [hij,hir,hjr]
  obtain ⟨J,hJ,hc,p⟩ := go {i,j,r} (by omega)
  have hJa := Subset.trans hJ sdiff_subset
  have hiJ : i ∉ J := fun hi => (mem_sdiff.mp (hJ hi)).2 (by simp)
  have hjJ : j ∉ J := fun hj => (mem_sdiff.mp (hJ hj)).2 (by simp)
  have hrJ : r ∉ J := fun hr => (mem_sdiff.mp (hJ hr)).2 (by simp)
  have hjB := disjoint_left.mp s.sep hjA
  have hjp : j ∉ P ∪ J := fun h' => (mem_union.mp h').elim (fun hh => hjB (hpb hh)) hjJ
  have hpd := Disjoint.mono hp hr hdt
  have hsep := disjoint_insert_left.mpr ⟨show j ∉ D from fun h' => hjB (hdb h'),
    disjoint_union_left.mpr ⟨hpd,Disjoint.mono hJa hdb s.sep⟩⟩
  have path := (p.snoc hjp eyj).glue tail hsep (s.sym (mem_nbr.mp haj).2)
  have eq : insert j (P ∪ J) ∪ D = P ∪ D ∪ insert j J := by
    ext z
    simp only [mem_union,mem_insert]
    tauto
  rw [eq] at path
  refine ⟨P ∪ D,union_subset hpb hdb,insert j J,insert_subset hjA hJa,?_,?_,u,v,path,
    i,mem_sdiff.mpr ⟨hiA,?_⟩,r,mem_sdiff.mpr ⟨hrA,?_⟩,hir,eui,evr⟩
  · rw [card_union_of_disjoint hpd,card_insert_of_notMem hjJ]
    omega
  · rw [card_insert_of_notMem hjJ]
    omega
  · simp [hij,hiJ]
  simp [Ne.symm hjr,hrJ]

theorem finish (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (hu : U.card+m+3 ≤ 2*k)
    (hs : 2*k ≤ U.card+m+T.card+3) : Ready E A B k := by
  have hsmall := g.many
  have hpos := g.pos
  have := g.extra
  have hm : m+3 ≤ k := by omega
  by_cases h : U.card+m+3 = 2*k
  · have hc := card_le_card (union_subset g.sub (Subset.trans q.sub sdiff_subset))
    rw [card_union_of_disjoint (g.nextDisjoint q),s.sizeB] at hc
    have := g.futureCount s q
    have hnum : (U.erase x).card + ({a} : Finset V).card + m + 3 = 2*k := by
      rw [card_erase_of_mem g.start,card_singleton]
      omega
    exact g.solve s q hd hm hu (erase_subset x U) (singleton_subset_iff.mpr q.run.first)
      hnum g.nextB (.point a) (Or.inr (by omega)) g.link
  obtain ⟨D,hD,hc,v,_,r⟩ := q.run.prefixOf
    (by omega : 1 ≤ 2*k-(U.card+m+3)) (by omega)
  have := g.small
  have := s.degree _ g.firstB
  exact g.solve s q hd hm hu (Subset.refl U) hD (by omega) g.firstB r
    (Or.inl (by omega)) (fun _ hR => g.run s hR)

end Chain

theorem Sides.ready (s : Sides E A B d) (hk : 3 ≤ k) (hd : 2*k ≤ d+1) : Ready E A B k := by
  have hb := s.sizeB
  obtain ⟨U,x,y,q⟩ := longest E (card_pos.mp (by omega : 0 < B.card))
  by_cases hlong : 2*k ≤ U.card + 3
  · exact s.longCase hk hd q hlong
  obtain ⟨w,g⟩ := s.initial q
  let F := fun n => ∃ H m a b c, Chain E A B H d m a b c ∧
    H.card + m = n ∧ n+3 ≤ 2*k
  have hn : ∃ n, F n := ⟨U.card+1,U,1,x,w,y,g,rfl,by omega⟩
  have bound (n) (h : F n) : n ≤ 2*k := by
    obtain ⟨_,_,_,_,_,_,_,h'⟩ := h
    omega
  obtain ⟨n,⟨H,m,u,v,z,r,he,hs⟩,hmax⟩ := bestBelow F hn bound
  have hc := card_sdiff_add_card_eq_card r.sub
  obtain ⟨T,a,b,r'⟩ := longest E (card_pos.mp (by omega : 0 < (B \ H).card))
  apply r.finish s r' hk hd (by omega)
  by_contra! h
  have sz := card_union_of_disjoint (r.nextDisjoint r')
  have rise := r.extend s r'
  have := hmax _ ⟨H ∪ T,m+1,u,v,b,rise,rfl,by omega⟩
  omega

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- Close the path through the center. Fewer than k vertices of its
neighbor set have been used. -/
theorem Ready.close (q : Ready E A B k) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hd : Disjoint A B) (hx : x ∉ A) (hy : x ∉ B) (he : ∀ a ∈ A, E x a) :
    ∃ U ⊆ B, ∃ J ⊆ A, U.card + J.card + 1 = 2*k ∧ J.card + 1 ≤ k ∧
      Circuit E (insert x (U ∪ J)) := by
  obtain ⟨U,hU,J,hJ,hc,hj,u,v,r,a,ha,b,hb,hab,eua,evb⟩ := q
  obtain ⟨ha,haJ⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hbJ⟩ := mem_sdiff.mp hb
  have haU := disjoint_left.mp (Disjoint.mono_right hU hd) ha
  have hbU := disjoint_left.mp (Disjoint.mono_right hU hd) hb
  have hsub := insert_subset ha (insert_subset hb hJ)
  have hnx : x ∉ U ∪ insert a (insert b J) :=
    fun hi => (mem_union.mp hi).elim (fun hh => hy (hU hh)) (fun hh => hx (hsub hh))
  have hnum : (insert a (insert b J)).card = J.card+2 := by
    rw [card_insert_of_notMem (by simp [hab,haJ]),card_insert_of_notMem hbJ]
  refine ⟨U,hU,insert a (insert b J),hsub,by omega,by omega,?_⟩
  rw [union_insert,union_insert] at hnx ⊢
  exact ⟨x,b,.cons hnx (he _ ha) (.cons (by simp [hab,haU,haJ]) (sym eua)
    (r.snoc (by simp [hbU,hbJ]) evb)),sym (he _ hb)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {d : ℕ}

def Adj (p : Paint V) (c : Bool) (i j : V) : Prop := i ≠ j ∧ p.E c i j
def Balanced (p : Paint V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ i ∈ S, ∀ e, (nbr (p.E e) i (S.erase i)).card = d

omit [DecidableEq V] in
theorem adjSym (p : Paint V) (c : Bool) ⦃i j : V⦄ (h : Adj p c i j) : Adj p c j i :=
  ⟨h.1.symm,p.sym _ h.2⟩

omit [DecidableEq V] in
theorem adjIrr (p : Paint V) (c : Bool) (i : V) : ¬ Adj p c i i := fun h => h.1 rfl

theorem adjNbr : nbr (Adj p c) x S = nbr (p.E c) x (S.erase x) := by
  ext i
  simp only [mem_nbr,mem_erase,Adj,ne_comm (a:=x)]
  tauto

theorem adjSides (p : Paint V) (c : Bool) (x : V) (S : Finset V) :
    nbr (Adj p c) x S ∪ nbr (Adj p (!c)) x S = S.erase x ∧
    Disjoint (nbr (Adj p c) x S) (nbr (Adj p (!c)) x S) := by
  rw [adjNbr,adjNbr,disjoint_left]
  constructor
  · ext i
    simp only [mem_union,mem_nbr,p.opp]
    tauto
  intro i hi hj
  exact (p.opp c _ _).mp (mem_nbr.mp hj).2 (mem_nbr.mp hi).2

namespace Balanced
variable (h : Balanced p S d) (hx : x ∈ S)
include h

theorem size (hy : y ∈ S) (c : Bool) : (nbr (Adj p c) y S).card = d := by
  rw [adjNbr,h _ hy c]

theorem equal (c : Bool) (hi : y ∈ nbr (Adj p (!c)) x S) :
    (nbr (Adj p c) y (nbr (Adj p c) x S)).card +
      (nbr (Adj p c) y (nbr (Adj p (!c)) x S)).card = d := by
  obtain ⟨hys,e⟩ := mem_nbr.mp hi
  have hn : ¬ Adj p c y x := fun e' => (p.opp _ _ _).mp e.2 (p.sym _ e'.2)
  obtain ⟨he,hd⟩ := adjSides p c x S
  rw [← outsideUnion hd,he,nbr_erase_no hn,h.size hys c]

include hx
theorem chooseColor (hd : 3 ≤ d) : ∃ e, ∃ i ∈ nbr (Adj p (!e)) x S,
    2 ≤ (nbr (Adj p e) i (nbr (Adj p (!e)) x S)).card := by
  let A := nbr (Adj p false) x S
  let B := nbr (Adj p true) x S
  have ca : A.card = d := h.size hx _
  have cb : B.card = d := h.size hx _
  by_cases h0 : ∃ i ∈ B, 2 ≤ (nbr (Adj p false) i B).card
  · exact ⟨false,h0⟩
  have enough (i) (hi : i ∈ B) : d ≤ (nbr (Adj p false) i A).card+1 := by
    have := h.equal false hi
    change (nbr (Adj p false) i A).card + (nbr (Adj p false) i B).card = d at this
    have : (nbr (Adj p false) i B).card < 2 :=
      Nat.lt_of_not_ge (fun hh => h0 ⟨i,hi,hh⟩)
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < B.card)
  have := enough _ hi
  have := enough _ hj
  have := union_lower (s:=nbr (Adj p false) i A) (t:=nbr (Adj p false) j A) (w:=A)
    nbr_sub nbr_sub
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nbr (Adj p false) i A ∩ nbr (Adj p false) j A).card)
  obtain ⟨hai,haj⟩ := mem_inter.mp ha
  have haA := nbr_sub hai
  have sub : nbr (Adj p true) a B ⊆ B \ {i,j} := by
    intro u hu
    obtain ⟨hu,eu⟩ := mem_nbr.mp hu
    refine mem_sdiff.mpr ⟨hu,?_⟩
    have hn := (p.opp false u a).mp (p.sym true eu.2)
    intro h'
    rcases mem_insert.mp h' with h'|h'
    · subst u; exact hn (mem_nbr.mp hai).2.2
    have he := mem_singleton.mp h'
    subst u; exact hn (mem_nbr.mp haj).2.2
  refine ⟨true,a,haA,?_⟩
  have eq : (nbr (Adj p true) a B).card + (nbr (Adj p true) a A).card = d :=
    h.equal true haA
  have hc := card_sdiff_add_card_eq_card (insert_subset hi (singleton_subset_iff.mpr hj))
  rw [card_pair hij] at hc
  have := card_le_card sub
  change 2 ≤ (nbr (Adj p true) a A).card
  omega

theorem sides (hd : 3 ≤ d) : ∃ e, Sides (Adj p e) (nbr (Adj p e) x S) (nbr (Adj p (!e)) x S) d := by
  obtain ⟨e,he⟩ := h.chooseColor hx hd
  refine ⟨e,adjSym p e,adjIrr p e,(adjSides p e x S).2,h.size hx _,h.size hx _,
    fun i hi => h.equal e hi,he,?_⟩
  intro a ha
  by_contra! hn
  have sub : insert x (nbr (Adj p (!e)) x S) ⊆ nbr (Adj p e) a S := by
    apply insert_subset (mem_nbr.mpr ⟨hx,adjSym p e (mem_nbr.mp ha).2⟩)
    exact fun i hi => mem_nbr.mpr ⟨nbr_sub hi,adjSym p e (hn i hi)⟩
  have hh := card_le_card sub
  have hnn : x ∉ nbr (Adj p (!e)) x S := fun hh => adjIrr p _ x (mem_nbr.mp hh).2
  rw [card_insert_of_notMem hnn,h.size hx _,h.size (nbr_sub ha) _] at hh
  omega

theorem found (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (hl : d+1 = k+l) : Found p S k l := by
  obtain ⟨e,s⟩ := h.sides hx (by omega)
  let A := nbr (Adj p e) x S
  let B := nbr (Adj p (!e)) x S
  have hxa : x ∉ A := fun hh => adjIrr p _ _ (mem_nbr.mp hh).2
  have hxb : x ∉ B := fun hh => adjIrr p _ _ (mem_nbr.mp hh).2
  obtain ⟨U,hU,J,hJ,hc,hj,q⟩ := (s.ready hk hd).close s.sym s.sep hxa hxb
    (fun _ hi => (mem_nbr.mp hi).2)
  have hnu : x ∉ U := fun hi => hxb (hU hi)
  have hnj : x ∉ J := fun hi => hxa (hJ hi)
  have hsep := Disjoint.mono hU hJ s.sep.symm
  have hs := insert_subset hx (union_subset (Subset.trans hU nbr_sub) (Subset.trans hJ nbr_sub))
  refine ⟨e,_,hs,?_,q.weaken (fun _ _ _ _ he => he.2),x,mem_insert_self ..,?_⟩
  · rw [card_insert_of_notMem (by simp [hnu,hnj]),card_union_of_disjoint hsep,hc]
  have sub : A \ J ⊆ nbr (p.E e) x (S \ insert x (U ∪ J)) := by
    intro i hi
    obtain ⟨hi,hiJ⟩ := mem_sdiff.mp hi
    obtain ⟨hiS,he⟩ := mem_nbr.mp hi
    have hiU : i ∉ U := fun hm => disjoint_left.mp s.sep hi (hU hm)
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hiS,by simp [he.1.symm,hiU,hiJ]⟩,he.2⟩
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff_of_subset hJ,s.sizeA]
  omega

end Balanced
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem Denied.absurd (h : Denied p S k l) : False := by
  have hk := h.length
  have hl := h.large
  have hn := h.size
  obtain ⟨c,C,hs,hc,q⟩ := even_cycle (S:=S) p (r:=k) (by omega) (by omega)
  have g : RingOn p c S C k := ⟨hs,hc,q⟩
  have hb : Balanced p S (k+l-1) := fun _ hz e => h.regular g hz e
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  exact h.bad (hb.found hx hk (by omega) (by omega))

theorem large_upper (p : Paint V) (hk : 3 ≤ k) (hl : k ≤ l) (hs : S.card + 1 = 2*k+2*l) :
    Found p S k l :=
  Classical.byContradiction (fun hn => Denied.absurd (⟨hk,hl,hs,hn⟩ : Denied p S k l))

end Pendant

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- In the one-extra-column case a single row of strictly larger degree
excludes the sole obstruction in the range with fewer rows than the degree. -/
theorem strictCycle (h : Disjoint X Y) (h2 : 2 ≤ X.card) (hk : X.card < l)
    (hy : Y.card < l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hs : l < (nbr E x Y).card) :
    Jackson.Cover E X Y X := by
  by_cases h' : Y.card + 2 ≤ l+l
  · exact Jackson.cover h (Subset.refl X) h2 hk.le h' hd
  by_contra hn
  have same (y) (hyX : y ∈ X) : nbr E x Y = nbr E y Y := by
    by_contra hne
    have hle := Jackson.bad_pair h hk (by omega) hd hn hx hyX hne
    have := union_lower (s:=nbr E x Y) (t:=nbr E y Y) (w:=Y) nbr_sub nbr_sub
    have := hd _ hyX
    omega
  apply hn
  apply Jackson.identical h h2 hk.le hd
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((same _ ha).symm.trans (same _ hb))

def Merged (E : V → V → Prop) (u v i j : V) : Prop :=
  E i j ∧ (i = u → E v j)

/-- Identify the two desired end rows, tracing only their common edges.
Cutting the covering cycle at that row yields the prescribed ends. -/
theorem splitRow (sym : ∀ ⦃a b⦄, E a b → E b a)
    (h : Disjoint X Y) (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hx : 3 ≤ X.card) (hl : X.card ≤ l) (hy : Y.card < l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hs : l < (nbr E u Y ∩ nbr E v Y).card) :
    ∃ T ⊆ Y, T.card+1 = X.card ∧ Arc E (X ∪ T) u v := by
  let W := X.erase v
  let M := Merged E u v
  have hw : W ⊆ X := erase_subset ..
  have hwu : u ∈ W := mem_erase.mpr ⟨huv,hu⟩
  have he : W.card = X.card - 1 := card_erase_of_mem hv
  have eq : nbr M u Y = nbr E u Y ∩ nbr E v Y := by
    ext i
    simp only [M,Merged,mem_nbr,mem_inter]
    tauto
  have deg (a) (ha : a ∈ W) : l ≤ (nbr M a Y).card := by
    by_cases h' : a = u
    · rw [h',eq]; exact hs.le
    have eq' : nbr M a Y = nbr E a Y := by
      ext z
      simp [M,Merged,h']
    rw [eq']
    exact hd _ (hw ha)
  obtain ⟨T,hT,hc,q⟩ := strictCycle (Disjoint.mono_left hw h) (by omega)
    (by omega : W.card < l) hy deg hwu (by rwa [eq])
  obtain ⟨f,r⟩ := q.orient
  have hu' := mem_union_left T hwu
  obtain ⟨a,ha,hfa⟩ := r.prev hu'
  have e₁ : E u (f u) := by
    rcases r.edge _ hu' with ⟨_,_,e⟩|⟨_,he',_⟩
    · exact e.1
    exact (disjoint_left.mp h hu he').elim
  have e₂ : E a v := by
    have h' := r.edge _ ha
    rw [hfa] at h'
    rcases h' with ⟨_,he',_⟩|⟨_,_,e⟩
    · exact (disjoint_left.mp h hu he').elim
    exact sym (e.2 rfl)
  have hsize : 1 < (W ∪ T).card :=
    lt_of_lt_of_le (by omega : 1 < W.card) (card_le_card subset_union_left)
  have rr := r.skip hsize ha
  rw [hfa] at rr
  have tail := rr.weaken (F:=E) (fun _ _ _ _ e => e.elim
    (fun e => e.2.2.1) (fun e => sym e.2.2.1))
  have path := Arc.cons (notMem_erase u _) e₁ tail
  rw [insert_erase hu'] at path
  have nv : v ∉ W ∪ T := by
    intro hm
    exact disjoint_left.mp h hv (hT ((mem_union.mp hm).resolve_left (notMem_erase v X)))
  have full := path.snoc nv e₂
  rw [← insert_union,show insert v W = X from insert_erase hv] at full
  exact ⟨T,hT,by omega,full⟩

end Pendant.Star
namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- A path with the two leaf quotas at its ends. The third inequality
accounts for the possibility of common neighbors. -/
def Linked (p : Paint V) (S : Finset V) (n m k : ℕ) : Prop :=
  ∃ c U x y, U ⊆ S ∧ U.card = 2*k ∧ Arc (p.E c) U x y ∧
    n ≤ (nbr (p.E c) x (S \ U)).card ∧ m ≤ (nbr (p.E c) y (S \ U)).card ∧
    n+m ≤ (nbr (p.E c) x (S \ U) ∪ nbr (p.E c) y (S \ U)).card

theorem Linked.reverse (h : Linked p S n m k) : Linked p S m n k := by
  obtain ⟨c,U,x,y,hu,hk,q,hx,hy,hn⟩ := h
  exact ⟨c,U,y,x,hu,hk,q.flip (p.sym c),hy,hx,by rw [union_comm,Nat.add_comm]; exact hn⟩

theorem remUnion (hx : X ⊆ C) (ht : T ⊆ Z) (h : Disjoint C Z) :
    (C \ X) ∪ (Z \ T) ⊆ (C ∪ Z) \ (X ∪ T) := by
  intro i hi
  simp only [mem_sdiff,mem_union] at hi ⊢
  rcases hi with ⟨hi,hn⟩|⟨hi,hn⟩
  · exact ⟨Or.inl hi,not_or.mpr ⟨hn,fun he => disjoint_left.mp h hi (ht he)⟩⟩
  exact ⟨Or.inr hi,not_or.mpr ⟨fun he => disjoint_right.mp h hi (hx he),hn⟩⟩

theorem separateLeaves (hu : U ⊆ S) (hc : U.card = 2*k) (q : Arc (p.E c) U x y)
    (ha : A ⊆ S \ U) (hb : B ⊆ S \ U) (hab : Disjoint A B)
    (hx : n ≤ (nbr (p.E c) x A).card) (hy : m ≤ (nbr (p.E c) y B).card) :
    Linked p S n m k := by
  have l := nbr_mono (E:=p.E c) (a:=x) ha
  have r := nbr_mono (E:=p.E c) (a:=y) hb
  refine ⟨c,U,x,y,hu,hc,q,hx.trans (card_le_card l),hy.trans (card_le_card r),?_⟩
  have g := card_le_card (union_subset_union l r)
  rw [card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hab)] at g
  exact (Nat.add_le_add hx hy).trans g

/-- Read the same tour backwards, with inverse successor on C. -/
theorem revArc (q : Arc E U x y)
    (step : ∀ i ∈ U, ∀ j ∈ U, E i j → F j i) : Arc F U y x := by
  induction q with
  | point => exact .point _
  | @cons a b c s ha e t ih =>
    have sub := subset_insert a s
    exact (ih (fun i hi j hj => step i (sub hi) j (sub hj))).snoc ha
      (step _ (mem_insert_self ..) _ (sub t.first) e)

theorem oppositeTour (r : Tour E C f) (sym : ∀ ⦃a b⦄, E a b → E b a)
    (x : V) :
    ∃ g, Tour E C g ∧ (∀ i ∈ C, f (g i) = i) ∧ (∀ i ∈ C, g (f i) = i) := by
  classical
  let g (i : V) : V := if h : i ∈ C then Classical.choose (r.prev h) else x
  have hg (i) (hi : i ∈ C) : g i ∈ C ∧ f (g i) = i := by
    simp only [g,dif_pos hi]
    exact Classical.choose_spec (r.prev hi)
  have hf (i) (hi : i ∈ C) : g (f i) = i :=
    r.inj (hg _ (r.step hi)).1 hi (hg _ (r.step hi)).2
  refine ⟨g,⟨?_,?_⟩,fun i hi => (hg _ hi).2,hf⟩
  · intro i hi
    have e := r.edge _ (hg i hi).1
    rw [(hg i hi).2] at e
    exact sym e
  intro i hi
  have q := r.run _ (hg i hi).1
  rw [(hg i hi).2] at q
  apply revArc q
  rintro a ha b _ ⟨he,hab⟩
  subst b
  exact ⟨hf _ ha,sym hab⟩

theorem notFour (q : Tour E C f) (hc : 4 < C.card) (hx : x ∈ C) :
    f (f (f (f x))) ≠ x := by
  intro he
  have sub : C ⊆ insert x {f x, f (f x), f (f (f x))} := by
    apply q.closed hx (mem_insert_self ..)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [he]
  exact (Nat.not_le_of_gt hc) ((card_le_card sub).trans
    ((card_insert_le ..).trans (Nat.succ_le_succ card_le_three)))

/-- Append all of a clique to an initial point. -/
theorem cliqueRun (hx : x ∉ X)
    (e : ∀ i ∈ X, E x i) (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → E i j) :
    ∃ y, Arc E (insert x X) x y ∧ (X.Nonempty → y ∈ X) := by
  induction X using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simpa using (Arc.point (E:=E) x),by simp⟩
  | @insert a X ha ih =>
    have sub := subset_insert a X
    obtain ⟨y,q,hy⟩ := ih ha
      (fun i hi => h _ (mem_insert_self ..) _ (sub hi) (ne_of_mem_of_not_mem hi ha).symm)
      (fun i hi j hj => h _ (sub hi) _ (sub hj))
    exact ⟨y,.cons hx (e _ (mem_insert_self ..)) q,fun _ => q.last⟩

theorem anyOrder (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    Arc (fun _ _ => True) X a b := by
  have hb' := mem_erase.mpr ⟨ne.symm,hb⟩
  obtain ⟨y,q,_⟩ := cliqueRun (E:=fun _ _ => True)
    (notMem_erase b (X.erase a)) (by simp) (by simp)
  rw [insert_erase hb'] at q
  have r := Arc.cons (notMem_erase a X) (show True from trivial) (q.flip (by simp))
  rwa [insert_erase ha] at r

/-- Fill every gap of a prescribed order with a different common neighbor. -/
theorem weave (sym : ∀ ⦃a b⦄, E a b → E b a) (q : Arc (fun _ _ => True) X a b)
    (hsep : Disjoint X Y)
    (hc : ∀ i ∈ X, ∀ j ∈ X, X.card ≤ (nbr E i Y ∩ nbr E j Y).card+1) :
    ∃ T ⊆ Y, T.card+1 = X.card ∧ Arc E (X ∪ T) a b := by
  induction q with
  | point x => exact ⟨∅,empty_subset _,by simp,by simpa using (Arc.point (E:=E) x)⟩
  | @cons x y z S hx _ q ih =>
    have sub := subset_insert x S
    have hs := Disjoint.mono_left sub hsep
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨T,ht,he,p⟩ := ih hs (fun i hi j hj => by
      have := hc _ (sub hi) _ (sub hj)
      omega)
    have hsize := hc x (mem_insert_self ..) y (sub q.first)
    obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (nbr E x Y ∩ nbr E y Y).card by omega)
    obtain ⟨⟨hY,ex⟩,_,ey⟩ := (show (i ∈ Y ∧ E x i) ∧ (i ∈ Y ∧ E y i) by
      simpa only [mem_nbr,mem_inter] using hi)
    have hn : i ∉ S ∪ T := fun hw =>
      hni ((mem_union.mp hw).resolve_left (disjoint_right.mp hs hY))
    have hxY := disjoint_left.mp hsep (mem_insert_self x S)
    have nx : x ∉ insert i (S ∪ T) := by
      rw [mem_insert,mem_union]
      exact not_or.mpr ⟨(ne_of_mem_of_not_mem hY hxY).symm,not_or.mpr ⟨hx,fun h => hxY (ht h)⟩⟩
    refine ⟨insert i T,insert_subset hY ht,?_,?_⟩
    · rw [card_insert_of_notMem hx,card_insert_of_notMem hni,he]
    rw [insert_union,union_insert]
    exact .cons nx ex (.cons hn (sym ey) p)

/-- Allocate distinct leaves. Use neighbors available only at the first
end before drawing on the intersection. -/
theorem allocate (ha : n ≤ A.card) (hb : m ≤ B.card) (hc : n+m ≤ (A ∪ B).card) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card = n ∧ Y.card = m ∧ Disjoint X Y := by
  by_cases h : n ≤ (A \ B).card
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq h
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hb
    exact ⟨X,Subset.trans hX sdiff_subset,Y,hY,hx,hy,Disjoint.mono hX hY sdiff_disjoint⟩
  obtain ⟨X,h₀,hX,hx⟩ := exists_subsuperset_card_eq (show A \ B ⊆ A from sdiff_subset)
    (by omega : (A \ B).card ≤ n) ha
  have sub : A ∪ B ⊆ X ∪ (B \ X) := by
    intro i hi
    by_cases h' : i ∈ X
    · exact mem_union_left _ h'
    apply mem_union_right
    refine mem_sdiff.mpr ⟨?_,h'⟩
    by_contra hn
    exact h' (h₀ (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_right hn,hn⟩))
  have hsize := (card_le_card sub).trans (card_union_le ..)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show m ≤ (B \ X).card by omega)
  exact ⟨X,hX,Y,Subset.trans hY sdiff_subset,hx,hy,Disjoint.mono_right hY sdiff_disjoint.symm⟩

end Pendant.Star
namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
    {a b : V} {k l N : ℕ}

/-- Give the vertices along a simple path their consecutive labels. -/
theorem Arc.label (q : Arc E S a b) :
    ∃ v : ℕ → V, v 0 = a ∧
      (∀ i, i+1 = S.card → v i = b) ∧
      (∀ i < S.card, v i ∈ S) ∧
      (∀ i < S.card, ∀ j < S.card, v i = v j → i = j) ∧
      (∀ i, i+1 < S.card → E (v i) (v (i+1))) := by
  induction q with
  | point x =>
    refine ⟨fun _ => x,rfl,fun _ _ => rfl,fun _ _ => mem_singleton_self _,?_,?_⟩
    · simp only [card_singleton]; omega
    · simp only [card_singleton]; omega
  | @cons x y z t hx e p ih =>
    obtain ⟨v,hv,hl,hm,hi,he⟩ := ih
    let w : ℕ → V := fun n => Nat.casesOn n x v
    have hw : w 0 = x := rfl
    have hp := card_pos.mpr (show t.Nonempty from ⟨y,p.first⟩)
    rw [card_insert_of_notMem hx]
    refine ⟨w,hw,?_,?_,?_,?_⟩
    · rintro (_|i) h
      · omega
      exact hl i (by omega)
    · rintro (_|i) h
      · exact mem_insert_self ..
      exact mem_insert_of_mem (hm i (by omega))
    · rintro (_|i) h (_|j) h' heq
      · rfl
      · change x = v j at heq
        exact (hx (heq.symm ▸ hm j (by omega) : x ∈ t)).elim
      · change v i = x at heq
        exact (hx (heq ▸ hm i (by omega) : x ∈ t)).elim
      exact congrArg Nat.succ (hi i (by omega) j (by omega) heq)
    · rintro (_|i) h
      · change E x (v 0)
        rwa [hv]
      exact he i (by omega)

end Pendant

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

lemma within (hx : x ∈ S) (hs : S ⊆ T) : x ∈ T := hs hx

lemma miss (h : Disjoint S T) (hx : x ∈ S) : x ∉ T := disjoint_left.mp h hx

lemma diffSub (ha : A ⊆ S) (h : Disjoint A B) : A ⊆ S \ B :=
  fun _ hi => mem_sdiff.mpr ⟨ha hi,miss h hi⟩

lemma allNbr (h : ∀ i ∈ A, E x i) : nbr E x A = A :=
  Subset.antisymm nbr_sub (fun i hi => mem_nbr.mpr ⟨hi,h i hi⟩)

lemma lose (E : V → V → Prop) (x : V) (A B : Finset V) :
    (nbr E x A).card ≤ (nbr E x (A \ B)).card + B.card := by
  rw [nbr_sdiff]
  exact (card_le_card (show nbr E x A ⊆ nbr E x A \ B ∪ B from
    fun i hi => by by_cases h : i ∈ B <;> simp [h,hi])).trans (card_union_le ..)

lemma diffBound (A B : Finset V) : A.card ≤ (A \ B).card + B.card := by
  exact (card_le_card (show A ⊆ A \ B ∪ B from
    fun i hi => by by_cases h : i ∈ B <;> simp [h,hi])).trans (card_union_le ..)

lemma contacts (h : n ≤ (nbr E x A).card) (hs : A ⊆ S) : n ≤ (nbr E x S).card :=
  h.trans (card_le_card (nbr_mono hs))

lemma fat (h : ¬ Linked p S n m k) (hu : U ⊆ S) (hc : U.card = 2*k)
    (q : Arc (p.E c) U x y) (ha : A ⊆ S \ U) (hb : B ⊆ S \ U)
    (hx : n + m ≤ (nbr (p.E c) x A).card) (hy : m ≤ (nbr (p.E c) y B).card) : False := by
  have large := contacts hx ha
  exact h ⟨c,U,x,y,hu,hc,q,by omega,contacts hy hb,large.trans (card_le_card subset_union_left)⟩

lemma fat₂ (h : ¬ Linked p S n m k) (hu : U ⊆ S) (hc : U.card = 2*k)
    (q : Arc (p.E c) U x y) (ha : A ⊆ S \ U) (hb : B ⊆ S \ U)
    (hx : n ≤ (nbr (p.E c) x A).card) (hy : n + m ≤ (nbr (p.E c) y B).card) : False := by
  have large := contacts hy hb
  exact h ⟨c,U,x,y,hu,hc,q,contacts hx ha,by omega,large.trans (card_le_card subset_union_right)⟩

lemma takeFrom (hx : x ∈ S) (hl : 1 ≤ n) (hu : n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ x ∈ T := by
  obtain ⟨T,ht,hT,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx) (by simpa using hl) hu
  exact ⟨T,hT,he,singleton_subset_iff.mp ht⟩

lemma twoFrom (hx : x ∈ S) (hy : y ∈ S) (hl : 2 ≤ n) (hu : n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ x ∈ T ∧ y ∈ T := by
  obtain ⟨T,ht,hT,he⟩ := exists_subsuperset_card_eq
    (insert_subset hx (singleton_subset_iff.mpr hy)) (card_le_two.trans hl) hu
  exact ⟨T,hT,he,ht (by simp),ht (by simp)⟩

lemma fromClique (hx : x ∈ X) (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → E i j) :
    ∃ y, Arc E X x y := by
  obtain ⟨y,q,_⟩ := cliqueRun (E:=E) (notMem_erase x X)
    (fun i hi => h x hx i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
    (fun i hi j hj => h i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  rw [insert_erase hx] at q
  exact ⟨y,q⟩

lemma anyPath (hx : x ∈ X) : ∃ y, Arc (fun _ _ => True) X x y :=
  fromClique hx (by simp)

lemma longPath (hx : x ∈ X) (h : ∀ a ∈ X, n ≤ (nbr E a X).card)
    (hd : 1 ≤ d) (he : d ≤ n) :
    ∃ U ⊆ X, U.card = d ∧ ∃ y, Arc E U x y := by
  induction d,hd using Nat.le_induction with
  | base => exact ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,x,.point _⟩
  | succ d _ ih =>
    obtain ⟨U,hU,hu,y,q⟩ := ih (by omega)
    have hlt : U.card < (nbr E y X).card := by have := h y (hU q.last); omega
    obtain ⟨z,hz,hzu⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hzx,e⟩ := mem_nbr.mp hz
    exact ⟨insert z U,insert_subset hzx hU,by rw [card_insert_of_notMem hzu,hu],z,q.snoc hzu e⟩

/-- An alternating path using all rows with a given initial row. -/
lemma zig (sym : ∀ ⦃i j⦄, E i j → E j i) (hx : x ∈ X) (h : Disjoint X Y)
    (hc : ∀ i ∈ X, ∀ j ∈ X, X.card ≤ (nbr E i Y ∩ nbr E j Y).card+1) :
    ∃ T ⊆ Y, T.card+1 = X.card ∧ ∃ y ∈ X, Arc E (X ∪ T) x y := by
  obtain ⟨y,q⟩ := anyPath hx
  obtain ⟨T,hT,ht,e⟩ := weave sym q h hc
  exact ⟨T,hT,ht,y,q.last,e⟩

lemma alt (sym : ∀ ⦃i j⦄, E i j → E j i) (hx : x ∈ X) (h : Disjoint X Y)
    (hc : X.card = Y.card) (he : ∀ i ∈ X, ∀ j ∈ Y, E i j) :
    ∃ y ∈ Y, Arc E (X ∪ Y) x y := by
  obtain ⟨T,hT,ht,a,ha,e⟩ := zig (E:=E) sym hx h (by
    intro i hi j hj
    rw [allNbr (he _ hi),allNbr (he _ hj),inter_self]
    omega)
  obtain ⟨y,hy,hyt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Y.card by omega)
  have hn : y ∉ X ∪ T := notMem_union.mpr ⟨miss h.symm hy,hyt⟩
  have eq : insert y T = Y :=
    eq_of_subset_of_card_le (insert_subset hy hT) (by rw [card_insert_of_notMem hyt]; omega)
  have r := e.snoc hn (he _ ha _ hy)
  rw [← union_insert,eq] at r
  exact ⟨y,hy,r⟩

end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- Rows of a cut with fewer than m contacts of the designated color. -/
noncomputable def lows (p : Paint V) (c : Bool) (C Z : Finset V) (m : ℕ) :=
  C.filter (fun i => (nbr (p.E c) i Z).card < m)

omit [DecidableEq V] in
lemma memL : x ∈ lows p c C Z m ↔ x ∈ C ∧ (nbr (p.E c) x Z).card < m := mem_filter

omit [DecidableEq V] in
lemma lsub : lows p c C Z m ⊆ C := filter_subset ..

lemma lowCommon (hi : i ∈ lows p c C Z m) (hj : j ∈ lows p c C Z m) :
    Z.card+2 ≤ (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z).card + 2*m := by
  have := (memL.mp hi).2
  have := (memL.mp hj).2
  have := p.split c i Z
  have := p.split c j Z
  have := union_lower (s:=nbr (p.E (!c)) i Z) (t:=nbr (p.E (!c)) j Z) (w:=Z)
    nbr_sub nbr_sub
  omega

/-- A cycle carrying both leaf quotas at one vertex. -/
structure Frame (p : Paint V) (c : Bool) (C Z : Finset V) (n m k : ℕ) : Prop where
  hm : 2 ≤ m
  hn : m ≤ n
  hk : n ≤ k
  hk' : 3 ≤ k
  dis : Disjoint C Z
  cyc : C.card = 2*k
  out : Z.card+1 = n+2*m+k
  bad : ¬ Linked p (C ∪ Z) n m k

namespace Frame
variable (h : Frame p c C Z n m k)
include h

/-- Every column reached in blue from a low row sees almost all other
columns in red, as soon as there are k low rows. -/
lemma column (ho : k ≤ (lows p c C Z m).card) (hu : u ∈ lows p c C Z m)
    (hz : z ∈ Z) (e : p.E (!c) u z) : n + m + k ≤ (nbr (p.E c) z Z).card + 1 := by
  have out := h.out
  have hn := h.hn
  have hp := h.hk'
  have := p.split c z Z
  by_contra! hsmall
  have hres : m ≤ ((nbr (p.E (!c)) z Z).erase z).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hres
  have bz : z ∉ B := fun h' => notMem_erase _ _ (hB h')
  have bZ : B ⊆ Z := Subset.trans hB (Subset.trans (erase_subset ..) nbr_sub)
  have size := card_insert_of_notMem bz
  obtain ⟨X,hX,hx,ux⟩ := takeFrom hu (by omega) ho
  have xC := Subset.trans hX lsub
  let Y := Z \ insert z B
  have yi : Y ⊆ Z := sdiff_subset
  have hi (i) (hi : i ∈ X) (j) (hj : j ∈ X) :
      X.card ≤ (nbr (p.E (!c)) i Y ∩ nbr (p.E (!c)) j Y).card+1 := by
    have := lowCommon (hX hi) (hX hj)
    have eq : nbr (p.E (!c)) i Y ∩ nbr (p.E (!c)) j Y =
        (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z) \ insert z B := by
      ext a; simp [Y]; tauto
    rw [eq]
    have := diffBound (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z) (insert z B)
    omega
  obtain ⟨T,hT,ht,v,hv,q⟩ := zig (p.sym (!c)) ux (Disjoint.mono xC yi h.dis) hi
  have tZ := Subset.trans hT yi
  have nz : z ∉ T := fun a => (mem_sdiff.mp (hT a)).2 (mem_insert_self ..)
  have nx := miss (Disjoint.mono_left xC h.dis).symm hz
  have r := (q.flip (p.sym (!c))).snoc (notMem_union.mpr ⟨nx,nz⟩) e
  rw [← union_insert] at r
  have iz := insert_subset hz tZ
  have hiU := remUnion xC iz h.dis
  have st : B ⊆ Z \ insert z T := by
    intro i hi
    refine mem_sdiff.mpr ⟨bZ hi,fun h' => ?_⟩
    rcases mem_insert.mp h' with hzi|a
    · exact bz (hzi ▸ hi)
    exact (mem_sdiff.mp (hT a)).2 (mem_insert_of_mem hi)
  have sz := card_insert_of_notMem nz
  apply fat h.bad (union_subset_union xC iz) _ r (Subset.trans subset_union_right hiU)
    (Subset.trans st (Subset.trans subset_union_right hiU))
  · have := p.split c v Z
    have := (memL.mp (hX hv)).2
    have := lose (p.E (!c)) v Z (insert z T)
    omega
  · rw [allNbr (fun _ hi => (mem_nbr.mp (mem_erase.mp (hB hi)).2).2),hb]
  rw [card_union_of_disjoint (Disjoint.mono xC iz h.dis)]
  omega

lemma adjLow (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card) :
    f x ∈ lows p c C Z m := by
  refine memL.mpr ⟨q.step hx,?_⟩
  apply lt_of_not_ge
  intro hy
  have sub : Z ⊆ (C ∪ Z) \ C := diffSub subset_union_right h.dis.symm
  exact fat h.bad subset_union_left h.cyc ((q.path hx).flip (p.sym c)) sub sub hi hy

/-- Two high cycle points at distance two rule out k low rows. -/
lemma skip (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card)
    (hj : n+m ≤ (nbr (p.E c) (f (f x)) Z).card) (ho : k ≤ (lows p c C Z m).card) : False := by
  have hl := h.adjLow q hx hi
  have hh := (memL.mp hl).2
  have hs := h.cyc
  have hk := h.hk'
  have hm := h.hm
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (nbr (p.E c) (f x) Z).card < (nbr (p.E c) (f (f x)) Z).card by omega)
  obtain ⟨hzZ,e⟩ := mem_nbr.mp hz
  have hzB : p.E (!c) (f x) z := (p.opp ..).mpr (fun e => hz' (mem_nbr.mpr ⟨hzZ,e⟩))
  have hzD := h.column ho hl hzZ hzB
  have nc := miss h.dis.symm hzZ
  have nu : z ∉ C.erase (f x) := fun h' => nc (mem_erase.mp h').2
  have r := ((q.skip (by omega) hx).flip (p.sym c)).snoc nu e
  have su : insert z (C.erase (f x)) ⊆ C ∪ Z :=
    insert_subset (mem_union_right _ hzZ) (Subset.trans (erase_subset ..) subset_union_left)
  have sb : Z.erase z ⊆ (C ∪ Z) \ insert z (C.erase (f x)) := by
    intro i hi
    obtain ⟨ne,hiz⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hiz, fun a =>
      miss h.dis.symm hiz (mem_erase.mp ((mem_insert.mp a).resolve_left ne)).2⟩
  have bound (w : V) : (nbr (p.E c) w Z).card ≤ (nbr (p.E c) w (Z.erase z)).card+1 := by
    simpa [sdiff_singleton_eq_erase] using lose (p.E c) w Z {z}
  have sz : (insert z (C.erase (f x))).card = 2*k := by
    rw [card_insert_of_notMem nu,card_erase_add_one (q.step hx),hs]
  exact fat₂ h.bad su sz r sb sb (by have := bound x; omega) (by have := bound z; omega)

omit h [DecidableEq V] in
lemma lowWeak : lows p c C Z m ⊆ lows p c C Z (n+m) := by
  intro i hi
  obtain ⟨hc,hm⟩ := memL.mp hi
  exact memL.mpr ⟨hc,by omega⟩

lemma manyWeak (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card) :
    k < (lows p c C Z (n+m)).card := by
  let U := lows p c C Z (n+m)
  let H := C \ U
  have us : U ⊆ C := lsub
  have hs : H ⊆ C := sdiff_subset
  have hs' : H.card+U.card = 2*k := (card_sdiff_add_card_eq_card us).trans h.cyc
  have hf : H.image f ⊆ lows p c C Z m := by
    intro i he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact h.adjLow q (hs hj) (le_of_not_gt fun h' => (mem_sdiff.mp hj).2 (memL.mpr ⟨hs hj,h'⟩))
  have card : (H.image f).card = H.card := card_image_of_injOn (q.inj.mono hs)
  change k < U.card
  by_contra! hle
  have ll : k ≤ (lows p c C Z m).card := by have := card_le_card hf; omega
  have eq : H.image f = U :=
    eq_of_subset_of_card_le (Subset.trans hf lowWeak) (by omega)
  apply h.skip q hx hi _ ll
  apply le_of_not_gt
  intro hff
  have mem : f (f x) ∈ H.image f := eq.symm ▸ (memL.mpr ⟨q.step (q.step hx),hff⟩ : f (f x) ∈ U)
  obtain ⟨j,hj,e⟩ := mem_image.mp mem
  have ee := q.inj (hs hj) (q.step hx) e
  exact (mem_sdiff.mp hj).2 (ee.symm ▸ lowWeak (n:=n) (h.adjLow q hx hi))

/-- A blue chord can be followed by a prescribed-end alternating path. -/
lemma noBlue (ht : k < (lows p c C Z (n+m)).card)
    (hu : u ∈ lows p c C Z m) (hv : v ∈ lows p c C Z m) (hvu : v ≠ u)
    (hy : y ∈ lows p c C Z (n+m)) (hyu : y ≠ u) (hyv : y ≠ v) : p.E c y u := by
  have hn := h.hn
  have hk := h.hk
  have hp := h.hk'
  have out := h.out
  by_contra hno
  let H := lows p c C Z (n+m)
  have he : k ≤ (H.erase y).card := by
    have := card_erase_add_one (s:=H) hy
    unfold H at *
    omega
  obtain ⟨X,hX,hx,hux,hvx⟩ := twoFrom (mem_erase.mpr ⟨hyu.symm,lowWeak hu⟩)
    (mem_erase.mpr ⟨hyv.symm,lowWeak hv⟩) (by omega) he
  have hs : X ⊆ H := Subset.trans hX (erase_subset ..)
  have xc : X ⊆ C := Subset.trans hs lsub
  have deg : ∀ i ∈ X, k+m ≤ (nbr (p.E (!c)) i Z).card := by
    intro i hi
    have := (memL.mp (hs hi)).2
    have := p.split c i Z
    omega
  obtain ⟨T,hT,ht',q⟩ := splitRow (p.sym (!c)) (Disjoint.mono_left xc h.dis)
    hux hvx hvu.symm (by omega) (by omega : X.card ≤ k+m) (by omega) deg
    (by have := lowCommon hu hv; omega)
  have yC := lsub hy
  have ny : y ∉ X := fun yx => (mem_erase.mp (hX yx)).1 rfl
  have nc : y ∉ X ∪ T := notMem_union.mpr ⟨ny,fun hy' => miss h.dis yC (hT hy')⟩
  have arc := Arc.cons nc ((p.opp ..).mpr hno) q
  rw [← insert_union] at arc
  have su := insert_subset yC xc
  have size : (insert y X ∪ T).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono su hT h.dis),card_insert_of_notMem ny]
    omega
  have rem := Subset.trans subset_union_right (remUnion su hT h.dis)
  apply fat h.bad (union_subset_union su hT) size (arc.flip (p.sym (!c))) rem rem
  · have := (memL.mp hv).2
    have := p.split c v Z
    have := lose (p.E (!c)) v Z T
    omega
  have := (memL.mp hy).2
  have := p.split c y Z
  have := lose (p.E (!c)) y Z T
  omega

lemma along (q : Tour (p.E c) C f) (r : Tour (p.E c) C g)
    (fg : ∀ i ∈ C, f (g i) = i) (gf : ∀ i ∈ C, g (f i) = i)
    (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card)
    (hy : y ∈ C) (hne : x ≠ y) (hf : f (f y) ≠ x) : y ∈ lows p c C Z m := by
  by_contra hn
  have hu := h.adjLow q hx hi
  have hv := h.adjLow r hx hi
  have ht := h.manyWeak q hx hi
  have hfy : f y ∈ lows p c C Z (n+m) := by
    refine memL.mpr ⟨q.step hy,?_⟩
    apply lt_of_not_ge
    intro hh
    have hb := h.adjLow r (q.step hy) hh
    rw [gf y hy] at hb; exact hn hb
  have hsz := h.cyc
  have hk := h.hk'
  have chord := h.noBlue ht hu hv
    (fun e => q.twoSteps (by omega) hx ((congrArg f e.symm).trans (fg _ hx)))
    hfy (fun e => hne (q.inj hx hy e.symm)) (fun e => hf ((congrArg f e).trans (fg _ hx)))
  obtain ⟨A,B,he,hd,pa,pb⟩ := q.pieces hx hy hne
  have arc := (pb.flip (p.sym c)).glue pa hd.symm chord
  rw [union_comm,← he] at arc
  have sub : Z ⊆ (C ∪ Z) \ C := diffSub subset_union_right h.dis.symm
  exact fat h.bad subset_union_left h.cyc arc sub sub hi
    (le_of_not_gt fun a => hn (memL.mpr ⟨hy,a⟩))

lemma isolated (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card) :
    C.erase x ⊆ lows p c C Z m := by
  obtain ⟨g,r,fg,gf⟩ := oppositeTour q (p.sym c) x
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  by_cases hf : f (f y) = x
  · apply h.along r q gf fg hx hi hy hne.symm
    intro hg
    have := notFour q (by have := h.cyc; have := h.hk'; omega) hy
    apply this
    rw [hf,← hg,fg _ (r.step hy),fg _ hy]
  exact h.along q r fg gf hx hi hy hne.symm hf

lemma finish (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : n+m ≤ (nbr (p.E c) x Z).card) :
    False := by
  have hc := h.cyc
  have hn := h.hn
  have hm := h.hm
  have hk := h.hk
  have hp := h.hk'
  have he := card_erase_add_one hx
  have hh := h.manyWeak q hx hi
  have hl := h.isolated q hx hi
  have ho : k ≤ (lows p c C Z m).card := by have := card_le_card hl; omega
  have clique (i) (hi : i ∈ C.erase x) (j) (hj : j ∈ C.erase x) (ne : i ≠ j) : p.E c i j := by
    obtain ⟨v,hv,hvi⟩ := pick_different
      (by have := card_erase_add_one hj; omega : 1 < ((C.erase x).erase j).card) i
    obtain ⟨hvj,hv⟩ := mem_erase.mp hv
    exact h.noBlue hh (hl hj) (hl hv) hvj (lowWeak (hl hi)) ne hvi.symm
  let G := Z.filter (fun z => ∃ j ∈ lows p c C Z m, p.E (!c) j z)
  have gs : G ⊆ Z := filter_subset ..
  have sub : Z \ G ⊆ nbr (p.E c) (f x) Z := by
    intro i hi
    obtain ⟨hz,hg⟩ := mem_sdiff.mp hi
    exact mem_nbr.mpr ⟨hz,Classical.byContradiction fun e =>
      hg (mem_filter.mpr ⟨hz,f x,h.adjLow q hx (by assumption),(p.opp ..).mpr e⟩)⟩
  have few := (card_le_card sub).trans_lt (memL.mp (h.adjLow q hx hi)).2
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : (Z \ G).card < (nbr (p.E c) x Z).card)
  obtain ⟨hzZ,exz⟩ := mem_nbr.mp hz
  have hzG : z ∈ G := Classical.byContradiction fun e => hz' (mem_sdiff.mpr ⟨hzZ,e⟩)
  have deg (i) (hi : i ∈ G) : n+m+k ≤ (nbr (p.E c) i Z).card+1 := by
    obtain ⟨hz,j,hj,e⟩ := mem_filter.mp hi
    exact h.column ho hj hz e
  have degG (i) (hi : i ∈ G) : m ≤ (nbr (p.E c) i G).card := by
    have := deg i hi
    have ll := lose (p.E c) i Z (Z \ G)
    rw [Finset.sdiff_sdiff_eq_self gs] at ll
    omega
  obtain ⟨T,hT,ht,w,pw⟩ := longPath hzG degG (by omega : 1 ≤ m) le_rfl
  have htz : T ⊆ Z := Subset.trans hT gs
  have hfx := mem_erase.mpr ⟨q.fixedFree (by omega) hx,q.step hx⟩
  obtain ⟨A,hA,ha,hfa⟩ := takeFrom hfx (by omega : 1 ≤ 2*k-m-1) (by omega)
  obtain ⟨y,py⟩ := fromClique hfa (fun i hi j hj => clique i (hA hi) j (hA hj))
  have xa : x ∉ A := fun h' => (mem_erase.mp (hA h')).1 rfl
  have xC := insert_subset hx (Subset.trans hA (erase_subset ..))
  have d := Disjoint.mono xC htz h.dis
  have r := ((Arc.cons xa (q.edge x hx) py).flip (p.sym c)).glue pw d exz
  have rem := remUnion xC htz h.dis
  have sz : (insert x A ∪ T).card = 2*k := by
    rw [card_union_of_disjoint d,card_insert_of_notMem xa]
    omega
  apply h.bad
  apply separateLeaves (union_subset_union xC htz) sz (r.flip (p.sym c))
    (Subset.trans subset_union_right rem) (Subset.trans subset_union_left rem)
    (Disjoint.mono sdiff_subset sdiff_subset h.dis.symm)
  · have := deg w (hT pw.last)
    have := lose (p.E c) w Z T
    omega
  have leaves (i) (hi : i ∈ C \ insert x A) : p.E c y i := by
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
    have ne := not_or.mp (mt mem_insert.mpr hno)
    exact clique y (hA py.last) i (mem_erase.mpr ⟨ne.1,hi⟩)
      (ne_of_mem_of_not_mem py.last ne.2)
  rw [allNbr leaves,card_sdiff_of_subset xC,card_insert_of_notMem xa]
  omega

end Frame

lemma smallUpper (p : Paint V) (hm : 2 ≤ m) (hn : m ≤ n) (hk : n ≤ k) (hp : 3 ≤ k)
    (hs : S.card+1 = n+2*m+3*k) : Linked p S n m k := by
  have found : Found p S k (n+m) := by
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq
      (show max (3*k+(n+m)) (2*k+2*(n+m))-1 ≤ S.card by omega)
    have h : Found p T k (n+m) := by
      by_cases h : n+m < k
      · exact upper_bound p hp (by omega) h (by omega)
      exact large_upper p hp (by omega) (by omega)
    obtain ⟨c,C,hC,hc,q,x,hx,hi⟩ := h
    exact ⟨c,C,Subset.trans hC hT,hc,q,x,hx,contacts hi (sdiff_subset_sdiff hT Subset.rfl)⟩
  obtain ⟨c,C,hC,hc,q,x,hx,hi⟩ := found
  obtain ⟨f,r⟩ := q.orient
  by_contra hb
  have g : Frame p c C (S \ C) n m k := by
    refine ⟨hm,hn,hk,hp,disjoint_sdiff, hc, ?_, ?_⟩
    · have := card_sdiff_add_card_eq_card hC; omega
    rwa [union_sdiff_of_subset hC]
  exact g.finish r hx hi

end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- If every point of X has fewer than k non-neighbours among other
points, a prescribed initial point is no obstruction to a spanning path. -/
lemma dirac (sym : ∀ ⦃i j⦄, E i j → E j i) (hx : x ∈ X) (hk : 2*k < X.card)
    (hd : ∀ i ∈ X, X.card ≤ (nbr E i (X.erase i)).card + k)
    (hl : 1 ≤ d) (hu : d ≤ X.card) : ∃ U ⊆ X, U.card = d ∧ ∃ y, Arc E U x y := by
  induction d,hl using Nat.le_induction with
  | base => exact ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,x,.point _⟩
  | succ d _ ih =>
    obtain ⟨U,hU,hu',y,q⟩ := ih (by omega)
    obtain ⟨z,hz,hzu⟩ := exists_mem_notMem_of_card_lt_card (show U.card < X.card by omega)
    by_contra hb
    have hh : nbr E y (X.erase y) ⊆ nbr E y (U.erase y) := by
      intro i hi
      obtain ⟨hi,e⟩ := mem_nbr.mp hi
      obtain ⟨hiy,hix⟩ := mem_erase.mp hi
      by_cases h : i ∈ U
      · exact mem_nbr.mpr ⟨mem_erase.mpr ⟨hiy,h⟩,e⟩
      exact (hb ⟨_,insert_subset hix hU,by rw [card_insert_of_notMem h,hu'],i,q.snoc h e⟩).elim
    have low := (hd _ (hU q.last)).trans (Nat.add_le_add_right (card_le_card hh) k)
    have hhigh := hd z hz
    have hle := card_le_card (nbr_mono (E:=E) (a:=z) (erase_subset z X))
    have step := nbr_remainder (E:=E) (a:=z) (t:=X \ U) sdiff_subset (le_refl _)
    rw [Finset.sdiff_sdiff_eq_self hU,card_sdiff_of_subset hU] at step
    have lost := nbr_insert_le E z x (U.erase x)
    rw [insert_erase q.first] at lost
    have both : (nbr E y (U.erase y)).card + (nbr E z (U.erase x)).card + 1 ≤ U.card := by
      apply q.edgeCount
      intro A B a b he hdis r _ s ha hb'
      have arc := r.glue (s.flip sym) hdis (sym ha)
      rw [← he] at arc
      exact hb ⟨_,insert_subset hz hU,by rw [card_insert_of_notMem hzu,hu'],z,arc.snoc hzu (sym hb')⟩
    omega

/-- Access to L in a color. Its complement consists of points pure in
the other color, irrespective of how edges inside L are colored. -/
noncomputable def access (p : Paint V) (c : Bool) (L S : Finset V) :=
  S.filter (fun x => ∃ a ∈ L, p.E c x a)

omit [DecidableEq V] in
lemma access_mem : x ∈ access p c L S ↔ x ∈ S ∧ ∃ a ∈ L, p.E c x a := mem_filter

omit [DecidableEq V] in
lemma access_sub : access p c L S ⊆ S := filter_subset ..

lemma pureAt (hx : x ∈ S \ access p c L S) (a) (ha : a ∈ L) : p.E (!c) x a := by
  obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
  exact (p.opp ..).mpr (fun e => hx (access_mem.mpr ⟨hs,a,ha,e⟩))

lemma pureTo (hx : x ∈ S) (e : ∀ a ∈ L, p.E (!c) x a) : x ∈ S \ access p c L S := by
  refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
  obtain ⟨_,a,ha,he⟩ := access_mem.mp h
  exact (p.opp ..).mp (e a ha) he

lemma pureSub (hx : X ⊆ S) : X \ access p c L X ⊆ S \ access p c L S :=
  fun _ hi => pureTo (hx (mem_sdiff.mp hi).1) (pureAt hi)

lemma missIns (h : x ≠ a) (hx : x ∉ S) : x ∉ insert a S :=
  fun he => (mem_insert.mp he).elim h hx

lemma noIns (h : x ∉ insert a S) : x ≠ a ∧ x ∉ S :=
  not_or.mp (mt mem_insert.mpr h)

lemma erSub (h : A ⊆ S) (ha : x ∉ A) : A ⊆ S.erase x :=
  fun _ hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ha,h hi⟩

lemma remIns (ha : A ⊆ S \ U) (hx : x ∉ A) : A ⊆ S \ insert x U := by
  intro i hi
  obtain ⟨hs,hn⟩ := mem_sdiff.mp (ha hi)
  exact mem_sdiff.mpr ⟨hs,missIns (ne_of_mem_of_not_mem hi hx) hn⟩

lemma unionRem (ha : A ⊆ S) (_hb : B ⊆ S) (h : Disjoint A B) (_hx : X ⊆ A) (hy : Y ⊆ B) :
    A \ X ⊆ S \ (X ∪ Y) := by
  intro i hi
  obtain ⟨hi,hx'⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨ha hi,notMem_union.mpr ⟨hx',fun e => miss h hi (hy e)⟩⟩

lemma subRem (ha : A ⊆ S) (hb : B ⊆ S) (h : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B) :
    (A \ X) ∪ (B \ Y) ⊆ S \ (X ∪ Y) :=
  Subset.trans (remUnion hx hy h) (sdiff_subset_sdiff (union_subset ha hb) Subset.rfl)

/-- The first center u has color c on L, the other b has opposite
color there. W excludes both poles and L. -/
structure Pole (p : Paint V) (c : Bool) (S L W : Finset V) (u b : V) (n m k r : ℕ) : Prop where
  hm : 2 ≤ m
  hn : m ≤ n
  hk : k+1 ≤ n
  hp : 2 ≤ k
  hr : n ≤ r
  hr' : 2*m+k+1 ≤ r
  sz : S.card = n+r+2*k+1
  ls : L ⊆ S
  lc : L.card = n+1
  ws : W ⊆ S
  wc : W.card+2 = r+2*k
  dis : Disjoint W L
  root : u ∈ S
  altroot : b ∈ S
  ne : u ≠ b
  ul : u ∉ L
  bl : b ∉ L
  uw : u ∉ W
  bw : b ∉ W
  red : ∀ i ∈ L, p.E c u i
  blue : ∀ i ∈ L, p.E (!c) b i
  bad : ¬ Linked p S n m (k+1)

namespace Pole
variable (h : Pole p c S L W u b n m k r)
include h

lemma flip : Pole p (!c) S L W b u n m k r :=
  ⟨h.hm,h.hn,h.hk,h.hp,h.hr,h.hr',h.sz,h.ls,h.lc,h.ws,h.wc,h.dis,
    h.altroot,h.root,h.ne.symm,h.bl,h.ul,h.bw,h.uw,h.blue,by simpa using h.red,h.bad⟩

lemma partition : S \ L = insert u (insert b W) := by
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset (mem_sdiff.mpr ⟨h.root,h.ul⟩)
    (insert_subset (mem_sdiff.mpr ⟨h.altroot,h.bl⟩) (diffSub h.ws h.dis))) ?_
  rw [card_sdiff_of_subset h.ls,card_insert_of_notMem (missIns h.ne h.uw),card_insert_of_notMem h.bw]
  have := h.sz; have := h.wc; have := h.lc; omega

lemma extend (hU : U ⊆ W) (hu : U.card = 2*k) (q : Arc (p.E c) U x y)
    (hx : x ∈ access p c L W) (hy : m ≤ (nbr (p.E c) y (W \ U)).card) : False := by
  obtain ⟨_,a,ha,he⟩ := access_mem.mp hx
  have aw := miss h.dis.symm ha
  have au : a ∉ U := fun e => aw (hU e)
  have unu := missIns (ne_of_mem_of_not_mem ha h.ul).symm (show u ∉ U from fun e => h.uw (hU e))
  have s := Arc.cons unu (h.red a ha) (Arc.cons au (p.sym _ he) q)
  have d : Disjoint (L.erase a) (W \ U) :=
    Disjoint.mono (erase_subset ..) sdiff_subset h.dis.symm
  have sub : L.erase a ⊆ S \ insert u (insert a U) := by
    refine remIns (remIns (diffSub (Subset.trans (erase_subset ..) h.ls)
      (Disjoint.mono (erase_subset ..) hU h.dis.symm)) (notMem_erase a L)) ?_
    exact fun e => h.ul (mem_erase.mp e).2
  have sub' : W \ U ⊆ S \ insert u (insert a U) := by
    refine remIns (remIns (sdiff_subset_sdiff h.ws Subset.rfl) ?_) ?_
    · exact fun e => aw (mem_sdiff.mp e).1
    exact fun e => h.uw (mem_sdiff.mp e).1
  apply h.bad
  apply separateLeaves (insert_subset h.root (insert_subset (h.ls ha) (Subset.trans hU h.ws)))
    _ s sub sub' d _ hy
  · rw [card_insert_of_notMem unu,card_insert_of_notMem au,hu]; omega
  rw [allNbr (fun _ hi => h.red _ (mem_erase.mp hi).2),card_erase_of_mem ha,h.lc]
  omega

/-- If the pure side is large, at every pure point there are fewer
than k contacts of this color off L. Otherwise reserve k of them and
alternate k+1 points on each side. -/
lemma fewOutside (hP : P ⊆ S \ L) (hp : r+k ≤ P.card+m)
    (e : ∀ i ∈ P, ∀ j ∈ L, p.E c i j) (hx : x ∈ P) :
    (nbr (p.E c) x ((S \ L).erase x)).card < k := by
  have hn := h.hk; have hm := h.hm; have hk := h.hp; have hr := h.hr'
  by_contra! hle
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hle
  have bs : B ⊆ S \ L := Subset.trans hB (Subset.trans nbr_sub (erase_subset ..))
  have xb : x ∉ B := fun hi => notMem_erase _ _ (nbr_sub (hB hi))
  have xp : x ∈ P \ B := mem_sdiff.mpr ⟨hx,xb⟩
  obtain ⟨X,hX,hx',xx⟩ := takeFrom xp (by omega : 1 ≤ k+1) (by have := diffBound P B; omega)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show k+1 ≤ L.card by have := h.lc; omega)
  have ps : P ⊆ S := Subset.trans hP sdiff_subset
  have xs : X ⊆ P := Subset.trans hX sdiff_subset
  have pl : Disjoint P L := Disjoint.mono_left hP sdiff_disjoint
  have xy := Disjoint.mono xs hY pl
  obtain ⟨y,yy,q⟩ := alt (p.sym c) xx xy (hx'.trans hy.symm)
    (fun i hi j hj => e i (xs hi) j (hY hj))
  have dx : Disjoint B X := (Disjoint.mono_left hX sdiff_disjoint).symm
  have dl : Disjoint B L := Disjoint.mono_left bs sdiff_disjoint
  have dA : Disjoint B (L \ Y) := Disjoint.mono_right sdiff_subset dl
  have rem := subRem ps h.ls pl xs hY
  have br : B ⊆ S \ (X ∪ Y) := diffSub (Subset.trans bs sdiff_subset)
    (disjoint_union_right.mpr ⟨dx,Disjoint.mono_right hY dl⟩)
  have rem' := Subset.trans subset_union_right rem
  have A := union_subset br rem'
  have sep := disjoint_union_left.mpr
    (show Disjoint B ((P \ B) \ X) ∧ Disjoint (L \ Y) ((P \ B) \ X) from
      ⟨Disjoint.mono_right sdiff_subset sdiff_disjoint.symm,
       Disjoint.mono sdiff_subset (Subset.trans sdiff_subset sdiff_subset) pl.symm⟩)
  have asub : (P \ B) \ X ⊆ S \ (X ∪ Y) :=
    Subset.trans (sdiff_subset_sdiff sdiff_subset Subset.rfl) (Subset.trans subset_union_left rem)
  have deg : ∀ i ∈ B ∪ (L \ Y), p.E c x i := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (mem_nbr.mp (hB hi)).2
    exact e _ hx i (mem_sdiff.mp hi).1
  apply h.bad
  apply separateLeaves (union_subset (Subset.trans xs ps) (Subset.trans hY h.ls)) _ q A asub sep
  · rw [allNbr deg,card_union_of_disjoint dA,card_sdiff_of_subset hY,h.lc]; omega
  · rw [allNbr (fun _ hi => p.sym _ (e _ (mem_sdiff.mp (mem_sdiff.mp hi).1).1 _ (hY yy)))]
    have := diffBound P B; have := diffBound (P \ B) X; omega
  rw [card_union_of_disjoint xy]; omega

/-- A path in the pure side can be attached to a blue access. -/
lemma bluePath (hP : P ⊆ S \ L) (hp : r+k ≤ P.card+m)
    (e : ∀ i ∈ P, ∀ j ∈ L, p.E c i j) (hy : y ∈ P) (hd : 1 ≤ d) (hu : d ≤ P.card) :
    ∃ T ⊆ P, T.card = d ∧ ∃ z, Arc (p.E (!c)) T y z ∧
        r+k ≤ (nbr (p.E (!c)) z (S \ L)).card := by
  have hk := h.hp; have hr := h.hr'
  have deg (i) (hi : i ∈ P) : P.card ≤ (nbr (p.E (!c)) i (P.erase i)).card + k := by
    have := h.fewOutside hP hp e hi
    have := card_le_card (nbr_mono (E:=p.E c) (a:=i) (erase_subset_erase i hP))
    have := p.split c i (P.erase i)
    have := card_erase_add_one hi
    omega
  obtain ⟨T,hT,ht,z,q⟩ := dirac (p.sym (!c)) hy (by omega) deg hd hu
  refine ⟨T,hT,ht,z,q,?_⟩
  apply contacts _ (erase_subset z (S \ L))
  have := h.fewOutside hP hp e (hT q.last)
  have := p.split c z ((S \ L).erase z)
  have := card_erase_add_one (hP (hT q.last))
  have := card_sdiff_add_card_eq_card h.ls
  have := h.sz; have := h.lc
  omega

lemma through (hP : P ⊆ S \ L) (hp : r+k ≤ P.card+m)
    (e : ∀ i ∈ P, ∀ j ∈ L, p.E c i j) (hy : y ∈ P) (hxy : p.E (!c) x y)
    (hs : U ⊆ S) (hd : Disjoint U P) (hu : U.card ≤ 3) (q : Arc (p.E (!c)) U b x)
    (hl : n ≤ (L \ U).card) : False := by
  have hk := h.hp; have hr := h.hr'; have hm := h.hm
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,q.last⟩)
  obtain ⟨T,hT,ht,z,s,deg⟩ := h.bluePath hP hp e hy
    (by omega : 1 ≤ 2*(k+1)-U.card) (by omega)
  have d := Disjoint.mono_right hT hd
  have arc := q.glue s d hxy
  have sz : (U ∪ T).card = 2*(k+1) := by rw [card_union_of_disjoint d]; omega
  have dt : Disjoint L T := (Disjoint.mono_left (Subset.trans hT hP) sdiff_disjoint).symm
  have sl : L \ U ⊆ S \ (U ∪ T) := by
    intro i hi
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨h.ls hi,notMem_union.mpr ⟨hno,miss dt hi⟩⟩
  apply h.bad
  apply separateLeaves (union_subset hs (Subset.trans hT (Subset.trans hP sdiff_subset)))
    sz arc sl (sdiff_subset_sdiff (sdiff_subset : S \ L ⊆ S) Subset.rfl)
    (Disjoint.mono sdiff_subset sdiff_subset sdiff_disjoint.symm)
  · rwa [allNbr (fun _ hi => h.blue _ (mem_sdiff.mp hi).1)]
  have := lose (p.E (!c)) z (S \ L) (U ∪ T)
  omega

lemma complete (hP : P ⊆ S \ L) (hp : r+k ≤ P.card+m)
    (e : ∀ i ∈ P, ∀ j ∈ L, p.E c i j) (e' : ∀ i ∈ (S \ L) \ P, ∃ a ∈ L, p.E (!c) i a)
    (y) (hy : y ∈ P) (x) (hx : x ∈ S \ P) : p.E c y x := by
  obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
  by_cases xl : x ∈ L
  · exact e y hy x xl
  by_contra hb
  have hxy := p.sym _ ((p.opp ..).mpr hb)
  by_cases xeq : x = b
  · subst x
    apply h.through hP hp e hy hxy (singleton_subset_iff.mpr xs)
      (disjoint_singleton_left.mpr xp) (by simp) (.point b)
    rw [sdiff_singleton_eq_erase,erase_eq_of_notMem h.bl,h.lc]; omega
  obtain ⟨a,ha,ex⟩ := e' x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xs,xl⟩,xp⟩)
  have ap : a ∉ P := fun e => (mem_sdiff.mp (hP e)).2 ha
  have bp : b ∉ P := fun e' => (p.opp ..).mp (h.blue _ ha) (e b e' a ha)
  have ax : a ≠ x := ne_of_mem_of_not_mem ha xl
  have ab : a ≠ b := ne_of_mem_of_not_mem ha h.bl
  have arc : Arc (p.E (!c)) {b,a,x} b x :=
    .cons (by simp [Ne.symm xeq,ab.symm]) (h.blue _ ha)
      (.cons (by simp [ax]) (p.sym _ ex) (.point _))
  apply h.through hP hp e hy hxy (insert_subset h.altroot
    (insert_subset (h.ls ha) (singleton_subset_iff.mpr xs)))
    (by simp [bp,ap,xp]) (by have := card_insert_le b ({a,x} : Finset V)
                             have h₂ : ({a,x} : Finset V).card ≤ 2 := card_le_two
                             omega) arc
  have sub : L.erase a ⊆ L \ {b,a,x} := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨hi,by simp [ne,ne_of_mem_of_not_mem hi h.bl,ne_of_mem_of_not_mem hi xl]⟩
  have := card_erase_add_one ha; have := h.lc; have := card_le_card sub; omega

lemma bothLarge (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hc : n+k+1 ≤ A.card) (hg : m+k+1 ≤ B.card)
    (he : ∀ i ∈ A, ∀ j ∈ B, p.E c i j) : False := by
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show k+1 ≤ A.card by omega)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show k+1 ≤ B.card by omega)
  obtain ⟨x,xx⟩ := card_pos.mp (show 0 < X.card by omega)
  have d := Disjoint.mono hX hY hd
  obtain ⟨y,yy,q⟩ := alt (p.sym c) xx d (hx.trans hy.symm)
    (fun i hi j hj => he i (hX hi) j (hY hj))
  have rem := subRem ha hb hd hX hY
  apply h.bad
  apply separateLeaves (union_subset (Subset.trans hX ha) (Subset.trans hY hb))
    _ (q.flip (p.sym c)) (Subset.trans subset_union_left rem)
    (Subset.trans subset_union_right rem) (Disjoint.mono sdiff_subset sdiff_subset hd)
  · rw [allNbr (fun _ hi => p.sym _ (he _ (mem_sdiff.mp hi).1 y (hY yy))),card_sdiff_of_subset hX]
    omega
  · rw [allNbr (fun _ hi => he x (hX xx) _ (mem_sdiff.mp hi).1),card_sdiff_of_subset hY]
    omega
  rw [card_union_of_disjoint d]; omega

lemma noClique (ha : P ⊆ S) (hc : n+m+2*(k+1) ≤ P.card)
    (he : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → p.E (!c) i j) : False := by
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show 2*(k+1) ≤ P.card by omega)
  obtain ⟨x,xx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y,q⟩ := fromClique xx (fun i hi j hj => he i (hX hi) j (hX hj))
  have deg (i) (hi : i ∈ X) : nbr (p.E (!c)) i (P \ X) = P \ X :=
    allNbr (fun j hj => he i (hX hi) j (mem_sdiff.mp hj).1
      (ne_of_mem_of_not_mem hi (mem_sdiff.mp hj).2))
  have rem := sdiff_subset_sdiff ha (Subset.rfl : X ⊆ X)
  apply fat h.bad (Subset.trans hX ha) hx q rem rem
  · rw [deg _ xx,card_sdiff_of_subset hX]; omega
  rw [deg _ q.last,card_sdiff_of_subset hX]; omega

/-- When one side of a complete cut is too short to supply m leaves,
a single edge in the larger side lets both ends use it as leaf pool. -/
lemma uneven (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hc : n+m+2*(k+1) ≤ A.card) (hg : k+1 ≤ B.card)
    (he : ∀ i ∈ A, ∀ j ∈ B, p.E c i j) : False := by
  apply h.noClique ha hc
  intro i hi j hj ne
  apply (p.opp ..).mpr
  intro e
  have hk := h.hp
  obtain ⟨X,hX,hx,ix⟩ := takeFrom (mem_erase.mpr ⟨ne,hi⟩) (by omega : 1 ≤ k)
    (by have := card_erase_add_one hj; omega)
  have xa : X ⊆ A := Subset.trans hX (erase_subset ..)
  have jx : j ∉ X := fun e => notMem_erase _ _ (hX e)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show k ≤ B.card by omega)
  obtain ⟨z,hz,zy⟩ := exists_mem_notMem_of_card_lt_card (show Y.card < B.card by omega)
  have d := Disjoint.mono xa hY hd
  obtain ⟨y,yy,q⟩ := alt (p.sym c) ix d (hx.trans hy.symm)
    (fun i hi j hj => he i (xa hi) j (hY hj))
  have xa' := insert_subset hj xa
  have yb' := insert_subset hz hY
  have jd := notMem_union.mpr ⟨jx,fun hh => miss hd hj (hY hh)⟩
  have q' := (q.flip (p.sym c)).snoc jd e
  rw [← insert_union] at q'
  have zd := notMem_union.mpr ⟨fun hh => miss hd.symm hz (xa' hh),zy⟩
  have q'' := q'.snoc zd (he _ hj _ hz)
  rw [← union_insert] at q''
  have rem := Subset.trans subset_union_left (subRem ha hb hd xa' yb')
  apply fat h.bad (union_subset (Subset.trans xa' ha) (Subset.trans yb' hb)) _ q'' rem rem
  · rw [allNbr (fun _ hi => p.sym _ (he _ (mem_sdiff.mp hi).1 y (hY yy))),
      card_sdiff_of_subset xa',card_insert_of_notMem jx]; omega
  · rw [allNbr (fun _ hi => p.sym _ (he _ (mem_sdiff.mp hi).1 z hz)),
      card_sdiff_of_subset xa',card_insert_of_notMem jx]; omega
  rw [card_union_of_disjoint (Disjoint.mono xa' yb' hd),
    card_insert_of_notMem jx,card_insert_of_notMem zy]; omega

lemma numerous : k+m ≤ (access p (!c) L W).card := by
  by_contra! hsmall
  let D := S \ L
  let P := D \ access p (!c) L D
  have pd : P ⊆ D := sdiff_subset
  have ps : P ⊆ S := Subset.trans pd sdiff_subset
  have hh : W \ access p (!c) L W ⊆ P := pureSub (diffSub h.ws h.dis)
  have up : u ∈ P := pureTo (mem_sdiff.mpr ⟨h.root,h.ul⟩) (by simpa using h.red)
  have sub := insert_subset up hh
  have us : u ∉ W \ access p (!c) L W := fun hi => h.uw (mem_sdiff.mp hi).1
  have hp : r+k ≤ P.card+m := by
    have := h.wc
    have h' := card_le_card sub
    rw [card_insert_of_notMem us,card_sdiff_of_subset access_sub] at h'
    omega
  have e : ∀ i ∈ P, ∀ j ∈ L, p.E c i j := by
    intro i hi j hj; simpa using pureAt hi _ hj
  have e' : ∀ i ∈ D \ P, ∃ a ∈ L, p.E (!c) i a := by
    intro i hi
    rw [show D \ P = access p (!c) L D from Finset.sdiff_sdiff_eq_self access_sub] at hi
    exact (access_mem.mp hi).2
  have cut := h.complete pd hp e e'
  have hs := card_sdiff_add_card_eq_card ps
  have sz := h.sz; have hr := h.hr; have hr' := h.hr'; have hk := h.hk
  have hd : Disjoint P (S \ P) := disjoint_sdiff
  by_cases hb : m+k+1 ≤ (S \ P).card
  · by_cases ha : n+k+1 ≤ P.card
    · exact h.bothLarge ps sdiff_subset hd ha hb cut
    exact h.bothLarge sdiff_subset ps hd.symm (by omega) (by omega)
      (fun i hi j hj => p.sym _ (cut j hj i hi))
  have ls : L ⊆ S \ P :=
    diffSub h.ls (Disjoint.mono_left pd sdiff_disjoint).symm
  have := card_le_card ls; have := h.lc
  exact h.uneven ps sdiff_subset hd (by omega) (by omega) cut

end Pole
end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

omit [DecidableEq V] in
lemma canAccess (hx : x ∈ S) (hl : L.Nonempty)
    (e : ∀ a ∈ L, p.E c x a) : x ∈ access p c L S := by
  obtain ⟨a,ha⟩ := hl
  exact access_mem.mpr ⟨hx,a,ha,e a ha⟩

omit [DecidableEq V] in
lemma accMono (h : X ⊆ S) : access p c L X ⊆ access p c L S := by
  intro i hi
  obtain ⟨hi,e⟩ := access_mem.mp hi
  exact access_mem.mpr ⟨h hi,e⟩

lemma remCommon (E : V → V → Prop) (i j : V) (X Y : Finset V) :
    (nbr E i X ∩ nbr E j X).card ≤ (nbr E i (X \ Y) ∩ nbr E j (X \ Y)).card + Y.card := by
  have eq : nbr E i (X \ Y) ∩ nbr E j (X \ Y) = (nbr E i X ∩ nbr E j X) \ Y := by
    ext a; simp; tauto
  rw [eq]; exact diffBound ..

/-- Partition the non-pole vertices outside L into a cycle C of size
2k and the remaining columns Z. -/
structure Wheel (p : Paint V) (c : Bool) (S L W C Z : Finset V) (u b : V) (f : V → V)
    (n m k r : ℕ) : Prop extends Pole p c S L W u b n m k r where
  cw : C ⊆ W
  sum : W \ C = Z
  size : C.card = 2*k
  tour : Tour (p.E c) C f

namespace Wheel
variable (h : Wheel p c S L W C Z u b f n m k r)
include h

lemma zw : Z ⊆ W := h.sum ▸ sdiff_subset
lemma cz : Disjoint C Z := h.sum ▸ disjoint_sdiff
lemma zz : k+2*m ≤ Z.card+1 := by
  have := card_sdiff_add_card_eq_card h.cw
  rw [h.sum,h.size] at this
  have := h.hr'; have := h.wc; omega

lemma many (hi : i ∈ lows p c C Z m) (hj : j ∈ lows p c C Z m) :
    k+1 ≤ (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z).card := by
  have := h.zz; have := lowCommon hi hj; omega

/-- With k low rows a path through these rows can start at any
opposite-color entry that has an edge to one of them. -/
lemma few (hl : k ≤ (lows p c C Z m).card) : (access p (!c) L Z).card < m := by
  have hk := h.hp
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq hl
  have xc : X ⊆ C := Subset.trans hX lsub
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  apply lt_of_le_of_lt (card_le_card (show access p (!c) L Z ⊆ nbr (p.E c) i Z from ?_))
    (memL.mp (hX hi)).2
  intro z hz
  have zz := access_sub hz
  refine mem_nbr.mpr ⟨zz,Classical.byContradiction fun eno => ?_⟩
  let Y := Z \ {z}
  have sub : Y ⊆ Z := sdiff_subset
  have hc : ∀ a ∈ X, ∀ b ∈ X, X.card ≤
      (nbr (p.E (!c)) a Y ∩ nbr (p.E (!c)) b Y).card+1 := by
    intro a ha b hb
    have := h.many (hX ha) (hX hb)
    have diff := remCommon (p.E (!c)) a b Z {z}
    rw [card_singleton] at diff
    unfold Y
    omega
  obtain ⟨T,hT,ht,j,hj,q⟩ := zig (p.sym (!c)) hi (Disjoint.mono xc sub h.cz) hc
  have nz : z ∉ T := fun a => (mem_sdiff.mp (hT a)).2 (mem_singleton_self _)
  have nx := miss (Disjoint.mono_left xc h.cz).symm zz
  have arc := Arc.cons (notMem_union.mpr ⟨nx,nz⟩) (p.sym _ ((p.opp ..).mpr eno)) q
  rw [← union_insert] at arc
  have iz := insert_subset zz (Subset.trans hT sub)
  have rem := Subset.trans subset_union_right (subRem h.cw h.zw h.cz xc iz)
  apply h.toPole.flip.extend (union_subset (Subset.trans xc h.cw) (Subset.trans iz h.zw))
    _ arc (accMono h.zw hz)
  · apply contacts _ rem
    have := (memL.mp (hX hj)).2
    have := p.split c j Z
    have := lose (p.E (!c)) j Z (insert z T)
    have := card_insert_of_notMem nz
    have := h.zz
    omega
  rw [card_union_of_disjoint (Disjoint.mono xc iz h.cz),card_insert_of_notMem nz]
  omega

/-- If the initial cycle has k low rows, alternate these with k
columns to obtain an opposite-color cycle, leaving at least m pure
columns of the original color. -/
lemma change (hl : k ≤ (lows p c C Z m).card) :
    ∃ C' Z' g, Wheel p (!c) S L W C' Z' b u g n m k r ∧
      (lows p (!c) C' Z' m).card < k ∧ m ≤ (Z' \ access p (!c) L Z').card := by
  have hk := h.hp
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq hl
  have xc : X ⊆ C := Subset.trans hX lsub
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨T,hT,ht,j,hj,q⟩ := zig (p.sym (!c)) hi (Disjoint.mono_left xc h.cz)
    (fun a ha b hb => by have := h.many (hX ha) (hX hb); omega)
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z).card by
      have := h.many (hX hi) (hX hj); omega)
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨zz,ei⟩ := mem_nbr.mp hz
  have nx := miss (Disjoint.mono_left xc h.cz).symm zz
  have arc := q.snoc (notMem_union.mpr ⟨nx,nz⟩) (mem_nbr.mp hz').2
  rw [← union_insert] at arc
  have iz := insert_subset zz hT
  have sz := card_insert_of_notMem nz
  have cyc : (X ∪ insert z T).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono xc iz h.cz)]; omega
  obtain ⟨g,_,t⟩ := arc.orientClosing (p.sym _ ei)
  let Z' := W \ (X ∪ insert z T)
  have r' : Wheel p (!c) S L W (X ∪ insert z T) Z' b u g n m k r :=
    ⟨h.toPole.flip,union_subset (Subset.trans xc h.cw) (Subset.trans iz h.zw),rfl,cyc,t⟩
  have sub : (Z \ access p (!c) L Z) \ insert z T ⊆ Z' \ access p (!c) L Z' := by
    intro a ha
    obtain ⟨ha,hno⟩ := mem_sdiff.mp ha
    have az := (mem_sdiff.mp ha).1
    have ax := miss (Disjoint.mono_left xc h.cz).symm az
    exact pureTo (mem_sdiff.mpr ⟨h.zw az,notMem_union.mpr ⟨ax,hno⟩⟩) (pureAt ha)
  have enough : m ≤ (Z' \ access p (!c) L Z').card := by
    have := h.zz; have := h.few hl; have := card_le_card sub
    have := diffBound Z (access p (!c) L Z)
    have := diffBound (Z \ access p (!c) L Z) (insert z T)
    omega
  refine ⟨_,_,_,r',?_,enough⟩
  apply lt_of_not_ge
  intro he
  have sub' : Z' \ access p (!c) L Z' ⊆ access p (!(!c)) L Z' := by
    intro a ha
    exact canAccess (mem_sdiff.mp ha).1 (card_pos.mp (by rw [h.lc]; omega)) (pureAt ha)
  exact (r'.few he).not_ge (enough.trans (card_le_card sub'))

lemma nextPure (hx : x ∈ C \ lows p c C Z m) :
    f x ∈ C \ access p c L C := by
  obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨h.tour.step hx,fun e => ?_⟩
  apply h.toPole.extend h.cw h.size (h.tour.path hx) (accMono h.cw e)
  rw [h.sum]
  exact le_of_not_gt (fun he => hno (memL.mpr ⟨hx,he⟩))

lemma nextTwo (hx : x ∈ C \ lows p c C Z m) (hy : y ∈ access p c L Z) :
    p.E (!c) (f (f x)) y := by
  apply (p.opp ..).mpr
  intro e
  obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
  have deg : m ≤ (nbr (p.E c) x Z).card := le_of_not_gt (fun he => hno (memL.mpr ⟨hx,he⟩))
  have yz := access_sub hy
  have yc := miss h.cz.symm yz
  have ye : y ∉ C.erase (f x) := fun he => yc (mem_erase.mp he).2
  have hk := h.hp; have hs := h.size
  have q := Arc.cons ye (p.sym _ e) (h.tour.skip (by omega) hx)
  have sub := insert_subset (h.zw yz) (Subset.trans (erase_subset (f x) C) h.cw)
  have sz : (insert y (C.erase (f x))).card = 2*k := by
    rw [card_insert_of_notMem ye,card_erase_add_one (h.tour.step hx),hs]
  apply h.toPole.extend sub sz q (accMono h.zw hy)
  have fx := h.tour.step hx
  have fy := ne_of_mem_of_not_mem fx yc
  have ins : insert (f x) (Z.erase y) ⊆ W \ insert y (C.erase (f x)) := by
    refine insert_subset (mem_sdiff.mpr ⟨h.cw fx,missIns fy (notMem_erase _ _)⟩) ?_
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨h.zw hi,missIns ne (fun he => miss h.cz.symm hi (mem_erase.mp he).2)⟩
  apply contacts _ ins
  have az : f x ∉ nbr (p.E c) x (Z.erase y) :=
    fun hi => miss h.cz fx (mem_erase.mp (nbr_sub hi)).2
  have ee : insert (f x) (nbr (p.E c) x (Z.erase y)) ⊆
      nbr (p.E c) x (insert (f x) (Z.erase y)) :=
    insert_subset (mem_nbr.mpr ⟨mem_insert_self ..,h.tour.edge x hx⟩)
      (nbr_mono (subset_insert ..))
  apply le_trans _ (card_le_card ee)
  rw [card_insert_of_notMem az]
  have ll := lose (p.E c) x Z {y}
  rw [card_singleton,sdiff_singleton_eq_erase] at ll
  omega

/-- If k entries are available outside, their complete cut with the
set of second successors suffices. One spare first successor reduces
the external pure quota from m to m-1. -/
lemma enough (hx : X ⊆ C \ access p c L C) (hxy : X.image f = Y)
    (hy : Y ⊆ C) (hx' : k < X.card) (hy' : X.card = Y.card)
    (e : ∀ i ∈ Y, ∀ j ∈ access p c L Z, p.E (!c) i j)
    (hz : k ≤ (access p c L Z).card)
    (hr : m ≤ (Z \ access p c L Z).card+1) : False := by
  have hk := h.hp; have hc := h.size
  have xc : X ⊆ C := Subset.trans hx sdiff_subset
  have overlap : 1 < (X ∩ Y).card := by have := union_lower xc hy; omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp overlap
  obtain ⟨ix,iy⟩ := mem_inter.mp hi
  obtain ⟨jx,jy⟩ := mem_inter.mp hj
  obtain ⟨A,hA,ha,ia,ja⟩ := twoFrom iy jy (by omega : 2 ≤ k+1) (by omega)
  have ac := Subset.trans hA hy
  have spare : ∃ t ∈ X, t ∉ A := by
    by_contra! hno
    have xa : X ⊆ A := hno
    have eq : X = Y := eq_of_subset_of_card_le (Subset.trans xa hA) hy'.ge
    have sub := h.tour.closed (xc ix) ix (fun _ hi => by
      rw [eq,← hxy]; exact mem_image_of_mem f hi)
    have := card_le_card (Subset.trans sub xa)
    omega
  obtain ⟨t,tx,ta⟩ := spare
  obtain ⟨T,hT,ht,q⟩ := weave (p.sym (!c)) (anyOrder ia ja ne)
    (Disjoint.mono ac (access_sub : access p c L Z ⊆ Z) h.cz) (by
      intro i hi j hj
      rw [allNbr (e _ (hA hi)),allNbr (e _ (hA hj)),inter_self]
      omega)
  have tz := Subset.trans hT access_sub
  have d := Disjoint.mono ac tz h.cz
  have support := union_subset (Subset.trans ac h.cw) (Subset.trans tz h.zw)
  have dl := Disjoint.mono_left support h.dis
  obtain ⟨a,hal⟩ := card_pos.mp (by rw [h.lc]; omega : 0 < L.card)
  have na := miss dl.symm hal
  have path := q.snoc na (pureAt (hx jx) _ hal)
  have sz : (insert a (A ∪ T)).card = 2*(k+1) := by
    rw [card_insert_of_notMem na,card_union_of_disjoint d]
    omega
  let B := Z \ access p c L Z
  have bz : B ⊆ Z := sdiff_subset
  have tb : t ∉ B := fun hi => miss h.cz (xc tx) (bz hi)
  have su := insert_subset (h.cw (xc tx)) (Subset.trans bz h.zw)
  have sep := Disjoint.mono_left su h.dis
  have bd : Disjoint (insert t B) (A ∪ T) := by
    refine disjoint_insert_left.mpr ⟨notMem_union.mpr ⟨ta,fun ht => miss h.cz (xc tx) (tz ht)⟩,?_⟩
    exact disjoint_union_right.mpr ⟨Disjoint.mono bz ac h.cz.symm,
      Disjoint.mono_right hT sdiff_disjoint⟩
  have sl : L.erase a ⊆ S \ insert a (A ∪ T) :=
    remIns (diffSub (Subset.trans (erase_subset ..) h.ls)
      (Disjoint.mono_left (erase_subset ..) dl.symm)) (notMem_erase _ _)
  have st := remIns (diffSub (Subset.trans su h.ws) bd) (miss sep.symm hal)
  apply h.bad
  apply separateLeaves (insert_subset (h.ls hal) (Subset.trans support h.ws))
    sz path sl st (Disjoint.mono_left (erase_subset ..) sep.symm)
  · rw [allNbr (fun _ hi => pureAt (hx ix) _ (mem_erase.mp hi).2),card_erase_of_mem hal,h.lc]
    omega
  have leaf (i) (hi : i ∈ insert t B) : p.E (!c) a i := by
    apply p.sym
    rcases mem_insert.mp hi with rfl|hi
    · exact pureAt (hx tx) _ hal
    exact pureAt hi _ hal
  rw [allNbr leaf,card_insert_of_notMem tb]
  exact hr

/-- Count accessible points by discarding pure successors on the
cycle. Every other accessible point is a column. -/
lemma count (hx : X ⊆ C \ access p c L C) (he : X.card + (lows p c C Z m).card = 2*k) :
    k+m ≤ (lows p c C Z m).card + (access p c L Z).card := by
  have sub : access p c L W ⊆ (C \ X) ∪ access p c L Z := by
    intro i hi
    obtain ⟨wi,ei⟩ := access_mem.mp hi
    by_cases h' : i ∈ C
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h',fun xx =>
        (mem_sdiff.mp (hx xx)).2 (access_mem.mpr ⟨h',ei⟩)⟩)
    have hz : i ∈ Z := h.sum ▸ (mem_sdiff.mpr ⟨wi,h'⟩ : i ∈ W \ C)
    exact mem_union_right _ (access_mem.mpr ⟨hz,ei⟩)
  have hh : k+m ≤ (access p c L W).card := by simpa using h.toPole.flip.numerous
  have bound := hh.trans ((card_le_card sub).trans (card_union_le ..))
  rw [card_sdiff_of_subset (Subset.trans hx sdiff_subset),h.size] at bound
  omega

/-- For s < k start with k-s pairs of pure columns and low rows.
The spare common neighbour permits a prescribed last row. -/
lemma firstBlock (ha : A ⊆ lows p c C Z m) (hy : y ∈ A)
    (hs : A.card+(access p c L Z).card = k) :
    ∃ T ⊆ Z \ access p c L Z, T.card = A.card ∧ ∃ x ∈ T,
      Arc (p.E (!c)) (A ∪ T) x y := by
  let P := Z \ access p c L Z
  have pz : P ⊆ Z := sdiff_subset
  have ac := Subset.trans ha lsub
  have d := Disjoint.mono ac pz h.cz
  have common (i) (hi : i ∈ A) (j) (hj : j ∈ A) : A.card <
      (nbr (p.E (!c)) i P ∩ nbr (p.E (!c)) j P).card := by
    have := h.many (ha hi) (ha hj)
    have := remCommon (p.E (!c)) i j Z (access p c L Z)
    unfold P
    omega
  obtain ⟨T,hT,ht,z,hz,q⟩ := zig (p.sym (!c)) hy d
    (fun i hi j hj => by have := common _ hi _ hj; omega)
  have he := common _ hz _ hz
  rw [inter_self] at he
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (nbr (p.E (!c)) z P).card by omega)
  obtain ⟨xp,ex⟩ := mem_nbr.mp hx
  have arc := q.snoc (notMem_union.mpr ⟨miss d.symm xp,nx⟩) ex
  rw [← union_insert] at arc
  exact ⟨_,insert_subset xp hT,by rw [card_insert_of_notMem nx,ht],x,mem_insert_self ..,
    arc.flip (p.sym (!c))⟩

omit [DecidableEq V] h in
lemma touch (hy : y ∈ lows p c C Z m) (hs : m < (access p c L Z).card) :
    1 < (nbr (p.E (!c)) y (access p c L Z)).card := by
  have := p.split c y (access p c L Z)
  have := (card_le_card (nbr_mono (E:=p.E c) (a:=y) (access_sub :
    access p c L Z ⊆ Z))).trans_lt (memL.mp hy).2
  omega

/-- All accessible columns, connected via one fewer second successors,
can be placed between any two specified low rows. -/
lemma secondBlock (hb : B ⊆ C) (hy : y ∈ lows p c C Z m) (hv : v ∈ lows p c C Z m)
    (he : ∀ i ∈ B, ∀ j ∈ access p c L Z, p.E (!c) i j)
    (hs : m < (access p c L Z).card) (ht : B.card+1 = (access p c L Z).card) :
    ∃ i j, p.E (!c) y i ∧ p.E (!c) j v ∧
      Arc (p.E (!c)) (access p c L Z ∪ B) i j := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (touch hy hs))
  obtain ⟨j,hj,hji⟩ := pick_different (touch hv hs) i
  obtain ⟨hi,ei⟩ := mem_nbr.mp hi
  obtain ⟨hj,ej⟩ := mem_nbr.mp hj
  obtain ⟨T,hT,ht',q⟩ := weave (p.sym (!c)) (anyOrder hi hj hji.symm)
    (Disjoint.mono access_sub hb h.cz.symm) (by
      intro i hi j hj
      rw [allNbr (fun _ hx => p.sym _ (he _ hx _ hi)),
        allNbr (fun _ hx => p.sym _ (he _ hx _ hj)),inter_self]
      omega)
  have := eq_of_subset_of_card_le hT (by omega)
  subst T
  exact ⟨i,j,ei,p.sym _ ej,q⟩

lemma short (hy : Y ⊆ C) (hy' : k < Y.card)
    (e : ∀ i ∈ Y, ∀ j ∈ access p c L Z, p.E (!c) i j)
    (hl : (lows p c C Z m).card < k)
    (hh : k+m ≤ (lows p c C Z m).card + (access p c L Z).card)
    (hs : (access p c L Z).card < k) : False := by
  let R := access p c L Z
  let P := Z \ R
  have rz : R ⊆ Z := access_sub
  have pz : P ⊆ Z := sdiff_subset
  have pr : Disjoint P R := sdiff_disjoint
  have hm := h.hm
  have hr : m < R.card := by unfold R; omega
  have hs' : R.card < k := hs
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq
    (show k-R.card ≤ (lows p c C Z m).card by unfold R; omega)
  obtain ⟨v,hv,va⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (lows p c C Z m).card by unfold R at *; omega)
  have vac := insert_subset (lsub hv) (Subset.trans hA lsub)
  have ac := Subset.trans hA lsub
  obtain ⟨y,ya⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show R.card-1 ≤ (Y \ insert v A).card by
    have := diffBound Y (insert v A); have := card_insert_of_notMem va; omega)
  have by' : B ⊆ Y := Subset.trans hB sdiff_subset
  have bc := Subset.trans by' hy
  have db := Disjoint.mono_left hB sdiff_disjoint
  have vb := (disjoint_insert_right.mp db).1
  have ab := (disjoint_insert_right.mp db).2.symm
  obtain ⟨T,hT,ht,x,xt,q⟩ := h.firstBlock hA ya (by change A.card+R.card = k; omega)
  obtain ⟨i,j,ei,ej,w⟩ := h.secondBlock bc (hA ya) hv (fun i hi => e i (by' hi))
    hr (by change B.card+1 = R.card; omega)
  have tz := Subset.trans hT pz
  have at' := Disjoint.mono ac tz h.cz
  have rb := Disjoint.mono rz bc h.cz.symm
  have ds : Disjoint (A ∪ T) (R ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨Disjoint.mono ac rz h.cz,ab⟩,
      disjoint_union_right.mpr ⟨Disjoint.mono_left hT pr,Disjoint.mono tz bc h.cz.symm⟩⟩
  have vz := miss h.cz (lsub hv)
  have vn : v ∉ (A ∪ T) ∪ (R ∪ B) := notMem_union.mpr
    ⟨notMem_union.mpr ⟨va,fun hi => vz (tz hi)⟩,notMem_union.mpr ⟨fun hi => vz (rz hi),vb⟩⟩
  have arc := (q.glue w ds ei).snoc vn ej
  have sub := insert_subset (h.cw (lsub hv)) (union_subset
    (union_subset (Subset.trans ac h.cw) (Subset.trans tz h.zw))
    (union_subset (Subset.trans rz h.zw) (Subset.trans bc h.cw)))
  have sz : (insert v ((A ∪ T) ∪ (R ∪ B))).card = 2*k := by
    rw [card_insert_of_notMem vn,card_union_of_disjoint ds,
      card_union_of_disjoint at',card_union_of_disjoint rb]
    omega
  have xp := hT xt
  have ax := canAccess (h.zw (pz xp)) (card_pos.mp (by rw [h.lc]; omega)) (pureAt xp)
  apply h.toPole.flip.extend sub sz arc ax
  have rem : P \ T ⊆ W \ insert v ((A ∪ T) ∪ (R ∪ B)) := by
    intro i hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    have iz := pz hi
    have nc := miss h.cz.symm iz
    exact mem_sdiff.mpr ⟨h.zw iz,missIns (ne_of_mem_of_not_mem iz vz) (notMem_union.mpr
      ⟨notMem_union.mpr ⟨fun ha => nc (ac ha),ni⟩,
        notMem_union.mpr ⟨miss pr hi,fun hb => nc (bc hb)⟩⟩)⟩
  apply contacts _ rem
  have := h.zz
  have := (memL.mp hv).2
  have := p.split c v Z
  have big : (nbr (p.E (!c)) v Z).card ≤ (nbr (p.E (!c)) v P).card + R.card :=
    lose _ _ _ _
  have := lose (p.E (!c)) v P T
  omega

lemma finish (hl : (lows p c C Z m).card < k)
    (hr : m ≤ (Z \ access p c L Z).card+1) : False := by
  let H := C \ lows p c C Z m
  let X := H.image f
  let Y := X.image f
  have hc : H ⊆ C := sdiff_subset
  have xp : X ⊆ C \ access p c L C := image_subset_iff.mpr (fun _ hi => h.nextPure hi)
  have xc : X ⊆ C := Subset.trans xp sdiff_subset
  have yc : Y ⊆ C := image_subset_iff.mpr (fun _ hi => h.tour.step (xc hi))
  have xx : X.card = H.card := card_image_of_injOn (h.tour.inj.mono hc)
  have yy : Y.card = X.card := card_image_of_injOn (h.tour.inj.mono xc)
  have xh : X.card+(lows p c C Z m).card = 2*k := by
    rw [xx]; exact (card_sdiff_add_card_eq_card lsub).trans h.size
  have e (i) (hi : i ∈ Y) (j) (hj : j ∈ access p c L Z) : p.E (!c) i j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact h.nextTwo hb hj
  by_cases hs : k ≤ (access p c L Z).card
  · exact h.enough xp rfl yc (by omega) yy.symm e hs hr
  exact h.short yc (by omega) e hl (h.count xp xh) (by omega)

lemma reserved (hp : P ⊆ W \ access p c L W)
    (he : P.card = min (m-1) (W \ access p c L W).card) (hd : Disjoint C P) : False := by
  by_cases hl : k ≤ (lows p c C Z m).card
  · obtain ⟨_,_,_,w,h',h''⟩ := h.change hl
    exact w.finish h' (by omega)
  apply h.finish (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C \ lows p c C Z m).card by
    rw [card_sdiff_of_subset lsub,h.size]; omega)
  have ip := h.nextPure hi
  have it := insert_subset (pureSub h.cw ip) hp
  have big := card_le_card it
  rw [card_insert_of_notMem (miss hd (mem_sdiff.mp ip).1)] at big
  have sub : P ⊆ Z \ access p c L Z := by
    intro x hx
    apply pureTo _ (pureAt (hp hx))
    rw [← h.sum]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hp hx)).1,miss hd.symm hx⟩
  have := card_le_card sub
  omega

end Wheel

/-- Polarized pairs are impossible. Reserve up to m-1 pure points in
each color, then find a monochromatic even cycle in the remainder. -/
lemma Pole.impossible (h : Pole p c S L W u b n m k r) : False := by
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (min_le_right (m-1) (W \ access p c L W).card)
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq (min_le_right (m-1) (W \ access p (!c) L W).card)
  have size : 3*k ≤ (W \ (P ∪ Q)).card := by
    have := diffBound W (P ∪ Q); have := card_union_le P Q
    have := h.wc; have := h.hr'; have := h.hm; omega
  obtain ⟨d,C,hc,he,s⟩ := even_cycle p h.hp size
  obtain ⟨f,t⟩ := s.orient
  have cw := Subset.trans hc sdiff_subset
  obtain ⟨dp,dq⟩ := disjoint_union_right.mp (Disjoint.mono_left hc sdiff_disjoint)
  by_cases eq : d = c
  · subst d
    exact (Wheel.mk h cw rfl he t).reserved hP hp dp
  have : d = !c := by cases c <;> cases d <;> simp_all
  rw [this] at t
  exact (Wheel.mk h.flip cw rfl he t).reserved hQ hq dq

end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- Count a directed cut with multiplicity, once at each starting point. -/
noncomputable def links (E : V → V → Prop) (A B : Finset V) :=
  ∑ i ∈ A, (nbr E i B).card

omit [DecidableEq V] in
lemma linksFlip (E : V → V → Prop) (A B : Finset V) :
    links E A B = links (fun i j => E j i) B A := by
  simp only [links,nbr,card_filter]
  rw [sum_comm]

omit [DecidableEq V] in
lemma linksSym (s : ∀ ⦃i j⦄, E i j → E j i) (A B : Finset V) :
    links E A B = links E B A := by
  rw [linksFlip,show (fun i j => E j i) = E by
    funext i j; exact propext ⟨fun h => s h,fun h => s h⟩]

omit [DecidableEq V] in
lemma linksLe (h : ∀ i ∈ A, (nbr E i B).card ≤ k) : links E A B ≤ A.card*k := by
  simpa [links] using sum_le_sum h

omit [DecidableEq V] in
lemma linksGe (h : ∀ i ∈ A, k ≤ (nbr E i B).card + (nbr E i C).card) :
    A.card*k ≤ links E A B + links E A C := by
  simpa [links,sum_add_distrib] using sum_le_sum h

/-- A broom has a simple path and a leaf quota at its final point. -/
def Broom (E : V → V → Prop) (S : Finset V) (m k : ℕ) : Prop :=
  ∃ U ⊆ S, U.card = k ∧ ∃ x y, Arc E U x y ∧ m ≤ (nbr E y (S \ U)).card

namespace Broom
variable {t : V → ℤ}

/-- Open cyclic interval for an injective ranking. Negating the ranking
reverses orientation. -/
noncomputable def arcSet (t : V → ℤ) (S : Finset V) (x y : V) :=
  S.filter (fun z => t x < t z ∧ t z < t y ∨
    t z < t y ∧ t y < t x ∨ t y < t x ∧ t x < t z)

omit [DecidableEq V] in
lemma arc_mem : z ∈ arcSet t S x y ↔ z ∈ S ∧
    (t x < t z ∧ t z < t y ∨ t z < t y ∧ t y < t x ∨ t y < t x ∧ t x < t z) :=
  mem_filter

omit [DecidableEq V] in
lemma inside (hz : z ∈ arcSet t S x y) : z ≠ x ∧ z ≠ y := by
  have hh := (arc_mem.mp hz).2
  constructor <;> intro e <;> subst z <;> omega

omit [DecidableEq V] in
lemma nested (hz : z ∈ arcSet t S x y) :
    arcSet (-t) S y z ⊆ arcSet t S x y := by
  intro i hi
  obtain ⟨hi,hh⟩ := arc_mem.mp hi
  have := (arc_mem.mp hz).2
  simp only [Pi.neg_apply] at hh
  exact arc_mem.mpr ⟨hi,by omega⟩

/-- For any list of candidates different from y choose a point whose
interval up to y contains every other candidate. -/
lemma outer (ht : Function.Injective t) (ha : A.Nonempty) (hs : A ⊆ S) (hy : y ∉ A) :
    ∃ x ∈ A, A.erase x ⊆ arcSet t S x y := by
  let B := A.filter (fun i => t y < t i)
  by_cases h : B.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image B t h
    obtain ⟨xa,hx⟩ := mem_filter.mp hx
    refine ⟨x,xa,?_⟩
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have := ht.ne ne
    have := ht.ne (ne_of_mem_of_not_mem hi hy)
    refine arc_mem.mpr ⟨hs hi,?_⟩
    by_cases h' : t y < t i
    · have := hmin i (mem_filter.mpr ⟨hi,h'⟩); omega
    omega
  obtain ⟨x,hx,hmin⟩ := exists_min_image A t ha
  refine ⟨x,hx,?_⟩
  intro i hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  have := ht.ne ne
  have := ht.ne (ne_of_mem_of_not_mem hi hy)
  have := hmin i hi
  have : ¬ t y < t i := fun e => h ⟨_,mem_filter.mpr ⟨hi,e⟩⟩
  exact arc_mem.mpr ⟨hs hi,by omega⟩

/-- After edge xy, y is active. The subsequent path points U and
all leaves must be in the open interval from x to y. -/
def Good (E : V → V → Prop) (S : Finset V) (t : V → ℤ) (m d : ℕ) (x y : V) : Prop :=
  ∃ U ⊆ arcSet t S x y, U.card = d ∧ ∃ a,
    Arc E (insert y U) y a ∧ m ≤ (nbr E a (arcSet t S x y \ U)).card

def Bad (E : V → V → Prop) (S : Finset V) (t : V → ℤ) (m d : ℕ) (y x : V) : Prop :=
  E y x ∧ ¬ Good E S t m d x y

lemma advance (hz : z ∈ arcSet t S x y) (e : E y z) (hh : Good E S (-t) m d y z) :
    Good E S t m (d+1) x y := by
  obtain ⟨U,hU,hu,a,q,deg⟩ := hh
  have zu : z ∉ U := fun hi => (inside (hU hi)).2 rfl
  have sub := insert_subset hz (Subset.trans hU (nested hz))
  have yu : y ∉ insert z U := fun h => (inside (sub h)).2 rfl
  refine ⟨_,sub,by rw [card_insert_of_notMem zu,hu],a,.cons yu e q,contacts deg ?_⟩
  intro i hi
  obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨nested hz hi,missIns (inside hi).2 hno⟩

lemma toBroom (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (e : E x y)
    (hh : Good E S t m d x y) : Broom E S m (d+2) := by
  obtain ⟨U,hU,hu,a,q,deg⟩ := hh
  have xu : x ∉ insert y U := missIns hne (fun hi => (inside (hU hi)).1 rfl)
  have yu : y ∉ U := fun hi => (inside (hU hi)).2 rfl
  have sub := insert_subset hx (insert_subset hy
    (Subset.trans hU (show arcSet t S x y ⊆ S from filter_subset ..)))
  refine ⟨_,sub,by rw [card_insert_of_notMem xu,card_insert_of_notMem yu,hu],
    x,a,.cons xu e q,contacts deg ?_⟩
  intro i hi
  obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨(arc_mem.mp hi).1,missIns (inside hi).1 (missIns (inside hi).2 hno)⟩

lemma initial (h : ∀ i, ¬ E i i) (ht : Function.Injective t) (y : V) :
    (nbr (Bad E S t m 0) y S).card ≤ m := by
  let A := nbr (Bad E S t m 0) y S
  change A.card ≤ m
  by_contra! hbig
  have hy : y ∉ A := fun he => h y (mem_nbr.mp he).2.1
  obtain ⟨x,hx,hs⟩ := outer ht (card_pos.mp (by omega : 0 < A.card)) nbr_sub hy
  apply (mem_nbr.mp hx).2.2
  refine ⟨∅,empty_subset _,card_empty,y,by simpa using Arc.point (E:=E) y,?_⟩
  rw [sdiff_empty]
  apply le_trans _ (card_le_card (show A.erase x ⊆ nbr E y (arcSet t S x y) from ?_))
  · have := card_erase_add_one hx; omega
  intro i hi
  exact mem_nbr.mpr ⟨hs hi,(mem_nbr.mp (mem_erase.mp hi).2).2.1⟩

lemma advanceCount (s : ∀ ⦃i j⦄, E i j → E j i) (h : ∀ i, ¬ E i i)
    (ht : Function.Injective t) (y : V) :
    (nbr (Bad E S t m (d+1)) y S).card ≤
      (nbr (fun i j => Bad E S (-t) m d j i) y S).card + 1 := by
  let A := nbr (Bad E S t m (d+1)) y S
  let B := nbr (fun i j => Bad E S (-t) m d j i) y S
  change A.card ≤ B.card + 1
  by_contra! hbig
  have hy : y ∉ A := fun he => h y (mem_nbr.mp he).2.1
  obtain ⟨x,hx,hs⟩ := outer ht (card_pos.mp (by omega : 0 < A.card)) nbr_sub hy
  have sub : A.erase x ⊆ B := by
    intro z hz
    obtain ⟨zs,ez,_⟩ := mem_nbr.mp (mem_erase.mp hz).2
    exact mem_nbr.mpr ⟨zs,s ez,fun good => (mem_nbr.mp hx).2.2 (advance (hs hz) ez good)⟩
  have := card_le_card sub; have := card_erase_add_one hx; omega

lemma failures (s : ∀ ⦃i j⦄, E i j → E j i) (h : ∀ i, ¬ E i i)
    (ht : Function.Injective t) : links (Bad E S t m d) S S ≤ S.card*(m+d) := by
  induction d generalizing t with
  | zero => exact linksLe (fun i _ => initial h ht i)
  | succ d ih =>
    have step := sum_le_sum (s:=S) (fun i _ => advanceCount (S:=S) (m:=m) (d:=d) s h ht i)
    have ht' : Function.Injective (-t) := fun i j he => ht (neg_injective he)
    have bound := ih ht'
    rw [linksFlip] at bound
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at step
    unfold links at *
    rw [← Nat.add_assoc,Nat.mul_add,Nat.mul_one]
    exact step.trans (Nat.add_le_add_right bound _)

/-- Cunzhe Li's cyclic interval proof of the sharp average-degree
threshold for a broom. The total counts oriented edges. -/
lemma bound [Fintype V] (s : ∀ ⦃i j⦄, E i j → E j i) (h : ∀ i, ¬ E i i)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hb : ¬ Broom E S m k) :
    links E S S ≤ S.card*(m+k-2) := by
  by_cases hk' : k = 1
  · subst k
    apply linksLe
    intro i hi
    apply le_of_not_gt
    intro he
    apply hb
    refine ⟨{i},singleton_subset_iff.mpr hi,card_singleton _,i,i,.point _,?_⟩
    rw [sdiff_singleton_eq_erase,nbr_erase_no (h i)]
    omega
  let t (i : V) : ℤ := ((Fintype.equivFin V i).val : ℤ)
  have ht : Function.Injective t := by
    intro i j e
    unfold t at e
    exact (Fintype.equivFin V).injective (Fin.ext (by exact_mod_cast e))
  have sub (y) (hy : y ∈ S) : nbr E y S ⊆ nbr (Bad E S t m (k-2)) y S := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_nbr.mp hx
    refine mem_nbr.mpr ⟨hx,e,fun good => hb ?_⟩
    have ne : x ≠ y := by intro he; subst x; exact h y e
    have q := toBroom hx hy ne (s e) good
    rwa [show k-2+2 = k by omega] at q
  rw [show m+k-2 = m+(k-2) by omega]
  exact (sum_le_sum (fun i hi => card_le_card (sub i hi))).trans (failures s h ht)

end Broom
end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- For degree counts ignore diagonal colors. -/
def adj (p : Paint V) (c : Bool) (x y : V) := x ≠ y ∧ p.E c x y

omit [DecidableEq V] in
lemma symAdj (p : Paint V) (c : Bool) ⦃i j⦄ (e : adj p c i j) :
    adj p c j i := ⟨e.1.symm,p.sym _ e.2⟩

omit [DecidableEq V] in
lemma noLoop (p : Paint V) (c : Bool) (i) : ¬ adj p c i i := fun e => e.1 rfl

omit [DecidableEq V] in
lemma adjSub : nbr (adj p c) x S ⊆ nbr (p.E c) x S := by
  intro i hi
  obtain ⟨hi,_,e⟩ := mem_nbr.mp hi
  exact mem_nbr.mpr ⟨hi,e⟩

lemma adjSplit (p : Paint V) (c : Bool) (x : V) (S : Finset V) :
    (nbr (adj p c) x S).card + (nbr (adj p (!c)) x S).card = (S.erase x).card := by
  have eq (b) : nbr (adj p b) x S = nbr (p.E b) x (S.erase x) := by
    ext i; simp only [mem_nbr,mem_erase,adj,ne_comm (a:=i)]; tauto
  rw [eq,eq,p.split]

lemma adjCut (hd : Disjoint A B) (p : Paint V) (c : Bool) :
    links (adj p c) A B + links (adj p (!c)) A B = A.card*B.card := by
  unfold links
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ A, B.card := sum_congr rfl fun i hi => by
      rw [adjSplit,erase_eq_of_notMem (miss hd hi)]
    _ = _ := by simp

lemma adjPath (hx : x ∈ X) (h : ∀ i ∈ X, d ≤ (nbr (adj p c) i X).card+1)
    (hd : 1 ≤ d) : ∃ U ⊆ X, U.card = d ∧ ∃ y, Arc (p.E c) U x y := by
  induction d,hd using Nat.le_induction with
  | base => exact ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,x,.point _⟩
  | succ d _ ih =>
    obtain ⟨U,hU,hu,y,q⟩ := ih (fun i hi => by have := h i hi; omega)
    have hlt : (U.erase y).card < (nbr (adj p c) y X).card := by
      have := h y (hU q.last); have := card_erase_add_one q.last; omega
    obtain ⟨i,hi,he⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hi,ne,e⟩ := mem_nbr.mp hi
    have ni : i ∉ U := fun hi => he (mem_erase.mpr ⟨ne.symm,hi⟩)
    exact ⟨insert i U,insert_subset hi hU,by rw [card_insert_of_notMem ni,hu],i,q.snoc ni e⟩

/-- At the vertex u and color c attaining maximum degree, A is its
c-neighbourhood, B its opposite neighbourhood. The parameter l is
the excess over n+k-1. -/
structure Peak (p : Paint V) (c : Bool) (S A B : Finset V) (u : V) (n m k r l : ℕ) : Prop where
  hm : 2 ≤ m
  hn : m ≤ n
  hk : k ≤ n
  hp : 3 ≤ k
  hr : n ≤ r
  hr' : 2*m+k ≤ r
  sz : S.card+1 = n+r+2*k
  root : u ∈ S
  red : A = nbr (adj p c) u S
  blue : B = nbr (adj p (!c)) u S
  ca : A.card+1 = n+k+l
  cb : B.card+1+l = r+k
  ab : B.card ≤ A.card
  large : ∀ (d : Bool), ∀ i ∈ S, B.card ≤ (nbr (adj p d) i S).card
  bad : ¬ Linked p S n m k

namespace Peak
variable (h : Peak p c S A B u n m k r l)
include h

lemma asub : A ⊆ S := h.red ▸ nbr_sub
lemma bsub : B ⊆ S := h.blue ▸ nbr_sub
lemma ua : u ∉ A := by rw [h.red]; exact fun hi => noLoop _ _ _ (mem_nbr.mp hi).2
lemma ub : u ∉ B := by rw [h.blue]; exact fun hi => noLoop _ _ _ (mem_nbr.mp hi).2

lemma ea (hi : i ∈ A) : p.E c u i := (mem_nbr.mp (h.red ▸ hi)).2.2
lemma eb (hi : i ∈ B) : p.E (!c) u i := (mem_nbr.mp (h.blue ▸ hi)).2.2
lemma dis : Disjoint A B := disjoint_left.mpr fun _ hi hj => (p.opp ..).mp (h.eb hj) (h.ea hi)

lemma union : A ∪ B = S.erase u := by
  apply eq_of_subset_of_card_le (erSub (union_subset h.asub h.bsub) (notMem_union.mpr ⟨h.ua,h.ub⟩))
  rw [card_union_of_disjoint h.dis,card_erase_of_mem h.root]
  have := h.sz; have := h.ca; have := h.cb; omega

lemma switch (hz : l = 0) : Peak p (!c) S B A u n m k r l := by
  have := h.hr; have := h.ca; have := h.cb; have := h.ab
  refine ⟨h.hm,h.hn,h.hk,h.hp,h.hr,h.hr',h.sz,h.root,h.blue,by simpa using h.red,
    by omega,by omega,by omega,?_,h.bad⟩
  intro d i hi; have := h.large d i hi; omega

/-- More than n opposite contacts in A would supply the forbidden
polarized pair. -/
lemma few (hi : i ∈ A ∪ B) : (nbr (adj p (!c)) i A).card ≤ n := by
  by_contra! hbig
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (show n+1 ≤ (nbr (adj p (!c)) i A).card by omega)
  have la := Subset.trans hL nbr_sub
  have ls := Subset.trans la h.asub
  have ul : u ∉ L := fun hu => h.ua (la hu)
  have il : i ∉ L := fun hj => noLoop _ _ _ (mem_nbr.mp (hL hj)).2
  rw [h.union] at hi
  obtain ⟨ne,hs⟩ := mem_erase.mp hi
  let W := (S \ L) \ {u,i}
  have sub : W ⊆ S \ L := sdiff_subset
  have pair : ({u,i} : Finset V) ⊆ S \ L := insert_subset (mem_sdiff.mpr ⟨h.root,ul⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs,il⟩))
  have hk := h.hp
  have hw : W.card+2 = r+2*(k-1) := by
    unfold W
    rw [card_sdiff_of_subset pair,card_sdiff_of_subset ls,card_pair ne.symm]
    have := h.sz; omega
  have uw : u ∉ W := fun hw => (mem_sdiff.mp hw).2 (by simp)
  have iw : i ∉ W := fun hw => (mem_sdiff.mp hw).2 (by simp)
  apply (Pole.mk h.hm h.hn (by have := h.hk; omega : k-1+1 ≤ n) (by omega)
    h.hr (by have := h.hr'; omega) (by have := h.sz; omega) ls hl
    (Subset.trans sub sdiff_subset) hw (Disjoint.mono_left sub sdiff_disjoint)
    h.root hs ne.symm ul il uw iw (fun _ hj => h.ea (la hj))
    (fun _ hj => (mem_nbr.mp (hL hj)).2.2) ?_).impossible
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact h.bad

lemma inA (hi : i ∈ A) : k+l ≤ (nbr (adj p c) i A).card+2 := by
  have := h.few (mem_union_left B hi)
  have := adjSplit p c i A
  have := card_erase_add_one hi
  have := h.ca
  omega

lemma fromB (hi : i ∈ B) : k+l ≤ (nbr (adj p c) i A).card+1 := by
  have := h.few (mem_union_right _ hi)
  have hh := adjSplit p c i A
  rw [erase_eq_of_notMem (miss h.dis.symm hi)] at hh
  have := h.ca
  omega

lemma grow (hx : x ∈ A \ R) (hd : 1 ≤ d) (hu : d+R.card+1 ≤ k+l) :
    ∃ U ⊆ A \ R, U.card = d ∧ ∃ y, Arc (p.E c) U x y := by
  apply adjPath hx _ hd
  intro i hi
  have := h.inA (mem_sdiff.mp hi).1
  have := lose (adj p c) i A R
  omega

/-- Append u and use reserved A-neighbours R and unused B-neighbours
at x. All remaining A-neighbours are available at u. -/
lemma attach (hu : U ⊆ A \ R) (ht : T ⊆ B) (hr : R ⊆ nbr (adj p c) x A)
    (hy : y ∈ A) (q : Arc (p.E c) (U ∪ T) x y)
    (sz : U.card+T.card+1 = 2*k) (big : n+U.card+R.card ≤ A.card)
    (leaf : m ≤ R.card + (nbr (adj p c) x (B \ T)).card) : False := by
  have ua : U ⊆ A := Subset.trans hu sdiff_subset
  have ra := Subset.trans hr nbr_sub
  have du := Disjoint.mono_left hu sdiff_disjoint
  have d := Disjoint.mono ua ht h.dis
  have uan : u ∉ U := fun hi => h.ua (ua hi)
  have ubn : u ∉ T := fun hi => h.ub (ht hi)
  have un := notMem_union.mpr ⟨uan,ubn⟩
  have arc := Arc.cons un (h.ea hy) (q.flip (p.sym c))
  have sub := insert_subset h.root (union_subset (Subset.trans ua h.asub) (Subset.trans ht h.bsub))
  have eq : (insert u (U ∪ T)).card = 2*k := by
    rw [card_insert_of_notMem un,card_union_of_disjoint d,sz]
  let D := A \ (U ∪ R)
  have da : D ⊆ A := sdiff_subset
  have rem := subRem h.asub h.bsub h.dis ua ht
  have remD : D ⊆ S \ insert u (U ∪ T) :=
    remIns (Subset.trans (sdiff_subset_sdiff (Subset.rfl : A ⊆ A) subset_union_left)
      (Subset.trans subset_union_left rem)) (fun hi => h.ua (da hi))
  have remR : R ⊆ S \ insert u (U ∪ T) :=
    remIns (Subset.trans (diffSub ra du.symm) (Subset.trans subset_union_left rem))
      (fun hi => h.ua (ra hi))
  let F := nbr (adj p c) x (B \ T)
  have fb : F ⊆ B := Subset.trans nbr_sub sdiff_subset
  have remF : F ⊆ S \ insert u (U ∪ T) :=
    remIns (Subset.trans nbr_sub (Subset.trans subset_union_right rem)) (fun hi => h.ub (fb hi))
  have dr : Disjoint D R := Disjoint.mono_right subset_union_right sdiff_disjoint
  have sep := disjoint_union_right.mpr ⟨dr,Disjoint.mono da fb h.dis⟩
  apply h.bad
  apply separateLeaves sub eq arc remD (union_subset remR remF) sep
  · rw [allNbr (fun _ hi => h.ea (da hi))]
    unfold D
    rw [card_sdiff_of_subset (union_subset ua ra),card_union_of_disjoint du]; omega
  have deg (i) (hi : i ∈ R ∪ F) : p.E c x i := by
    rcases mem_union.mp hi with hi|hi
    · exact (mem_nbr.mp (hr hi)).2.2
    exact (mem_nbr.mp hi).2.2
  rw [allNbr deg,card_union_of_disjoint (Disjoint.mono ra fb h.dis)]
  exact leaf

lemma attachB (hu : U ⊆ A) (ht : T ⊆ B) (hy : y ∈ A) (q : Arc (p.E c) (U ∪ T) x y)
    (sz : U.card+T.card+1 = 2*k) (big : U.card+1 ≤ k+l)
    (leaf : m ≤ (nbr (adj p c) x (B \ T)).card) : False := by
  apply h.attach (R:=∅) (by simpa) ht (empty_subset _) hy q sz
  · rw [card_empty]; have := h.ca; omega
  simpa

/-- At excess l≥k, if the final vertex in A has enough contacts
in B, reserve the remainder in A first. -/
lemma highA (hl : k ≤ l) (hx : x ∈ A) :
    l+(nbr (adj p c) x B).card < m+k := by
  by_contra! hbig
  have hk := h.hp
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq
    (show m-(nbr (adj p c) x B).card ≤ (nbr (adj p c) x A).card by
      have := h.inA hx; omega)
  have xr : x ∈ A \ R := mem_sdiff.mpr ⟨hx,fun he => noLoop _ _ _ (mem_nbr.mp (hR he)).2⟩
  obtain ⟨U,hU,hu,y,q⟩ := h.grow xr (by omega : 1 ≤ 2*k-1) (by omega)
  have hy := (mem_sdiff.mp (hU q.last)).1
  apply h.attach hU (empty_subset B) hR hy (by simpa using q)
  · rw [card_empty]; omega
  · have := h.ca; omega
  rw [sdiff_empty]; omega

lemma highB (hl : k ≤ l) (hx : x ∈ B) :
    l+1+(nbr (adj p c) x B).card < m+k := by
  by_contra! hbig
  have hk := h.hp
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq
    (show m-(nbr (adj p c) x B).card ≤ (nbr (adj p c) x A).card by
      have := h.fromB hx; omega)
  obtain ⟨z,hz,zr⟩ := exists_mem_notMem_of_card_lt_card
    (show R.card < (nbr (adj p c) x A).card by have := h.fromB hx; omega)
  obtain ⟨za,_,e⟩ := mem_nbr.mp hz
  obtain ⟨U,hU,hu,y,q⟩ := h.grow (mem_sdiff.mpr ⟨za,zr⟩) (by omega : 1 ≤ 2*k-2) (by omega)
  have hy := (mem_sdiff.mp (hU q.last)).1
  have xu : x ∉ U := fun hi => miss h.dis.symm hx (mem_sdiff.mp (hU hi)).1
  have arc := Arc.cons xu e q
  apply h.attach hU (singleton_subset_iff.mpr hx) hR hy (by simpa using arc)
  · rw [card_singleton]; omega
  · have := h.ca; omega
  rw [sdiff_singleton_eq_erase,nbr_erase_no (noLoop p c x)]; omega

lemma sumLower : B.card*B.card ≤ links (adj p c) B B + links (adj p c) B A := by
  apply linksGe
  intro i hi
  have no : ¬ adj p c i u := fun e => (p.opp ..).mp (h.eb hi) (p.sym _ e.2)
  have he := h.large c i (h.bsub hi)
  rw [← nbr_erase_no (U:=S) no,← h.union, nbr_union] at he
  rw [Nat.add_comm]
  exact he.trans (card_union_le ..)

lemma high (hl : k ≤ l) : False := by
  let z := m+k-l
  have ha := h.ca; have hb := h.cb; have hp := h.hp
  have hr := h.hr; have hr' := h.hr'
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  have := h.highA hl hi
  have bp : 0 < B.card := by omega
  have ua : links (adj p c) A B ≤ A.card*(z-1) := linksLe (fun i hi => by
    have := h.highA hl hi; unfold z; omega)
  have ub : links (adj p c) B B ≤ B.card*(z-2) := linksLe (fun i hi => by
    have := h.highB hl hi; unfold z; omega)
  have lower := h.sumLower
  rw [linksSym (symAdj p c) B A] at lower
  have m1 := Nat.mul_le_mul_right (z-1) (show A.card ≤ B.card+2*l by omega)
  have m2 := Nat.mul_le_mul_left l (show 2*(z-1) ≤ B.card by unfold z; omega)
  have m3 := Nat.mul_lt_mul_of_pos_left
    (show (z-2)+(z-1)+l < B.card by unfold z; omega) bp
  linarith only [m1,m2,m3,ua,ub,lower]

lemma noBroom (hl : l < k) : ¬ Broom (adj p c) B m (k-l) := by
  rintro ⟨T,hT,ht,t,x,q,deg⟩
  have hk := h.hp
  have tb := hT q.first
  obtain ⟨z,hz⟩ := card_pos.mp
    (by have := h.fromB tb; omega : 0 < (nbr (adj p c) t A).card)
  obtain ⟨za,_,e⟩ := mem_nbr.mp hz
  obtain ⟨U,hU,hu,y,s⟩ := h.grow (R:=∅) (by simpa using za)
    (by omega : 1 ≤ k+l-1) (by rw [card_empty]; omega)
  rw [sdiff_empty] at hU
  have path := q.weaken (F:=p.E c) (fun _ _ _ _ h => h.2)
  have arc := (path.flip (p.sym c)).glue s (Disjoint.mono hT hU h.dis.symm) e
  rw [union_comm] at arc
  exact h.attachB hU hT (hU s.last) arc (by omega) (by omega) deg

lemma cutBound [Fintype V] (hl : l < k) :
    B.card*(r-m+1) ≤ links (adj p c) A B := by
  have ub := Broom.bound (symAdj p c) (noLoop p c) (by have := h.hm; omega)
    (by omega) (h.noBroom hl)
  have lower := h.sumLower
  rw [linksSym (symAdj p c) B A] at lower
  have eq : B.card = (m+(k-l)-2)+(r-m+1) := by
    have := h.hm; have := h.cb; have := h.hr'; omega
  have bb := congrArg (B.card * ·) eq
  rw [Nat.mul_add] at bb
  omega

lemma zero [Fintype V] (hz : l = 0) : False := by
  have ca := h.ca; have cb := h.cb; have hr := h.hr; have hr' := h.hr'
  have hp := h.hp; have ab := h.ab
  have ua := h.cutBound (by omega)
  have ub := (h.switch hz).cutBound (by omega)
  rw [linksSym (symAdj p (!c)) B A] at ub
  have sum := Nat.add_le_add ua ub
  rw [adjCut h.dis,show A.card = B.card by omega,← Nat.mul_add] at sum
  exact (Nat.mul_lt_mul_of_pos_left
    (show B.card < r-m+1+(r-m+1) by omega) (show 0 < B.card by omega)).not_ge sum

/-- Some point in A has at least m+t contacts in B when t=k-l
and the excess l is strictly between 0 and k. -/
lemma prolific [Fintype V] (hl : l < k) :
    ∃ x ∈ A, m+(k-l) ≤ (nbr (adj p c) x B).card := by
  by_contra! hno
  have ub : links (adj p c) A B ≤ A.card*(m+(k-l)-1) :=
    linksLe (fun i hi => by have := hno i hi; omega)
  have lower := (h.cutBound hl).trans ub
  have ca := h.ca; have cb := h.cb; have hr := h.hr; have hr' := h.hr'; have hm := h.hm
  let t := k-l
  have ht : t+l = k := by unfold t; omega
  let e := r-(2*m+k)
  have he : 2*m+k+e = r := by unfold e; omega
  have ua := Nat.mul_le_mul_right (m+(k-l)-1)
    (show A.card ≤ r+k+l-1 by omega)
  have bad := lower.trans ua
  rw [show B.card = 2*m+k+e+t-1 by omega,
    show r-m+1 = m+k+e+1 by omega,show r+k+l-1 = 2*m+k+e+k+l-1 by omega,
    show k-l = t by omega] at bad
  -- Cancel the two positive subtractions before expanding products.
  have hm' : 1 ≤ m := by omega
  have h1 : 1 ≤ 2*m+k+e+t := by omega
  have h2 : 1 ≤ 2*m+k+e+k+l := by omega
  have h3 : 1 ≤ m+t := by omega
  zify [h1,h2,h3] at bad
  have ht' : (k : ℤ) = t+l := by omega
  rw [ht'] at bad
  have pos : (0 : ℤ) ≤ 2*e*(l+m+(t : ℤ))+e+3*l+4*t := by positivity
  have low : (2 : ℤ) ≤ m := by omega
  linarith only [bad,pos,low,sq_nonneg (l : ℤ),sq_nonneg (e : ℤ)]

end Peak
end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- Record the successors on an open path, using a formal closing
edge merely to make the successor map injective. -/
lemma markArc (q : Arc E U x y) (a : V) :
    ∃ f : V → V, f y = a ∧ Arc (fun i j => f i = j ∧ E i j) U x y := by
  induction q with
  | point => exact ⟨fun _ => a,rfl,.point _⟩
  | @cons i j z U hi e q ih =>
    obtain ⟨f,hf,r⟩ := ih
    refine ⟨fun b => if b = i then j else f b,?_,.cons hi ⟨by simp,e⟩ ?_⟩
    · simpa [ne_of_mem_of_not_mem q.last hi] using hf
    apply r.weaken
    intro b hb c _ e
    simpa [ne_of_mem_of_not_mem hb hi] using e

lemma successors (q : Arc E U x y) :
    ∃ f : V → V, Set.InjOn f ↑U ∧ Arc (fun i j => f i = j ∧ E i j) U x y := by
  obtain ⟨f,hf,r⟩ := markArc q x
  have t := r.weaken (F:=fun i j => f i = j) (fun _ _ _ _ h => h.1)
  obtain ⟨g,_,s⟩ := t.orientClosing hf
  refine ⟨f,?_,r⟩
  intro i hi j hj e
  exact s.inj hi hj ((s.edge _ hi).symm.trans (e.trans (s.edge _ hj)))

/-- Steps with no two consecutive points from A. -/
def Step (p : Paint V) (c : Bool) (B : Finset V) (i j : V) :=
  adj p c i j ∧ (i ∈ B ∨ j ∈ B)

omit [DecidableEq V] in
lemma symStep (p : Paint V) (c : Bool) (B : Finset V) ⦃i j⦄ (e : Step p c B i j) :
    Step p c B j i := ⟨symAdj _ _ e.1,e.2.symm⟩

structure Visit (p : Paint V) (c : Bool) (A B X Y : Finset V) (x v : V) : Prop where
  xa : X ⊆ A
  yb : Y ⊆ B
  xx : x ∈ X
  vy : v ∈ Y
  len : X.card ≤ Y.card
  path : Arc (Step p c B) (X ∪ Y) x v

def Visits (p : Paint V) (c : Bool) (A B : Finset V) (x : V) (d : ℕ) :=
  ∃ X Y v, Visit p c A B X Y x v ∧ Y.card = d

namespace Visit
variable (q : Visit p c A B X Y x v)
include q

lemma forward (hd : Disjoint A B) (hi : i ∈ B \ Y) (e : adj p c v i) : Visits p c A B x (Y.card+1) := by
  obtain ⟨ib,iy⟩ := mem_sdiff.mp hi
  have ix : i ∉ X := fun h => miss hd.symm ib (q.xa h)
  refine ⟨X,insert i Y,i,⟨q.xa,insert_subset ib q.yb,q.xx,mem_insert_self ..,?_,?_⟩,
    card_insert_of_notMem iy⟩
  · rw [card_insert_of_notMem iy]; have := q.len; omega
  rw [union_insert]
  exact q.path.snoc (notMem_union.mpr ⟨ix,iy⟩) ⟨e,Or.inr ib⟩

lemma across (hd : Disjoint A B) (ha : a ∈ A \ X) (hi : i ∈ B \ Y)
    (e : adj p c v a) (g : adj p c a i) : Visits p c A B x (Y.card+1) := by
  obtain ⟨aa,ax⟩ := mem_sdiff.mp ha
  obtain ⟨ib,iy⟩ := mem_sdiff.mp hi
  have an := notMem_union.mpr ⟨ax,fun h => miss hd aa (q.yb h)⟩
  have ip := notMem_union.mpr ⟨fun h => miss hd.symm ib (q.xa h),iy⟩
  have q' := q.path.snoc an ⟨e,Or.inl (q.yb q.vy)⟩
  have q'' := q'.snoc (missIns g.1.symm ip) ⟨g,Or.inr ib⟩
  refine ⟨insert a X,insert i Y,i,
    ⟨insert_subset aa q.xa,insert_subset ib q.yb,mem_insert_of_mem q.xx,mem_insert_self ..,?_,?_⟩,
    card_insert_of_notMem iy⟩
  · rw [card_insert_of_notMem ax,card_insert_of_notMem iy]; have := q.len; omega
  rw [union_insert,insert_union]
  exact q''

/-- Among paths with the same number of visits to B, consider one
with the fewest A-points. Every neighbour of the last point on the
path must have a B-successor, by a suffix reversal. -/
lemma onPath (hd : Disjoint A B)
    (least : ∀ X' Y' v', Visit p c A B X' Y' x v' → Y'.card = Y.card → X.card ≤ X'.card) :
    (nbr (adj p c) v (X ∪ Y)).card ≤ Y.card := by
  obtain ⟨f,hf,r⟩ := successors q.path
  have sub : (nbr (adj p c) v (X ∪ Y)).image f ⊆ Y := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,e⟩ := mem_nbr.mp hi
    obtain ⟨L,R,a,he,d,ql,⟨eq,es⟩,qr⟩ := r.cut hi e.1.symm
    rw [eq]
    have ar := qr.first
    have ax : a ∈ X ∪ Y := by rw [he]; exact mem_union_right _ ar
    rcases mem_union.mp ax with ax|ay
    · have nb := miss hd (q.xa ax)
      have ne : a ≠ v := (ne_of_mem_of_not_mem (q.yb q.vy) nb).symm
      obtain ⟨T,b,et,na,⟨_,eb⟩,qt⟩ := qr.uncons ne
      subst R
      have bb := eb.2.resolve_left nb
      have bt := qt.first
      have by' : b ∈ Y := by
        have hxy : b ∈ X ∪ Y := by rw [he]; exact mem_union_right _ (mem_insert_of_mem bt)
        exact (mem_union.mp hxy).resolve_left (fun h => miss hd.symm bb (q.xa h))
      have ib := es.2.resolve_right nb
      obtain ⟨al,dt⟩ := disjoint_insert_right.mp d
      have xa := ne_of_mem_of_not_mem ql.first al
      have ay : a ∉ Y := fun hi => nb (q.yb hi)
      have eq' : X.erase a ∪ Y = L ∪ T := by
        calc
          _ = (X ∪ Y).erase a := by
            ext j; simp only [mem_erase,mem_union]
            by_cases h : j = a
            · subst j; simp [ay]
            tauto
          _ = _ := by
            rw [he,union_insert,erase_insert (notMem_union.mpr ⟨al,na⟩)]
      have left := ql.weaken (F:=Step p c B) (fun _ _ _ _ h => h.2)
      have right := qt.weaken (F:=Step p c B) (fun _ _ _ _ h => h.2)
      have arc := left.glue (right.flip (symStep p c B)) dt ⟨symAdj _ _ e,Or.inl ib⟩
      rw [← eq'] at arc
      have size := card_erase_add_one ax
      have q' : Visit p c A B (X.erase a) Y x b :=
        ⟨Subset.trans (erase_subset ..) q.xa,q.yb,mem_erase.mpr ⟨xa,q.xx⟩,by',
          by have := q.len; omega,arc⟩
      have := least _ _ _ q' rfl
      omega
    exact ay
  have bound := card_le_card sub
  rw [card_image_of_injOn (hf.mono nbr_sub)] at bound
  exact bound

end Visit
namespace Peak
variable (h : Peak p c S A B u n m k r l)
include h

/-- Equality in the bound on opposite contacts creates a large
complete cut. Alternate in the cut and then append u. -/
lemma spareCut (hl : 1 ≤ l) (ha : G ⊆ A) (hb : H ⊆ B)
    (hg : k ≤ G.card) (hh : r ≤ H.card) (e : ∀ a ∈ G, ∀ b ∈ H, p.E c a b) : False := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hg
  have hk := h.hp; have hr := h.hr'
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have ua := Subset.trans hU ha
  obtain ⟨T,hT,ht,y,hy,q⟩ := zig (p.sym c) hx (Disjoint.mono ua hb h.dis) (by
    intro i hi j hj
    rw [allNbr (e _ (hU hi)),allNbr (e _ (hU hj)),inter_self]; omega)
  apply h.attachB ua (Subset.trans hT hb) (ua hy) q (by omega) (by omega)
  have sub : H \ T ⊆ nbr (adj p c) x (B \ T) := by
    intro i hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    have ne := ne_of_mem_of_not_mem (hb hi) (miss h.dis (ua hx))
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hb hi,ni⟩,ne.symm,e _ (hU hx) _ hi⟩
  have := card_le_card sub; have := diffBound H T; omega

lemma extendVisit (hl : 1 ≤ l) (hd : d < k-l) (q : Visits p c A B x d) :
    Visits p c A B x (d+1) := by
  let F (a : ℕ) := ∃ X Y v, Visit p c A B X Y x v ∧ Y.card = d ∧ X.card = a
  have ex : ∃ a, F a := by
    obtain ⟨X,Y,v,q,hy⟩ := q
    exact ⟨_,X,Y,v,q,hy,rfl⟩
  obtain ⟨X,Y,v,q,hy,hx⟩ := Nat.find_spec ex
  have bound := q.onPath h.dis (by
    intro X' Y' v' q' h'
    rw [hx]
    exact Nat.find_min' ex ⟨_,_,_,q',h'.trans hy,rfl⟩)
  by_contra hb
  have stop : ¬ Visits p c A B x (Y.card+1) := hy.symm ▸ hb
  let R := nbr (adj p c) v (A \ X)
  have ra : R ⊆ A := Subset.trans nbr_sub sdiff_subset
  have vb := q.yb q.vy
  have sub : nbr (adj p c) v (S \ (X ∪ Y)) ⊆ R := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_nbr.mp hi
    obtain ⟨is,ni⟩ := mem_sdiff.mp hi
    obtain ⟨ix,iy⟩ := notMem_union.mp ni
    have ne : i ≠ u := by
      intro he; subst i
      exact (p.opp ..).mp (h.eb vb) (p.sym _ e.2)
    have either : i ∈ A ∪ B := by rw [h.union]; exact mem_erase.mpr ⟨ne,is⟩
    have ia := (mem_union.mp either).resolve_right (fun ib =>
      stop (q.forward h.dis (mem_sdiff.mpr ⟨ib,iy⟩) e))
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨ia,ix⟩,e⟩
  have big : B.card ≤ R.card + Y.card := by
    have hh := h.large c v (h.bsub vb)
    have us := union_subset (Subset.trans q.xa h.asub) (Subset.trans q.yb h.bsub)
    rw [← nbr_parts us] at hh
    exact hh.trans (Nat.add_le_add (card_le_card sub) bound)
  have cb := h.cb; have ca := h.ca; have hr := h.hr; have hr' := h.hr'
  have spare : r ≤ (B \ Y).card := by rw [card_sdiff_of_subset q.yb]; omega
  have blue (i) (hi : i ∈ B \ Y) : nbr (adj p (!c)) i A = R := by
    have ib := (mem_sdiff.mp hi).1
    symm
    apply eq_of_subset_of_card_le _ ((h.few (mem_union_right _ ib)).trans (by omega))
    intro a ha
    obtain ⟨aa,ea⟩ := mem_nbr.mp ha
    have ia := ne_of_mem_of_not_mem (ra ha) (miss h.dis.symm ib)
    refine mem_nbr.mpr ⟨ra ha,ia.symm,(p.opp ..).mpr fun e => ?_⟩
    exact stop (q.across h.dis aa hi ea ⟨ia,p.sym _ e⟩)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (B \ Y).card)
  have few := h.few (mem_union_right _ (mem_sdiff.mp hi).1)
  rw [blue _ hi] at few
  apply h.spareCut hl (sdiff_subset : A \ R ⊆ A) sdiff_subset _ spare
  · intro a ha i hi
    obtain ⟨aa,na⟩ := mem_sdiff.mp ha
    have ne := ne_of_mem_of_not_mem aa (miss h.dis.symm (mem_sdiff.mp hi).1)
    apply p.sym
    by_contra he
    rw [← blue _ hi] at na
    exact na (mem_nbr.mpr ⟨aa,ne.symm,(p.opp ..).mpr he⟩)
  rw [card_sdiff_of_subset ra]; omega

lemma runVisits (hl : 1 ≤ l) (hx : x ∈ A) (he : m+(k-l) ≤ (nbr (adj p c) x B).card)
    (hd : 1 ≤ d) (hu : d ≤ k-l) : Visits p c A B x d := by
  induction d,hd using Nat.le_induction with
  | base =>
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (nbr (adj p c) x B).card)
    obtain ⟨vb,ev⟩ := mem_nbr.mp hv
    refine ⟨{x},{v},v,⟨singleton_subset_iff.mpr hx,singleton_subset_iff.mpr vb,
      mem_singleton_self _,mem_singleton_self _,by simp,?_⟩,card_singleton _⟩
    rw [singleton_union]
    exact .cons (by simpa using ev.1) ⟨ev,Or.inr vb⟩ (.point _)
  | succ d _ ih => exact h.extendVisit hl (by omega) (ih (by omega))

lemma finishVisits (hl : 1 ≤ l) (hlt : l < k)
    (he : m+(k-l) ≤ (nbr (adj p c) x B).card) (q : Visits p c A B x (k-l)) : False := by
  obtain ⟨X,Y,v,q,hy⟩ := q
  have len := q.len
  have fromb := h.fromB (q.yb q.vy)
  obtain ⟨a,ha,ax⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : X.card < (nbr (adj p c) v A).card)
  obtain ⟨aa,_,ea⟩ := mem_nbr.mp ha
  obtain ⟨T,hT,ht,y,s⟩ := h.grow (mem_sdiff.mpr ⟨aa,ax⟩)
    (by omega : 1 ≤ k+l-1-X.card) (by omega)
  have ta := Subset.trans hT sdiff_subset
  have ya := ta s.last
  have ds := disjoint_union_left.mpr
    (show Disjoint X T ∧ Disjoint Y T from
      ⟨(Disjoint.mono_left hT sdiff_disjoint).symm,Disjoint.mono q.yb ta h.dis.symm⟩)
  have path := q.path.weaken (F:=p.E c) (fun _ _ _ _ e => e.1.2)
  have arc := path.glue s ds ea
  rw [union_right_comm] at arc
  apply h.attachB (union_subset q.xa ta) q.yb ya arc
  · rw [card_union_of_disjoint (disjoint_union_left.mp ds).1]; omega
  · have := card_union_le X T; omega
  have := lose (adj p c) x B Y; omega

lemma impossible [Fintype V] : False := by
  by_cases ht : k ≤ l
  · exact h.high ht
  by_cases hz : l = 0
  · exact h.zero hz
  obtain ⟨x,hx,e⟩ := h.prolific (by omega)
  exact h.finishVisits (by omega) (by omega) e
    (h.runVisits (by omega) hx e (by omega) le_rfl)

end Peak
end Pendant.Star.Even

namespace Pendant.Star.Even
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D Q W R P : Finset V}
    {x y u v a b z w t i j : V} {n m k d l r : ℕ}

/-- For n≥k choose a maximum single-color degree. In a counterexample
this gives a Peak, which was ruled out in all ranges of the excess. -/
lemma largeUpper [Fintype V] (p : Paint V) (hm : 2 ≤ m) (hn : m ≤ n) (hk : k ≤ n)
    (hp : 3 ≤ k) (hr : n ≤ r) (hr' : 2*m+k ≤ r)
    (hs : S.card+1 = n+r+2*k) : Linked p S n m k := by
  by_contra hb
  let G := (univ : Finset Bool) ×ˢ S
  let f (z : Bool × V) := (nbr (adj p z.1) z.2 S).card
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have ex : G.Nonempty := ⟨(false,i),mem_product.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨⟨c,u⟩,hu,hmax⟩ := exists_max_image G f ex
  have us : u ∈ S := (mem_product.mp hu).2
  let A := nbr (adj p c) u S
  let B := nbr (adj p (!c)) u S
  have maxD (d) (v) (hv : v ∈ S) : (nbr (adj p d) v S).card ≤ A.card :=
    hmax (d,v) (mem_product.mpr ⟨mem_univ _,hv⟩)
  have ab : B.card ≤ A.card := maxD _ _ us
  have sum : A.card+B.card = (S.erase u).card := adjSplit p c u S
  have su := card_erase_add_one us
  let z := A.card+1-(n+k)
  have ca : A.card+1 = n+k+z := by unfold z; omega
  have cb : B.card+1+z = r+k := by omega
  apply (Peak.mk hm hn hk hp hr hr' hs us (rfl : A = _) (rfl : B = _) ca cb ab _ hb).impossible
  intro d v hv
  have := maxD (!d) v hv
  have := adjSplit p d v S
  have := card_erase_add_one hv
  omega

lemma upper [Fintype V] (p : Paint V) (hm : 2 ≤ m) (hn : m ≤ n) (hp : 3 ≤ k)
    (hs : S.card = max (2*n+2*k-1) (n+2*m+3*k-1)) : Linked p S n m k := by
  by_cases hk : n ≤ k
  · exact smallUpper p hm hn hk hp (by omega)
  exact largeUpper p hm hn (by omega) hp (le_max_left n (2*m+k)) (le_max_right ..) (by omega)

open SimpleGraph OMA.S_ramsey_number_even_linked_double_stars

/-- Turn the simple path and leaf-count inequalities into the path
and disjoint leaf sets required by the embedding lemma. -/
lemma diagram (J : SimpleGraph V) (hk : 1 ≤ k)
    (e : ∀ i j, i ≠ j → p.E c i j → J.Adj i j)
    (hu : U.card = 2*k) (q : Arc (p.E c) U x y)
    (hx : n ≤ (nbr (p.E c) x (S \ U)).card) (hy : m ≤ (nbr (p.E c) y (S \ U)).card)
    (hxy : n+m ≤ (nbr (p.E c) x (S \ U) ∪ nbr (p.E c) y (S \ U)).card) :
    RamseyELDS._E J n m k := by
  obtain ⟨A,hA,B,hB,ha,hb,d⟩ := allocate hx hy hxy
  obtain ⟨v,h0,hl,hm,hi,he⟩ := q.label
  rw [hu] at hl hm hi he
  let P (i : Fin (2*k)) := v i.val
  have inj : Function.Injective P := fun i j h => Fin.ext (hi _ i.isLt _ j.isLt h)
  refine ⟨hk,P,A,B,inj,?_,ha.ge,hb.ge,d,?_,?_,?_,?_⟩
  · intro i h
    apply e _ _ _ (he i h)
    intro eq
    have := hi i (by omega) (i+1) h eq
    omega
  · intro i hi
    exact (mem_sdiff.mp (nbr_sub (hA hi))).2 (hm _ i.isLt)
  · intro i hi
    exact (mem_sdiff.mp (nbr_sub (hB hi))).2 (hm _ i.isLt)
  · intro i h
    change J.Adj (v 0) i
    rw [h0]
    obtain ⟨hi,e'⟩ := mem_nbr.mp (hA h)
    exact e _ _ (ne_of_mem_of_not_mem q.first (mem_sdiff.mp hi).2) e'
  intro i h
  change J.Adj (v (2*k-1)) i
  rw [hl _ (by omega)]
  obtain ⟨hi,e'⟩ := mem_nbr.mp (hB h)
  exact e _ _ (ne_of_mem_of_not_mem q.last (mem_sdiff.mp hi).2) e'

lemma mono [Fintype V] (J : SimpleGraph V) (hm : 2 ≤ m) (hn : m ≤ n) (hp : 2 ≤ k)
    (hs : Fintype.card V = max (2*n+2*k-1) (n+2*m+3*k-1)) :
    RamseyELDS._M J n m k := by
  by_cases hk : k = 2
  · subst k
    exact RamseyELDS._0S J hm hn (by omega) (by omega)
  let p : Paint V := ⟨fun i j => decide (J.Adj i j),by
    intro i j
    simp only [decide_eq_decide]
    exact ⟨fun h => h.symm,fun h => h.symm⟩⟩
  have large := upper (S:=univ) p hm hn (k:=k) (by omega) (by rw [card_univ,hs])
  obtain ⟨c,U,x,y,_,hu,q,hx,hy,hxy⟩ := large
  cases c with
  | false =>
    right
    apply diagram Jᶜ (by omega) _ hu q hx hy hxy
    intro i j ne e
    exact ⟨ne,of_decide_eq_false e⟩
  | true =>
    left
    apply diagram J (by omega) _ hu q hx hy hxy
    intro i j _ e
    exact of_decide_eq_true e

/-- Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, Conjecture 1. -/
theorem treeRamsey :
    ∀ n m p : ℕ, m ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast (ramseyOrders (evenLinkedDoubleStar n m p))
        (max (2*n+2*p-1) (n+2*m+3*p-1)) := by
  intro n m p hn hm hp
  constructor
  · refine ⟨by omega,?_⟩
    intro J
    rcases mono J hm hn hp (Fintype.card_fin _) with h|h
    · exact Or.inl h.to_isContained
    exact Or.inr h.to_isContained
  intro N hN
  exact OMA.R_ramsey_number_even_linked_double_stars_R1.ramsey_lower_bound n m p N hn (by omega) hN

end Pendant.Star.Even

theorem OMA.solution : type_of% @OMA.S_ramsey_number_even_linked_double_stars.main := by
  exact Pendant.Star.Even.treeRamsey
