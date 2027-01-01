import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

-- Reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H4.R1 of step can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1.H4
-- Credit: @Mateusz-Tatarski

/-!
# Overhang at an extremal support row

This reduction concerns the zero-stability model, including point contacts.
The scalar trace in H1 pays for any sequence of rightmost loads with no
jump greater than half a unit. Xavier Butler's attained function in the
merged R1.H2 proof supplies that comparison.

H2, H3 and H4 ask for competitors to arbitrary positive tolerance.
Compactness makes this enough. The second block c from the right in
row two sends respectively zero, a proper part, or all of its load to
the rightmost table block b. The easternmost block a has only b as a
support and presses exactly at its right endpoint. Before an upward
jump in load there must already be an eastern pair touching end to end.

Some reusable tools are in the Overhang namespace below.

* best, rooted_attains and unrestricted_attains handle the unbounded
  table by closing gaps in the horizontal projection.
* balance_test removes crossed contacts and recovers the complete
  contact matrix by differences of ordered partial sums.
* tight_price constructs one row attaining both the minimum number
  of supports and the minimum required table position. cut_tests
  and no_offer use this to test upper assemblies.
* critical and profile give exact torque and force equations.
  dominance bounds the possible counterweight component.
* slope and feasible_ray test joint position and force perturbations.
  propagate, climb and latch give the geometric obstruction before a jump.

The larger comparison remains conditional on the listed hypotheses.
-/

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H4_R1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset

namespace Overhang

variable {n : ℕ}

/-!
# Attainment of optimal overhang

Every realisable family of layers has a maximizing configuration.
To compactify, process the block centres from right to left. If the next
centre is far away, slide the entire remaining part to within one block
of the region already processed. No positive contact crosses such a gap.
This also handles disconnected components and arbitrary unloaded contacts.
-/

/-- A translation which leaves a prescribed gap between two groups of blocks. -/
lemma close_gap (s : Stack n) (hs : IsBalanced s) (A : Finset (Fin n))
    (d : ℝ) (hd : 0 < d)
    (left : ∀ i ∈ A, s.x i + d ≤ -1)
    (gap : ∀ i ∈ A, ∀ j ∉ A, s.x i + d + 1 ≤ s.x j) :
    IsBalanced (Stack.mk (fun i => s.x i + if i ∈ A then d else 0) s.layer) := by
  obtain ⟨valid, F, P, nn, edge, bal, mom⟩ := hs
  let a (i : Fin n) : ℝ := if i ∈ A then d else 0
  have same (i j : Fin n) (h : F i (some j) ≠ 0) : a i = a j := by
    obtain ⟨_,hi,hj⟩ := edge i _ h
    change s.x i - 1/2 ≤ P i (some j) ∧ P i (some j) ≤ s.x i + 1/2 at hi
    change s.x j - 1/2 ≤ P i (some j) ∧ P i (some j) ≤ s.x j + 1/2 at hj
    by_cases u : i ∈ A <;> by_cases v : j ∈ A
    · simp only [a, if_pos u, if_pos v]
    · linarith [gap i u j v]
    · linarith [gap j v i u]
    · simp only [a, if_neg u, if_neg v]
  refine ⟨⟨valid.1, ?_⟩, F, (fun i j => P i j + a i), nn, ?_, bal, ?_⟩
  · intro i j h e
    change 1 ≤ |(s.x i + a i) - (s.x j + a j)|
    have sep := valid.2 i j h e
    by_cases u : i ∈ A <;> by_cases v : j ∈ A
    · simpa only [a, if_pos u, if_pos v, add_sub_add_right_eq_sub] using sep
    · rw [abs_of_nonpos (by simp only [a, if_pos u, if_neg v]; linarith [gap i u j v])]
      simp only [a, if_pos u, if_neg v]
      linarith [gap i u j v]
    · rw [abs_of_nonneg (by simp only [a, if_neg u, if_pos v]; linarith [gap j v i u])]
      simp only [a, if_neg u, if_pos v]
      linarith [gap j v i u]
    · simpa only [a, if_neg u, if_neg v, add_sub_add_right_eq_sub] using sep
  · intro i j h
    obtain ⟨hl,hi,hj⟩ := edge i j h
    change s.x i - 1/2 ≤ P i j ∧ P i j ≤ s.x i + 1/2 at hi
    refine ⟨hl, ?_, ?_⟩
    · change s.x i + a i - 1/2 ≤ P i j + a i ∧ P i j + a i ≤ s.x i + a i + 1/2
      constructor <;> linarith
    cases j with
    | none =>
      change P i none ≤ 0 at hj
      change P i none + a i ≤ 0
      by_cases u : i ∈ A
      · rw [show a i = d from if_pos u]
        linarith [left i u]
      · simpa only [a, if_neg u, add_zero] using hj
    | some j =>
      change s.x j - 1/2 ≤ P i (some j) ∧ P i (some j) ≤ s.x j + 1/2 at hj
      change s.x j + a j - 1/2 ≤ P i (some j) + a i ∧
        P i (some j) + a i ≤ s.x j + a j + 1/2
      rw [same i j h]
      constructor <;> linarith
  · intro i
    have shift : ∑ k, F k (some i) * (P k (some i) + a k) =
        ∑ k, F k (some i) * (P k (some i) + a i) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : F k (some i) = 0
      · simp [hk]
      rw [same k i hk]
    change (∑ j, F i j * (P i j + a i)) = s.x i + a i +
      ∑ k, F k (some i) * (P k (some i) + a k)
    rw [shift]
    simp only [mul_add, sum_add_distrib, ← sum_mul, bal i, mom i]
    ring

/-- Outside the unprocessed set, every centre is already at least minus the
number of processed blocks. Process one more, moving no block to the left. -/
lemma pack_left (A : Finset (Fin n)) (s : Stack n) (hs : IsBalanced s)
    (h : ∀ i ∉ A, (A.card : ℝ) - n ≤ s.x i) :
    ∃ t : Stack n, IsBalanced t ∧ t.layer = s.layer ∧
      (∀ i, s.x i ≤ t.x i) ∧ ∀ i, -(n : ℝ) ≤ t.x i := by
  induction A using Finset.strongInductionOn generalizing s with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|hne
    · subst A
      exact ⟨s, hs, rfl, fun _ => le_rfl, fun i => by simpa using h i (by simp)⟩
    obtain ⟨k,hk,hmax⟩ := exists_max_image A s.x hne
    have card : ((A.erase k).card : ℝ) + 1 = A.card := by
      exact_mod_cast card_erase_add_one hk
    have big : (A.card : ℝ) ≤ n := by
      exact_mod_cast (card_le_univ A).trans (le_of_eq (Fintype.card_fin n))
    let b : ℝ := (A.card : ℝ) - n - 1
    let d := max 0 (b - s.x k)
    let v : Stack n := ⟨fun i => s.x i + if i ∈ A then d else 0, s.layer⟩
    have dn : 0 ≤ d := le_max_left _ _
    have hv : IsBalanced v := by
      rcases dn.eq_or_lt with z|pos
      · simpa only [v, ← z, ite_self, add_zero] using hs
      have val : d = b - s.x k :=
        max_eq_right (le_of_not_ge fun le => pos.ne (max_eq_left le).symm)
      apply close_gap s hs A d pos
      · intro i hi
        dsimp [b] at val
        linarith [hmax i hi]
      · intro i hi j hj
        dsimp [b] at val
        linarith [hmax i hi, h j hj]
    have mono (i) : s.x i ≤ v.x i := by
      dsimp [v]
      split <;> linarith
    have keep (i) (hi : i ∉ A.erase k) : ((A.erase k).card : ℝ) - n ≤ v.x i := by
      by_cases hik : i = k
      · subst i
        have lo : b - s.x k ≤ d := le_max_right _ _
        dsimp [b] at lo
        dsimp [v]
        rw [if_pos hk]
        linarith
      · have out : i ∉ A := fun he => hi (mem_erase.mpr ⟨hik,he⟩)
        linarith [mono i, h i out]
    obtain ⟨t,ht,eq,up,lo⟩ := ih _ (erase_ssubset hk) v hv keep
    exact ⟨t,ht,eq,fun i => (mono i).trans (up i),lo⟩

/-- Total load at a block cannot exceed the size of the part of the stack
at and above its level. Sum the force equations on that part. -/
lemma load_bound (L : Fin n → ℕ) (F : Fin n → Option (Fin n) → ℝ)
    (nn : ∀ i j, 0 ≤ F i j)
    (edges : ∀ i j, F i (some j) ≠ 0 → L i = L j + 1)
    (bal : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i)) (i : Fin n) :
    ∑ j, F i j ≤ ((univ.filter fun j => L i ≤ L j).card : ℝ) := by
  let A := univ.filter fun j => L i ≤ L j
  have memA (j : Fin n) : j ∈ A ↔ L i ≤ L j := by simp [A]
  have internal (k : Fin n) (hk : k ∉ A) (j : Fin n) (hj : j ∈ A) :
      F k (some j) = 0 := by
    by_contra h
    apply hk
    exact (memA k).mpr ((memA j).mp hj |>.trans ((edges _ _ h).symm ▸ Nat.le_succ _))
  have noSelf (j : Fin n) (hj : j ∈ A) : F i (some j) = 0 := by
    by_contra h
    have := (memA j).mp hj
    have := edges _ _ h
    omega
  have aux (k : Fin n) (hk : k ∈ A) :
      (if k = i then (∑ j, F i j) else 0) + ∑ j ∈ A, F k (some j) ≤ ∑ j, F k j := by
    by_cases h : k = i
    · subst k
      rw [if_pos rfl, sum_eq_zero noSelf, add_zero]
    rw [if_neg h, zero_add, Fintype.sum_option]
    exact le_add_of_nonneg_of_le (nn k none)
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _ => nn k _))
  have cast (j : Fin n) (hj : j ∈ A) :
      ∑ k, F k (some j) = ∑ k ∈ A, F k (some j) :=
    (sum_subset (subset_univ A) (fun k _ hk => internal k hk j hj)).symm
  have budget := sum_le_sum aux
  have inA := (memA i).mpr le_rfl
  rw [sum_add_distrib, sum_ite_eq', if_pos inA, sum_comm (s := A) (t := A)] at budget
  have right : (∑ k ∈ A, ∑ j, F k j) =
      (A.card : ℝ) + ∑ k ∈ A, ∑ j ∈ A, F j (some k) := by
    simp_rw [bal]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun r => (A.card : ℝ) + r) (sum_congr rfl cast)
  rw [right] at budget
  exact le_of_add_le_add_right budget

-- The induction on layers also appears in the ceiling lemma of @0thomas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354715 (via LTS Wiki)
/-- Each right edge lies at most its layer index from the edge of the table. -/
lemma layer_ceiling (s : Stack n) (hs : IsBalanced s) (i : Fin n) :
    s.x i + 1/2 ≤ (s.layer i : ℝ) := by
  obtain ⟨valid,F,P,nn,edge,bal,_⟩ := hs
  generalize e : s.layer i = h
  induction h generalizing i with
  | zero =>
    have := (valid.1 i).1
    omega
  | succ h ih =>
    have : ∃ k, F i k ≠ 0 := by
      by_contra! z
      have he := bal i
      simp only [z, sum_const_zero] at he
      have hn : 0 ≤ ∑ j, F j (some i) := sum_nonneg fun j _ => nn _ _
      linarith
    obtain ⟨k,hk⟩ := this
    obtain ⟨l,a,b⟩ := edge i k hk
    have lo : s.x i - 1/2 ≤ P i k := a.1
    rw [Nat.cast_succ]
    cases k with
    | none =>
      change P i none ≤ 0 at b
      linarith [Nat.cast_nonneg (α := ℝ) h]
    | some j =>
      have up : P i (some j) ≤ s.x j + 1/2 := b.2
      change s.layer i = s.layer j + 1 at l
      linarith [ih j (by omega)]

lemma closed_all {α : Type} [TopologicalSpace α] {ι : Sort*} {p : α → ι → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_or {α : Type} [TopologicalSpace α] {p q : α → Prop}
    (a : IsClosed {x | p x}) (b : IsClosed {x | q x}) : IsClosed {x | p x ∨ q x} :=
  a.union b

/- Keep the real resultants as coordinates in addition to the forces.
The option of zero force makes the constraint set closed. -/
set_option maxHeartbeats 650000 in
lemma compact_layer (L : Fin n → ℕ) :
    IsCompact {x : Fin n → ℝ | (∀ i, -(n : ℝ) ≤ x i) ∧ IsBalanced ⟨x,L⟩} := by
  let feasible (L : Fin n → ℕ) (u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ))) : Prop :=
    IsValidPlacement ⟨u.1, L⟩ ∧
    (∀ i j, 0 ≤ u.2.1 i j) ∧
    (∀ i j, u.2.1 i j = 0 ∨
      L i = supportLayer L j + 1 ∧
      u.2.2 i j ∈ supportInterval u.1 (some i) ∧ u.2.2 i j ∈ supportInterval u.1 j) ∧
    (∀ i, ∑ j, u.2.1 i j = 1 + ∑ k, u.2.1 k (some i)) ∧
    (∀ i, ∑ j, u.2.1 i j * u.2.2 i j = u.1 i + ∑ k, u.2.1 k (some i) * u.2.2 k (some i))
  have feasible_closed (L : Fin n → ℕ) : IsClosed {u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) | feasible L u} := by
    have cx (i : Fin n) : Continuous (fun u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) => u.1 i) :=
      (continuous_apply i).comp continuous_fst
    have cf (i : Fin n) (j : Option (Fin n)) :
        Continuous (fun u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) => u.2.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd.fst)
    have cp (i : Fin n) (j : Option (Fin n)) :
        Continuous (fun u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) => u.2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd.snd)
    have interval (i : Fin n) (j b : Option (Fin n)) :
        IsClosed {u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) | u.2.2 i j ∈ supportInterval u.1 b} := by
      cases b with
      | none => exact isClosed_le (cp i j) continuous_const
      | some b =>
        exact IsClosed.and (isClosed_le ((cx b).sub continuous_const) (cp i j))
          (isClosed_le (cp i j) ((cx b).add continuous_const))
    unfold feasible IsValidPlacement
    dsimp only
    refine IsClosed.and (IsClosed.and isClosed_const ?_) (IsClosed.and ?_
      (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
    · exact closed_all fun i => closed_all fun j => closed_all fun _ => closed_all fun _ =>
        isClosed_le continuous_const ((cx i).sub (cx j)).abs
    · exact closed_all fun i => closed_all fun j => isClosed_le continuous_const (cf i j)
    · exact closed_all fun i => closed_all fun j => closed_or (isClosed_eq (cf i j) continuous_const)
        (IsClosed.and isClosed_const (IsClosed.and (interval i j (some i)) (interval i j j)))
    · exact closed_all fun i => isClosed_eq (continuous_finsetSum _ (fun j _ => cf i j))
        (continuous_const.add (continuous_finsetSum _ (fun k _ => cf k (some i))))
    · exact closed_all fun i => isClosed_eq
        (continuous_finsetSum _ (fun j _ => (cf i j).mul (cp i j)))
        ((cx i).add (continuous_finsetSum _ (fun k _ => (cf k (some i)).mul (cp k (some i)))))
  let low : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) := (fun _ => -(n:ℝ), fun _ _ => 0, fun _ _ => -(n:ℝ) - 1)
  let high : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) := (fun _ => (n:ℝ), fun _ _ => (n:ℝ), fun _ _ => (n:ℝ) + 1)
  let C := Set.Icc low high ∩ {u : ((Fin n → ℝ) × (Fin n → Option (Fin n) → ℝ) × (Fin n → Option (Fin n) → ℝ)) | feasible L u}
  have hc : IsCompact C := isCompact_Icc.inter_right (feasible_closed L)
  suffices e : {x : Fin n → ℝ | (∀ i, -(n : ℝ) ≤ x i) ∧ IsBalanced ⟨x,L⟩} = Prod.fst '' C by
    rw [e]
    exact hc.image continuous_fst
  ext x
  constructor
  · rintro ⟨lo, hs⟩
    have hi (i : Fin n) : x i ≤ (n:ℝ) := by
      have a : x i + 1/2 ≤ (L i:ℝ) := layer_ceiling _ hs i
      have b : (L i:ℝ) ≤ n := Nat.cast_le.mpr (hs.1.1 i).2
      linarith
    obtain ⟨valid,F,P,nn,edge,bal,mom⟩ := hs
    let p (i : Fin n) (j : Option (Fin n)) := if F i j = 0 then (0:ℝ) else P i j
    have ub (i j) : F i j ≤ (n:ℝ) := by
      have a := load_bound L F nn (fun k l e => (edge k (some l) e).1) bal i
      refine (single_le_sum (s := univ) (f := F i) (fun k _ => nn i k)
        (mem_univ j)).trans (a.trans ?_)
      exact Nat.cast_le.mpr ((card_le_univ _).trans (le_of_eq (Fintype.card_fin n)))
    have bp (i j) : -(n:ℝ) - 1 ≤ p i j ∧ p i j ≤ (n:ℝ)+1 := by
      by_cases eq : F i j = 0
      · simp only [p, if_pos eq]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [show p i j = P i j from if_neg eq]
      have a : P i j ∈ Set.Icc (x i - 1/2) (x i + 1/2) := (edge i j eq).2.1
      constructor <;> linarith [lo i, hi i, a.1, a.2]
    have same (i j) : F i j * p i j = F i j * P i j := by
      by_cases e : F i j = 0 <;> simp [p,e]
    refine ⟨(x,F,p), ⟨⟨⟨lo,nn,fun i j => (bp i j).1⟩,
      ⟨hi,ub,fun i j => (bp i j).2⟩⟩, valid, nn, ?_, bal, ?_⟩, rfl⟩
    · intro i j
      change F i j = 0 ∨ _
      by_cases h : F i j = 0
      · exact Or.inl h
      exact Or.inr (by simpa only [p, if_neg h] using edge i j h)
    · intro i
      dsimp only
      simp only [same]
      exact mom i
  · rintro ⟨⟨x,F,P⟩, ⟨⟨a,_⟩, valid, nn, edge, bal, mom⟩, rfl⟩
    exact ⟨a.1, valid, F, P, nn, fun i j e => (edge i j).resolve_left e, bal, mom⟩

/-- One may impose any restriction on the layers, for instance a prescribed
number of blocks directly on the table. -/
lemma best (hn : 0 < n) (G : (Fin n → ℕ) → Prop)
    (ex : ∃ s : Stack n, G s.layer ∧ IsBalanced s) :
    ∃ s : Stack n, G s.layer ∧ IsBalanced s ∧
      ∀ t : Stack n, G t.layer → IsBalanced t → overhang hn t ≤ overhang hn s := by
  let S := {L : Fin n → ℕ | G L ∧ ∀ i, 1 ≤ L i ∧ L i ≤ n}
  have fs : S.Finite := by
    apply (Set.Finite.pi (fun _ : Fin n => Set.finite_Icc 1 n)).subset
    intro L h i _
    exact h.2 i
  let K := ⋃ L ∈ S, {x : Fin n → ℝ | (∀ i, -(n:ℝ) ≤ x i) ∧ IsBalanced ⟨x,L⟩}
  have hk : IsCompact K := fs.isCompact_biUnion fun L _ => compact_layer L
  have pack (t : Stack n) (g : G t.layer) (b : IsBalanced t) :
      ∃ x ∈ K, ∀ i, t.x i ≤ x i := by
    obtain ⟨v,hv,eq,up,lo⟩ := pack_left univ t b (by simp)
    refine ⟨v.x, Set.mem_iUnion₂.mpr ⟨v.layer,⟨eq.symm ▸ g, hv.1.1⟩, lo, hv⟩, up⟩
  have ne : K.Nonempty := by
    obtain ⟨s,gs,hs⟩ := ex
    obtain ⟨x,hx,_⟩ := pack s gs hs
    exact ⟨x,hx⟩
  let H : (Fin n → ℝ) → ℝ := fun x =>
    univ.sup' ⟨⟨0,hn⟩,mem_univ _⟩ (fun i => x i + 1/2)
  have hc : Continuous H :=
    Continuous.finset_sup'_apply (f := fun i (x : Fin n → ℝ) => x i + 1/2)
      _ fun i _ => (continuous_apply i).add continuous_const
  obtain ⟨x,hx,win⟩ := hk.exists_isMaxOn ne hc.continuousOn
  obtain ⟨L,hl,_,good⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨⟨x,L⟩, hl.1, good, ?_⟩
  intro t ht bt
  obtain ⟨y,hy,up⟩ := pack t ht bt
  refine le_trans ?_ (win hy)
  apply Finset.sup'_le
  intro i _
  exact (add_le_add (up i) le_rfl).trans
    (Finset.le_sup' (fun j => y j + 1/2) (mem_univ i))

lemma tower (hn : 0 < n) : ∃ s : Stack n, IsBalanced s ∧ HasSingleBase s := by
  let L (i : Fin n) := i.val+1
  let s : Stack n := ⟨fun _ => 0, L⟩
  let w (i : Fin n) := (n:ℝ) - i.val
  let F (i : Fin n) (j : Option (Fin n)) := if i.val = supportLayer L j then w i else 0
  have out (i : Fin n) : ∑ j, F i j = w i := by
    obtain ⟨j, hj⟩ : ∃ j, i.val = supportLayer L j := by
      by_cases e : i.val = 0
      · exact ⟨none,e⟩
      exact ⟨some ⟨i.val-1,by omega⟩,show i.val = i.val - 1 + 1 by omega⟩
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · exact if_pos hj
    intro k _ ne
    apply if_neg
    intro hk
    apply ne
    have q := hk.symm.trans hj
    cases k <;> cases j <;> simp [supportLayer,L,Fin.ext_iff] at q ⊢
    exact q
  have inc (i : Fin n) : 1 + ∑ k, F k (some i) = w i := by
    by_cases e : i.val + 1 < n
    · let a : Fin n := ⟨i.val+1,e⟩
      rw [sum_eq_single_of_mem a (mem_univ a)]
      · rw [show F a (some i) = w a from if_pos rfl]
        dsimp [w,a]
        push_cast
        ring
      intro k _ ne
      exact if_neg fun h => ne (Fin.ext h)
    have hz (k : Fin n) : F k (some i) = 0 :=
      if_neg (show k.val ≠ i.val+1 by omega)
    simp only [hz,sum_const_zero,add_zero]
    have hi : n = i.val + 1 := by omega
    have eq : (n:ℝ) = (i.val:ℝ)+1 := by exact_mod_cast hi
    dsimp [w]
    linarith
  refine ⟨s, ⟨⟨?_,?_⟩,F,(fun _ _ => 0),?_,?_,fun i => (out i).trans (inc i).symm,?_⟩,?_⟩
  · exact fun i => ⟨Nat.succ_pos _,i.isLt⟩
  · exact fun i j h e => False.elim (h (Fin.ext (Nat.succ.inj e)))
  · intro i j
    dsimp [F,w]
    have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr i.isLt.le
    split <;> linarith
  · intro i j h
    have l : i.val = supportLayer L j := by
      by_contra he
      exact h (if_neg he)
    refine ⟨congrArg Nat.succ l,?_,?_⟩
    · simp [s,supportInterval]
    · cases j <;> simp [s,supportInterval]
  · intro i
    simp [s]
  · refine ⟨⟨0,hn⟩,rfl,?_⟩
    intro j hj
    exact Fin.ext (Nat.succ.inj hj)

theorem rooted_attains (hn : 0 < n) :
    ∃ s : Stack n, IsBalanced s ∧ HasSingleBase s ∧ D1 n hn = overhang hn s := by
  obtain ⟨s,bs,gs⟩ := tower hn
  obtain ⟨t,gt,bt,mx⟩ := best hn (fun L => ∃! i, L i = 1) ⟨s,gs,bs⟩
  refine ⟨t,bt,gt,?_⟩
  exact IsGreatest.csSup_eq ⟨⟨t,bt,gt,rfl⟩,by
    rintro _ ⟨u,bu,gu,rfl⟩
    exact mx u gu bu⟩

theorem unrestricted_attains (hn : 0 < n) :
    ∃ s : Stack n, IsBalanced s ∧ D n hn = overhang hn s := by
  obtain ⟨s,bs,_⟩ := tower hn
  obtain ⟨t,_,bt,mx⟩ := best hn (fun _ => True) ⟨s,trivial,bs⟩
  refine ⟨t,bt,?_⟩
  exact IsGreatest.csSup_eq ⟨⟨t,bt,rfl⟩,by
    rintro _ ⟨u,bu,rfl⟩
    exact mx u trivial bu⟩

/-!
# Exact reconstruction of the first row

Cut off a bottom row at a desired right endpoint. Pack each interval
only as far left as needed. Every original contact in the retained
half-line remains covered, even for a disconnected bottom row.
-/

lemma pack_row (S : Finset (Fin n)) (x : Fin n → ℝ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i - x j|) (r : ℝ) :
    ∃ y : Fin n → ℝ, (∀ i ∈ S, y i + 1/2 ≤ r) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |y i - y j|) ∧
      ∀ i ∈ S, ∀ p ∈ Set.Icc (x i - 1/2) (x i + 1/2), p ≤ r →
        ∃ j ∈ S, p ∈ Set.Icc (y j - 1/2) (y j + 1/2) := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | h
    · exact ⟨x, by simp [e], sep, by simp [e]⟩
    obtain ⟨k,hk,maxk⟩ := exists_max_image S x h
    let a := min r (x k + 1/2)
    have ar : a ≤ r := min_le_left _ _
    have ax : a ≤ x k + 1/2 := min_le_right _ _
    obtain ⟨u,up,apart,cover⟩ := ih (S.erase k) (erase_ssubset hk)
      (fun i hi j hj => sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) (a-1)
    let y (i : Fin n) := if i = k then a-1/2 else u i
    have yk : y k = a-1/2 := if_pos rfl
    have lower (j : Fin n) (hj : j ∈ S) (e : j ≠ k) : y j + 1 ≤ y k := by
      rw [yk, show y j = u j from if_neg e]
      linarith [up j (mem_erase.mpr ⟨e,hj⟩)]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = k
      · rw [e,yk]
        linarith
      linarith [lower i hi e, yk]
    · intro i hi j hj ne
      by_cases e : i = k
      · subst i
        linarith [lower j hj ne.symm, le_abs_self (y k - y j)]
      by_cases d : j = k
      · subst j
        linarith [lower i hi e, neg_le_abs (y i - y k)]
      simp only [y, if_neg e, if_neg d]
      exact apart i (mem_erase.mpr ⟨e,hi⟩) j (mem_erase.mpr ⟨d,hj⟩) ne
    intro i hi p hp hpr
    have hpa : p ≤ a := le_min hpr (hp.2.trans (add_le_add (maxk i hi) le_rfl))
    by_cases low : p < a-1
    · have e : i ≠ k := by
        rintro rfl
        linarith [hp.1]
      obtain ⟨j,hj,hp'⟩ := cover i (mem_erase.mpr ⟨e,hi⟩) p hp low.le
      exact ⟨j, mem_of_mem_erase hj, by simpa only [y, if_neg (mem_erase.mp hj).1] using hp'⟩
    exact ⟨k, hk, by rw [yk]; constructor <;> linarith⟩

/-- Put the specified end on the rightmost block and pack the rest to its left. -/
lemma new_floor (S : Finset (Fin n)) (x : Fin n → ℝ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i - x j|)
    (b : Fin n) (hb : b ∈ S) (z : ℝ) (hz : z ≤ x b - 1/2) :
    ∃ y : Fin n → ℝ, y b = z+1/2 ∧ (∀ i ∈ S, i ≠ b → y i + 1/2 ≤ z) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |y i - y j|) ∧
      ∀ i ∈ S, ∀ p ∈ Set.Icc (x i - 1/2) (x i + 1/2), p < z →
        ∃ j ∈ S, j ≠ b ∧ p ∈ Set.Icc (y j - 1/2) (y j + 1/2) := by
  obtain ⟨u,up,apart,cover⟩ := pack_row (S.erase b) x
    (fun i hi j hj => sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) z
  let y (i : Fin n) := if i = b then z+1/2 else u i
  have yb : y b = z+1/2 := if_pos rfl
  have west (i : Fin n) (hi : i ∈ S) (e : i ≠ b) : y i + 1/2 ≤ z := by
    rw [show y i = u i from if_neg e]
    exact up i (mem_erase.mpr ⟨e,hi⟩)
  refine ⟨y,yb,west,?_,?_⟩
  · intro i hi j hj ne
    by_cases e : i = b
    · subst i
      linarith [west j hj ne.symm, le_abs_self (y b - y j)]
    by_cases d : j = b
    · subst j
      linarith [west i hi e, neg_le_abs (y i - y b)]
    simp only [y, if_neg e, if_neg d]
    exact apart i (mem_erase.mpr ⟨e,hi⟩) j (mem_erase.mpr ⟨d,hj⟩) ne
  intro i hi p hp low
  have ne : i ≠ b := by
    rintro rfl
    linarith [hp.1]
  obtain ⟨j,hj,hp'⟩ := cover i (mem_erase.mpr ⟨ne,hi⟩) p hp low.le
  exact ⟨j, mem_of_mem_erase hj, (mem_erase.mp hj).1,
    by simpa only [y, if_neg (mem_erase.mp hj).1] using hp'⟩

lemma bracket {w q : ℝ} (f p : Fin n → ℝ)
    (hw : 0 < w) (nn : ∀ j, 0 ≤ f j) (bal : ∑ j, f j = w)
    (tor : ∑ j, f j * p j = w*q) :
    (∃ j, f j ≠ 0 ∧ p j ≤ q) ∧ ∃ j, f j ≠ 0 ∧ q ≤ p j := by
  have nz : ∃ j, f j ≠ 0 := by
    by_contra! z
    simp only [z,sum_const_zero] at bal
    exact hw.ne bal
  obtain ⟨k,hk⟩ := nz
  have pk : 0 < f k := lt_of_le_of_ne (nn k) (Ne.symm hk)
  have eq : ∑ j, f j * p j = ∑ j, f j * q := by rw [tor, ← sum_mul,bal]
  constructor
  · by_contra! h
    refine eq.not_gt (sum_lt_sum ?_ ⟨k,mem_univ _, mul_lt_mul_of_pos_left (h k hk) pk⟩)
    intro j _
    by_cases z : f j = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_left (h j z).le (nn j)
  · by_contra! h
    refine eq.not_lt (sum_lt_sum ?_ ⟨k,mem_univ _, mul_lt_mul_of_pos_left (h k hk) pk⟩)
    intro j _
    by_cases z : f j = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_left (h j z).le (nn j)

lemma one_load (G : Fin n → ℝ → Prop) {w q : ℝ} (hw : 0 < w)
    (j : Fin n) (hj : G j q) :
    ∃ f p : Fin n → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≠ 0 → G i (p i)) ∧
      (∑ i, f i) = w ∧ (∑ i, f i * p i) = w*q ∧
      ∀ b, f b * p b = if b = j then w*q else 0 := by
  refine ⟨fun i => if i = j then w else 0, fun _ => q, ?_, ?_, by simp, ?_, ?_⟩
  · intro i
    by_cases h : i = j <;> simp [h,hw.le]
  · intro i e
    by_cases h : i = j
    · exact h.symm ▸ hj
    simp [h] at e
  · rw [← sum_mul]
    simp
  · intro b
    simp [ite_mul]

lemma two_loads (G : Fin n → ℝ → Prop) {w q a c : ℝ} (hw : 0 < w)
    (j k : Fin n) (ne : j ≠ k) (hj : G j a) (hk : G k c)
    (lo : a ≤ q) (hi : q ≤ c) (lt : a < c) :
    ∃ f p : Fin n → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≠ 0 → G i (p i)) ∧
      (∑ i, f i) = w ∧ (∑ i, f i * p i) = w*q ∧
      ∀ b, b ≠ j → f b * p b = if b = k then w*(q-a)/(c-a)*c else 0 := by
  let v := w*(q-a)/(c-a)
  have hd : 0 < c-a := sub_pos.mpr lt
  have vp : 0 ≤ v := div_nonneg (mul_nonneg hw.le (sub_nonneg.mpr lo)) hd.le
  have vu : v ≤ w := (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (by linarith) hw.le)
  let p (i : Fin n) := if i = k then c else a
  have pj : p j = a := if_neg ne
  have pk : p k = c := if_pos rfl
  refine ⟨fun i => (if i = j then w-v else 0) + (if i = k then v else 0), p,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> split <;> linarith
  · intro i e
    by_cases d : i = j
    · rw [d,pj]
      exact hj
    by_cases t : i = k
    · rw [t,pk]
      exact hk
    simp [d,t] at e
  · simp [sum_add_distrib]
  · simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
      if_true, pj, pk]
    have hv : v * (c-a) = w*(q-a) := div_mul_cancel₀ _ hd.ne'
    linarith
  intro b h
  by_cases e : b = k
  · subst b
    simp [ne.symm,pk,v]
  simp only [if_neg h, if_neg e, add_zero, zero_mul]

/-- With a new eastern support [z,z+1], the least possible moment sent
there has three regimes. A resultant q ≥ z can be sent there in full.
A block ending strictly before z is entirely supported to the west.
Otherwise use its own left end and the new seam z. -/
lemma reprice (S : Finset (Fin n)) (x y : Fin n → ℝ) (b : Fin n) (hb : b ∈ S)
    (z : ℝ) (hz : z ≤ 0) (low : z ≤ x b - 1/2)
    (west : ∀ i ∈ S, i ≠ b → x i + 1/2 ≤ 0) (east : y b = z+1/2)
    (bound : ∀ i ∈ S, i ≠ b → y i + 1/2 ≤ z)
    (cover : ∀ i ∈ S, ∀ p ∈ Set.Icc (x i - 1/2) (x i + 1/2), p < z →
      ∃ j ∈ S, j ≠ b ∧ p ∈ Set.Icc (y j - 1/2) (y j + 1/2))
    (l w q : ℝ) (hw : 0 < w) (cap : q ≤ z+1) (f p : Fin n → ℝ)
    (nn : ∀ j, 0 ≤ f j) (bal : ∑ j, f j = w) (tor : ∑ j, f j * p j = w*q)
    (old : ∀ j, f j ≠ 0 → j ∈ S ∧ p j ∈ Set.Icc l (l+1) ∧
      p j ∈ Set.Icc (x j - 1/2) (x j + 1/2)) :
    let c := if z ≤ q then w*q else if l+1 < z then 0 else w*(q-l)/(z-l)*z
    c ≤ f b * p b ∧
    ∃ g t : Fin n → ℝ, (∀ j, 0 ≤ g j) ∧ (∀ j, g j ≠ 0 → j ∈ S ∧
      t j ∈ Set.Icc l (l+1) ∧ t j ∈ Set.Icc (y j - 1/2) (y j + 1/2)) ∧
      (∑ j, g j) = w ∧ (∑ j, g j * t j) = w*q ∧ g b * t b = c := by
  intro c
  obtain ⟨⟨i,fi,pi⟩,⟨k,fk,pk⟩⟩ := bracket f p hw nn bal tor
  obtain ⟨is,il,ix⟩ := old i fi
  obtain ⟨ks,kl,kx⟩ := old k fk
  have lq : l ≤ q := il.1.trans pi
  have uq : q ≤ l+1 := pk.trans kl.2
  let G (j : Fin n) (t : ℝ) :=
    j ∈ S ∧ t ∈ Set.Icc l (l+1) ∧ t ∈ Set.Icc (y j - 1/2) (y j + 1/2)
  by_cases e : z ≤ q
  · have eq : c = w*q := if_pos e
    rw [eq]
    constructor
    · rw [← tor, ← sum_erase_add _ _ (mem_univ b)]
      refine add_le_of_nonpos_left (sum_nonpos ?_)
      intro j hj
      by_cases d : f j = 0
      · simp [d]
      obtain ⟨js,_,jx⟩ := old j d
      exact mul_nonpos_of_nonneg_of_nonpos (nn j) (jx.2.trans (west j js (mem_erase.mp hj).1))
    have gq : G b q := ⟨hb,⟨lq,uq⟩,by rw [east]; constructor <;> linarith⟩
    obtain ⟨g,t,ng,ge,gb,gt,fee⟩ := one_load G hw b gq
    exact ⟨g,t,ng,ge,gb,gt,(fee b).trans (if_pos rfl)⟩
  have qz : q < z := not_le.mp e
  obtain ⟨j,js,jb,jy⟩ := cover i is (p i) ix (pi.trans_lt qz)
  by_cases d : l+1 < z
  · have eq : c = 0 := (if_neg e).trans (if_pos d)
    rw [eq]
    have fb : f b = 0 := by
      by_contra nz
      obtain ⟨_,bl,bx⟩ := old b nz
      linarith [bl.2,bx.1]
    refine ⟨by rw [fb,zero_mul], ?_⟩
    obtain ⟨m,ms,mb,my⟩ := cover k ks (p k) kx (kl.2.trans_lt d)
    by_cases h : q ≤ y j + 1/2
    · have gq : G j q := ⟨js,⟨lq,uq⟩,jy.1.trans pi,h⟩
      obtain ⟨g,t,ng,ge,gb,gt,fee⟩ := one_load G hw j gq
      exact ⟨g,t,ng,ge,gb,gt,(fee b).trans (if_neg jb.symm)⟩
    have jm : j ≠ m := by
      rintro rfl
      exact h (pk.trans my.2)
    have lt : p i < p k := by linarith [jy.2]
    obtain ⟨g,t,ng,ge,gb,gt,fee⟩ := two_loads G hw j m jm
      ⟨js,il,jy⟩ ⟨ms,kl,my⟩ pi pk lt
    exact ⟨g,t,ng,ge,gb,gt,(fee b jb.symm).trans (if_neg mb.symm)⟩
  have zl : z ≤ l+1 := not_lt.mp d
  have lz : l < z := lq.trans_lt qz
  have eq : c = w*(q-l)/(z-l)*z := (if_neg e).trans (if_neg d)
  rw [eq]
  constructor
  · have pz : f b * z ≤ f b * p b := by
      by_cases fb : f b = 0
      · simp [fb]
      exact mul_le_mul_of_nonneg_left (low.trans (old b fb).2.2.1) (nn b)
    have cost : f b * (z-l) ≤ w*(q-l) := by
      calc
        _ ≤ f b * (p b-l) := by simp only [mul_sub]; linarith
        _ ≤ ∑ j, f j * (p j-l) := by
          refine single_le_sum (f := fun j => f j * (p j-l)) ?_ (mem_univ b)
          intro j _
          by_cases a : f j = 0
          · simp [a]
          exact mul_nonneg (nn j) (sub_nonneg.mpr (old j a).2.1.1)
        _ = _ := by simp only [mul_sub, sum_sub_distrib, tor, ← sum_mul, bal]
    exact (mul_le_mul_of_nonpos_right ((le_div_iff₀ (sub_pos.mpr lz)).mpr cost) hz).trans pz
  have gj : G j l :=
    ⟨js,⟨le_rfl,by linarith⟩,by constructor <;> linarith [bound j js jb,jy.2,il.1]⟩
  have gb' : G b z := ⟨hb,⟨lz.le,zl⟩,by rw [east]; constructor <;> linarith⟩
  obtain ⟨g,t,ng,ge,gb,gt,fee⟩ := two_loads G hw j b jb gj gb' lq qz.le lz
  exact ⟨g,t,ng,ge,gb,gt,(fee b jb.symm).trans (if_pos rfl)⟩

lemma interior (x w q : ℝ) (f p : Fin n → ℝ) (nn : ∀ j, 0 ≤ f j)
    (within : ∀ j, f j ≠ 0 → p j ∈ Set.Icc (x-1/2) (x+1/2))
    (hw : w = 1 + ∑ j, f j) (hq : w*q = x + ∑ j, f j*p j) :
    x-1/2 < q ∧ q < x+1/2 := by
  have pos : 0 < w := hw.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun j _ => nn j)
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [hq,hw, add_mul, one_mul, sum_mul]
    refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum ?_)
    intro j _
    by_cases e : f j = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (within j e).1 (nn j)
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [hq,hw, add_mul, one_mul, sum_mul]
    refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum ?_)
    intro j _
    by_cases e : f j = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (within j e).2 (nn j)

lemma translate (s : Stack n) (f p : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = 1 + ∑ k, f k j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = s.x j + ∑ k, f k j * p k j)
    (d : ℝ) (slack : ∀ j, s.layer j = 1 →
      s.x j + (∑ k, f k j * p k j) + (1 + ∑ k, f k j)*d ≤ 0) :
    IsBalanced (Stack.mk (fun j => s.x j + d) s.layer) := by
  let w (i : Fin n) := 1 + ∑ k, f k i
  let q (i : Fin n) := (s.x i + ∑ k, f k i * p k i) / w i + d
  have pos (i : Fin n) : 0 < w i :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => nn j i)
  have eq (i : Fin n) : w i * q i = s.x i + (∑ k, f k i * p k i) + w i*d := by
    unfold q
    rw [mul_add,mul_div_cancel₀ _ (pos i).ne']
  apply OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.recover
    (f := f) (p := fun i j => p i j + d) (w := w) (q := q)
  · refine ⟨valid.1,?_⟩
    intro i j ne e
    change 1 ≤ |s.x i + d - (s.x j + d)|
    rw [add_sub_add_right_eq_sub]
    exact valid.2 i j ne e
  · exact nn
  · intro i j h
    obtain ⟨e,a,b⟩ := edge i j h
    dsimp only
    exact ⟨e,⟨by linarith [a.1], by linarith [a.2]⟩,by linarith [b.1],by linarith [b.2]⟩
  · exact fun _ => rfl
  · intro j
    dsimp only
    rw [eq]
    simp only [mul_add, sum_add_distrib, ← sum_mul,w]
    ring
  · intro j hj
    apply le_of_mul_le_mul_left _ (pos j)
    rw [mul_zero,eq]
    exact slack j hj
  · exact wt
  intro j hj
  simp only [mul_add, sum_add_distrib, ← sum_mul, mom j hj, wt j hj, eq, w]

lemma slack_move (s : Stack n) (f p : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = 1 + ∑ k, f k j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = s.x j + ∑ k, f k j * p k j)
    (existsBase : ∃ j, s.layer j = 1)
    (slack : ∀ j, s.layer j = 1 → s.x j + (∑ k, f k j * p k j) < 0) :
    ∃ t : Stack n, t.layer = s.layer ∧ IsBalanced t ∧ ∀ i, s.x i < t.x i := by
  let S := univ.filter (fun i => s.layer i = 1)
  have ne : S.Nonempty := by
    obtain ⟨j,h⟩ := existsBase
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let d (j : Fin n) := -(s.x j + (∑ k, f k j * p k j)) / (1 + ∑ k, f k j)
  have pos (j : Fin n) : 0 < 1 + ∑ k, f k j :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k j)
  obtain ⟨j,hj,least⟩ := exists_min_image S d ne
  have dp : 0 < d j := div_pos (neg_pos.mpr (slack j (mem_filter.mp hj).2)) (pos j)
  refine ⟨⟨fun i => s.x i + d j,s.layer⟩, rfl, translate s f p valid nn edge wt mom (d j) ?_,
    fun i => lt_add_of_pos_right _ dp⟩
  intro i hi
  have h := least i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have u := (le_div_iff₀ (pos i)).mp h
  linarith

/-- Replace the entire supporting row. Each second-row block can be
treated separately because both its total force and moment are preserved.
Strict slack on the rightmost support then improves every upper centre. -/
lemma splice (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (y : Fin n → ℝ) (b : Fin n) (hb : s.layer b = 1)
    (west : ∀ j, s.layer j = 1 → j ≠ b → y j + 1/2 ≤ 0)
    (sep : ∀ i, s.layer i = 1 → ∀ j, s.layer j = 1 → i ≠ j → 1 ≤ |y i - y j|)
    (c : Fin n → ℝ) (other : ∀ j, s.layer j ≠ 2 → c j = 0)
    (install : ∀ j, s.layer j = 2 → ∃ g t : Fin n → ℝ,
      (∀ k, 0 ≤ g k) ∧ (∀ k, g k ≠ 0 → s.layer k = 1 ∧
        t k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ t k ∈ Set.Icc (y k-1/2) (y k+1/2)) ∧
      (∑ k, g k) = w j ∧ (∑ k, g k * t k) = w j*q j ∧ g b * t b = c j)
    (slack : y b + ∑ j, c j < 0) :
    ∃ t : Stack n, t.layer = s.layer ∧ IsBalanced t ∧
      ∀ i, 1 < s.layer i → s.x i < t.x i := by
  let X (i : Fin n) := if s.layer i = 1 then y i else s.x i
  have below (j : Fin n) (h : s.layer j = 1) : X j = y j := if_pos h
  have above (j : Fin n) (h : 1 < s.layer j) : X j = s.x j := if_neg h.ne'
  have ok : IsValidPlacement (Stack.mk X s.layer) := by
    refine ⟨valid.1,?_⟩
    intro i j ne e
    change s.layer i = s.layer j at e
    change 1 ≤ |X i - X j|
    by_cases d : s.layer i = 1
    · rw [below i d,below j (e.symm.trans d)]
      exact sep i d j (e.symm.trans d) ne
    simp only [X,if_neg d,if_neg (show s.layer j ≠ 1 from fun a => d (e.trans a))]
    exact valid.2 i j ne e
  have row (i : Fin n) :
      ∃ g t : Fin n → ℝ, (∀ k, 0 ≤ g k) ∧
      (∀ k, g k ≠ 0 → s.layer i = s.layer k + 1 ∧
        t k ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ t k ∈ Set.Icc (X k-1/2) (X k+1/2)) ∧
      (1 < s.layer i → (∑ k, g k) = w i ∧ (∑ k, g k * t k) = w i*q i) ∧
      (∀ k, 1 < s.layer k → g k = f i k ∧ g k * t k = f i k * p i k) ∧
      g b * t b = c i := by
    by_cases h : s.layer i = 2
    · obtain ⟨g,t,gn,ge,gw,gm,gb⟩ := install i h
      refine ⟨g,t,gn,?_,fun _ => ⟨gw,gm⟩,?_,gb⟩
      · intro k hk
        obtain ⟨l,a,d⟩ := ge k hk
        rw [above i (by omega),below k l]
        exact ⟨by omega,a,d⟩
      intro k hk
      have z : g k = 0 := by
        by_contra nz
        exact hk.ne (ge k nz).1.symm
      have u : f i k = 0 := by
        by_contra nz
        have := (edge i k nz).1
        omega
      simp [z,u]
    refine ⟨f i,p i,nn i,?_,fun u => ⟨wt i u,mom i u⟩,fun _ _ => ⟨rfl,rfl⟩,?_⟩
    · intro k hk
      obtain ⟨l,a,d⟩ := edge i k hk
      have := (valid.1 k).1
      rw [above i (by omega), above k (by omega)]
      exact ⟨l,a,d⟩
    have z : f i b = 0 := by
      by_contra nz
      have := (edge i b nz).1
      omega
    rw [z,zero_mul,other i h]
  choose g t ng ge totals same cost using row
  have gw (j : Fin n) (hi : 1 < s.layer j) : ∑ k, g j k = 1 + ∑ k, g k j := by
    rw [(totals j hi).1, hw j]
    exact congrArg (fun a : ℝ => 1+a) (sum_congr rfl fun k _ => (same k j hi).1.symm)
  have gm (j : Fin n) (hi : 1 < s.layer j) :
      ∑ k, g j k * t j k = X j + ∑ k, g k j * t k j := by
    rw [(totals j hi).2, hq j, above j hi]
    exact congrArg (fun a : ℝ => s.x j+a) (sum_congr rfl fun k _ => (same k j hi).2.symm)
  have free (j : Fin n) (l : s.layer j = 1) : X j + ∑ k, g k j * t k j < 0 := by
    by_cases h : j = b
    · subst j
      rw [below b hb, sum_congr rfl (fun k _ => cost k)]
      exact slack
    have ny : X j + 1/2 ≤ 0 := by rw [below j l]; exact west j l h
    refine add_neg_of_neg_of_nonpos (by linarith) (sum_nonpos ?_)
    intro k _
    by_cases d : g k j = 0
    · simp [d]
    exact mul_nonpos_of_nonneg_of_nonpos (ng k j) ((ge k j d).2.2.2.trans ny)
  obtain ⟨u,lay,bu,up⟩ := slack_move ⟨X,s.layer⟩ g t ok ng ge gw gm ⟨b,hb⟩ free
  refine ⟨u,lay,bu,fun i hi => ?_⟩
  rw [← above i hi]
  exact up i

/-- An optimal placement has no slack in the eastern end of its bottom
row. The price from every incoming block is minimal, for every equilibrium.
The marked block may be any upper block. -/
lemma tight_cap (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) (hi : 1 < s.layer i)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (z : ℝ) (low : z ≤ s.x b - 1/2) (cap : ∀ j, s.layer j = 2 → q j ≤ z+1) :
    let C (j : Fin n) :=
      let l := s.x j - 1/2
      if s.layer j = 2 then
        if z ≤ q j then w j*q j else if l+1 < z then 0 else w j*(q j-l)/(z-l)*z
      else 0
    z = s.x b - 1/2 ∧ q b = 0 ∧ (∀ j, C j = f j b * p j b) ∧
      z + 1/2 + ∑ j, C j = 0 := by
  intro C
  have pos (j : Fin n) : 0 < w j := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k j)
  have bound : s.x b - 1/2 < 0 :=
    (interior _ _ _ _ _ (fun j => nn j b) (fun j d => (edge j b d).2.2)
      (hw b) (hq b)).1.trans_le (floor b hb)
  let S := univ.filter fun a => s.layer a = 1
  have mem (j : Fin n) : j ∈ S ↔ s.layer j = 1 := by simp [S]
  have bs : b ∈ S := (mem b).mpr hb
  have sep (j : Fin n) (hj : j ∈ S) (k : Fin n) (hk : k ∈ S) (ne : j ≠ k) :
      1 ≤ |s.x j - s.x k| := valid.2 j k ne (((mem j).mp hj).trans ((mem k).mp hk).symm)
  have west (j : Fin n) (hj : j ∈ S) (ne : j ≠ b) : s.x j + 1/2 ≤ 0 := by
    have h := sep j hj b bs ne
    rw [abs_of_nonpos (sub_nonpos.mpr (right j ((mem j).mp hj)))] at h
    linarith
  obtain ⟨y,yb,less,apart,cover⟩ := new_floor S s.x sep b bs z low
  have cost (j : Fin n) (l : s.layer j = 2) : C j ≤ f j b * p j b ∧
      ∃ g t : Fin n → ℝ, (∀ k, 0 ≤ g k) ∧ (∀ k, g k ≠ 0 → s.layer k = 1 ∧
        t k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ t k ∈ Set.Icc (y k-1/2) (y k+1/2)) ∧
      (∑ k, g k) = w j ∧ (∑ k, g k * t k) = w j*q j ∧ g b * t b = C j := by
    have e : s.x j - 1/2 + 1 = s.x j + 1/2 := by ring
    have old (k : Fin n) (h : f j k ≠ 0) :
        k ∈ S ∧ p j k ∈ Set.Icc (s.x j-1/2) (s.x j-1/2+1) ∧
        p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2) := by
      rw [e,mem]
      obtain ⟨d,a,c⟩ := edge j k h
      exact ⟨by omega,a,c⟩
    have t := reprice S s.x y b bs z (low.trans bound.le) low west yb less cover
      (s.x j-1/2) (w j) (q j) (pos j) (cap j l) (f j) (p j) (nn j)
      (wt j (by omega)) (mom j (by omega)) old
    simpa only [mem,e,C,if_pos l] using t
  have other (j : Fin n) (h : s.layer j ≠ 2) : C j = 0 := if_neg h
  have lower (j : Fin n) : C j ≤ f j b * p j b := by
    by_cases l : s.layer j = 2
    · exact (cost j l).1
    have u : f j b = 0 := by
      by_contra nz
      have := (edge j b nz).1
      omega
    rw [other j l,u,zero_mul]
  have noSlack : 0 ≤ y b + ∑ j, C j := by
    by_contra! h
    obtain ⟨t,l,ht,up⟩ := splice s f p w q valid nn edge hw hq wt mom y b hb
      (fun j hj ne => (less j ((mem j).mpr hj) ne).trans (low.trans bound.le))
      (fun j hj k hk => apart j ((mem j).mpr hj) k ((mem k).mpr hk))
      C other (fun j l => (cost j l).2) h
    exact (opt t l ht).not_gt (up i hi)
  rw [yb] at noSlack
  have lc : ∑ j, C j ≤ ∑ j, f j b * p j b := sum_le_sum fun j _ => lower j
  have pay : w b * q b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pos b).le (floor b hb)
  have he := hq b
  have ez : z = s.x b - 1/2 := by linarith
  have eq : w b * q b = 0 := by linarith
  have same : ∑ j, C j = ∑ j, f j b * p j b := by linarith
  refine ⟨ez,(mul_eq_zero.mp eq).resolve_left (pos b).ne',?_,by linarith⟩
  intro j
  exact le_antisymm (lower j) (not_lt.mp fun h =>
    same.not_lt (sum_lt_sum (fun k _ => lower k) ⟨j,mem_univ _,h⟩))

/-- The rightmost block in the second row necessarily presses on the
extreme end of the eastern base. It contacts no other base. -/
lemma exposed (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) (hi : 1 < s.layer i)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (two : ∃ j, s.layer j = 2) :
    ∃ a, s.layer a = 2 ∧ s.x b < s.x a ∧ q a = s.x b + 1/2 ∧ q b = 0 ∧
      (∀ k, f a k ≠ 0 → k = b) ∧ f a b = w a ∧ p a b = q a ∧
      ∀ j, s.layer j = 2 → j ≠ a → s.x j + 1 ≤ s.x a ∧ q j < q a := by
  have pos (j : Fin n) : 0 < w j := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k j)
  have ins (j : Fin n) : s.x j-1/2 < q j ∧ q j < s.x j+1/2 :=
    interior _ _ _ _ _ (fun k => nn k j) (fun k d => (edge k j d).2.2) (hw j) (hq j)
  let A := univ.filter fun j => s.layer j = 2
  have ne : A.Nonempty := by
    obtain ⟨k,h⟩ := two
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨a,ha,ma⟩ := exists_max_image A q ne
  have la := (mem_filter.mp ha).2
  have ua : 1 < s.layer a := by omega
  have bound : q a ≤ s.x b + 1/2 := by
    obtain ⟨k,hk,h⟩ := (bracket (f a) (p a) (pos a) (nn a) (wt a ua) (mom a ua)).2
    obtain ⟨l,_,y⟩ := edge a k hk
    exact (h.trans y.2).trans (add_le_add (right k (by omega)) le_rfl)
  obtain ⟨e,hbq,_⟩ := tight_cap s f p w q valid nn edge hw hq floor wt mom i hi opt b hb
    right (q a-1) (by linarith) (fun j l => by
      linarith [ma j (mem_filter.mpr ⟨mem_univ _,l⟩)])
  have qa : q a = s.x b + 1/2 := by linarith
  have ax : s.x b < s.x a := by linarith [(ins a).2]
  have only (k : Fin n) (nz : f a k ≠ 0) : k = b := by
    obtain ⟨l,v,u⟩ := edge a k nz
    have lk : s.layer k = 1 := by omega
    by_contra d
    have gap := valid.2 k b d (lk.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right k lk))] at gap
    linarith [u.2,v.1]
  have zero (k : Fin n) (d : k ≠ b) : f a k = 0 := by
    by_contra h
    exact d (only k h)
  have fa : f a b = w a := by
    rw [← wt a ua]
    exact (sum_eq_single_of_mem b (mem_univ _) (fun k _ => zero k)).symm
  have pa : p a b = q a := by
    apply mul_left_cancel₀ (pos a).ne'
    rw [← mom a ua, sum_eq_single_of_mem b (mem_univ _) (fun k _ h => by rw [zero k h,zero_mul]),fa]
  refine ⟨a,la,ax,qa,hbq,only,fa,pa,?_⟩
  intro j lj d
  have qja := ma j (mem_filter.mpr ⟨mem_univ _,lj⟩)
  have gap := valid.2 j a d (lj.trans la.symm)
  have h : s.x j + 1 ≤ s.x a := by
    rcases le_total (s.x j) (s.x a) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at gap
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at gap
    linarith [(ins j).1,(ins a).2]
  exact ⟨h,by linarith [(ins j).2,(ins a).1]⟩

/-! ## Recover contact forces and moments from two scalars per block -/

/-- Two reversed contacts can only meet at a common corner of four blocks.
Both have exactly the same line of action. -/
lemma corner (s : Stack n) (f m : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2))
    (i j a b : Fin n) (ia : f i a ≠ 0) (jb : f j b ≠ 0)
    (ly : s.layer i = s.layer j) (ij : s.x i < s.x j) (ba : s.x b < s.x a) :
    s.x i = s.x b ∧ s.x j = s.x a ∧ s.x i + 1 = s.x j ∧
      m i a = f i a * (s.x i + 1/2) ∧ m j b = f j b * (s.x i + 1/2) := by
  have lx : s.layer b = s.layer a := by
    have := lev i a ia
    have := lev j b jb
    omega
  have up := valid.2 i j (fun h => ij.ne (congrArg s.x h)) ly
  have dn := valid.2 b a (fun h => ba.ne (congrArg s.x h)) lx
  rw [abs_of_nonpos (sub_nonpos.mpr ij.le)] at up
  rw [abs_of_nonpos (sub_nonpos.mpr ba.le)] at dn
  have leta : s.x a - 1/2 ≤ s.x i + 1/2 :=
    le_of_mul_le_mul_left ((hit i a).2.2.1.trans (hit i a).2.1) (lt_of_le_of_ne (nn i a) ia.symm)
  have letb : s.x j - 1/2 ≤ s.x b + 1/2 :=
    le_of_mul_le_mul_left ((hit j b).1.trans (hit j b).2.2.2) (lt_of_le_of_ne (nn j b) jb.symm)
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · exact le_antisymm (hit i a).2.1 (by
      rw [show s.x i + 1/2 = s.x a - 1/2 by linarith]
      exact (hit i a).2.2.1)
  exact le_antisymm (by
    rw [show s.x i + 1/2 = s.x b + 1/2 by linarith]
    exact (hit j b).2.2.2) (by
    rw [show s.x i + 1/2 = s.x j - 1/2 by linarith]
    exact (hit j b).1)

lemma add_at {u v x y d c : ℝ} (hd : 0 ≤ d)
    (hx : x-1/2 ≤ c ∧ c ≤ x+1/2) (hy : y-1/2 ≤ c ∧ c ≤ y+1/2)
    (h : u*(x-1/2) ≤ v ∧ v ≤ u*(x+1/2) ∧ u*(y-1/2) ≤ v ∧ v ≤ u*(y+1/2)) :
    (u+d)*(x-1/2) ≤ v+d*c ∧ v+d*c ≤ (u+d)*(x+1/2) ∧
      (u+d)*(y-1/2) ≤ v+d*c ∧ v+d*c ≤ (u+d)*(y+1/2) := by
  simp only [add_mul]
  exact ⟨add_le_add h.1 (mul_le_mul_of_nonneg_left hx.1 hd),
    add_le_add h.2.1 (mul_le_mul_of_nonneg_left hx.2 hd),
    add_le_add h.2.2.1 (mul_le_mul_of_nonneg_left hy.1 hd),
    add_le_add h.2.2.2 (mul_le_mul_of_nonneg_left hy.2 hd)⟩

lemma drop_at {u v x y d c : ℝ} (hd : d ≤ u)
    (hx : x-1/2 ≤ c ∧ c ≤ x+1/2) (hy : y-1/2 ≤ c ∧ c ≤ y+1/2)
    (h : v = u*c) :
    0 ≤ u + -d ∧ (u + -d)*(x-1/2) ≤ v+ -d*c ∧ v+ -d*c ≤ (u + -d)*(x+1/2) ∧
      (u + -d)*(y-1/2) ≤ v+ -d*c ∧ v+ -d*c ≤ (u + -d)*(y+1/2) := by
  have pos : 0 ≤ u + -d := by linarith
  rw [h, ← add_mul]
  exact ⟨pos,mul_le_mul_of_nonneg_left hx.1 pos,mul_le_mul_of_nonneg_left hx.2 pos,
    mul_le_mul_of_nonneg_left hy.1 pos,mul_le_mul_of_nonneg_left hy.2 pos⟩

/- Replace the smaller of two crossed forces, and an equal amount
of the other, by vertical contacts at the common point. -/
set_option maxHeartbeats 500000 in
lemma uncross (s : Stack n) (f m : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2))
    (i j a b : Fin n) (ia : f i a ≠ 0) (jb : f j b ≠ 0)
    (ly : s.layer i = s.layer j) (ij : s.x i < s.x j) (ba : s.x b < s.x a) :
    ∃ g t : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ g u v) ∧
      (∀ u v, g u v ≠ 0 → s.layer u = s.layer v + 1) ∧
      (∀ u v, g u v * (s.x u - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x u + 1/2) ∧
        g u v * (s.x v - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x v + 1/2)) ∧
      (∀ u, ∑ v, g u v = ∑ v, f u v) ∧ (∀ u, ∑ v, t u v = ∑ v, m u v) ∧
      (∀ v, ∑ u, g u v = ∑ u, f u v) ∧ (∀ v, ∑ u, t u v = ∑ u, m u v) ∧
      (univ.filter (fun e : Fin n × Fin n => g e.1 e.2 ≠ 0 ∧ s.x e.1 ≠ s.x e.2)).card <
        (univ.filter (fun e : Fin n × Fin n => f e.1 e.2 ≠ 0 ∧ s.x e.1 ≠ s.x e.2)).card := by
  obtain ⟨ib,ja,step,ma,mb⟩ := corner s f m valid nn lev hit i j a b ia jb ly ij ba
  have nij : i ≠ j := fun h => ij.ne (congrArg s.x h)
  have nba : b ≠ a := fun h => ba.ne (congrArg s.x h)
  let d := min (f i a) (f j b)
  have dp : 0 ≤ d := le_min (nn _ _) (nn _ _)
  let c := s.x i + 1/2
  have ci : s.x i-1/2 ≤ c ∧ c ≤ s.x i+1/2 := ⟨by unfold c; linarith,le_rfl⟩
  have cj : s.x j-1/2 ≤ c ∧ c ≤ s.x j+1/2 := by unfold c; constructor <;> linarith
  have ca : s.x a-1/2 ≤ c ∧ c ≤ s.x a+1/2 := ja ▸ cj
  have cb : s.x b-1/2 ≤ c ∧ c ≤ s.x b+1/2 := by rw [← ib]; exact ci
  let A (u : Fin n) := (if u = i then (1:ℝ) else 0) - (if u = j then 1 else 0)
  let B (v : Fin n) := (if v = b then (1:ℝ) else 0) - (if v = a then 1 else 0)
  let D (u v : Fin n) := A u * B v * d
  have d1 : D i a = -d := by simp [D,A,B,nij,nba.symm]
  have d2 : D j b = -d := by simp [D,A,B,nij.symm,nba]
  have d3 : D i b = d := by simp [D,A,B,nij,nba]
  have d4 : D j a = d := by simp [D,A,B,nij.symm,nba.symm]
  have casesD (u v : Fin n) :
      D u v = 0 ∨ (u=i ∧ v=a) ∨ (u=j ∧ v=b) ∨ (u=i ∧ v=b) ∨ (u=j ∧ v=a) := by
    by_cases z : u=i ∨ u=j
    · by_cases w : v=a ∨ v=b
      · rcases z with rfl|rfl <;> rcases w with rfl|rfl <;> simp
      exact Or.inl (by simp [D,B,(not_or.mp w).1,(not_or.mp w).2])
    exact Or.inl (by simp [D,A,(not_or.mp z).1,(not_or.mp z).2])
  let g (u v : Fin n) := f u v + D u v
  let t (u v : Fin n) := m u v + D u v * c
  have goods (u v : Fin n) :
      0 ≤ g u v ∧ g u v * (s.x u - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x u + 1/2) ∧
        g u v * (s.x v - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x v + 1/2) := by
    unfold g t
    rcases casesD u v with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [h,add_zero,zero_mul]
      exact ⟨nn u v,hit u v⟩
    · rw [d1]
      exact drop_at (min_le_left _ _) ci ca ma
    · rw [d2]
      exact drop_at (min_le_right _ _) cj cb mb
    · rw [d3]
      exact ⟨add_nonneg (nn _ _) dp,add_at dp ci cb (hit _ _)⟩
    rw [d4]
    exact ⟨add_nonneg (nn _ _) dp,add_at dp cj ca (hit _ _)⟩
  have rows (u : Fin n) : ∑ v, D u v = 0 := by
    simp only [D, ← sum_mul, ← mul_sum]
    simp [B,sum_sub_distrib]
  have cols (v : Fin n) : ∑ u, D u v = 0 := by
    simp only [D, ← sum_mul]
    simp [A,sum_sub_distrib]
  refine ⟨g,t,fun u v => (goods u v).1,?_,fun u v => (goods u v).2,?_,?_,?_,?_,?_⟩
  · intro u v nz
    have := lev i a ia
    have := lev j b jb
    rcases casesD u v with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lev u v (by simpa only [g,h,add_zero] using nz)
    all_goals omega
  · intro u
    simp only [g,sum_add_distrib,rows,add_zero]
  · intro u
    simp only [t,sum_add_distrib,← sum_mul,rows,zero_mul,add_zero]
  · intro v
    simp only [g,sum_add_distrib,cols,add_zero]
  · intro v
    simp only [t,sum_add_distrib,← sum_mul,cols,zero_mul,add_zero]
  apply card_lt_card
  constructor
  · rintro ⟨u,v⟩ h
    obtain ⟨-,nz,ne⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,?_,ne⟩
    change g u v ≠ 0 at nz
    change s.x u ≠ s.x v at ne
    rcases casesD u v with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [g,h,add_zero] using nz
    · exact ia
    · exact jb
    · exact (ne ib).elim
    exact (ne ja).elim
  intro h
  rcases le_total (f i a) (f j b) with e|e
  · have z : g i a = 0 := by simp [g,d1,d,min_eq_left e]
    have nz : g i a ≠ 0 :=
      (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ (i,a),ia,fun e => ij.ne (e.trans ja.symm)⟩))).2.1
    exact nz z
  have z : g j b = 0 := by simp [g,d2,d,min_eq_right e]
  have nz : g j b ≠ 0 :=
    (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ (j,b),jb,fun e => ij.ne.symm (e.trans ib.symm)⟩))).2.1
  exact nz z

lemma ordered (s : Stack n) (f m : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2)) :
    ∃ g t : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ g u v) ∧
      (∀ u v, g u v ≠ 0 → s.layer u = s.layer v + 1) ∧
      (∀ u v, g u v * (s.x u - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x u + 1/2) ∧
        g u v * (s.x v - 1/2) ≤ t u v ∧ t u v ≤ g u v * (s.x v + 1/2)) ∧
      (∀ u, ∑ v, g u v = ∑ v, f u v) ∧ (∀ u, ∑ v, t u v = ∑ v, m u v) ∧
      (∀ v, ∑ u, g u v = ∑ u, f u v) ∧ (∀ v, ∑ u, t u v = ∑ u, m u v) ∧
      (∀ i j a b, g i a ≠ 0 → g j b ≠ 0 → s.layer i = s.layer j → s.x i < s.x j →
        s.x a ≤ s.x b) := by
  let cost (g : Fin n → Fin n → ℝ) :=
    (univ.filter (fun e : Fin n × Fin n => g e.1 e.2 ≠ 0 ∧ s.x e.1 ≠ s.x e.2)).card
  generalize h : cost f = k
  induction k using Nat.strong_induction_on generalizing f m with
  | h k ih =>
    by_cases good : ∀ i j a b, f i a ≠ 0 → f j b ≠ 0 → s.layer i = s.layer j →
        s.x i < s.x j → s.x a ≤ s.x b
    · exact ⟨f,m,nn,lev,hit,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,good⟩
    push Not at good
    obtain ⟨i,j,a,b,ia,jb,ly,ij,ba⟩ := good
    obtain ⟨g,t,gn,gl,gh,r1,r2,c1,c2,less⟩ :=
      uncross s f m valid nn lev hit i j a b ia jb ly ij ba
    have decr : cost g < k := by rw [← h]; exact less
    obtain ⟨u,v,un,ul,uh,d1,d2,e1,e2,o⟩ := ih (cost g) decr g t gn gl gh rfl
    exact ⟨u,v,un,ul,uh,fun l => (d1 l).trans (r1 l),fun l => (d2 l).trans (r2 l),
      fun l => (e1 l).trans (c1 l),fun l => (e2 l).trans (c2 l),o⟩

lemma rectangle_small (f : Fin n → Fin n → ℝ) (A B : Finset (Fin n))
    (nn : ∀ i j, 0 ≤ f i j)
    (cross : ∀ i ∈ A, ∀ j ∉ B, f i j ≠ 0 → ∀ k ∉ A, ∀ l ∈ B, f k l = 0)
    (le : (∑ i ∈ A, ∑ j, f i j) ≤ ∑ j ∈ B, ∑ i, f i j) :
    ∀ i ∈ A, ∀ j ∉ B, f i j = 0 := by
  intro i hi j hj
  by_contra nz
  have sub (l : Fin n) (hl : l ∈ B) : ∑ k, f k l = ∑ k ∈ A, f k l :=
    (sum_subset (subset_univ A) fun k _ hk => cross i hi j hj nz k hk l hl).symm
  rw [sum_congr rfl sub, sum_comm (s := B) (t := A)] at le
  refine le.not_gt (sum_lt_sum (fun k _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun m _ _ => nn k m)) ⟨i,hi,?_⟩)
  have h : insert j B ⊆ univ := subset_univ _
  have hu := sum_le_sum_of_subset_of_nonneg h (fun m _ _ => nn i m)
  rw [sum_insert hj] at hu
  exact (lt_add_of_pos_left _ (lt_of_le_of_ne (nn i j) (Ne.symm nz))).trans_le hu

/-- A rectangle cut from two ordered rows has exactly the smaller
prefix load. Its first moment is the one paired with that load. -/
lemma rectangle (f m : Fin n → Fin n → ℝ) (A B : Finset (Fin n))
    (nn : ∀ i j, 0 ≤ f i j) (zero : ∀ i j, f i j = 0 → m i j = 0)
    (cross : ∀ i ∈ A, ∀ j ∉ B, f i j ≠ 0 → ∀ k ∉ A, ∀ l ∈ B, f k l = 0) :
    (∑ i ∈ A, ∑ j ∈ B, m i j) =
      if (∑ i ∈ A, ∑ j, f i j) ≤ (∑ j ∈ B, ∑ i, f i j)
      then (∑ i ∈ A, ∑ j, m i j) else (∑ j ∈ B, ∑ i, m i j) := by
  split
  next le =>
    exact sum_congr rfl fun i hi => sum_subset (subset_univ B) fun j _ hj =>
      zero i j (rectangle_small f A B nn cross le i hi j hj)
  next lt =>
    have flip : ∀ l ∈ B, ∀ k ∉ A, f k l ≠ 0 → ∀ j ∉ B, ∀ i ∈ A, f i j = 0 := by
      intro l hl k hk nz j hj i hi
      exact Classical.byContradiction fun h => nz (cross i hi j hj h k hk l hl)
    have h := rectangle_small (fun j i => f i j) B A (fun j i => nn i j) flip (le_of_not_ge lt)
    rw [sum_comm]
    exact sum_congr rfl fun j hj => sum_subset (subset_univ A) fun i _ hi =>
      zero i j (h j hj i hi)

lemma cell (f : Fin n → Fin n → ℝ) (A B : Finset (Fin n)) (i j : Fin n)
    (hi : i ∉ A) (hj : j ∉ B) :
    let K (P Q : Finset (Fin n)) := ∑ u ∈ P, ∑ v ∈ Q, f u v
    K (insert i A) (insert j B) - K A (insert j B) - K (insert i A) B + K A B = f i j := by
  intro K
  simp only [K,sum_insert hi,sum_insert hj,sum_add_distrib]
  ring

/-- The formula for one contact applied to either coordinate. -/
lemma four (s : Stack n) (f m : Fin n → Fin n → ℝ)
    (nn : ∀ i j, 0 ≤ f i j) (zero : ∀ i j, f i j = 0 → m i j = 0)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (mono : ∀ i j a b, f i a ≠ 0 → f j b ≠ 0 → s.layer i = s.layer j → s.x i < s.x j →
      s.x a ≤ s.x b)
    (valid : IsValidPlacement s)
    (u v w q : Fin n → ℝ)
    (row : ∀ i, 1 < s.layer i → ∑ j, f i j = u i)
    (rval : ∀ i, 1 < s.layer i → ∑ j, m i j = v i)
    (col : ∀ j, ∑ i, f i j = w j)
    (cval : ∀ j, ∑ i, m i j = q j)
    (i j : Fin n) (adj : s.layer i = s.layer j + 1) :
    let P (a : Fin n) := univ.filter fun k => s.layer k = s.layer a ∧ s.x k < s.x a
    let K (A B : Finset (Fin n)) :=
      if (∑ k ∈ A, u k) ≤ (∑ l ∈ B, w l) then ∑ k ∈ A, v k else ∑ l ∈ B, q l
    K (insert i (P i)) (insert j (P j)) - K (P i) (insert j (P j)) -
      K (insert i (P i)) (P j) + K (P i) (P j) = m i j := by
  intro P K
  have pin (a k : Fin n) (h : k ∈ P a) : s.layer k = s.layer a ∧ s.x k < s.x a :=
    (mem_filter.mp h).2
  have self (a : Fin n) : a ∉ P a := fun h => (lt_irrefl _ (pin a a h).2)
  have down (a : Fin n) (A : Finset (Fin n)) (h : A = P a ∨ A = insert a (P a))
      (r : Fin n) (hr : r ∈ A) : s.layer r = s.layer a ∧
      ∀ t, s.layer t = s.layer a → t ∉ A → s.x r < s.x t := by
    have level : s.layer r = s.layer a ∧ s.x r ≤ s.x a := by
      rcases h with rfl|rfl
      · exact ⟨(pin a r hr).1,(pin a r hr).2.le⟩
      rcases mem_insert.mp hr with rfl|m'
      · exact ⟨rfl,le_rfl⟩
      exact ⟨(pin a r m').1,(pin a r m').2.le⟩
    refine ⟨level.1,?_⟩
    intro t ht nt
    have at' : s.x a ≤ s.x t := by
      by_contra! e
      have mp : t ∈ P a := mem_filter.mpr ⟨mem_univ _,ht,e⟩
      exact nt (by rcases h with rfl|rfl; exact mp; exact mem_insert_of_mem mp)
    have d : r ≠ t := fun e => nt (e ▸ hr)
    have sep := valid.2 r t d (level.1.trans ht.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (level.2.trans at'))] at sep
    linarith
  have corners (A B : Finset (Fin n)) (ha : A = P i ∨ A = insert i (P i))
      (hb : B = P j ∨ B = insert j (P j)) :
      K A B = ∑ a ∈ A, ∑ b ∈ B, m a b := by
    have no : ∀ a ∈ A, ∀ b ∉ B, f a b ≠ 0 → ∀ k ∉ A, ∀ l ∈ B, f k l = 0 := by
      intro a aA b nb ab k nk l lB
      by_contra kl
      obtain ⟨al,ad⟩ := down _ _ ha a aA
      obtain ⟨ll,ld⟩ := down _ _ hb l lB
      have := lev a b ab
      have := lev k l kl
      exact (ld b (by omega) nb).not_ge (mono a k b l ab kl (by omega) (ad k (by omega) nk))
    have h (a : Fin n) (ha' : a ∈ A) : 1 < s.layer a := by
      have := (down i A ha a ha').1
      have := (valid.1 j).1
      omega
    rw [rectangle f m A B nn zero no,
      sum_congr rfl (fun a ha' => row a (h a ha')),
      sum_congr rfl (fun a ha' => rval a (h a ha'))]
    simp only [col,cval,K]
  rw [corners _ _ (Or.inr rfl) (Or.inr rfl), corners _ _ (Or.inl rfl) (Or.inr rfl),
    corners _ _ (Or.inr rfl) (Or.inl rfl), corners _ _ (Or.inl rfl) (Or.inl rfl)]
  exact cell m _ _ i j (self i) (self j)

lemma actual (s : Stack n) (f m : Fin n → Fin n → ℝ) (w v : Fin n → ℝ)
    (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2))
    (wt : ∀ i, w i = 1 + ∑ j, f j i)
    (tor : ∀ i, v i = s.x i + ∑ j, m j i)
    (floor : ∀ i, s.layer i = 1 → v i ≤ 0)
    (rm : ∀ i, 1 < s.layer i → ∑ j, m i j = v i) :
    let p (i j : Fin n) := m i j / f i j
    let q (i : Fin n) := v i / w i
    (∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2)) ∧
    (∀ j, w j * q j = s.x j + ∑ k, f k j * p k j) ∧
    (∀ j, s.layer j = 1 → q j ≤ 0) ∧
    (∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) := by
  intro p q
  have pos (i : Fin n) : 0 < w i := by
    rw [wt i]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => nn j i)
  have eq (i j : Fin n) : f i j * p i j = m i j := by
    by_cases h : f i j = 0
    · have a := (hit i j).1
      have b := (hit i j).2.1
      rw [h,zero_mul] at a b ⊢
      exact le_antisymm a b
    exact mul_div_cancel₀ _ h
  have eqv (i : Fin n) : w i * q i = v i := mul_div_cancel₀ _ (pos i).ne'
  refine ⟨?_,?_,fun i h => div_nonpos_of_nonpos_of_nonneg (floor i h) (pos i).le,?_⟩
  · intro i j h
    have u := lt_of_le_of_ne (nn i j) h.symm
    obtain ⟨a,b,c,d⟩ := hit i j
    rw [← eq i j] at a b c d
    exact ⟨lev i j h,⟨le_of_mul_le_mul_left a u,le_of_mul_le_mul_left b u⟩,
      le_of_mul_le_mul_left c u,le_of_mul_le_mul_left d u⟩
  · intro i
    simp only [eq,eqv]
    exact tor i
  intro i h
  simp only [eq,eqv]
  exact rm i h

lemma restore (s : Stack n) (f m : Fin n → Fin n → ℝ) (w v : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2))
    (wt : ∀ i, w i = 1 + ∑ j, f j i)
    (tor : ∀ i, v i = s.x i + ∑ j, m j i)
    (floor : ∀ i, s.layer i = 1 → v i ≤ 0)
    (row : ∀ i, 1 < s.layer i → ∑ j, f i j = w i)
    (rm : ∀ i, 1 < s.layer i → ∑ j, m i j = v i) :
    IsBalanced s := by
  obtain ⟨edge,hq,fl,mom⟩ := actual s f m w v nn lev hit wt tor floor rm
  exact OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.recover
    valid nn edge wt hq fl row mom

lemma zero_moment {x f m : ℝ} (h : f * (x-1/2) ≤ m) (g : m ≤ f * (x+1/2)) (z : f = 0) :
    m = 0 := by
  rw [z,zero_mul] at h g
  exact le_antisymm g h

/- Each contact in the canonical arrangement is determined by the two
marginal quantities w and v on each block. At a pair of cumulative
boundaries, take the first moment of the side with smaller weight.
Then use inclusion-exclusion on the four pairs around the cell. -/
set_option maxHeartbeats 600000 in
theorem balance_test (s : Stack n) :
    let P (a : Fin n) := univ.filter fun k => s.layer k = s.layer a ∧ s.x k < s.x a
    let K (w v u : Fin n → ℝ) (A B : Finset (Fin n)) :=
      if (∑ k ∈ A, w k) ≤ (∑ l ∈ B, (w l-1)) then ∑ k ∈ A, v k else ∑ l ∈ B, u l
    let D (w v u : Fin n → ℝ) (i j : Fin n) :=
      if s.layer i = s.layer j + 1 then
        K w v u (insert i (P i)) (insert j (P j)) - K w v u (P i) (insert j (P j)) -
          K w v u (insert i (P i)) (P j) + K w v u (P i) (P j)
      else 0
    IsBalanced s ↔ IsValidPlacement s ∧ ∃ w v : Fin n → ℝ,
    let f := D w w (fun i => w i - 1)
    let m := D w v (fun i => v i - s.x i)
    (∀ j k, 0 ≤ f j k) ∧
    (∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2)) ∧
    (∀ i, w i = 1 + ∑ j, f j i) ∧
    (∀ i, v i = s.x i + ∑ j, m j i) ∧
    (∀ i, s.layer i = 1 → v i ≤ 0) ∧
    (∀ i, 1 < s.layer i → ∑ j, f i j = w i) ∧
    (∀ i, 1 < s.layer i → ∑ j, m i j = v i) := by
  intro P K D
  constructor
  · intro hs
    have valid := hs.1
    obtain ⟨f,p,w,q,nn,edge,hw,hq,hb,wt,mom⟩ := OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.internal hs
    let m (i j : Fin n) := f i j * p i j
    let v (i : Fin n) := w i * q i
    have ll (i j : Fin n) (h : f i j ≠ 0) := (edge i j h).1
    have hit (i j : Fin n) :
        f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
        f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2) := by
      by_cases h : f i j = 0
      · simp [m,h]
      obtain ⟨_,a,b⟩ := edge i j h
      exact ⟨mul_le_mul_of_nonneg_left a.1 (nn i j),mul_le_mul_of_nonneg_left a.2 (nn i j),
        mul_le_mul_of_nonneg_left b.1 (nn i j),mul_le_mul_of_nonneg_left b.2 (nn i j)⟩
    obtain ⟨g,t,ng,lg,hg,rg,rt,cg,ct,ord⟩ := ordered s f m valid nn ll hit
    have z (i j : Fin n) (h : g i j = 0) : t i j = 0 :=
      zero_moment (hg i j).1 (hg i j).2.1 h
    have r (i : Fin n) (hi : 1 < s.layer i) : ∑ j, g i j = w i :=
      (rg i).trans (wt i hi)
    have c (j : Fin n) : ∑ i, g i j = w j - 1 := by rw [cg,hw]; ring
    have r' (i : Fin n) (hi : 1 < s.layer i) : ∑ j, t i j = v i :=
      (rt i).trans (mom i hi)
    have c' (j : Fin n) : ∑ i, t i j = v j - s.x j := by
      rw [ct, show v j = s.x j + ∑ i, m i j from hq j]
      ring
    have e : D w w (fun i => w i-1) = g := by
      funext i j
      by_cases l : s.layer i = s.layer j + 1
      · rw [show D w w (fun i => w i-1) i j = _ from if_pos l]
        exact four s g g ng (fun _ _ d => d) lg ord valid w w _ _ r r c c i j l
      have gz : g i j = 0 := by
        by_contra nz
        exact l (lg i j nz)
      rw [gz]
      exact if_neg l
    have e' : D w v (fun i => v i-s.x i) = t := by
      funext i j
      by_cases l : s.layer i = s.layer j + 1
      · rw [show D w v (fun i => v i-s.x i) i j = _ from if_pos l]
        exact four s g t ng z lg ord valid w v _ _ r r' c c' i j l
      have gz : g i j = 0 := by
        by_contra nz
        exact l (lg i j nz)
      rw [z i j gz]
      exact if_neg l
    refine ⟨valid,w,v,?_⟩
    dsimp only
    rw [e,e']
    refine ⟨ng,hg,?_,?_,?_,r,r'⟩
    · intro i
      rw [c]; ring
    · intro i
      rw [c']; ring
    intro i hi
    have pos : 0 < w i := by
      rw [hw]
      exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => nn j i)
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (hb i hi)
  rintro ⟨hv,w,v,h⟩
  obtain ⟨nn,hit,wt,tor,fl,r,c⟩ := h
  refine restore _ _ _ w v hv nn ?_ hit wt tor fl r c
  intro i j nz
  by_contra d
  exact nz (if_neg d)

/-! ## Sharp support count by interval piercing -/

/-- Greedy interval piercing. The chosen intervals are disjoint.
Their left endpoints together meet every interval in the family. -/
lemma greedy {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (ok : ∀ i ∈ S, a i ≤ b i) :
    ∃ T ⊆ S, (∀ i ∈ S, ∃ j ∈ T, a i ≤ a j ∧ a j ≤ b i) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i < a j ∨ b j < a i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨e,he,hi⟩ := exists_max_image S a ne
    let U := S.filter (fun i => b i < a e)
    have less : U ⊂ S :=
      ⟨filter_subset _ _,fun h => ((mem_filter.mp (h he)).2.not_ge (ok e he))⟩
    obtain ⟨T,sub,meets,apart⟩ := ih U less (fun i h => ok i (less.1 h))
    have far {i : ι} (h : i ∈ T) : b i < a e := (mem_filter.mp (sub h)).2
    refine ⟨insert e T,insert_subset he (sub.trans less.1),?_,?_⟩
    · intro i h
      by_cases f : b i < a e
      · obtain ⟨j,hj,g⟩ := meets i (mem_filter.mpr ⟨h,f⟩)
        exact ⟨j,mem_insert_of_mem hj,g⟩
      exact ⟨e,mem_insert_self _ _,hi i h,not_lt.mp f⟩
    intro i h j k d
    rcases mem_insert.mp h with rfl|t
    · exact Or.inr (far ((mem_insert.mp k).resolve_left d.symm))
    rcases mem_insert.mp k with rfl|v
    · exact Or.inl (far t)
    exact apart i t j v d

/-- A certificate of disjointness also lower-bounds the size of any
other family of supporting points. -/
lemma pierce_bound {ι κ : Type} (T : Finset ι) (a b : ι → ℝ)
    (apart : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i < a j ∨ b j < a i)
    (U : Finset κ) (y : κ → ℝ)
    (meets : ∀ i ∈ T, ∃ j ∈ U, a i ≤ y j ∧ y j ≤ b i) :
    T.card ≤ U.card := by
  classical
  have h (i : T) : ∃ j : U, a i ≤ y j ∧ y j ≤ b i := by
    obtain ⟨j,hj,e⟩ := meets i i.property
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using h
  have inj : Function.Injective g := by
    intro i j e
    have h1 := hg i
    rw [e] at h1
    have h2 := hg j
    apply Subtype.ext
    by_contra d
    rcases apart i i.property j j.property d with l|l <;> linarith [h1.1,h1.2,h2.1,h2.2]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

/-- If an upper block has interval [l,l+1] and pressure q, it can
rest on a given set of supports iff the right endpoints of the supports
meet both [l,q+1] and [q,l+2]. The two roles may use the same support. -/
lemma pierce_iff (S : Finset (Fin n)) (x : Fin n → ℝ) (l w q : ℝ)
    (hw : 0 < w) (hlo : l ≤ q) (hhi : q ≤ l+1) :
    (∃ f p : Fin n → ℝ, (∀ j, 0 ≤ f j) ∧ (∀ j, f j ≠ 0 → j ∈ S ∧
      p j ∈ Set.Icc l (l+1) ∧ p j ∈ Set.Icc (x j-1/2) (x j+1/2)) ∧
      (∑ j, f j) = w ∧ (∑ j, f j * p j) = w*q) ↔
      (∃ a ∈ S, l ≤ x a + 1/2 ∧ x a + 1/2 ≤ q+1) ∧
      (∃ b ∈ S, q ≤ x b + 1/2 ∧ x b + 1/2 ≤ l+2) := by
  constructor
  · rintro ⟨f,p,nn,old,bal,tor⟩
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := bracket f p hw nn bal tor
    obtain ⟨aS,la,xa⟩ := old a ha
    obtain ⟨bS,lb,xb⟩ := old b hb
    refine ⟨⟨a,aS,la.1.trans xa.2,?_⟩,⟨b,bS,pb.trans xb.2,?_⟩⟩
    · linarith [xa.1]
    linarith [xb.1,lb.2]
  rintro ⟨⟨a,ha,a1,a2⟩,⟨b,hb,b1,b2⟩⟩
  let G (j : Fin n) (t : ℝ) :=
    j ∈ S ∧ t ∈ Set.Icc l (l+1) ∧ t ∈ Set.Icc (x j-1/2) (x j+1/2)
  by_cases left : q ≤ x a + 1/2
  · have e : G a q := ⟨ha,⟨hlo,hhi⟩,by linarith,left⟩
    obtain ⟨f,p,nn,ok,bal,tor,_⟩ := one_load G hw a e
    exact ⟨f,p,nn,ok,bal,tor⟩
  by_cases right : x b - 1/2 ≤ q
  · have e : G b q := ⟨hb,⟨hlo,hhi⟩,right,b1⟩
    obtain ⟨f,p,nn,ok,bal,tor,_⟩ := one_load G hw b e
    exact ⟨f,p,nn,ok,bal,tor⟩
  have ne : a ≠ b := by rintro rfl; exact left b1
  have ga : G a (x a+1/2) := ⟨ha,⟨a1,by linarith⟩,by linarith,le_rfl⟩
  have gb : G b (x b-1/2) := ⟨hb,⟨by linarith,by linarith⟩,le_rfl,by linarith⟩
  obtain ⟨f,p,nn,ok,bal,tor,_⟩ := two_loads (q := q) G hw a b ne ga gb (by linarith)
    (by linarith) (by linarith)
  exact ⟨f,p,nn,ok,bal,tor⟩

/-- A shortest supporting row, disregarding the table moment.
A disjoint family of demands of the same size certifies optimality.
The pressure of one selected terminal exceeds every other selected
pressure to its left by strictly more than one. -/
lemma foundation (A : Finset (Fin n)) (l q : Fin n → ℝ)
    (ins : ∀ i ∈ A, l i < q i ∧ q i < l i+1)
    (a : Fin n) (ha : a ∈ A) (last : ∀ j ∈ A, q j ≤ q a) :
    let S := A ×ˢ (univ : Finset Bool)
    let lo (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let hi (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    ∃ T ⊆ S,
      (∀ i ∈ S, ∃ j ∈ T, lo i ≤ lo j ∧ lo j ≤ hi i) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → hi i < lo j ∨ hi j < lo i) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 < |q i.1 - q j.1| ∧ 1 < |lo i - lo j|) ∧
      (∃ j ∈ T, lo j = q a) ∧ (∀ j ∈ T, lo j ≤ q a) ∧
      T.card ≤ A.card ∧
      ∀ (U : Finset (Fin n)) (x : Fin n → ℝ),
        (∀ i ∈ A, (∃ b ∈ U, l i ≤ x b + 1/2 ∧ x b + 1/2 ≤ q i+1) ∧
          (∃ b ∈ U, q i ≤ x b + 1/2 ∧ x b + 1/2 ≤ l i+2)) → T.card ≤ U.card := by
  intro S lo hi
  have props (i : Fin n × Bool) (h : i ∈ S) : lo i ≤ q i.1 ∧ q i.1 + 1 ≤ hi i := by
    have ii := ins _ (mem_product.mp h).1
    unfold lo hi
    split <;> constructor <;> linarith [ii.1,ii.2]
  have le (i : Fin n × Bool) (h : i ∈ S) : lo i ≤ hi i := by
    have := props i h
    linarith [this.1,this.2]
  obtain ⟨T,sub,hit,apart⟩ := greedy S lo hi le
  have far (i : Fin n × Bool) (h : i ∈ T) (j : Fin n × Bool) (k : j ∈ T) (ne : i ≠ j) :
      1 < |q i.1 - q j.1| ∧ 1 < |lo i - lo j| := by
    obtain ⟨l1,r1⟩ := props i (sub h)
    obtain ⟨l2,r2⟩ := props j (sub k)
    rcases apart i h j k ne with e|e
    · exact ⟨lt_of_lt_of_le (by linarith) (neg_le_abs _),
        lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
    exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _),
      lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
  have up (j : Fin n × Bool) (h : j ∈ T) : lo j ≤ q a :=
    (props j (sub h)).1.trans (last _ (mem_product.mp (sub h)).1)
  refine ⟨T,sub,hit,apart,far,?_,up,?_,?_⟩
  · obtain ⟨j,hj,qj,_⟩ := hit (a,true) (mem_product.mpr ⟨ha,mem_univ _⟩)
    exact ⟨j,hj,le_antisymm (up j hj) qj⟩
  · apply card_le_card_of_injOn Prod.fst
    · intro j h
      exact (mem_product.mp (sub h)).1
    intro i h j k d
    by_contra ne
    have gap := (far i h j k ne).1
    rw [d,sub_self,abs_zero] at gap
    linarith
  intro U x cover
  apply pierce_bound T lo hi apart U (fun b => x b + 1/2)
  rintro ⟨i,t⟩ h
  have hit' := cover i (mem_product.mp (sub h)).1
  cases t with
  | false => exact hit'.1
  | true => exact hit'.2

/-- Give the canonical supports available labels, with no gaps of
length zero between them. -/
lemma give_labels {ι : Type} (T : Finset ι) (lo : ι → ℝ)
    (gap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 < |lo i - lo j|)
    (U : Finset (Fin n)) (enough : T.card ≤ U.card) (z : ℝ)
    (top : ∃ e ∈ T, lo e = z+1) (up : ∀ e ∈ T, lo e ≤ z+1) :
    ∃ (D : Finset (Fin n)) (x : Fin n → ℝ) (b : Fin n),
      D ⊆ U ∧ D.card = T.card ∧ b ∈ D ∧ x b = z+1/2 ∧
      (∀ j ∈ D, j ≠ b → x j + 1/2 < z) ∧
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1 < |x i - x j|) ∧
      (∀ i ∈ T, ∃ j ∈ D, x j + 1/2 = lo i) := by
  classical
  obtain ⟨D,du,eq⟩ := exists_subset_card_eq enough
  let e : D ≃ T := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using eq)
  let x (j : Fin n) := if hj : j ∈ D then lo (e ⟨j,hj⟩) - 1/2 else 0
  have eval (j : D) : x j + 1/2 = lo (e j) := by
    simp only [x,dif_pos j.property,sub_add_cancel]
  have hit (i : ι) (h : i ∈ T) : ∃ j ∈ D, x j + 1/2 = lo i := by
    let j := e.symm ⟨i,h⟩
    exact ⟨j,j.property,by simpa only [j,e.apply_symm_apply] using eval j⟩
  have apart (i : Fin n) (hi : i ∈ D) (j : Fin n) (hj : j ∈ D) (d : i ≠ j) :
      1 < |x i - x j| := by
    have ne : (e ⟨i,hi⟩).val ≠ (e ⟨j,hj⟩).val :=
      fun h => d (congrArg Subtype.val (e.injective (Subtype.ext h)))
    have out := gap _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property ne
    rw [← eval, ← eval, add_sub_add_right_eq_sub] at out
    exact out
  obtain ⟨a,ha,qa⟩ := top
  obtain ⟨b,hb,bx⟩ := hit a ha
  refine ⟨D,x,b,du,eq,hb,by linarith,?_,apart,hit⟩
  intro j hj d
  have mx : x j + 1/2 ≤ z+1 := (eval ⟨j,hj⟩).le.trans (up _ (e ⟨j,hj⟩).property)
  have sep := apart j hj b hb d
  rw [abs_of_nonpos (by linarith)] at sep
  linarith

/-- A necessary bound for any placement with these upper pressures. -/
lemma necessary (A : Finset (Fin n)) (l w q : Fin n → ℝ)
    (ins : ∀ i ∈ A, l i < q i ∧ q i < l i+1)
    (pos : ∀ i ∈ A, 0 < w i)
    (a : Fin n) (ha : a ∈ A) (last : ∀ j ∈ A, q j ≤ q a)
    (z : ℝ) (endpt : q a = z+1) (D : Finset (Fin n))
    (x : Fin n → ℝ) (f p : Fin n → Fin n → ℝ)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1 ≤ |x i - x j|)
    (contact : ∀ i ∈ A, (∀ j, 0 ≤ f i j) ∧ (∀ j, f i j ≠ 0 → j ∈ D ∧
        p i j ∈ Set.Icc (l i) (l i+1) ∧ p i j ∈ Set.Icc (x j-1/2) (x j+1/2)) ∧
      (∑ j, f i j) = w i ∧ (∑ j, f i j * p i j) = w i*q i)
    (table : ∀ j ∈ D, x j + ∑ i ∈ A, f i j * p i j ≤ 0) :
    let c (i : Fin n) := if z ≤ q i then w i*q i
      else if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)*z
    (∀ i ∈ A, (∃ b ∈ D, l i ≤ x b + 1/2 ∧ x b + 1/2 ≤ q i+1) ∧
      (∃ b ∈ D, q i ≤ x b + 1/2 ∧ x b + 1/2 ≤ l i+2)) ∧
      z < 0 ∧ z + 1/2 + ∑ i ∈ A, c i ≤ 0 := by
  intro c
  have covered : (∀ i ∈ A, (∃ b ∈ D, l i ≤ x b + 1/2 ∧ x b + 1/2 ≤ q i+1) ∧
      (∃ b ∈ D, q i ≤ x b + 1/2 ∧ x b + 1/2 ≤ l i+2)) := by
    intro i hi
    apply (pierce_iff D x (l i) (w i) (q i) (pos i hi) (ins i hi).1.le (ins i hi).2.le).mp
    exact ⟨f i,p i,contact i hi⟩
  obtain ⟨k,hk,mx,_⟩ := (covered a ha).2
  obtain ⟨b,hb,mb⟩ := exists_max_image D x ⟨k,hk⟩
  have xl : z ≤ x b - 1/2 := by linarith [mb k hk]
  have neg : x b - 1/2 < 0 := by
    by_contra! h
    have p0 : 0 ≤ ∑ i ∈ A, f i b * p i b := by
      refine sum_nonneg fun i hi => ?_
      obtain ⟨nn,edge,_⟩ := contact i hi
      by_cases u : f i b = 0
      · simp [u]
      exact mul_nonneg (nn b) (h.trans (edge b u).2.2.1)
    linarith [table b hb]
  have west (i : Fin n) (h : i ∈ D) (ne : i ≠ b) : x i + 1/2 ≤ 0 := by
    have u := sep i h b hb ne
    rw [abs_of_nonpos (sub_nonpos.mpr (mb i h))] at u
    linarith
  obtain ⟨y,yb,yw,_,yc⟩ := new_floor D x sep b hb z xl
  have each (i : Fin n) (h : i ∈ A) : c i ≤ f i b * p i b := by
    obtain ⟨nn,edge,wt,mom⟩ := contact i h
    exact (reprice D x y b hb z (xl.trans neg.le) xl west yb yw yc
      (l i) (w i) (q i) (pos i h) ((last i h).trans endpt.le) (f i) (p i)
      nn wt mom edge).1
  exact ⟨covered,xl.trans_lt neg,by linarith [table b hb,sum_le_sum each]⟩

/-- The greedy row also attains the moment bound on its eastern support.
Every one of its other supports has strict table slack. -/
lemma sufficient (A : Finset (Fin n)) (l w q : Fin n → ℝ)
    (ins : ∀ i ∈ A, l i < q i ∧ q i < l i+1)
    (pos : ∀ i ∈ A, 0 < w i)
    (a : Fin n) (_ha : a ∈ A) (last : ∀ j ∈ A, q j ≤ q a)
    (z : ℝ) (endpt : q a = z+1) (U : Finset (Fin n)) :
    let S := A ×ˢ (univ : Finset Bool)
    let lo (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let hi (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let c (i : Fin n) := if z ≤ q i then w i*q i
      else if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)*z
    ∀ T ⊆ S,
      (∀ i ∈ S, ∃ j ∈ T, lo i ≤ lo j ∧ lo j ≤ hi i) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 < |lo i - lo j|) →
      (∃ j ∈ T, lo j = q a) → (∀ j ∈ T, lo j ≤ q a) →
      T.card ≤ U.card → z < 0 → z + 1/2 + (∑ i ∈ A, c i) ≤ 0 →
    ∃ (D : Finset (Fin n)) (x : Fin n → ℝ) (b : Fin n) (f p : Fin n → Fin n → ℝ),
      D ⊆ U ∧ D.card = T.card ∧ b ∈ D ∧ x b = z+1/2 ∧
      (∀ j ∈ D, j ≠ b → x j + 1/2 < z) ∧
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1 < |x i - x j|) ∧
      (∀ i ∈ A, (∀ j, 0 ≤ f i j) ∧ (∀ j, f i j ≠ 0 → j ∈ D ∧
        p i j ∈ Set.Icc (l i) (l i+1) ∧ p i j ∈ Set.Icc (x j-1/2) (x j+1/2)) ∧
      (∑ j, f i j) = w i ∧ (∑ j, f i j * p i j) = w i*q i ∧ f i b * p i b = c i) ∧
      (∀ j ∈ D, x j + ∑ i ∈ A, f i j * p i j ≤ 0) := by
  intro S lo hi c T _ hit gap top up enough hz hcost
  obtain ⟨D,x,b,du,card,hb,xb,west,sep,labels⟩ :=
    give_labels T lo gap U enough z (by rw [← endpt]; exact top)
      (fun j hj => (up j hj).trans endpt.le)
  have cover (i : Fin n) (h : i ∈ A) : ∃ j ∈ D, l i ≤ x j + 1/2 ∧ x j + 1/2 ≤ q i+1 := by
    obtain ⟨e,he,le,ge⟩ := hit (i,false) (mem_product.mpr ⟨h,mem_univ _⟩)
    obtain ⟨j,hj,eq⟩ := labels _ he
    exact ⟨j,hj,by rw [eq]; exact ⟨le,ge⟩⟩
  have cover' (i : Fin n) (h : i ∈ A) : ∃ j ∈ D, q i ≤ x j + 1/2 ∧ x j + 1/2 ≤ l i+2 := by
    obtain ⟨e,he,le,ge⟩ := hit (i,true) (mem_product.mpr ⟨h,mem_univ _⟩)
    obtain ⟨j,hj,eq⟩ := labels _ he
    exact ⟨j,hj,by rw [eq]; exact ⟨le,ge⟩⟩
  have idcov (j : Fin n) (h : j ∈ D) (p : ℝ) (ip : p ∈ Set.Icc (x j-1/2) (x j+1/2))
      (pz : p < z) : ∃ k ∈ D, k ≠ b ∧ p ∈ Set.Icc (x k-1/2) (x k+1/2) := by
    exact ⟨j,h,by rintro rfl; linarith [ip.1],ip⟩
  have each (i : Fin n) (h : i ∈ A) :
      ∃ f p : Fin n → ℝ, (∀ j, 0 ≤ f j) ∧ (∀ j, f j ≠ 0 → j ∈ D ∧
        p j ∈ Set.Icc (l i) (l i+1) ∧ p j ∈ Set.Icc (x j-1/2) (x j+1/2)) ∧
      (∑ j, f j) = w i ∧ (∑ j, f j * p j) = w i*q i ∧ f b * p b = c i := by
    obtain ⟨f,p,nn,old,wt,mom⟩ := (pierce_iff D x (l i) (w i) (q i) (pos i h)
      (ins i h).1.le (ins i h).2.le).mpr ⟨cover i h,cover' i h⟩
    exact (reprice D x x b hb z hz.le (by linarith)
      (fun j hj d => (west j hj d).le.trans hz.le) xb
      (fun j hj d => (west j hj d).le) idcov (l i) (w i) (q i) (pos i h)
      ((last i h).trans endpt.le) f p nn wt mom old).2
  choose! f p ok using each
  refine ⟨D,x,b,f,p,du,card,hb,xb,west,sep,ok,?_⟩
  intro j hj
  by_cases d : j = b
  · subst j
    rw [xb,sum_congr rfl (fun i h => (ok i h).2.2.2.2)]
    exact hcost
  have w0 : x j + 1/2 < 0 := (west _ hj d).trans hz
  refine add_nonpos (by linarith) (sum_nonpos ?_)
  intro i h
  by_cases e : f i j = 0
  · simp [e]
  exact mul_nonpos_of_nonneg_of_nonpos ((ok i h).1 j)
    (((ok i h).2.1 j e).2.2.2.trans w0.le)

/-- Exact feasibility for fixed terminal pressures and at most as many
bases as there are labels in U. The cardinality and moment tests can be
applied independently and achieved simultaneously. -/
theorem foundation_iff (A : Finset (Fin n)) (l w q : Fin n → ℝ)
    (ins : ∀ i ∈ A, l i < q i ∧ q i < l i+1)
    (pos : ∀ i ∈ A, 0 < w i)
    (a : Fin n) (ha : a ∈ A) (last : ∀ j ∈ A, q j ≤ q a)
    (z : ℝ) (endpt : q a = z+1) (U : Finset (Fin n)) :
    let S := A ×ˢ (univ : Finset Bool)
    let lo (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let hi (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let c (i : Fin n) := if z ≤ q i then w i*q i
      else if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)*z
    (∃ (D : Finset (Fin n)) (x : Fin n → ℝ) (f p : Fin n → Fin n → ℝ),
      D ⊆ U ∧ (∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1 ≤ |x i - x j|) ∧
      (∀ i ∈ A, (∀ j, 0 ≤ f i j) ∧ (∀ j, f i j ≠ 0 → j ∈ D ∧
        p i j ∈ Set.Icc (l i) (l i+1) ∧ p i j ∈ Set.Icc (x j-1/2) (x j+1/2)) ∧
      (∑ j, f i j) = w i ∧ (∑ j, f i j * p i j) = w i*q i) ∧
      (∀ j ∈ D, x j + ∑ i ∈ A, f i j * p i j ≤ 0)) ↔
    z < 0 ∧ z + 1/2 + (∑ i ∈ A, c i) ≤ 0 ∧
    (∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → hi i < lo j ∨ hi j < lo i) →
      T.card ≤ U.card) := by
  intro S lo hi c
  constructor
  · rintro ⟨D,x,f,p,du,sep,con,pay⟩
    obtain ⟨cover,neg,price⟩ := necessary A l w q ins pos a ha last z endpt D x f p sep con pay
    refine ⟨neg,price,?_⟩
    intro T sub pair
    refine (pierce_bound T lo hi pair D (fun b => x b + 1/2) ?_).trans (card_le_card du)
    rintro ⟨i,t⟩ h
    have h' := cover i (mem_product.mp (sub h)).1
    cases t with
    | false => exact h'.1
    | true => exact h'.2
  rintro ⟨neg,price,bound⟩
  obtain ⟨T,sub,hit,pair,apart,top,up,_⟩ := foundation A l q ins a ha last
  obtain ⟨D,x,b,f,p,du,_,_,_,_,sep,con,pay⟩ :=
    sufficient A l w q ins pos a ha last z endpt U T sub hit
      (fun i h j k d => (apart i h j k d).2) top up (bound T sub pair) neg price
  refine ⟨D,x,f,p,du,fun i h j k d => (sep i h j k d).le,?_,pay⟩
  intro i h
  obtain ⟨nn,edge,wt,mom,_⟩ := con i h
  exact ⟨nn,edge,wt,mom⟩

/-! ## Label management, heights and a common optimal support row -/

-- Adapted from the layer bound in restrict by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b62f2ff60cc4f2309795f1b9526f97677a15fd0/reductions/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R3.H2.R1.lean (via LTS Wiki)
lemma height (S : Finset (Fin n)) (L : Fin n → ℕ)
    (lower : ∀ i ∈ S, 1 < L i → ∃ j ∈ S, L i = L j + 1)
    (i : Fin n) (h : i ∈ S) : L i ≤ S.card := by
  have sub : Icc 1 (L i) ⊆ S.image L := by
    intro k hk
    obtain ⟨kl,kh⟩ := mem_Icc.mp hk
    have go (d : ℕ) : ∀ j ∈ S, k+d = L j → k ∈ S.image L := by
      induction d with
      | zero =>
        intro j hj e
        exact mem_image.mpr ⟨j,hj,by omega⟩
      | succ d ih =>
        intro j hj e
        obtain ⟨b,hb,eb⟩ := lower j hj (by omega)
        exact ih b hb (by omega)
    exact go (L i-k) i h (by omega)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using (card_le_card sub).trans card_image_le

lemma reindex_sum (S : Finset (Fin n)) (e : Fin S.card ≃ S) (f : Fin n → ℝ) :
    ∑ i : Fin S.card, f (e i) = ∑ i ∈ S, f i := by
  calc
    _ = ∑ i : S, f i := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := Finset.sum_attach S f

/-- From statics on any subset of labels, build a stack with the exact
cardinality, exact number of table supports and at least the marked reach. -/
lemma realize
    (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ)
    (lo : ∀ i ∈ S, 1 ≤ L i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L i = L j → 1 ≤ |X i - X j|)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (wt : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j = 1 + ∑ k ∈ S, f k i)
    (mom : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j*p i j = X i + ∑ k ∈ S, f k i*p k i)
    (floor : ∀ i ∈ S, L i = 1 → X i + ∑ k ∈ S, f k i*p k i ≤ 0)
    (i : Fin n) (hi : i ∈ S) :
    ∃ (h : 0 < S.card) (t : Stack S.card), IsBalanced t ∧
      (univ.filter (fun a => t.layer a = 1)).card = (S.filter (fun a => L a = 1)).card ∧
      X i + 1/2 ≤ overhang h t := by
  have lower (j : Fin n) (hj : j ∈ S) (high : 1 < L j) :
      ∃ k ∈ S, L j = L k + 1 := by
    by_contra! no
    have z : ∀ k ∈ S, f j k = 0 := by
      intro k hk
      by_contra nz
      exact no k hk (edge j hj k hk nz).1
    have out := wt j hj high
    rw [sum_eq_zero z] at out
    have nonneg : 0 ≤ ∑ k ∈ S, f k j := sum_nonneg (fun k hk => nn k hk j hj)
    linarith
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let t : Stack S.card := ⟨fun j => X (e j), fun j => L (e j)⟩
  let g (j k : Fin S.card) := f (e j) (e k)
  let u (j k : Fin S.card) := p (e j) (e k)
  have valid : IsValidPlacement t := by
    refine ⟨fun j => ⟨lo _ (e j).property,height S L lower _ (e j).property⟩,?_⟩
    intro j k ne eq
    exact sep _ (e j).property _ (e k).property
      (fun h => ne (e.injective (Subtype.ext h))) eq
  have eq : (Stack.mk (fun j => t.x j + 0) t.layer) = t := by simp
  have good : IsBalanced t := by
    have bal (j : Fin S.card) (hj : 1 < t.layer j) :
        ∑ k, g j k = 1 + ∑ k, g k j := by
      rw [reindex_sum S e (fun k => f (e j) k),reindex_sum S e (fun k => f k (e j))]
      exact wt _ (e j).property hj
    have bot (j : Fin S.card) : (∑ k, g k j*u k j) = ∑ k ∈ S, f k (e j)*p k (e j) :=
      reindex_sum S e (fun k => f k (e j)*p k (e j))
    have torque (j : Fin S.card) (hj : 1 < t.layer j) :
        ∑ k, g j k*u j k = t.x j + ∑ k, g k j*u k j := by
      rw [bot, reindex_sum S e (fun k => f (e j) k*p (e j) k)]
      exact mom _ (e j).property hj
    have shifted := translate t g u valid (fun j k => nn _ (e j).property _ (e k).property)
      (fun j k => edge _ (e j).property _ (e k).property) bal torque 0
    rw [eq] at shifted
    apply shifted
    intro j hj
    rw [mul_zero,add_zero,bot]
    exact floor _ (e j).property hj
  have hn : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  refine ⟨hn,t,good,?_,?_⟩
  · apply card_bij (fun j _ => (e j).val)
    · intro j h
      exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp h).2⟩
    · intro j _ k _ h
      exact e.injective (Subtype.ext h)
    rintro k hk
    obtain ⟨hs,hl⟩ := mem_filter.mp hk
    refine ⟨e.symm ⟨k,hs⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change L (e (e.symm ⟨k,hs⟩)) = 1
      rw [e.apply_symm_apply]
      exact hl
    rw [e.apply_symm_apply]
  let j := e.symm ⟨i,hi⟩
  have eqx : X i = t.x j := by
    change X i = X (e (e.symm ⟨i,hi⟩))
    rw [e.apply_symm_apply]
  rw [eqx]
  exact le_sup' (fun u => t.x u + 1/2) (mem_univ j)

/- Join an open upper assembly and any admissible set of supports. -/
set_option maxHeartbeats 500000 in
lemma assemble (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (lo : ∀ i ∈ S, 1 ≤ L i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L i = L j → 1 ≤ |X i - X j|)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (hw : ∀ i ∈ S, w i = 1 + ∑ j ∈ S, f j i)
    (hq : ∀ i ∈ S, w i*q i = X i + ∑ j ∈ S, f j i*p j i)
    (wt : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j = w i)
    (mom : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j*p i j = w i*q i)
    (D : Finset (Fin n)) (y : Fin n → ℝ) (g t : Fin n → Fin n → ℝ)
    (dis : Disjoint S D)
    (space : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1 ≤ |y i - y j|)
    (ground : ∀ i ∈ S, L i = 1 → (∀ j, 0 ≤ g i j) ∧
      (∀ j, g i j ≠ 0 → j ∈ D ∧ t i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧
        t i j ∈ Set.Icc (y j-1/2) (y j+1/2)) ∧
      (∑ j, g i j) = w i ∧ (∑ j, g i j * t i j) = w i*q i)
    (table : ∀ j ∈ D, y j + ∑ i ∈ S.filter (fun i => L i = 1), g i j * t i j ≤ 0)
    (a : Fin n) (ha : a ∈ S) :
    ∃ (M : ℕ) (h : 0 < M) (u : Stack M), M = S.card + D.card ∧ IsBalanced u ∧
      (univ.filter (fun j => u.layer j = 1)).card = D.card ∧ X a + 1/2 ≤ overhang h u := by
  let B := S ∪ D
  let Y (i : Fin n) := if i ∈ S then L i+1 else 1
  let Z (i : Fin n) := if i ∈ S then X i else y i
  let F (i j : Fin n) := if i ∈ S then
    (if j ∈ S then f i j else if L i = 1 then g i j else 0) else 0
  let P (i j : Fin n) := if j ∈ S then p i j else t i j
  have out (j : Fin n) (h : j ∈ D) : j ∉ S := fun k => disjoint_left.mp dis k h
  have high (j : Fin n) (h : j ∈ S) : 1 < Y j := by
    rw [show Y j = L j+1 from if_pos h]
    have := lo j h
    omega
  have low (j : Fin n) (h : j ∈ D) : Y j = 1 := if_neg (out j h)
  have layer (i : Fin n) (h : i ∈ B) : 1 ≤ Y i := by
    rcases mem_union.mp h with k|k
    · exact (high i k).le
    exact (low i k).ge
  have apart (i : Fin n) (h : i ∈ B) (j : Fin n) (k : j ∈ B)
      (ne : i ≠ j) (same : Y i = Y j) : 1 ≤ |Z i - Z j| := by
    rcases mem_union.mp h with u|u <;> rcases mem_union.mp k with v|v
    · simp only [Y,if_pos u,if_pos v,Nat.add_right_cancel_iff] at same
      simpa only [Z,if_pos u,if_pos v] using sep i u j v ne same
    · exact ((high i u).ne' (same.trans (low j v))).elim
    · exact ((high j v).ne' (same.symm.trans (low i u))).elim
    simpa only [Z,if_neg (out i u),if_neg (out j v)] using space i u j v ne
  have nonneg (i : Fin n) (_h : i ∈ B) (j : Fin n) (k : j ∈ B) : 0 ≤ F i j := by
    by_cases u : i ∈ S
    · rcases mem_union.mp k with v|v
      · simpa only [F,if_pos u,if_pos v] using nn i u j v
      simp only [F,if_pos u,if_neg (out j v)]
      split
      next e => exact (ground i u e).1 j
      exact le_rfl
    simp [F,u]
  have link (i : Fin n) (_h : i ∈ B) (j : Fin n) (k : j ∈ B) (nz : F i j ≠ 0) :
      Y i = Y j + 1 ∧ P i j ∈ Set.Icc (Z i-1/2) (Z i+1/2) ∧
        P i j ∈ Set.Icc (Z j-1/2) (Z j+1/2) := by
    have u : i ∈ S := by
      by_contra d
      simp [F,d] at nz
    rcases mem_union.mp k with v|v
    · simp only [F,if_pos u,if_pos v] at nz
      obtain ⟨e,h1,h2⟩ := edge i u j v nz
      simp only [Y,P,Z,if_pos u,if_pos v]
      exact ⟨by omega,h1,h2⟩
    have d := out j v
    have l : L i = 1 := by
      by_contra no
      simp [F,u,d,no] at nz
    simp only [F,if_pos u,if_neg d,if_pos l] at nz
    obtain ⟨_,hh⟩ := (ground i u l).2.1 j nz
    simp only [Y,P,Z,if_pos u,if_neg d,l]
    exact ⟨trivial,hh⟩
  have input (i : Fin n) (h : i ∈ S) :
      w i = 1 + ∑ k ∈ B, F k i ∧ w i*q i = Z i + ∑ k ∈ B, F k i * P k i := by
    have e (k : Fin n) (hk : k ∈ D) : F k i = 0 := if_neg (out k hk)
    unfold B
    rw [sum_union dis,sum_union dis,sum_eq_zero e,
      sum_eq_zero (s := D) (f := fun k => F k i * P k i) (fun k hk => by rw [e k hk,zero_mul]),
      add_zero,add_zero,hq i h,hw i h,show Z i = X i from if_pos h]
    constructor
    · exact congrArg (fun r : ℝ => 1+r) (sum_congr rfl fun k hk => by simp only [F,if_pos hk,if_pos h])
    exact congrArg (fun r : ℝ => X i+r) (sum_congr rfl fun k hk => by simp only [F,P,if_pos hk,if_pos h])
  have output (i : Fin n) (h : i ∈ S) :
      (∑ j ∈ B, F i j) = w i ∧ (∑ j ∈ B, F i j * P i j) = w i*q i := by
    by_cases e : L i = 1
    · obtain ⟨_,hit,g1,g2⟩ := ground i h e
      have gone (j : Fin n) (d : j ∉ D) : g i j = 0 := by
        by_contra nz
        exact d (hit j nz).1
      have eq (j : Fin n) (k : j ∈ B) : F i j = g i j ∧ F i j * P i j = g i j * t i j := by
        rcases mem_union.mp k with v|v
        · have z : f i j = 0 := by
            by_contra nz
            have := (edge i h j v nz).1
            have := lo j v
            omega
          simp only [F,if_pos h,if_pos v,z,gone j (disjoint_left.mp dis v),zero_mul,and_self]
        simp only [F,P,if_pos h,if_neg (out j v),if_pos e,and_self]
      have sub : B ⊆ univ := subset_univ _
      rw [sum_congr rfl (fun j k => (eq j k).1),sum_congr rfl (fun j k => (eq j k).2)]
      refine ⟨(sum_subset sub ?_).trans g1,(sum_subset sub ?_).trans g2⟩
      · exact fun j _ d => gone j (fun v => d (mem_union_right S v))
      intro j _ d
      rw [gone j (fun v => d (mem_union_right S v)),zero_mul]
    have high' : 1 < L i := lt_of_le_of_ne (lo i h) (Ne.symm e)
    have eq (j : Fin n) (k : j ∈ S) : F i j = f i j ∧ P i j = p i j :=
      ⟨by simp [F,h,k],by simp [P,k]⟩
    have z (j : Fin n) (k : j ∈ D) : F i j = 0 := by simp [F,h,out j k,e]
    unfold B
    rw [sum_union dis,sum_union dis,sum_eq_zero z,
      sum_eq_zero (s := D) (f := fun j => F i j * P i j) (fun j k => by rw [z j k,zero_mul]),
      add_zero,add_zero]
    exact ⟨(sum_congr rfl (fun j k => (eq j k).1)).trans (wt i h high'),
      (sum_congr rfl (fun j k => congrArg₂ (· * ·) (eq j k).1 (eq j k).2)).trans (mom i h high')⟩
  have upper (i : Fin n) (h : i ∈ B) (hi : 1 < Y i) : i ∈ S :=
    (mem_union.mp h).resolve_right fun d => hi.ne' (low i d)
  have can (j : Fin n) (hj : j ∈ B) (l : Y j = 1) :
      Z j + ∑ i ∈ B, F i j * P i j ≤ 0 := by
    have d : j ∉ S := fun h => (high j h).ne' l
    have h := (mem_union.mp hj).resolve_left d
    have z (i : Fin n) (k : i ∈ D) : F i j * P i j = 0 := by simp [F,out i k]
    have step : (∑ i ∈ S, F i j*P i j) = ∑ i ∈ S.filter (fun i => L i=1), g i j * t i j := by
      rw [sum_filter]
      refine sum_congr rfl fun i k => ?_
      simp only [F,P,if_pos k,if_neg d,ite_mul,zero_mul]
    unfold B
    rw [sum_union dis,sum_eq_zero z,add_zero,step,show Z j = y j from if_neg d]
    exact table _ h
  obtain ⟨hn,u,bu,card,reach⟩ := realize B Y Z F P layer apart nonneg link
    (fun i h hi => (output i (upper i h hi)).1.trans (input i (upper i h hi)).1)
    (fun i h hi => (output i (upper i h hi)).2.trans (input i (upper i h hi)).2)
    can a (mem_union_left D ha)
  have eqD : B.filter (fun j => Y j = 1) = D := by
    ext j
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      exact (mem_union.mp m).resolve_left (fun k => (high j k).ne' l)
    intro k
    exact mem_filter.mpr ⟨mem_union_right S k,low j k⟩
  rw [eqD] at card
  rw [show Z a = X a from if_pos ha] at reach
  exact ⟨_,hn,u,card_union_of_disjoint dis,bu,card,reach⟩

/-- The required table abscissa is a weighted average. The effective
load from a terminal strictly left of the seam is only the amount
that can be sent to that seam using its entire available lever arm. -/
lemma fee (A : Finset (Fin n)) (l w q : Fin n → ℝ)
    (ins : ∀ i ∈ A, l i < q i ∧ q i < l i+1) (pos : ∀ i ∈ A, 0 < w i)
    (z d : ℝ) :
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    let c (i : Fin n) := if z-d ≤ q i-d then w i*(q i-d)
      else if l i-d+1 < z-d then 0 else w i*(q i-d-(l i-d))/(z-d-(l i-d))*(z-d)
    z < P ∧ (P ≤ d ↔ z-d + 1/2 + ∑ i ∈ A, c i ≤ 0) := by
  intro E P c
  have nonneg (i : Fin n) (hi : i ∈ A) : 0 ≤ E i := by
    unfold E
    split
    · exact (pos i hi).le
    next h =>
      split
      · exact le_rfl
      have := (ins i hi).1
      exact div_nonneg (mul_nonneg (pos i hi).le (sub_nonneg.mpr this.le))
        (sub_nonneg.mpr (by linarith))
  have top : 0 < 1 + ∑ i ∈ A, E i :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg nonneg)
  have shift (i : Fin n) : c i = E i * max (q i) z - E i*d := by
    unfold E c
    rw [← mul_sub]
    by_cases h : z ≤ q i
    · rw [if_pos h,if_pos (sub_le_sub_right h d),max_eq_left h]
    rw [if_neg h,if_neg (show ¬ z-d ≤ q i-d by linarith),max_eq_right (le_of_not_ge h),
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    by_cases e : l i+1 < z
    · rw [if_pos e,if_pos (show l i-d+1 < z-d by linarith),zero_mul]
    rw [if_neg e,if_neg (show ¬ l i-d+1 < z-d by linarith)]
  constructor
  · unfold P
    rw [lt_div_iff₀ top]
    have u : ∑ i ∈ A, E i*z ≤ ∑ i ∈ A, E i*max (q i) z :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_right _ _) (nonneg i hi)
    rw [← sum_mul] at u
    linarith
  unfold P
  rw [div_le_iff₀ top, sum_congr rfl (fun i _ => shift i), sum_sub_distrib, ← sum_mul]
  constructor <;> intro h <;> linarith

lemma open_interior (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (hw : ∀ i ∈ S, w i = 1 + ∑ j ∈ S, f j i)
    (hq : ∀ i ∈ S, w i*q i = X i + ∑ j ∈ S, f j i*p j i)
    (i : Fin n) (h : i ∈ S) :
    0 < w i ∧ X i - 1/2 < q i ∧ q i < X i - 1/2 + 1 := by
  have pos : 0 < w i := by
    rw [hw i h]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k hk => nn k hk i h)
  refine ⟨pos,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [hq i h,hw i h,add_mul,one_mul,sum_mul]
    refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum ?_)
    intro k hk
    by_cases e : f k i = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (edge k hk i h e).2.2.1 (nn k hk i h)
  rw [show X i - 1/2 + 1 = X i + 1/2 by ring]
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [hq i h,hw i h,add_mul,one_mul,sum_mul]
  refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum ?_)
  intro k hk
  by_cases e : f k i = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (edge k hk i h e).2.2.2 (nn k hk i h)

/- An exact price for rebuilding under any open assembly.
The supports are assigned to an available set of labels. -/
set_option maxHeartbeats 650000 in
lemma mount (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (lo : ∀ i ∈ S, 1 ≤ L i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L i = L j → 1 ≤ |X i - X j|)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (hw : ∀ i ∈ S, w i = 1 + ∑ j ∈ S, f j i)
    (hq : ∀ i ∈ S, w i*q i = X i + ∑ j ∈ S, f j i*p j i)
    (wt : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j = w i)
    (mom : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j*p i j = w i*q i)
    (U : Finset (Fin n)) (dis : Disjoint S U)
    (i : Fin n) (hi : i ∈ S) (a : Fin n) (ha : a ∈ S) (la : L a = 1)
    (last : ∀ j ∈ S, L j = 1 → q j ≤ q a) :
    let A := S.filter (fun j => L j = 1)
    let l := fun j => X j - 1/2
    let z := q a - 1
    let H := A ×ˢ (univ : Finset Bool)
    let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    ∀ T ⊆ H, (∀ i ∈ H, ∃ j ∈ T, u i ≤ u j ∧ u j ≤ v i) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 < |u i - u j|) →
      (∃ j ∈ T, u j = q a) → (∀ j ∈ T, u j ≤ q a) →
      T.card ≤ U.card → ∀ d : ℝ, P ≤ d →
    ∃ (M : ℕ) (h : 0 < M) (b : Stack M), M = S.card + T.card ∧ IsBalanced b ∧
      (univ.filter (fun j => b.layer j = 1)).card = T.card ∧ X i + 1/2 ≤ overhang h b + d := by
  intro A l z H u v E P T sub hit gap top up labels d hd
  have ins (j : Fin n) (h : j ∈ A) : l j < q j ∧ q j < l j+1 :=
    (open_interior S L X f p w q nn edge hw hq j (mem_filter.mp h).1).2
  have pos (j : Fin n) (h : j ∈ A) : 0 < w j :=
    (open_interior S L X f p w q nn edge hw hq j (mem_filter.mp h).1).1
  obtain ⟨gt,price⟩ := fee A l w q ins pos z d
  have neg : z-d < 0 := sub_neg.mpr (gt.trans_le hd)
  let l' (j : Fin n) := l j - d
  let q' (j : Fin n) := q j - d
  let X' (j : Fin n) := X j - d
  let p' (j k : Fin n) := p j k - d
  have lo' (e : Fin n × Bool) :
      (if e.2 then q' e.1 else l' e.1) = u e - d := by
    simp only [q',l',u]
    split <;> rfl
  have hi' (e : Fin n × Bool) :
      (if e.2 then l' e.1 + 2 else q' e.1 + 1) = v e - d := by
    simp only [q',l',v]
    split <;> ring
  have proof := sufficient A l' w q'
    (fun j h => by
      unfold l' q'
      constructor <;> linarith [(ins j h).1,(ins j h).2])
    pos a (mem_filter.mpr ⟨ha,la⟩)
    (fun j h => sub_le_sub_right (last j (mem_filter.mp h).1 (mem_filter.mp h).2) d)
    (z-d) (by unfold q' z; ring) U T sub
  have gap' (j : Fin n × Bool) (hj : j ∈ T) (k : Fin n × Bool) (hk : k ∈ T)
      (ne : j ≠ k) : 1 < |(if j.2 then q' j.1 else l' j.1) -
        (if k.2 then q' k.1 else l' k.1)| := by
    rw [lo' j,lo' k,sub_sub_sub_cancel_right]
    exact gap j hj k hk ne
  have ready := proof (by
      intro e he
      obtain ⟨j,hj,r,s⟩ := hit e he
      refine ⟨j,hj,?_⟩
      dsimp only
      rw [lo' e,lo' j,hi' e]
      exact ⟨sub_le_sub_right r d,sub_le_sub_right s d⟩)
    gap' (by
      obtain ⟨j,hj,h⟩ := top
      refine ⟨j,hj,?_⟩
      dsimp only
      rw [lo',h])
    (by
      intro j h
      dsimp only
      rw [lo']
      exact sub_le_sub_right (up j h) d) labels neg (price.mp hd)
  obtain ⟨D,y,b,g,t,du,card,_,_,_,apart,con,pay⟩ := ready
  have sep' (j : Fin n) (h : j ∈ S) (k : Fin n) (r : k ∈ S) (ne : j ≠ k) (eq : L j = L k) :
      1 ≤ |X' j - X' k| := by
    unfold X'
    rw [sub_sub_sub_cancel_right]
    exact sep j h k r ne eq
  have edge' (j : Fin n) (h : j ∈ S) (k : Fin n) (r : k ∈ S) (nz : f j k ≠ 0) :
      L j = L k+1 ∧ p' j k ∈ Set.Icc (X' j - 1/2) (X' j + 1/2) ∧
      p' j k ∈ Set.Icc (X' k - 1/2) (X' k + 1/2) := by
    obtain ⟨e,a1,a2⟩ := edge j h k r nz
    unfold p' X'
    exact ⟨e,⟨by linarith [a1.1],by linarith [a1.2]⟩,by linarith [a2.1],by linarith [a2.2]⟩
  have hq' (j : Fin n) (h : j ∈ S) :
      w j * q' j = X' j + ∑ k ∈ S, f k j * p' k j := by
    simp only [q',X',p',mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hq j h, hw j h]
    ring
  have mom' (j : Fin n) (h : j ∈ S) (et : 1 < L j) :
      ∑ k ∈ S, f j k * p' j k = w j * q' j := by
    simp only [q',p',mul_sub, sum_sub_distrib, ← sum_mul, mom j h et, wt j h et]
  have ground (j : Fin n) (h : j ∈ S) (et : L j = 1) : (∀ k, 0 ≤ g j k) ∧
      (∀ k, g j k ≠ 0 → k ∈ D ∧ t j k ∈ Set.Icc (X' j-1/2) (X' j+1/2) ∧
        t j k ∈ Set.Icc (y k-1/2) (y k+1/2)) ∧
      (∑ k, g j k) = w j ∧ (∑ k, g j k * t j k) = w j*q' j := by
    obtain ⟨ng,eg,m1,m2,_⟩ := con j (mem_filter.mpr ⟨h,et⟩)
    refine ⟨ng,?_,m1,m2⟩
    intro k nz
    obtain ⟨kd,x1,x2⟩ := eg k nz
    have e1 : X' j - 1/2 = l' j := by unfold X' l' l; ring
    have e2 : X' j + 1/2 = l' j + 1 := by unfold X' l' l; ring
    exact ⟨kd,by rw [e1,e2]; exact x1,x2⟩
  obtain ⟨M,h,r,e,hb,ct,reach⟩ := assemble S L X' f p' w q' lo sep' nn edge' hw hq' wt mom'
    D y g t (Disjoint.mono_right du dis) (fun j h k h' e => (apart j h k h' e).le) ground pay i hi
  rw [card] at e ct
  unfold X' at reach
  exact ⟨M,h,r,e,hb,ct,by linarith⟩

lemma match_count (H T : Finset (Fin n × Bool)) (u v : Fin n × Bool → ℝ)
    (sub : T ⊆ H) (hit : ∀ i ∈ H, ∃ j ∈ T, u i ≤ u j ∧ u j ≤ v i)
    (apart : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → v i < u j ∨ v j < u i) :
    let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      v j < u k ∨ v k < u j)).sup Finset.card
    K = T.card := by
  intro K
  apply le_antisymm
  · refine Finset.sup_le fun R h => ?_
    obtain ⟨inH,dis⟩ := mem_filter.mp h
    exact pierce_bound R u v dis T u (fun i hi => hit _ (mem_powerset.mp inH hi))
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,apart⟩)

/-- The number K is both an optimum and a certificate. Its support
geometry achieves P, with no rounding of the pressure locations. -/
lemma tight_price (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (lo : ∀ i ∈ S, 1 ≤ L i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L i = L j → 1 ≤ |X i - X j|)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (hw : ∀ i ∈ S, w i = 1 + ∑ j ∈ S, f j i)
    (hq : ∀ i ∈ S, w i*q i = X i + ∑ j ∈ S, f j i*p j i)
    (wt : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j = w i)
    (mom : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j*p i j = w i*q i)
    (i : Fin n) (hi : i ∈ S) (a : Fin n) (ha : a ∈ S) (la : L a = 1)
    (last : ∀ j ∈ S, L j = 1 → q j ≤ q a) :
    let A := S.filter (fun j => L j = 1)
    let l := fun j => X j - 1/2
    let z := q a - 1
    let H := A ×ˢ (univ : Finset Bool)
    let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      v j < u k ∨ v k < u j)).sup Finset.card
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    (0 < K ∧ K ≤ A.card) ∧
    (∃ T ⊆ H, T.card = K ∧ (∀ j ∈ T, ∀ k ∈ T, j ≠ k → v j < u k ∨ v k < u j) ∧
      ∀ j ∈ T, ∀ k ∈ T, j ≠ k → 1 < |q j.1 - q k.1|) ∧
    (∀ (R : Finset (Fin n)) (y : Fin n → ℝ),
      (∀ j ∈ A, (∃ b ∈ R, l j ≤ y b + 1/2 ∧ y b + 1/2 ≤ q j+1) ∧
        (∃ b ∈ R, q j ≤ y b + 1/2 ∧ y b + 1/2 ≤ l j+2)) → K ≤ R.card) ∧
    (S.card + K ≤ n →
      ∃ (M : ℕ) (h : 0 < M) (b : Stack M), M = S.card + K ∧ IsBalanced b ∧
      (univ.filter (fun j => b.layer j = 1)).card = K ∧ X i + 1/2 ≤ overhang h b + P) := by
  intro A l z H u v K E P
  have ins (j : Fin n) (h : j ∈ A) : l j < q j ∧ q j < l j+1 :=
    (open_interior S L X f p w q nn edge hw hq j (mem_filter.mp h).1).2
  obtain ⟨T,sub,hit,pair,space,top,up,card,cover⟩ := foundation A l q ins a
    (mem_filter.mpr ⟨ha,la⟩) (fun j h => last j (mem_filter.mp h).1 (mem_filter.mp h).2)
  have eq : K = T.card := match_count H T u v sub hit pair
  rw [eq]
  have ne : T.Nonempty := by
    obtain ⟨j,h,_⟩ := top
    exact ⟨j,h⟩
  refine ⟨⟨card_pos.mpr ne,card⟩,⟨T,sub,rfl,pair,
    fun j hj k hk e => (space j hj k hk e).1⟩,cover,?_⟩
  intro room
  let U := univ \ S
  have dis : Disjoint S U := disjoint_sdiff
  have enough : T.card ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  exact mount S L X f p w q lo sep nn edge hw hq wt mom U dis i hi a ha la last T sub hit
    (fun j hj k hk e => (space j hj k hk e).2) top up enough P le_rfl

/- A cut can retain any force-closed union above it. The new base count
cannot exceed the size of the old supporting layer. -/
set_option maxHeartbeats 600000 in
lemma cut_exact (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (k : ℕ) (S : Finset (Fin n)) (live : i ∈ S)
    (high : ∀ j ∈ S, k < s.layer j)
    (closed : ∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S))
    (kp : 0 < k)
    (a : Fin n) (ha : a ∈ S) (la : s.layer a = k+1)
    (last : ∀ j ∈ S, s.layer j = k+1 → q j ≤ q a) :
    let A := S.filter (fun j => s.layer j = k+1)
    let l := fun j => s.x j - 1/2
    let z := q a - 1
    let H := A ×ˢ (univ : Finset Bool)
    let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      v j < u k ∨ v k < u j)).sup Finset.card
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    let R := univ.filter (fun j => s.layer j = k)
    0 < K ∧ K ≤ A.card ∧ K ≤ R.card ∧
    (∃ T ⊆ H, T.card = K ∧ (∀ j ∈ T, ∀ b ∈ T, j ≠ b → v j < u b ∨ v b < u j) ∧
      ∀ j ∈ T, ∀ b ∈ T, j ≠ b → 1 < |q j.1 - q b.1|) ∧
    S.card + R.card ≤ n ∧
    (∃ (M : ℕ) (h : 0 < M) (b : Stack M), M = S.card + K ∧ IsBalanced b ∧
      (univ.filter (fun j => b.layer j = 1)).card = K ∧ s.x i + 1/2 ≤ overhang h b + P) := by
  intro A l z H u v K E P R
  let L (j : Fin n) := s.layer j - k
  have lo (j : Fin n) (h : j ∈ S) : 1 ≤ L j := Nat.sub_pos_of_lt (high _ h)
  have sep (j : Fin n) (h : j ∈ S) (b : Fin n) (g : b ∈ S) (ne : j ≠ b) (ly : L j = L b) :
      1 ≤ |s.x j - s.x b| := by
    have := high j h
    have := high b g
    unfold L at ly
    exact valid.2 j b ne (by omega)
  have link (j : Fin n) (_h : j ∈ S) (b : Fin n) (g : b ∈ S) (nz : f j b ≠ 0) :
      L j = L b + 1 ∧ p j b ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧
      p j b ∈ Set.Icc (s.x b-1/2) (s.x b+1/2) := by
    have := high b g
    obtain ⟨e,p1,p2⟩ := edge j b nz
    exact ⟨by unfold L; omega,p1,p2⟩
  have input (j : Fin n) (h : j ∈ S) (b : Fin n) (e : b ∉ S) : f b j = 0 := by
    by_contra nz
    exact e ((closed b j (high j h) nz).mpr h)
  have output (j : Fin n) (h : j ∈ S) (ly : 1 < L j) (b : Fin n) (e : b ∉ S) : f j b = 0 := by
    by_contra nz
    have := (edge j b nz).1
    unfold L at ly
    exact e ((closed j b (by omega) nz).mp h)
  have w' (j : Fin n) (h : j ∈ S) : w j = 1 + ∑ b ∈ S, f b j := by
    rw [hw j]
    exact congrArg (fun r : ℝ => 1+r) (sum_subset (subset_univ S) (fun b _ => input j h b)).symm
  have q' (j : Fin n) (h : j ∈ S) : w j*q j = s.x j + ∑ b ∈ S, f b j * p b j := by
    rw [hq j]
    exact congrArg (fun r : ℝ => s.x j+r) (sum_subset (subset_univ S)
      (fun b _ d => by rw [input j h b d,zero_mul])).symm
  have w'' (j : Fin n) (h : j ∈ S) (ly : 1 < L j) : ∑ b ∈ S, f j b = w j := by
    have := high _ h
    rw [← wt j (by omega)]
    exact sum_subset (subset_univ S) (fun b _ => output j h ly b)
  have q'' (j : Fin n) (h : j ∈ S) (ly : 1 < L j) : ∑ b ∈ S, f j b*p j b = w j*q j := by
    have := high _ h
    rw [← mom j (by omega)]
    exact sum_subset (subset_univ S) (fun b _ d => by rw [output j h ly b d,zero_mul])
  have test := tight_price S L s.x f p w q lo sep (fun j _ b _ => nn j b) link w' q' w'' q''
    i live a ha (by unfold L; omega) (fun j h t => last j h (by unfold L at t; omega))
  have eq : S.filter (fun j => L j = 1) = A := by
    apply filter_congr
    intro j hj
    have h := high j hj
    change s.layer j - k = 1 ↔ s.layer j = k+1
    omega
  dsimp only at test
  rw [eq] at test
  obtain ⟨⟨pos,less⟩,cert,cover,mk⟩ := test
  have kr : K ≤ R.card := by
    apply cover R s.x
    intro j h
    have yj := (mem_filter.mp h).2
    have lj : 1 < s.layer j := by omega
    have int' := open_interior S L s.x f p w q (fun j _ b _ => nn j b)
      link w' q' j (mem_filter.mp h).1
    apply (pierce_iff R s.x (l j) (w j) (q j) int'.1 int'.2.1.le int'.2.2.le).mp
    refine ⟨f j,p j,nn j,?_,wt j lj,mom j lj⟩
    intro b nz
    obtain ⟨e,r,t⟩ := edge j b nz
    have eq' : l j + 1 = s.x j + 1/2 := by unfold l; ring
    exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,by rw [eq']; exact r,t⟩
  have dis : Disjoint S R := by
    refine disjoint_left.mpr fun j hs hr => ?_
    exact (high _ hs).ne' (mem_filter.mp hr).2
  have room : S.card + R.card ≤ n := by
    rw [← card_union_of_disjoint dis]
    simpa using card_le_univ (S ∪ R)
  exact ⟨pos,less,kr,cert,room,mk ((Nat.add_le_add_left kr _).trans room)⟩

/-! ## Refine a maximizer and test joint variations of positions and forces -/

/-- Maximize the marked centre first, then a strictly convex increasing
function of all centres. This excludes even a midpoint between placements
with different force systems or different horizontal orders. -/
lemma extreme (r : Stack n) (hr : IsBalanced r) (i : Fin n) :
    ∃ s : Stack n, s.layer = r.layer ∧ IsBalanced s ∧ r.x i ≤ s.x i ∧
      (∀ j, -(n:ℝ) ≤ s.x j) ∧
      (∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i) ∧
      (∀ t : Stack n, t.layer = s.layer → IsBalanced t → s.x i ≤ t.x i →
        ∑ j, Real.exp (t.x j) ≤ ∑ j, Real.exp (s.x j)) ∧
      (∀ t u : Stack n, t.layer = s.layer → u.layer = s.layer → IsBalanced t → IsBalanced u →
        (∀ j, t.x j + u.x j = 2*s.x j) → ∀ j, t.x j = s.x j) := by
  let K := {x : Fin n → ℝ | (∀ j, -(n:ℝ) ≤ x j) ∧ IsBalanced ⟨x,r.layer⟩}
  have pack (s : Stack n) (l : s.layer = r.layer) (h : IsBalanced s) :
      ∃ x ∈ K, ∀ j, s.x j ≤ x j := by
    obtain ⟨t,ht,ly,up,lo⟩ := pack_left univ s h (by simp)
    exact ⟨t.x,⟨lo,by rw [← l,← ly]; exact ht⟩,up⟩
  have ne : K.Nonempty := by
    obtain ⟨x,h,_⟩ := pack r rfl hr
    exact ⟨x,h⟩
  have compact : IsCompact K := compact_layer r.layer
  obtain ⟨v,hv,maxv⟩ := compact.exists_isMaxOn ne (continuous_apply i).continuousOn
  have best (t : Stack n) (l : t.layer = r.layer) (h : IsBalanced t) : t.x i ≤ v i := by
    obtain ⟨x,hx,u⟩ := pack t l h
    exact (u i).trans (maxv hx)
  let E (x : Fin n → ℝ) := ∑ j, Real.exp (x j)
  have cont : Continuous E :=
    continuous_finsetSum _ fun j _ => Real.continuous_exp.comp (continuous_apply j)
  have slice : IsCompact (K ∩ {x | v i ≤ x i}) :=
    compact.inter_right (isClosed_le continuous_const (continuous_apply i))
  obtain ⟨x,⟨hx,eq⟩,top⟩ := slice.exists_isMaxOn ⟨v,hv,show v i ≤ v i from le_rfl⟩ cont.continuousOn
  have u : v i ≤ x i := eq
  have opt (t : Stack n) (l : t.layer = r.layer) (h : IsBalanced t) :
      t.x i ≤ x i := (best t l h).trans u
  have fine (t : Stack n) (l : t.layer = r.layer) (h : IsBalanced t) (p : x i ≤ t.x i) :
      E t.x ≤ E x := by
    obtain ⟨y,hy,yy⟩ := pack t l h
    exact (sum_le_sum (s := univ) (fun j _ => Real.exp_le_exp.mpr (yy j))).trans
      (top ⟨hy,u.trans (p.trans (yy i))⟩)
  refine ⟨⟨x,r.layer⟩,rfl,hx.2,opt r rfl hr,hx.1,opt,fine,?_⟩
  intro t w lt lw ht hw mid j
  change ∀ b, t.x b + w.x b = 2*x b at mid
  have t0 := opt t lt ht
  have w0 := opt w lw hw
  have p1 := fine t lt ht (by linarith [mid i])
  have p2 := fine w lw hw (by linarith [mid i])
  change t.x j = x j
  by_contra d
  have expid (k : Fin n) :
      Real.exp (t.x k) + Real.exp (w.x k) = 2 * Real.exp (x k) +
        (Real.exp (t.x k / 2) - Real.exp (w.x k / 2))^2 := by
    rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    norm_num
    rw [show 2*(t.x k/2) = t.x k by ring, show 2*(w.x k/2) = w.x k by ring,
      show t.x k/2+w.x k/2=x k by linarith [mid k]]
    ring
  have nz : Real.exp (t.x j / 2) - Real.exp (w.x j / 2) ≠ 0 := by
    intro e
    have := Real.exp_injective (sub_eq_zero.mp e)
    exact d (by linarith [mid j])
  have more : ∑ k, 2 * Real.exp (x k) < ∑ k, (Real.exp (t.x k) + Real.exp (w.x k)) := by
    refine sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩
    · intro k _
      rw [expid]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [expid]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero nz)
  rw [← mul_sum,sum_add_distrib] at more
  unfold E at p1 p2
  linarith

open Filter Topology

/-- Exact criterion for a quadratic slack on a small positive ray. -/
lemma quadratic_ok (a b c : ℝ) (ha : 0 ≤ a)
    (h : a = 0 → 0 < b ∨ b = 0 ∧ 0 ≤ c) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ a + d*(b + d*c) := by
  have pos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  have lin : Continuous (fun d : ℝ => b + d*c) :=
    continuous_const.add (continuous_id.mul continuous_const)
  rcases ha.eq_or_lt with eq|lt
  · rcases h eq.symm with e|⟨t,u⟩
    · have w : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), 0 < b + d*c :=
        lin.continuousAt.eventually (lt_mem_nhds (by simpa using e : 0 < b + 0*c))
      filter_upwards [pos,w.filter_mono nhdsWithin_le_nhds] with d pd ld
      exact add_nonneg ha (mul_nonneg pd.le ld.le)
    filter_upwards [pos] with d pd
    exact add_nonneg ha (mul_nonneg pd.le (add_nonneg t.ge (mul_nonneg pd.le u)))
  have cf : Continuous (fun d : ℝ => a + d*(b + d*c)) :=
    continuous_const.add (continuous_id.mul lin)
  have w : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), 0 < a + d*(b + d*c) :=
    cf.continuousAt.eventually (lt_mem_nhds (by simpa using lt : 0 < a + 0*(b + 0*c)))
  exact (w.filter_mono nhdsWithin_le_nhds).mono fun _ h' => h'.le

/-- The exponential tie breaker detects any improvement with zero
speed at the marked block and nonnegative weighted total speed. -/
lemma slope (s : Stack n) (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (fine : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → s.x i ≤ t.x i →
      ∑ j, Real.exp (t.x j) ≤ ∑ j, Real.exp (s.x j))
    (v : Fin n → ℝ) (move : ∃ j, v j ≠ 0)
    (step : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), IsBalanced ⟨fun j => s.x j + d*v j,s.layer⟩) :
    v i < 0 ∨ (v i = 0 ∧ ∑ j, Real.exp (s.x j) * v j < 0) := by
  have pos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,ok⟩ := (pos.and step).exists
  have ui : s.x i + d*v i ≤ s.x i := opt ⟨fun j => s.x j + d*v j,s.layer⟩ rfl ok
  have le : v i ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hd
  rcases le.eq_or_lt with e|l
  · right
    refine ⟨e,?_⟩
    have gain : ∑ j, Real.exp (s.x j + d*v j) ≤ ∑ j, Real.exp (s.x j) :=
      fine ⟨fun j => s.x j + d*v j,s.layer⟩ rfl ok (by change s.x i ≤ s.x i + d*v i; rw [e,mul_zero,add_zero])
    obtain ⟨a,ha⟩ := move
    have strict : ∑ j, (d * (Real.exp (s.x j)*v j) + Real.exp (s.x j)) <
        ∑ j, Real.exp (s.x j + d*v j) := by
      refine sum_lt_sum ?_ ⟨a,mem_univ _,?_⟩
      · intro j _
        rw [Real.exp_add]
        linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*v j)) (Real.exp_pos (s.x j)).le]
      rw [Real.exp_add]
      linarith only [mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero hd.ne' ha))
        (Real.exp_pos (s.x a))]
    rw [sum_add_distrib, ← mul_sum] at strict
    exact lt_of_mul_lt_mul_left (by rw [mul_zero]; linarith) hd.le
  exact Or.inl l

lemma contact_ray (x v f g m t u : ℝ) (l : f*(x-1/2) ≤ m) (h : m ≤ f*(x+1/2))
    (low : m = f*(x-1/2) →
      let a := g*(x-1/2) + f*v
      a < t ∨ (a = t ∧ g*v ≤ u))
    (high : m = f*(x+1/2) →
      let a := g*(x+1/2) + f*v
      t < a ∨ (t = a ∧ u ≤ g*v)) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      (f+d*g)*(x+d*v-1/2) ≤ m+d*(t+d*u) ∧ m+d*(t+d*u) ≤ (f+d*g)*(x+d*v+1/2) := by
  have left := quadratic_ok (m-f*(x-1/2)) (t-(g*(x-1/2)+f*v)) (u-g*v) (sub_nonneg.mpr l)
    (by
      intro eq
      rcases low (sub_eq_zero.mp eq) with lt|⟨e,a⟩
      · exact Or.inl (sub_pos.mpr lt)
      exact Or.inr ⟨sub_eq_zero.mpr e.symm,sub_nonneg.mpr a⟩)
  have right := quadratic_ok (f*(x+1/2)-m) (g*(x+1/2)+f*v-t) (g*v-u) (sub_nonneg.mpr h)
    (by
      intro eq
      rcases high (sub_eq_zero.mp eq).symm with lt|⟨e,a⟩
      · exact Or.inl (sub_pos.mpr lt)
      exact Or.inr ⟨sub_eq_zero.mpr e.symm,sub_nonneg.mpr a⟩)
  filter_upwards [left,right] with d a b
  constructor <;> linarith only [a,b]

lemma order_ray (s : Stack n) (valid : IsValidPlacement s) (v : Fin n → ℝ)
    (side : ∀ i j, s.layer i = s.layer j → s.x i+1 = s.x j → v i ≤ v j) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), IsValidPlacement ⟨fun j => s.x j + d*v j,s.layer⟩ := by
  have run (i j : Fin n) (h : s.layer i = s.layer j) (le : s.x i + 1 ≤ s.x j) :
      ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), s.x i + d*v i + 1 ≤ s.x j + d*v j := by
    have ok := quadratic_ok (s.x j-(s.x i+1)) (v j-v i) 0 (sub_nonneg.mpr le)
      (by
        intro e
        rcases (side i j h (sub_eq_zero.mp e).symm).eq_or_lt with a|a
        · exact Or.inr ⟨sub_eq_zero.mpr a.symm,le_rfl⟩
        exact Or.inl (sub_pos.mpr a))
    filter_upwards [ok] with d a
    linarith
  have e : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → s.layer i = s.layer j →
      1 ≤ |(s.x i + d*v i)-(s.x j + d*v j)| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases z : i = j
    · exact Eventually.of_forall fun _ ne => (ne z).elim
    by_cases l : s.layer i = s.layer j
    · have sep := valid.2 i j z l
      rcases le_total (s.x i) (s.x j) with a|a
      · rw [abs_of_nonpos (sub_nonpos.mpr a)] at sep
        filter_upwards [run i j l (by linarith)] with d r
        intro _ _
        exact le_trans (by linarith) (neg_le_abs _)
      rw [abs_of_nonneg (sub_nonneg.mpr a)] at sep
      filter_upwards [run j i l.symm (by linarith)] with d r
      intro _ _
      exact le_trans (by linarith) (le_abs_self _)
    exact Eventually.of_forall fun _ _ ly => (l ly).elim
  exact e.mono fun _ h => ⟨valid.1,h⟩

/- Move centres and forces linearly and allow quadratic contact moments.
The second coefficient pays for the force times displacement term of
either sign. A previously unloaded contact may open during the move. -/
set_option maxHeartbeats 700000 in
lemma feasible_ray (s : Stack n) (f m : Fin n → Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (lev : ∀ i j, f i j ≠ 0 → s.layer i = s.layer j + 1)
    (hit : ∀ i j, f i j * (s.x i - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x i + 1/2) ∧
      f i j * (s.x j - 1/2) ≤ m i j ∧ m i j ≤ f i j * (s.x j + 1/2))
    (wt : ∀ i, 1 < s.layer i → ∑ j, f i j = 1 + ∑ j, f j i)
    (mom : ∀ i, 1 < s.layer i → ∑ j, m i j = s.x i + ∑ j, m j i)
    (floor : ∀ i, s.layer i = 1 → s.x i + ∑ j, m j i ≤ 0)
    (v : Fin n → ℝ) (g t u : Fin n → Fin n → ℝ)
    (side : ∀ i j, s.layer i = s.layer j → s.x i+1 = s.x j → v i ≤ v j)
    (grow : ∀ i j, f i j = 0 → 0 ≤ g i j)
    (link : ∀ i j, g i j ≠ 0 → s.layer i = s.layer j + 1)
    (lower : ∀ i j k, k = i ∨ k = j → m i j = f i j*(s.x k - 1/2) →
      let a := g i j*(s.x k - 1/2) + f i j*v k
      a < t i j ∨ (a = t i j ∧ g i j*v k ≤ u i j))
    (upper : ∀ i j k, k = i ∨ k = j → m i j = f i j*(s.x k + 1/2) →
      let a := g i j*(s.x k + 1/2) + f i j*v k
      t i j < a ∨ (t i j = a ∧ u i j ≤ g i j*v k))
    (balance : ∀ i, 1 < s.layer i → ∑ j, g i j = ∑ j, g j i)
    (torque : ∀ i, 1 < s.layer i → ∑ j, t i j = v i + ∑ j, t j i)
    (balance₂ : ∀ i, 1 < s.layer i → ∑ j, u i j = ∑ j, u j i)
    (tab : ∀ i, s.layer i = 1 → s.x i + (∑ j, m j i) = 0 →
      v i + (∑ j, t j i) < 0 ∨ v i + (∑ j, t j i) = 0 ∧ ∑ j, u j i ≤ 0) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), IsBalanced ⟨fun j => s.x j + d*v j,s.layer⟩ := by
  let F (d : ℝ) (i j : Fin n) := f i j + d*g i j
  let M (d : ℝ) (i j : Fin n) := m i j + d*(t i j + d*u i j)
  let X (d : ℝ) (i : Fin n) := s.x i + d*v i
  have npos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, 0 ≤ F d i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h := quadratic_ok (f i j) (g i j) 0 (nn i j) (by
      intro z
      rcases (grow i j z).eq_or_lt with e|e
      · exact Or.inr ⟨e.symm,le_rfl⟩
      exact Or.inl e)
    simpa only [mul_zero,add_zero,F] using h
  have arms : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i j,
      F d i j * (X d i - 1/2) ≤ M d i j ∧ M d i j ≤ F d i j * (X d i + 1/2) ∧
      F d i j * (X d j - 1/2) ≤ M d i j ∧ M d i j ≤ F d i j * (X d j + 1/2) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨l,h,l',h'⟩ := hit i j
    have a := contact_ray _ (v i) _ _ _ (t i j) (u i j) l h
      (lower i j i (Or.inl rfl)) (upper i j i (Or.inl rfl))
    have b := contact_ray _ (v j) _ _ _ (t i j) (u i j) l' h'
      (lower i j j (Or.inr rfl)) (upper i j j (Or.inr rfl))
    filter_upwards [a,b] with d q r
    exact ⟨q.1,q.2,r⟩
  have pay : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i, s.layer i = 1 →
      X d i + (∑ j, M d j i) ≤ 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases l : s.layer i = 1
    · have good := quadratic_ok (-(s.x i + (∑ j, m j i))) (-(v i + ∑ j, t j i))
        (-(∑ j, u j i)) (neg_nonneg.mpr (floor i l)) (by
          intro e
          rcases tab i l (neg_eq_zero.mp e) with q|⟨q,r⟩
          · exact Or.inl (neg_pos.mpr q)
          exact Or.inr ⟨neg_eq_zero.mpr q,neg_nonneg.mpr r⟩)
      filter_upwards [good] with d h
      intro _
      simp only [X,M,sum_add_distrib,← mul_sum]
      linarith
    exact Eventually.of_forall fun _ e => (l e).elim
  filter_upwards [order_ray s valid v side,npos,arms,pay] with d hv ng arms' pay'
  refine restore ⟨X d,s.layer⟩ (F d) (M d) (fun i => 1+∑ j, F d j i)
    (fun i => X d i+∑ j, M d j i) hv ng ?_ arms' (fun _ => rfl) (fun _ => rfl) pay' ?_ ?_
  · intro i j nz
    by_cases h : f i j = 0
    · have g' : g i j ≠ 0 := by
        intro e
        simp [F,h,e] at nz
      exact link i j g'
    exact lev i j h
  · intro i h
    change 1 < s.layer i at h
    simp only [F,sum_add_distrib,← mul_sum,wt i h,balance i h]
    ring
  intro i h
  change 1 < s.layer i at h
  simp only [M,X,sum_add_distrib,← mul_sum,mom i h,torque i h,balance₂ i h]
  ring

/-! ## Test all force-closed cuts, with or without another support row -/

lemma barriers (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) (base : ∃ b, s.layer b = 1) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    ∀ (k : ℕ) (S : Finset (Fin n)), i ∈ S → (∀ j ∈ S, k < s.layer j) →
    (∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) → 0 < k →
    ∀ a ∈ S, s.layer a = k+1 → (∀ j ∈ S, s.layer j = k+1 → q j ≤ q a) →
    let A := S.filter (fun j => s.layer j = k+1)
    let l := fun j => s.x j - 1/2
    let z := q a - 1
    let H := A ×ˢ (univ : Finset Bool)
    let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      v j < u k ∨ v k < u j)).sup Finset.card
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    0 < K ∧ K ≤ A.card ∧ K ≤ (univ.filter (fun j => s.layer j = k)).card ∧
    (∃ T ⊆ H, T.card = K ∧ (∀ j ∈ T, ∀ b ∈ T, j ≠ b → v j < u b ∨ v b < u j) ∧
      ∀ j ∈ T, ∀ b ∈ T, j ≠ b → 1 < |q j.1 - q b.1|) ∧
    S.card + K ≤ n ∧ (S.card + K = n → k = 1 ∧ K = B) ∧
    (S.card + K < n → ∀ d, credit (S.card + K) d → d < P) := by
  intro B C credit no k S live high closed kp a ha la last A l z H u v K E P
  obtain ⟨pos,le,kr,cert,room,M,h,b,count,good,bc,reach⟩ := cut_exact
    s f p w q valid nn edge hw hq wt mom i k S live high closed kp a ha la last
  have size : S.card + K ≤ n := (Nat.add_le_add_left kr _).trans room
  refine ⟨pos,le,kr,cert,size,?_,?_⟩
  · intro full
    let R := univ.filter (fun j => s.layer j = k)
    have eq : S.card + R.card = n :=
      le_antisymm room (full.symm.trans_le (Nat.add_le_add_left kr _))
    have dis : Disjoint S R := disjoint_left.mpr
      (fun j h' k' => (high j h').ne' (mem_filter.mp k').2)
    have all : S ∪ R = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_union_of_disjoint dis,eq,card_univ,Fintype.card_fin])
    obtain ⟨j,hj⟩ := base
    have l : k = 1 := by
      have h' : j ∈ S ∪ R := by rw [all]; exact mem_univ _
      rcases mem_union.mp h' with r|r
      · have := high j r
        omega
      exact ((mem_filter.mp r).2).symm.trans hj
    have e : K = R.card := Nat.add_left_cancel (full.trans eq.symm)
    exact ⟨l,e.trans (by unfold R B; rw [l])⟩
  intro smaller d cd
  have cmp := no M h b d good (Or.inl (count.trans_lt smaller)) (by rw [count]; exact cd)
  change s.x i + 1/2 ≤ overhang h b + P at reach
  linarith

/-- Put the terminals directly on the table, with arbitrary offset. -/
lemma drop_to_table (S : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (lo : ∀ i ∈ S, 1 ≤ L i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L i = L j → 1 ≤ |X i - X j|)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, f i j ≠ 0 → L i = L j + 1 ∧
      p i j ∈ Set.Icc (X i-1/2) (X i+1/2) ∧ p i j ∈ Set.Icc (X j-1/2) (X j+1/2))
    (hw : ∀ i ∈ S, w i = 1 + ∑ j ∈ S, f j i)
    (hq : ∀ i ∈ S, w i*q i = X i + ∑ j ∈ S, f j i*p j i)
    (wt : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j = w i)
    (mom : ∀ i ∈ S, 1 < L i → ∑ j ∈ S, f i j*p i j = w i*q i)
    (d : ℝ) (limit : ∀ j ∈ S, L j = 1 → q j ≤ d)
    (i : Fin n) (live : i ∈ S) :
    ∃ (h : 0 < S.card) (t : Stack S.card), IsBalanced t ∧
      (univ.filter (fun a => t.layer a = 1)).card = (S.filter (fun a => L a = 1)).card ∧
      X i + 1/2 ≤ overhang h t + d := by
  let q' (j : Fin n) := q j - d
  let X' (j : Fin n) := X j - d
  let p' (j k : Fin n) := p j k - d
  have sep' (j : Fin n) (h : j ∈ S) (k : Fin n) (r : k ∈ S) (ne : j ≠ k) (eq : L j = L k) :
      1 ≤ |X' j - X' k| := by
    unfold X'
    rw [sub_sub_sub_cancel_right]
    exact sep j h k r ne eq
  have edge' (j : Fin n) (h : j ∈ S) (k : Fin n) (r : k ∈ S) (nz : f j k ≠ 0) :
      L j = L k+1 ∧ p' j k ∈ Set.Icc (X' j - 1/2) (X' j + 1/2) ∧
      p' j k ∈ Set.Icc (X' k - 1/2) (X' k + 1/2) := by
    obtain ⟨e,a1,a2⟩ := edge j h k r nz
    unfold p' X'
    exact ⟨e,⟨by linarith [a1.1],by linarith [a1.2]⟩,by linarith [a2.1],by linarith [a2.2]⟩
  have hq' (j : Fin n) (h : j ∈ S) :
      w j * q' j = X' j + ∑ k ∈ S, f k j * p' k j := by
    simp only [q',X',p',mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hq j h, hw j h]
    ring
  have mom' (j : Fin n) (h : j ∈ S) (et : 1 < L j) :
      ∑ k ∈ S, f j k * p' j k = w j * q' j := by
    simp only [q',p',mul_sub, sum_sub_distrib, ← sum_mul, mom j h et, wt j h et]
  have floor (j : Fin n) (h : j ∈ S) (et : L j = 1) :
      X' j + ∑ k ∈ S, f k j * p' k j ≤ 0 := by
    rw [← hq' j h]
    exact mul_nonpos_of_nonneg_of_nonpos
      (open_interior S L X f p w q nn edge hw hq j h).1.le (sub_nonpos.mpr (limit _ h et))
  obtain ⟨h,t,ok,bc,reach⟩ := realize S L X' f p' lo sep' nn edge'
    (fun j h e => (wt j h e).trans (hw j h))
    (fun j h e => (mom' j h e).trans (hq' j h)) floor i live
  unfold X' at reach
  exact ⟨h,t,ok,bc,by linarith⟩

lemma pressure (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    ∀ (k : ℕ) (S : Finset (Fin n)), i ∈ S → (∀ j ∈ S, k < s.layer j) →
    (∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) → S.card < n →
    ∀ d, credit S.card d → ∃ a ∈ S, s.layer a = k+1 ∧ d < q a := by
  intro B C credit no k S live high closed small d cd
  by_contra! bad
  let L (j : Fin n) := s.layer j - k
  have lo (j : Fin n) (h : j ∈ S) : 1 ≤ L j := Nat.sub_pos_of_lt (high _ h)
  have sep (j : Fin n) (h : j ∈ S) (b : Fin n) (g : b ∈ S) (ne : j ≠ b) (ly : L j = L b) :
      1 ≤ |s.x j - s.x b| := by
    have := high j h
    have := high b g
    unfold L at ly
    exact valid.2 j b ne (by omega)
  have link (j : Fin n) (_h : j ∈ S) (b : Fin n) (g : b ∈ S) (nz : f j b ≠ 0) :
      L j = L b + 1 ∧ p j b ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧
      p j b ∈ Set.Icc (s.x b-1/2) (s.x b+1/2) := by
    have := high b g
    obtain ⟨e,p1,p2⟩ := edge j b nz
    exact ⟨by unfold L; omega,p1,p2⟩
  have input (j : Fin n) (h : j ∈ S) (b : Fin n) (e : b ∉ S) : f b j = 0 := by
    by_contra nz
    exact e ((closed b j (high j h) nz).mpr h)
  have output (j : Fin n) (h : j ∈ S) (ly : 1 < L j) (b : Fin n) (e : b ∉ S) : f j b = 0 := by
    by_contra nz
    have := (edge j b nz).1
    unfold L at ly
    exact e ((closed j b (by omega) nz).mp h)
  have w' (j : Fin n) (h : j ∈ S) : w j = 1 + ∑ b ∈ S, f b j := by
    rw [hw j]
    exact congrArg (fun r : ℝ => 1+r) (sum_subset (subset_univ S) (fun b _ => input j h b)).symm
  have q' (j : Fin n) (h : j ∈ S) : w j*q j = s.x j + ∑ b ∈ S, f b j * p b j := by
    rw [hq j]
    exact congrArg (fun r : ℝ => s.x j+r) (sum_subset (subset_univ S)
      (fun b _ d => by rw [input j h b d,zero_mul])).symm
  have w'' (j : Fin n) (h : j ∈ S) (ly : 1 < L j) : ∑ b ∈ S, f j b = w j := by
    have := high _ h
    rw [← wt j (by unfold L at ly; omega)]
    exact sum_subset (subset_univ S) (fun b _ => output j h ly b)
  have q'' (j : Fin n) (h : j ∈ S) (ly : 1 < L j) : ∑ b ∈ S, f j b*p j b = w j*q j := by
    have := high _ h
    rw [← mom j (by unfold L at ly; omega)]
    exact sum_subset (subset_univ S) (fun b _ d => by rw [output j h ly b d,zero_mul])
  have limit (j : Fin n) (h : j ∈ S) (e : L j = 1) : q j ≤ d := by
    unfold L at e
    exact bad j h (by omega)
  obtain ⟨h,t,ok,_,reach⟩ := drop_to_table S L s.x f p w q lo sep (fun j _ b _ => nn j b)
    link w' q' w'' q'' d limit i live
  exact (no S.card h t d ok (Or.inl small) cd).not_ge reach

lemma credit_floor {m n : ℕ} (lt : m < n) :
    let C (k : ℕ) := ∑ j ∈ range k, (1/2 : ℝ) / ((j:ℝ)+1)
    ((n:ℝ)-m)/(2*n) ≤ C n - C m := by
  intro C
  have sub : range m ⊆ range n := range_mono lt.le
  have size : ((range n \ range m).card : ℝ) = (n:ℝ)-m := by
    rw [card_sdiff_of_subset sub,card_range,card_range,Nat.cast_sub lt.le]
  unfold C
  rw [← sum_sdiff_eq_sub sub]
  calc
    _ = ∑ _j ∈ range n \ range m, (1/2:ℝ)/n := by
      rw [sum_const,nsmul_eq_mul,size]
      ring
    _ ≤ _ := sum_le_sum fun j hj => by
      have l : (j:ℝ) + 1 ≤ (n:ℝ) := by
        exact_mod_cast (mem_range.mp (mem_sdiff.mp hj).1 : j < n)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) l

/-! ## Rigidity of the bottom two rows -/

/-- Equal row size and certificate size force separation of all pressures. -/
lemma crowded (A : Finset (Fin n)) (q : Fin n → ℝ) (a : Fin n) (ha : a ∈ A)
    (last : ∀ j ∈ A, q j ≤ q a) (T : Finset (Fin n × Bool))
    (sub : T ⊆ A ×ˢ (univ : Finset Bool)) (card : A.card = T.card)
    (gap : ∀ j ∈ T, ∀ r ∈ T, j ≠ r → 1 < |q j.1 - q r.1|) :
    ∀ j ∈ A, j ≠ a → q j < q a - 1 := by
  have inj : Set.InjOn Prod.fst (↑T : Set (Fin n × Bool)) := by
    intro j h r hr eq
    by_contra ne
    have bad := gap j h r hr ne
    rw [eq,sub_self,abs_zero] at bad
    norm_num at bad
  have cover : T.image Prod.fst = A := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,card])
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact (mem_product.mp (sub hr)).1
  intro j hj ne
  obtain ⟨r,hr,er⟩ := mem_image.mp (show j ∈ T.image Prod.fst from cover.symm ▸ hj)
  obtain ⟨e,he,ee⟩ := mem_image.mp (show a ∈ T.image Prod.fst from cover.symm ▸ ha)
  have apart := gap r hr e he (fun h => ne (er.symm.trans ((congrArg Prod.fst h).trans ee)))
  rw [er,ee,abs_of_nonpos (sub_nonpos.mpr (last _ hj))] at apart
  linarith

/- Every maximizing bottom row uses a minimum-cardinality cover if the
induction and the reduction in base count both fail. The optimal table
price on this cover is zero. -/
set_option maxHeartbeats 900000 in
lemma critical (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) (hi : 1 < s.layer i)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (two : ∃ j, s.layer j = 2) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    let S := univ.filter (fun j => 1 < s.layer j)
    let A := univ.filter (fun j => s.layer j = 2)
    ∃ a : Fin n,
    let l := fun j => s.x j - 1/2
    let z := q a - 1
    let H := A ×ˢ (univ : Finset Bool)
    let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
    let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
    let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      v j < u k ∨ v k < u j)).sup Finset.card
    let E (i : Fin n) := if z ≤ q i then w i else
      if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
    let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
    s.layer a = 2 ∧ s.x b < s.x a ∧ q a = s.x b + 1/2 ∧ q b = 0 ∧
    (∀ k, f a k ≠ 0 → k = b) ∧ f a b = w a ∧ p a b = q a ∧
    (∀ j, s.layer j = 2 → j ≠ a → s.x j + 1 ≤ s.x a ∧ q j < q a) ∧
    0 < q a ∧ q a < 1 ∧ (B:ℝ)/(2*n) < q a ∧
    (∀ d, credit S.card d → d < q a) ∧
    (∀ j ∈ A, E j * max (q j) z = f j b * p j b) ∧
    z + 1/2 + ∑ j ∈ A, E j * max (q j) z = 0 ∧
    P = 0 ∧ K = B ∧
    (∃ T ⊆ H, T.card = B ∧ (∀ j ∈ T, ∀ r ∈ T, j ≠ r → v j < u r ∨ v r < u j) ∧
      ∀ j ∈ T, ∀ r ∈ T, j ≠ r → 1 < |q j.1 - q r.1|) ∧
    (A.card = B → ∀ j ∈ A, j ≠ a → q j < z) := by
  intro B C credit no S A
  obtain ⟨a,la,xb,qa,qb,only,fa,pa,east⟩ := exposed s f p w q valid nn edge hw hq floor
    wt mom i hi opt b hb right two
  refine ⟨a,?_⟩
  intro l z H u v K E P
  have mem (j : Fin n) : j ∈ S ↔ 1 < s.layer j := by simp [S]
  have row (j : Fin n) : j ∈ A ↔ s.layer j = 2 := by simp [A]
  have ha := (row a).mpr la
  have last (j : Fin n) (lj : s.layer j = 2) : q j ≤ q a := by
    by_cases e : j = a
    · rw [e]
    exact (east j lj e).2.le
  have count : S.card+B = n := by
    have pairs := card_filter_add_card_filter_not (s := univ) (fun j => 1 < s.layer j)
    have eq : univ.filter (fun j => ¬ 1 < s.layer j) = univ.filter (fun j => s.layer j = 1) := by
      apply filter_congr
      intro j _
      have := (valid.1 j).1
      omega
    rw [eq,card_univ,Fintype.card_fin] at pairs
    exact pairs
  have bp : 0 < B := card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have small : S.card < n := by omega
  have closed (j r : Fin n) (high : 1 < s.layer r) (nz : f j r ≠ 0) : j ∈ S ↔ r ∈ S := by
    have := (edge j r nz).1
    rw [mem,mem]
    omega
  have pressure' (d : ℝ) (cd : credit S.card d) : d < q a := by
    obtain ⟨j,_,lj,g⟩ := pressure s f p w q valid nn edge hw hq wt mom i no 1 S
      ((mem i).mpr hi) (fun j => (mem j).mp) closed small d cd
    exact g.trans_le (last j lj)
  have lower : (B:ℝ)/(2*n) < q a := by
    have h := (credit_floor small).trans_lt (pressure' _ (Or.inl rfl))
    rw [show (n:ℝ) - S.card = B from sub_eq_iff_eq_add.mpr (by
      exact_mod_cast (by omega : n = B + S.card))] at h
    exact h
  have pos : 0 < q a := lt_of_le_of_lt (by positivity) lower
  have neg := (interior _ _ _ _ _ (fun j => nn j b) (fun j d => (edge j b d).2.2)
      (hw b) (hq b)).1
  have bound : q a < 1 := by linarith
  have raw := tight_cap s f p w q valid nn edge hw hq floor wt mom i hi opt b hb right z
    (by unfold z; linarith) (fun j h => by unfold z; linarith [last j h])
  let amount (j : Fin n) := if s.layer j = 2 then
    if z ≤ q j then w j*q j else if l j+1 < z then 0 else w j*(q j-l j)/(z-l j)*z
    else 0
  have link (j : Fin n) :
      (if s.layer j = 2 then E j * max (q j) z else 0) = amount j := by
    unfold amount E
    by_cases e : s.layer j = 2
    · rw [if_pos e,if_pos e]
      by_cases side : z ≤ q j
      · rw [if_pos side,if_pos side,max_eq_left side]
      rw [if_neg side,if_neg side,max_eq_right (le_of_not_ge side)]
      split <;> simp
    rw [if_neg e,if_neg e]
  have priced (j : Fin n) (hj : j ∈ A) : E j * max (q j) z = f j b * p j b := by
    have e := link j
    rw [if_pos ((row j).mp hj)] at e
    exact e.trans (raw.2.2.1 j)
  have paid : z + 1/2 + ∑ j ∈ A, E j * max (q j) z = 0 := by
    unfold A
    rw [sum_filter,sum_congr rfl (fun j _ => link j)]
    exact raw.2.2.2
  have free : P = 0 := by unfold P; rw [paid,zero_div]
  have test := barriers s f p w q valid nn edge hw hq wt mom i ⟨b,hb⟩ no 1 S
    ((mem i).mpr hi) (fun j => (mem j).mp) closed (by decide) a
    ((mem a).mpr (by omega)) la (fun j _ => last j)
  have eq : S.filter (fun j => s.layer j = 1+1) = A := by
    ext j
    rw [mem_filter,mem,row]
    omega
  dsimp only at test
  rw [eq] at test
  obtain ⟨_,_,_,cert,le,full,less⟩ := test
  have kb : K = B := by
    rcases le.eq_or_lt with e|e
    · exact (full e).2
    have h : C n - C (S.card+K) < P := less e _ (Or.inl rfl)
    have u : 0 ≤ C n - C (S.card+K) := le_trans
      (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e.le)) (by positivity)) (credit_floor e)
    linarith
  refine ⟨la,xb,qa,qb,only,fa,pa,east,pos,bound,lower,pressure',priced,paid,free,kb,?_,?_⟩
  · rw [← kb]
    exact cert
  intro same
  obtain ⟨T,sub,size,_,g⟩ := cert
  exact crowded A q a ha (fun j h => last j ((row j).mp h)) T sub
    (same.trans (kb.symm.trans size.symm)) g

/-- Extremality determines both the force and the point of application,
including the equality case at a common end point of two supports. -/
lemma seat (f p : Fin n → ℝ) (b : Fin n) (l z q w : ℝ)
    (neg : z < 0) (pos : 0 < w) (ins : l < q ∧ q < l+1)
    (nn : ∀ j, 0 ≤ f j) (bal : ∑ j, f j = w) (tor : ∑ j, f j * p j = w*q)
    (inside : ∀ j, f j ≠ 0 → p j ∈ Set.Icc l (l+1))
    (west : ∀ j, j ≠ b → f j ≠ 0 → p j ≤ z) (east : f b ≠ 0 → z ≤ p b) :
    let e := if z ≤ q then w else if l+1 < z then 0 else w*(q-l)/(z-l)
    e * max q z = f b * p b →
    f b = e ∧ (f b ≠ 0 → p b = max q z) ∧
    (z ≤ q → ∀ k, f k ≠ 0 → k = b) ∧
    (q < z → z ≤ l+1 → 0 < f b ∧ f b < w ∧
      ∀ k, k ≠ b → f k ≠ 0 → p k = l) := by
  intro e tight
  have point (eq : f b = e) (nz : f b ≠ 0) : p b = max q z :=
    mul_left_cancel₀ nz (by rw [eq] at tight ⊢; exact tight.symm)
  by_cases high : z ≤ q
  · have ew : e = w := if_pos high
    rw [ew,max_eq_left high] at tight
    have none (k : Fin n) (nz : f k ≠ 0) : k = b := by
      by_contra ne
      have lt : f k * p k < 0 :=
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (nn k) (Ne.symm nz)) ((west k ne nz).trans_lt neg)
      have pay : (∑ j ∈ univ.erase b, f j * p j) < 0 := by
        refine sum_neg' ?_ ⟨k,mem_erase.mpr ⟨ne,mem_univ _⟩,lt⟩
        intro j hj
        by_cases h : f j = 0
        · simp [h]
        exact mul_nonpos_of_nonneg_of_nonpos (nn j)
          ((west _ (mem_erase.mp hj).1 h).trans neg.le)
      rw [← sum_erase_add _ _ (mem_univ b)] at tor
      linarith
    have eq : f b = e := by
      rw [ew,← bal,sum_eq_single_of_mem b (mem_univ _) (fun k _ h => by
        by_contra nz
        exact h (none k nz))]
    exact ⟨eq,point eq,fun _ => none,fun h => (h.not_ge high).elim⟩
  have side := not_le.mp high
  have lz : l < z := ins.1.trans side
  by_cases far : l+1 < z
  · have zero : f b = 0 := by
      by_contra h
      exact far.not_ge ((east h).trans (inside b h).2)
    have eq : f b = e := zero.trans ((if_neg high).trans (if_pos far) : e = 0).symm
    exact ⟨eq,point eq,fun h => (high h).elim,fun _ h => (far.not_ge h).elim⟩
  have val : e = w*(q-l)/(z-l) := (if_neg high).trans (if_neg far)
  have lo : 0 < e := by
    rw [val]
    exact div_pos (mul_pos pos (sub_pos.mpr ins.1)) (sub_pos.mpr lz)
  have up : e < w := by
    rw [val,div_lt_iff₀ (sub_pos.mpr lz)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right side _) pos
  have pz : f b * z ≤ f b * p b := by
    by_cases fb : f b = 0
    · simp [fb]
    exact mul_le_mul_of_nonneg_left (east fb) (nn b)
  have Nonneg (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) : 0 ≤ f j * (p j-l) := by
    by_cases h : f j = 0
    · simp [h]
    exact mul_nonneg (nn j) (sub_nonneg.mpr (inside j h).1)
  have sum : ∑ j, f j * (p j-l) = w*(q-l) := by
    simp only [mul_sub, sum_sub_distrib, tor, ← sum_mul, bal]
  have cost : f b * (z-l) ≤ w*(q-l) := by
    rw [← sum]
    exact le_trans (by simp only [mul_sub]; linarith)
      (single_le_sum (f := fun j => f j * (p j-l)) Nonneg (mem_univ b))
  rw [max_eq_right side.le] at tight
  have eq : f b = e := le_antisymm
    (val.symm ▸ (le_div_iff₀ (sub_pos.mpr lz)).mpr cost)
    (not_lt.mp fun h => (mul_lt_mul_of_neg_right h neg).not_ge (pz.trans_eq tight.symm))
  have pb : p b = z := mul_left_cancel₀ (eq.symm ▸ lo.ne' : f b ≠ 0)
    (by rw [eq] at tight ⊢; exact tight.symm)
  refine ⟨eq,point eq,fun h => (high h).elim,fun _ _ =>
    ⟨eq.symm ▸ lo,eq.symm ▸ up,?_⟩⟩
  intro k ne nz
  have rest : (∑ j ∈ univ.erase b, f j * (p j-l)) = 0 := by
    rw [← sum_erase_add _ _ (mem_univ b),pb,eq,(eq_div_iff (sub_pos.mpr lz).ne').mp val] at sum
    linarith
  have zero : f k * (p k-l) = 0 := le_antisymm
    ((single_le_sum (f := fun j => f j * (p j-l)) (fun j _ => Nonneg j (mem_univ _))
      (mem_erase.mpr ⟨ne,mem_univ _⟩)).trans_eq rest) (Nonneg k (mem_univ _))
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)

lemma second_place (s : Stack n) (valid : IsValidPlacement s)
    (A : Finset (Fin n)) (row : ∀ j, j ∈ A ↔ s.layer j = 2)
    (a : Fin n) (ha : a ∈ A) (size : 2 ≤ A.card) :
    ∃ c ∈ A, c ≠ a ∧ ∀ j ∈ A, j ≠ a → j ≠ c → s.x j+1 ≤ s.x c := by
  have nz : (A.erase a).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨c,hc,last⟩ := exists_max_image _ s.x nz
  obtain ⟨ne,h⟩ := mem_erase.mp hc
  refine ⟨c,h,ne,?_⟩
  intro j hj ja jc
  have d := valid.2 j c jc (((row j).mp hj).trans ((row c).mp h).symm)
  rw [abs_of_nonpos (sub_nonpos.mpr (last j (mem_erase.mpr ⟨ja,hj⟩)))] at d
  linarith

lemma pair_total (r : Fin n → ℝ) (a c : Fin n) (ne : c ≠ a)
    (only : ∀ j, j ≠ a → j ≠ c → r j = 0) :
    (∑ j, r j) = r a + r c := by
  rw [← sum_erase_add _ _ (mem_univ a),add_comm _ (r a)]
  have h : c ∈ univ.erase a := mem_erase.mpr ⟨ne,mem_univ _⟩
  rw [sum_eq_single_of_mem c h (fun j hj e => only j (mem_erase.mp hj).1 e)]

/- Only the two easternmost terminals can pay toward the exposed support.
The isolated, split, and full-load regimes have different equations. -/
set_option maxHeartbeats 800000 in
lemma profile (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (a : Fin n) (la : s.layer a = 2)
    (qa : q a = s.x b + 1/2) (qb : q b = 0) (fa : f a b = w a) (pa : p a b = q a)
    (east : ∀ j, s.layer j = 2 → j ≠ a → s.x j + 1 ≤ s.x a ∧ q j < q a)
    (upper : q a < 1) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let A := univ.filter (fun j => s.layer j = 2)
    let l (j : Fin n) := s.x j - 1/2
    let z := q a - 1
    let E (j : Fin n) := if z ≤ q j then w j else
      if l j+1 < z then 0 else w j*(q j-l j)/(z-l j)
    2 ≤ B → B ≤ A.card → (B:ℝ)/(2*n) < q a →
    (∀ j ∈ A, E j * max (q j) z = f j b * p j b) →
    (A.card = B → ∀ j ∈ A, j ≠ a → q j < z) →
    ∃ c : Fin n,
    c ∈ A ∧ c ≠ a ∧
    (∀ j ∈ A, j ≠ a → j ≠ c → s.x j+1 ≤ s.x c ∧ s.x j+1/2 < z) ∧
    (∀ j, f j b ≠ 0 → j = a ∨ j = c) ∧
    f c b = E c ∧ (f c b ≠ 0 → p c b = max (q c) z) ∧
    w b = 1 + w a + f c b ∧
    q a - 1/2 + w a*q a + f c b * max (q c) z = 0 ∧
    (s.x c+1/2 < z → f c b = 0 ∧ (1+w a)*q a = 1/2 ∧ (B:ℝ)*(1+w a) < n) ∧
    (q c < z → z ≤ s.x c+1/2 → 0 < f c b ∧ f c b < w c ∧
      (∀ k, k ≠ b → f c k ≠ 0 → p c k = l c) ∧ w b*q a = 1/2 + f c b) ∧
    (z ≤ q c → B < A.card ∧ f c b = w c ∧ (∀ k, f c k ≠ 0 → k = b) ∧
      w b*q a ≤ 1/2 + w c) := by
  intro B A l z E two size lower priced gap
  have row (j : Fin n) : j ∈ A ↔ s.layer j = 2 := by simp [A]
  have pos (j : Fin n) : 0 < w j := by
    rw [hw j]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k j)
  have ins (j : Fin n) : s.x j-1/2 < q j ∧ q j < s.x j+1/2 :=
    interior _ _ _ _ _ (fun k => nn k j) (fun k d => (edge k j d).2.2) (hw j) (hq j)
  obtain ⟨c,hc,ca,west⟩ := second_place s valid A row a ((row a).mpr la) (two.trans size)
  have cl := (row c).mp hc
  have up := (east c cl ca).1
  have far (j : Fin n) (hj : j ∈ A) (ja : j ≠ a) (jc : j ≠ c) :
      s.x j+1 ≤ s.x c ∧ s.x j+1/2 < z := by
    have h := west j hj ja jc
    exact ⟨h,by unfold z; linarith [(ins a).1]⟩
  have only (j : Fin n) (nz : f j b ≠ 0) : j = a ∨ j = c := by
    by_contra! h
    obtain ⟨y,t,r⟩ := edge j b nz
    have g := (far j ((row j).mpr (by omega)) h.1 h.2).2
    unfold z at g
    linarith [t.2,r.1]
  have off (j : Fin n) (ja : j ≠ a) (jc : j ≠ c) : f j b = 0 := by
    by_contra nz
    exact jc ((only j nz).resolve_left ja)
  have eq : l c+1 = s.x c+1/2 := by unfold l; ring
  have west' (k : Fin n) (ne : k ≠ b) (nz : f c k ≠ 0) : p c k ≤ z := by
    obtain ⟨y,_,r⟩ := edge _ _ nz
    have h : s.layer k = 1 := by omega
    have d := valid.2 k b ne (h.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right k h))] at d
    unfold z
    linarith [r.2]
  obtain ⟨ec,pc,all,split⟩ := seat (f c) (p c) b (l c) z (q c) (w c)
    (by unfold z; linarith) (pos c) (by rw [eq]; exact ins c) (nn c)
    (wt c (by omega)) (mom c (by omega)) (fun j h => by rw [eq]; exact (edge c j h).2.1)
    west' (by intro h; unfold z; linarith [(edge c b h).2.2.1]) (priced c hc)
  have bw : w b = 1 + w a + f c b := by
    rw [hw b,pair_total (fun j => f j b) a c ca off,fa,add_assoc]
  have torque : q a - 1/2 + w a*q a + f c b * max (q c) z = 0 := by
    have paid := hq b
    rw [qb,mul_zero,pair_total (fun j => f j b * p j b) a c ca
      (fun j ja jc => by rw [off j ja jc,zero_mul]),fa,pa] at paid
    by_cases h : f c b = 0
    · rw [h,zero_mul] at paid ⊢
      linarith
    rw [pc h] at paid
    linarith
  refine ⟨c,hc,ca,far,only,ec,pc,bw,torque,?_,?_,?_⟩
  · intro miss
    have zero : f c b = 0 := by
      by_contra h
      obtain ⟨_,t,r⟩ := edge c b h
      unfold z at miss
      linarith [r.1,t.2]
    rw [zero,zero_mul] at torque
    have pay : (1+w a)*q a = 1/2 := by linarith
    have np : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt b.isLt
    have credit := (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp lower
    have h := mul_lt_mul_of_pos_right credit (add_pos zero_lt_one (pos a))
    exact ⟨zero,pay,by linarith only [h,congrArg (fun x : ℝ => 2*n*x) pay]⟩
  · intro low near
    obtain ⟨fo,less,ext⟩ := split low (eq.symm ▸ near)
    rw [max_eq_right low.le] at torque
    unfold z at torque
    exact ⟨fo,less,ext,by rw [bw]; linarith⟩
  intro hi
  have more : B < A.card := lt_of_le_of_ne size (fun eq' => (gap eq'.symm c hc ca).not_ge hi)
  have full : f c b = w c := ec.trans (if_pos hi)
  rw [max_eq_left hi,full] at torque
  unfold z at hi
  refine ⟨more,full,all hi,?_⟩
  rw [bw,full]
  linarith [mul_le_mul_of_nonneg_left hi (pos c).le]

/-! ## The only possible extra component above the table -/

/- A cheaper cut for pruning components. Keep the actual bottom row
and all its remaining contacts. Only its rightmost block can be tight. -/
set_option maxHeartbeats 700000 in
lemma prune (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (b : Fin n) (hb : s.layer b = 1)
    (west : ∀ j, s.layer j = 1 → j ≠ b → s.x j + 1/2 ≤ 0)
    (i : Fin n) (S : Finset (Fin n)) (live : i ∈ S)
    (high : ∀ j ∈ S, 1 < s.layer j)
    (closed : ∀ j k, 1 < s.layer k → f j k ≠ 0 → (j ∈ S ↔ k ∈ S))
    (d : ℝ) (nonneg : 0 ≤ d)
    (test : s.x b + ∑ j ∈ S, f j b*p j b ≤ d * (1 + ∑ j ∈ S, f j b)) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    ∃ (M : ℕ) (h : 0 < M) (t : Stack M), M = S.card+B ∧ IsBalanced t ∧
      s.x i + 1/2 ≤ overhang h t + d := by
  intro B
  let R := univ.filter (fun j => s.layer j = 1)
  let V := S ∪ R
  let X (j : Fin n) := s.x j-d
  let t (j k : Fin n) := p j k-d
  have mem (j : Fin n) : j ∈ R ↔ s.layer j = 1 := by simp [R]
  have above (j : Fin n) (h : j ∈ V) (e : 1 < s.layer j) : j ∈ S :=
    (mem_union.mp h).resolve_right fun r => e.ne' ((mem j).mp r)
  have lo (j : Fin n) (_ : j ∈ V) : 1 ≤ s.layer j := (valid.1 j).1
  have sep (j : Fin n) (_ : j ∈ V) (k : Fin n) (_ : k ∈ V) (ne : j ≠ k)
      (eq : s.layer j = s.layer k) : 1 ≤ |X j - X k| := by
    unfold X
    rw [sub_sub_sub_cancel_right]
    exact valid.2 _ _ ne eq
  have link (j : Fin n) (_ : j ∈ V) (k : Fin n) (_ : k ∈ V) (nz : f j k ≠ 0) :
      s.layer j = s.layer k+1 ∧ t j k ∈ Set.Icc (X j - 1/2) (X j + 1/2) ∧
      t j k ∈ Set.Icc (X k - 1/2) (X k + 1/2) := by
    obtain ⟨e,a1,a2⟩ := edge j k nz
    unfold t X
    exact ⟨e,⟨by linarith [a1.1],by linarith [a1.2]⟩,by linarith [a2.1],by linarith [a2.2]⟩
  have missing (j : Fin n) (h : j ∈ V) (e : 1 < s.layer j) (k : Fin n) (m : k ∉ V) :
      f j k = 0 ∧ f k j = 0 := by
    have js := above j h e
    have l : 1 < s.layer k := lt_of_le_of_ne (valid.1 k).1
      (fun eq => m (mem_union_right S ((mem k).mpr eq.symm)))
    exact ⟨by
      by_contra nz
      exact m (mem_union_left R ((closed j k l nz).mp js)), by
      by_contra nz
      exact m (mem_union_left R ((closed k j e nz).mpr js))⟩
  have mass (j : Fin n) (h : j ∈ V) (e : 1 < s.layer j) :
      ∑ k ∈ V, f j k = 1 + ∑ k ∈ V, f k j := by
    rw [sum_subset (subset_univ V) (fun k _ m => (missing j h e k m).1),
      sum_subset (subset_univ V) (fun k _ m => (missing j h e k m).2),wt j e,hw j]
  have moment (j : Fin n) (h : j ∈ V) (e : 1 < s.layer j) :
      ∑ k ∈ V, f j k*t j k = X j + ∑ k ∈ V, f k j*t k j := by
    rw [sum_subset (subset_univ V) (fun k _ m => by rw [(missing j h e k m).1,zero_mul]),
      sum_subset (subset_univ V) (fun k _ m => by rw [(missing j h e k m).2,zero_mul])]
    simp only [t,X,mul_sub,sum_sub_distrib,← sum_mul]
    rw [mom j e,hq j,wt j e,hw j]
    ring
  have floor (j : Fin n) (_ : j ∈ V) (e : s.layer j = 1) :
      X j + ∑ k ∈ V, f k j * t k j ≤ 0 := by
    by_cases ne : j = b
    · subst j
      have no (k : Fin n) (hk : k ∈ V) (m : k ∉ S) : f k b*t k b = 0 := by
        have l := (mem k).mp ((mem_union.mp hk).resolve_left m)
        have z : f k b = 0 := by
          by_contra nz
          have := (edge k b nz).1
          omega
        rw [z,zero_mul]
      rw [← sum_subset (subset_union_left (s₁ := S) (s₂ := R)) no]
      simp only [X,t,mul_sub,sum_sub_distrib,← sum_mul]
      linarith
    have bound := west j e ne
    refine add_nonpos (by unfold X; linarith) (sum_nonpos ?_)
    intro k _
    by_cases z : f k j = 0
    · simp [z]
    exact mul_nonpos_of_nonneg_of_nonpos (nn _ _) (by unfold t; linarith [(edge _ _ z).2.2.2])
  obtain ⟨h,r,hg,_,reach⟩ := realize V s.layer X f t lo sep (fun j _ k _ => nn j k)
    link mass moment floor i (mem_union_left _ live)
  have dis : Disjoint S R := disjoint_left.mpr (fun j hs hr => (high j hs).ne' ((mem j).mp hr))
  unfold X at reach
  exact ⟨V.card,h,r,card_union_of_disjoint dis,hg,by linarith⟩

lemma saving {m n : ℕ} (lt : m < n) :
    let C (k : ℕ) := ∑ j ∈ range k, (1/2 : ℝ) / ((j:ℝ)+1)
    0 < C n - C m := by
  intro C
  have v : (m:ℝ) < n := Nat.cast_lt.mpr lt
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr v)
    (mul_pos (by norm_num) (lt_of_le_of_lt (by positivity) v))) (credit_floor lt)

/- Above the table the force component containing the mark must also
contain the exposed terminal. Every other component would have to contain
the very same second terminal and supply a minimum counterweight. -/
set_option maxHeartbeats 950000 in
lemma dominance (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n) (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (a c : Fin n) (la : s.layer a = 2) (ca : c ≠ a)
    (qa : q a = s.x b + 1/2) (pa : p a b = q a) (fa : f a b = w a)
    (pos : 0 < q a) (upper : q a < 1)
    (far : ∀ j, s.layer j = 2 → j ≠ a → j ≠ c → s.x j+1/2 < q a-1)
    (only : ∀ j, f j b ≠ 0 → j = a ∨ j = c)
    (pc : f c b ≠ 0 → p c b = max (q c) (q a-1))
    (torque : q a - 1/2 + w a*q a + f c b * max (q c) (q a-1) = 0) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    let S := univ.filter (fun j => 1 < s.layer j)
    ∀ V : Finset (Fin n), i ∈ V → (∀ j ∈ V, 1 < s.layer j) →
      (∀ j k, 1 < s.layer k → f j k ≠ 0 → (j ∈ V ↔ k ∈ V)) →
      a ∈ V ∧ (V ≠ S → c ∉ V ∧ 0 < f c b ∧ q c < 0 ∧
        ∀ d, 0 ≤ d → credit (V.card + B) d → d*(1+w a) < -f c b * p c b) := by
  intro B C credit no S V live high closed
  have mem (j : Fin n) : j ∈ S ↔ 1 < s.layer j := by simp [S]
  by_cases eq : V = S
  · exact ⟨eq.symm ▸ (mem a).mpr (by omega),fun ne => (ne eq).elim⟩
  have count : S.card + B = n := by
    have pairs := card_filter_add_card_filter_not (s := univ) (fun j => 1 < s.layer j)
    have e : univ.filter (fun j => ¬ 1 < s.layer j) = univ.filter (fun j => s.layer j = 1) := by
      apply filter_congr
      intro j _
      have := (valid.1 j).1
      omega
    rw [e,card_univ,Fintype.card_fin] at pairs
    exact pairs
  have sub : V ⊆ S := fun j h => (mem j).mpr (high j h)
  have lv := lt_of_le_of_ne (card_le_card sub)
    (fun e => eq (eq_of_subset_of_card_le sub e.ge))
  have lt : V.card + B < n := by omega
  have west (j : Fin n) (h : s.layer j = 1) (ne : j ≠ b) : s.x j + 1/2 ≤ 0 := by
    have d := valid.2 j b ne (h.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right j h))] at d
    linarith
  have must (d : ℝ) (hd : 0 ≤ d) (cd : credit (V.card+B) d) :
      d*(1+∑ j ∈ V, f j b) < s.x b + ∑ j ∈ V, f j b*p j b := by
    by_contra! h
    obtain ⟨M,l,t,e,ok,reach⟩ := prune s f p w q valid nn edge hw hq wt mom b hb west
      i V live high closed d hd h
    exact (no M l t d ok (Or.inl (e.trans_lt lt)) (by rw [e]; exact cd)).not_ge reach
  have strict : 0 < s.x b + ∑ j ∈ V, f j b*p j b :=
    lt_of_le_of_lt (mul_nonneg (saving lt).le (add_nonneg zero_le_one
      (sum_nonneg fun j _ => nn j b))) (must _ (saving lt).le (Or.inl rfl))
  have off (j : Fin n) (ja : j ≠ a) (jc : j ≠ c) : f j b = 0 := by
    by_contra nz
    exact jc ((only j nz).resolve_left ja)
  have total : s.x b + w a*q a + f c b*p c b = 0 := by
    by_cases nz : f c b = 0
    · rw [nz,zero_mul] at torque ⊢
      linarith
    rw [pc nz]
    linarith
  have nc : c ∉ V := by
    intro vc
    rw [← sum_erase_add _ _ vc] at strict
    have le : ∑ j ∈ V.erase c, f j b*p j b ≤ w a*q a := by
      by_cases av : a ∈ V
      · have h : a ∈ V.erase c := mem_erase.mpr ⟨ca.symm,av⟩
        rw [sum_eq_single_of_mem a h (fun j hj ja => by
          rw [off j ja (mem_erase.mp hj).1,zero_mul]),fa,pa]
      have zero : ∑ j ∈ V.erase c, f j b*p j b = 0 := sum_eq_zero fun j hj => by
        rw [off j (fun e => av (e ▸ (mem_erase.mp hj).2)) (mem_erase.mp hj).1,zero_mul]
      rw [zero]
      apply mul_nonneg _ pos.le
      rw [hw a]
      exact add_nonneg zero_le_one (sum_nonneg fun j _ => nn j a)
    linarith
  have av : a ∈ V := by
    have smaller : V.card < n := by omega
    obtain ⟨j,hj,ly,r⟩ := pressure s f p w q valid nn edge hw hq wt mom i no 1 V live
      high closed smaller _ (Or.inl rfl)
    by_contra na
    have g := far j ly (fun e => na (e ▸ hj)) (fun e => nc (e ▸ hj))
    have h := (interior _ _ _ _ _ (fun k => nn k j) (fun k d => (edge k j d).2.2)
      (hw j) (hq j)).2
    have p' : 0 < q j := (saving smaller).trans r
    linarith
  have force : ∑ j ∈ V, f j b = w a :=
    (sum_eq_single_of_mem a av (fun j hj ja => off j ja (fun e => nc (e ▸ hj)))).trans fa
  have moment : (∑ j ∈ V, f j b * p j b) = w a*q a := by
    rw [sum_eq_single_of_mem a av (fun j hj ja => by
      rw [off j ja (fun e => nc (e ▸ hj)),zero_mul]),fa,pa]
  rw [moment] at strict
  have neg : f c b * p c b < 0 := by linarith
  have fc : 0 < f c b := lt_of_le_of_ne (nn c b) (fun h => by
    rw [← h,zero_mul] at neg
    exact lt_irrefl _ neg)
  have left : q c < 0 := by
    rw [pc fc.ne'] at neg
    exact not_le.mp fun h => neg.not_ge
      (mul_nonneg fc.le (h.trans (le_max_left _ _)))
  refine ⟨av,fun _ => ⟨nc,fc,left,?_⟩⟩
  intro d hd cd
  have h := must d hd cd
  rw [force,moment] at h
  linarith

/-! ## Turn approximate competitors into exact competitors -/

lemma top_credit (n : ℕ) :
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    ∀ m, ∃ d, credit m d ∧ ∀ d', credit m d' → d' ≤ d := by
  intro C credit m
  by_cases h : 247 ≤ m ∨ 495 ≤ n
  · let d := C n - C m
    let e := ((n:ℝ)-m-3/2)/((n:ℝ)-1)
    refine ⟨max d e,?_,?_⟩
    · rcases max_choice d e with a|a
      · exact Or.inl a
      exact Or.inr ⟨h,a⟩
    rintro d' (rfl|⟨_,rfl⟩)
    · exact le_max_left _ _
    exact le_max_right _ _
  refine ⟨_,Or.inl rfl,?_⟩
  rintro d' (rfl|⟨a,_⟩)
  · exact le_rfl
  exact (h a).elim

/-- Uniform separation across all smaller sizes, including the
same-size alternative with fewer bases. Hence arbitrarily close
competitors suffice in all the open cases. -/
lemma uniform_gap (s : Stack n) (i : Fin n) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    ∃ r : ℝ, r < s.x i ∧
      ∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d ≤ r + 1/2 := by
  intro B C credit no
  let G (M : ℕ) (L : Fin M → ℕ) :=
    M < n ∨ (M = n ∧ (univ.filter (fun j => L j = 1)).card < B)
  let Bound (M : ℕ) (r : ℝ) := ∀ (h : 0 < M) (t : Stack M) (d : ℝ),
    IsBalanced t → G M t.layer → credit M d → overhang h t + d ≤ r + 1/2
  have atSize (M : ℕ) : ∃ r, r < s.x i ∧ Bound M r := by
    by_cases good : 0 < M ∧ ∃ t : Stack M, G M t.layer ∧ IsBalanced t
    · obtain ⟨h,ex⟩ := good
      obtain ⟨t,yes,ok,highest⟩ := best h (G M) ex
      obtain ⟨d,cd,large⟩ := top_credit n M
      have cmp := no M h t d ok yes cd
      refine ⟨overhang h t+d-1/2,by linarith,?_⟩
      intro h' u e balanced eligible fee
      have hc := add_le_add (highest u eligible balanced) (large e fee)
      rw [sub_add_cancel]
      exact hc
    exact ⟨s.x i-1,by linarith,fun h t _ ok yes _ => (good ⟨h,t,yes,ok⟩).elim⟩
  have many (k : ℕ) : ∃ r, r < s.x i ∧ ∀ M ≤ k, Bound M r := by
    induction k with
    | zero =>
      obtain ⟨r,l,b⟩ := atSize 0
      exact ⟨r,l,fun m h => by rw [Nat.eq_zero_of_le_zero h]; exact b⟩
    | succ k ih =>
      obtain ⟨r,l,b⟩ := ih
      obtain ⟨r',l',b'⟩ := atSize (k+1)
      refine ⟨max r r',max_lt l l',?_⟩
      intro M h
      rcases Nat.eq_or_lt_of_le h with e|e
      · subst M
        exact fun h t d a g c => (b' h t d a g c).trans (add_le_add (le_max_right _ _) le_rfl)
      exact fun h t d a g c => (b M (Nat.le_of_lt_succ e) h t d a g c).trans
        (add_le_add (le_max_left _ _) le_rfl)
  obtain ⟨r,l,b⟩ := many n
  refine ⟨r,l,?_⟩
  intro M h t d a g c
  exact b M (g.elim (fun u => u.le) (fun u => u.1.le)) h t d a g c

/-- An open upper assembly can either use its terminals as bases or
insert a fresh row paying the exact shift and count. -/
lemma no_offer (s : Stack n) (r : ℝ) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    let cost (A : Finset (Fin n)) (X w q : Fin n → ℝ) (a : Fin n) :=
      let l := fun j => X j - 1/2
      let z := q a - 1
      let H := A ×ˢ (univ : Finset Bool)
      let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
      let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
      let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
        v j < u k ∨ v k < u j)).sup Finset.card
      let E (i : Fin n) := if z ≤ q i then w i else
        if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
      let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
      (K,P)
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d ≤ r + 1/2) →
    ¬ (
    ∃ (U : Finset (Fin n)) (L : Fin n → ℕ) (X : Fin n → ℝ)
      (F T : Fin n → Fin n → ℝ) (W Q : Fin n → ℝ) (h e : Fin n) (d : ℝ),
    let J := U.filter (fun j => L j = 1)
    let k := (cost J X W Q e).1
    let t := (cost J X W Q e).2
    h ∈ U ∧ e ∈ J ∧ (∀ j ∈ J, Q j ≤ Q e) ∧
    (∀ j ∈ U, 1 ≤ L j) ∧
    (∀ j ∈ U, ∀ l ∈ U, j ≠ l → L j = L l → 1 ≤ |X j - X l|) ∧
    (∀ j ∈ U, ∀ l ∈ U, 0 ≤ F j l) ∧
    (∀ j ∈ U, ∀ l ∈ U, F j l ≠ 0 → L j = L l + 1 ∧
      T j l ∈ Set.Icc (X j-1/2) (X j+1/2) ∧ T j l ∈ Set.Icc (X l-1/2) (X l+1/2)) ∧
    (∀ j ∈ U, W j = 1 + ∑ l ∈ U, F l j) ∧
    (∀ j ∈ U, W j*Q j = X j + ∑ l ∈ U, F l j*T l j) ∧
    (∀ j ∈ U, 1 < L j → ∑ l ∈ U, F j l = W j) ∧
    (∀ j ∈ U, 1 < L j → ∑ l ∈ U, F j l*T j l = W j*Q j) ∧
    (((U.card < n ∨ (U.card = n ∧ J.card < B)) ∧ credit U.card d ∧ r + Q e < X h + d) ∨
     ((U.card+k < n ∨ (U.card+k = n ∧ k < B)) ∧ credit (U.card+k) d ∧ r + t < X h + d))) := by
  intro B C credit cost stop cand
  obtain ⟨U,L,X,F,T,W,Q,h,e,d,ok⟩ := cand
  let J := U.filter fun j => L j = 1
  let k := (cost J X W Q e).1
  let t := (cost J X W Q e).2
  obtain ⟨live,mem,last,lo,sep,nn,edge,hw,hq,wt,mom,method⟩ := ok
  have cap (j : Fin n) (hj : j ∈ U) (l : L j = 1) : Q j ≤ Q e :=
    last j (mem_filter.mpr ⟨hj,l⟩)
  rcases method with ⟨size,cd,reach⟩|⟨size,cd,reach⟩
  · obtain ⟨p,b,bal,bases,cmp⟩ := drop_to_table U L X F T W Q lo sep nn edge hw hq wt mom
      (Q e) cap h live
    have bound := stop U.card p b d bal (by rw [bases]; exact size) cd
    linarith
  have room : U.card+k ≤ n := size.elim (fun l => l.le) (fun a => a.1.le)
  obtain ⟨_,_,_,mk⟩ := tight_price U L X F T W Q lo sep nn edge hw hq wt mom h live e
    (mem_filter.mp mem).1 (mem_filter.mp mem).2 cap
  obtain ⟨M,p,b,eq,bal,bases,cmp⟩ := mk room
  change (univ.filter fun j => b.layer j = 1).card = k at bases
  change M = U.card+k at eq
  change X h + 1/2 ≤ overhang p b + t at cmp
  change r + t < X h + d at reach
  have bound := stop M p b d bal (by rw [bases,eq]; exact size) (by rw [eq]; exact cd)
  linarith

/-! ## Transport moment deficits along active contacts -/

/- The other bases are strictly inside the table. A negative derivative
of the input moment at b could pay for a small common right shift. -/
set_option maxHeartbeats 900000 in
lemma pivot_rule (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0)
    (v : Fin n → ℝ) (t : Fin n → Fin n → ℝ)
    (fixed : v i = 0)
    (side : ∀ j k, s.layer j = s.layer k → s.x j+1 = s.x k → v j ≤ v k)
    (lower : ∀ j k h, f j k ≠ 0 → h = j ∨ h = k → p j k = s.x h-1/2 → f j k*v h ≤ t j k)
    (upper : ∀ j k h, f j k ≠ 0 → h = j ∨ h = k → p j k = s.x h+1/2 → t j k ≤ f j k*v h)
    (off : ∀ j k, f j k = 0 → t j k = 0)
    (torque : ∀ j, 1 < s.layer j → ∑ k, t j k = v j + ∑ k, t k j) :
    0 ≤ v b + ∑ j, t j b := by
  by_contra! neg
  have pos (j : Fin n) : 0 < w j := by
    rw [hw j]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k j)
  let r := -(v b + ∑ j, t j b) / w b
  have pr : 0 < r := div_pos (neg_pos.mpr neg) (pos b)
  have pay : w b * r = -(v b + ∑ j, t j b) := mul_div_cancel₀ _ (pos b).ne'
  let m (j k : Fin n) := f j k*p j k
  let V (j : Fin n) := v j + r
  let T (j k : Fin n) := t j k + f j k*r
  let Z (_ _ : Fin n) : ℝ := 0
  have hit (j k : Fin n) :
      f j k * (s.x j - 1/2) ≤ m j k ∧ m j k ≤ f j k * (s.x j + 1/2) ∧
      f j k * (s.x k - 1/2) ≤ m j k ∧ m j k ≤ f j k * (s.x k + 1/2) := by
    by_cases h : f j k = 0
    · simp [m,h]
    obtain ⟨_,a,c⟩ := edge j k h
    exact ⟨mul_le_mul_of_nonneg_left a.1 (nn j k),mul_le_mul_of_nonneg_left a.2 (nn j k),
      mul_le_mul_of_nonneg_left c.1 (nn j k),mul_le_mul_of_nonneg_left c.2 (nn j k)⟩
  have fl (j : Fin n) (h : s.layer j = 1) : s.x j + ∑ k, m k j ≤ 0 := by
    unfold m
    rw [← hq]
    exact mul_nonpos_of_nonneg_of_nonpos (pos j).le (floor j h)
  have pin (j : Fin n) (h : s.layer j = 1) (eq : s.x j + ∑ k, m k j = 0) : j = b := by
    by_contra d
    have minus (k : Fin n) (l : Fin n) :
        s.x k-1/2 < q k ∧ q l < s.x l+1/2 := by
      have ins (a : Fin n) := interior _ _ _ _ _ (fun u => nn u a)
        (fun u z => (edge u a z).2.2) (hw a) (hq a)
      exact ⟨(ins k).1,(ins l).2⟩
    have gap := valid.2 j b d (h.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right _ h))] at gap
    unfold m at eq
    rw [← hq] at eq
    have := (mul_eq_zero.mp eq).resolve_left (pos j).ne'
    linarith [(minus b j).1,(minus b j).2]
  have vel (j : Fin n) (h : 1 < s.layer j) : ∑ k, T j k = V j + ∑ k, T k j := by
    simp only [T,V,sum_add_distrib,← sum_mul,torque j h,wt j h,hw j]
    ring
  have ok : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      IsBalanced ⟨fun j => s.x j+d*V j,s.layer⟩ := by
    refine feasible_ray s f m valid nn (fun j k h => (edge j k h).1) hit
      (fun j h => (wt j h).trans (hw j)) (fun j h => (mom j h).trans (hq j)) fl
      V Z T Z (fun j k h e => add_le_add (side _ _ h e) le_rfl)
      (fun _ _ _ => le_rfl) (fun _ _ h => (h rfl).elim) ?_ ?_ (by simp [Z]) vel (by simp [Z]) ?_
    · intro j k h atEnd eq a
      have le : a ≤ T j k := by
        simp only [a,Z,V,T,zero_mul,zero_add,mul_add]
        refine add_le_add ?_ le_rfl
        by_cases g : f j k = 0
        · rw [off j k g,g,zero_mul]
        exact lower j k h g atEnd (mul_left_cancel₀ g eq)
      exact le.lt_or_eq.imp_right fun e => ⟨e,by simp [Z]⟩
    · intro j k h atEnd eq a
      have le : T j k ≤ a := by
        simp only [a,Z,V,T,zero_mul,zero_add,mul_add]
        refine add_le_add ?_ le_rfl
        by_cases g : f j k = 0
        · rw [off j k g,g,zero_mul]
        exact upper j k h g atEnd (mul_left_cancel₀ g eq)
      exact le.lt_or_eq.imp_right fun e => ⟨e,by simp [Z]⟩
    intro j h e
    have jb := pin j h e
    subst j
    right
    refine ⟨?_,by simp [Z]⟩
    simp only [V,T,sum_add_distrib,← sum_mul]
    rw [hw b] at pay
    linarith
  have dp : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h⟩ := (dp.and ok).exists
  have bound : s.x i + d*V i ≤ s.x i := opt ⟨fun j => s.x j+d*V j,s.layer⟩ rfl h
  rw [show V i = r by simp [V,fixed]] at bound
  exact (lt_add_of_pos_right _ (mul_pos hd pr)).not_ge bound

/- Propagation of a moment deficit along any path whose loaded contact
points are strictly to the right of both left endpoints. The intermediate
blocks need not move. -/
set_option maxHeartbeats 800000 in
lemma propagate (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0) :
    let D (v : Fin n → ℝ) (t : Fin n → Fin n → ℝ) (j : Fin n) :=
      v j + (∑ k, t k j) - ∑ k, t j k
    let pinned (a : Fin n) := ∀ (v : Fin n → ℝ) (t : Fin n → Fin n → ℝ),
      v i = 0 →
      (∀ j k, s.layer j = s.layer k → s.x j+1 = s.x k → v j ≤ v k) →
      (∀ j k h, f j k ≠ 0 → h = j ∨ h = k → p j k = s.x h-1/2 → f j k*v h ≤ t j k) →
      (∀ j k h, f j k ≠ 0 → h = j ∨ h = k → p j k = s.x h+1/2 → t j k ≤ f j k*v h) →
      (∀ j k, f j k = 0 → t j k = 0) →
      (∀ j, j ≠ a → D v t j = 0) → 0 ≤ D v t a
    let route (b a : Fin n) := f a b ≠ 0 ∧ s.x a-1/2 < p a b ∧ s.x b-1/2 < p a b
    ∀ j, Relation.ReflTransGen route b j → pinned j := by
  intro D pinned route j path
  induction path with
  | refl =>
    intro v t fixed side lower upper off elsewhere
    have torque (j : Fin n) (high : 1 < s.layer j) : ∑ k, t j k = v j + ∑ k, t k j :=
      (sub_eq_zero.mp (elsewhere j (by intro eq; subst j; omega))).symm
    have zero' : ∑ k, t b k = 0 := sum_eq_zero fun k _ => off b k (by
      by_contra nz
      have := (edge b k nz).1
      have := (valid.1 k).1
      omega)
    unfold D
    rw [zero',sub_zero]
    exact pivot_rule s f p w q valid nn edge hw hq floor wt mom i opt b hb right zero
      v t fixed side lower upper off torque
  | @tail j a _ step ih =>
    intro v t fixed side lower upper off elsewhere
    by_contra! neg
    obtain ⟨nz,la,lj⟩ := step
    have ne : a ≠ j := by
      have := (edge a j nz).1
      intro eq
      subst a
      omega
    let T (u k : Fin n) := t u k + if u = a ∧ k = j then D v t a else 0
    have lo (u k h : Fin n) (no : f u k ≠ 0) (hh : h = u ∨ h = k)
        (l : p u k = s.x h-1/2) : f u k*v h ≤ T u k := by
      have notEdge : ¬(u = a ∧ k = j) := by
        rintro ⟨rfl,rfl⟩
        rcases hh with rfl|rfl
        · exact la.ne l.symm
        exact lj.ne l.symm
      unfold T
      rw [if_neg notEdge,add_zero]
      exact lower u k h no hh l
    have up (u k h : Fin n) (no : f u k ≠ 0) (hh : h = u ∨ h = k)
        (r : p u k = s.x h+1/2) : T u k ≤ f u k*v h := by
      apply le_trans _ (upper u k h no hh r)
      exact add_le_of_nonpos_right (by split <;> linarith)
    have z (u k : Fin n) (h : f u k = 0) : T u k = 0 := by
      have notEdge : ¬(u = a ∧ k = j) := by rintro ⟨rfl,rfl⟩; exact nz h
      simp only [T,if_neg notEdge,off u k h,add_zero]
    have flow (h : Fin n) :
        D v T h = D v t h + (if h = j then D v t a else 0) - if h = a then D v t a else 0 := by
      have inc : ∑ u, T u h = (∑ u, t u h) + if h = j then D v t a else 0 := by
        unfold T
        rw [sum_add_distrib,sum_eq_single_of_mem a (mem_univ _)
          (fun k _ ne => if_neg (fun e => ne e.1))]
        simp
      have out : ∑ u, T h u = (∑ u, t h u) + if h = a then D v t a else 0 := by
        unfold T
        rw [sum_add_distrib,sum_eq_single_of_mem j (mem_univ _)
          (fun k _ ne => if_neg (fun e => ne e.2))]
        simp
      simp only [D] at inc out ⊢
      rw [inc,out]
      ring
    have rest (h : Fin n) (d : h ≠ j) : D v T h = 0 := by
      rw [flow h,if_neg d,add_zero]
      by_cases e : h = a
      · rw [if_pos e,e,sub_self]
      rw [if_neg e,elsewhere h e,sub_zero]
    have bad := ih v T fixed side lo up z rest
    rw [flow j,if_pos rfl,if_neg ne.symm,elsewhere j ne.symm,zero_add,sub_zero] at bad
    exact neg.not_ge bad

/-- Every reached block other than the mark is stopped either by a
neighbour on its left or by a load at its right endpoint. -/
lemma stopped (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0) :
    let route (b a : Fin n) := f a b ≠ 0 ∧ s.x a-1/2 < p a b ∧ s.x b-1/2 < p a b
    ∀ a, Relation.ReflTransGen route b a → a ≠ i →
      (∃ c, s.layer c = s.layer a ∧ s.x c+1 = s.x a) ∨
      (∃ j, f j a ≠ 0 ∧ p j a = s.x a+1/2) ∨
      (∃ k, f a k ≠ 0 ∧ p a k = s.x a+1/2) := by
  intro route a path ai
  by_contra bad
  have stuck := propagate s f p w q valid nn edge hw hq floor wt mom i opt b hb right zero a path
  let v (j : Fin n) : ℝ := if j = a then -1 else 0
  let t (_ _ : Fin n) : ℝ := 0
  have nonpos (j : Fin n) : v j ≤ 0 := by unfold v; split <;> norm_num
  have side (j k : Fin n) (ly : s.layer j = s.layer k) (touch : s.x j+1 = s.x k) :
      v j ≤ v k := by
    have ne : k ≠ a := by
      rintro rfl
      exact bad (Or.inl ⟨j,ly,touch⟩)
    rw [show v k = 0 from if_neg ne]
    exact nonpos j
  have endpt (j k h : Fin n) (nz : f j k ≠ 0) (e : h = j ∨ h = k)
      (eq : p j k = s.x h+1/2) : t j k ≤ f j k*v h := by
    have ne : h ≠ a := by
      rintro rfl
      rcases e with e|e
      · subst j
        exact bad (Or.inr (Or.inr ⟨k,nz,eq⟩))
      subst k
      exact bad (Or.inr (Or.inl ⟨j,nz,eq⟩))
    simp [v,t,ne]
  have no := stuck v t (if_neg ai.symm) side
    (fun j k h _ _ _ => mul_nonpos_of_nonneg_of_nonpos (nn j k) (nonpos h))
    endpt (fun _ _ _ => rfl) (by intro j ne; simp [t,v,ne])
  norm_num [t,v] at no

/- A free gap to the left of a reached eastern block forces an
additional right-end load in the next row. This is a full reaction
at the new block's own pressure, so the same test can be iterated. -/
set_option maxHeartbeats 600000 in
lemma climb (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0) :
    let route (b a : Fin n) := f a b ≠ 0 ∧ s.x a-1/2 < p a b ∧ s.x b-1/2 < p a b
    let east (j : Fin n) := ∀ k, s.layer k = s.layer j → s.x k ≤ s.x j
    let endLoad (j : Fin n) := ∃ d, q j = s.x d + 1/2 ∧ f j d = w j ∧
      p j d = q j ∧ (∀ k, f j k ≠ 0 → k = d)
    let touch (j : Fin n) := ∃ k, s.layer k = s.layer j ∧ s.x k+1 = s.x j
    ∀ j, Relation.ReflTransGen route b j → east j → endLoad j → j ≠ i → ¬touch j →
      ∃ k, s.layer k = s.layer j+1 ∧ s.x j < s.x k ∧ east k ∧
        q k = s.x j+1/2 ∧ f k j = w k ∧ p k j = q k ∧
        (∀ d, f k d ≠ 0 → d = j) ∧ route j k := by
  intro route east endLoad touch j path last pinned diff clear
  have pos (r : Fin n) : 0 < w r := by
    rw [hw r]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k r)
  have ins (r : Fin n) : s.x r-1/2 < q r ∧ q r < s.x r+1/2 :=
    interior _ _ _ _ _ (fun k => nn k r) (fun k d => (edge k r d).2.2) (hw r) (hq r)
  have stop := stopped s f p w q valid nn edge hw hq floor wt mom i opt b hb right zero j path diff
  have input : ∃ k, f k j ≠ 0 ∧ p k j = s.x j+1/2 := by
    rcases stop.resolve_left clear with h|⟨k,nz,eq⟩
    · exact h
    obtain ⟨d,_,_,paid,only⟩ := pinned
    rw [only k nz,paid] at eq
    exact ((ins j).2.ne eq).elim
  obtain ⟨k,nz,tip⟩ := input
  obtain ⟨y,t,_⟩ := edge k j nz
  have hi := (valid.1 j).1
  have big : 1 < s.layer k := by omega
  have only (d : Fin n) (f' : f k d ≠ 0) : d = j := by
    by_contra ne
    obtain ⟨l,r,g⟩ := edge k d f'
    have ly : s.layer d = s.layer j := by omega
    have away := valid.2 d j ne ly
    rw [abs_of_nonpos (sub_nonpos.mpr (last d ly))] at away
    exact clear ⟨d,ly,by linarith [t.2,r.1,g.2]⟩
  have off (d : Fin n) (ne : d ≠ j) : f k d = 0 := by
    by_contra h
    exact ne (only d h)
  have fk : f k j = w k := by
    rw [← wt k big,sum_eq_single_of_mem j (mem_univ _) (fun d _ => off d)]
  have pk : p k j = q k := by
    apply mul_left_cancel₀ (pos k).ne'
    rw [← mom k big,sum_eq_single_of_mem j (mem_univ _) (fun d _ ne => by
      rw [off d ne,zero_mul]),fk]
  have up : s.x j < s.x k := by linarith [(ins k).2]
  refine ⟨k,y,up,?_,pk.symm.trans tip,fk,pk,only,nz,?_,?_⟩
  · intro r ly
    obtain ⟨d,h,ge⟩ := (bracket (f r) (p r) (pos r) (nn r)
      (wt r (by omega)) (mom r (by omega))).2
    obtain ⟨l,_,g⟩ := edge r d h
    have lim := last d (by omega)
    by_contra! right'
    have gap := valid.2 r k (by rintro rfl; exact lt_irrefl _ right') ly
    rw [abs_of_nonneg (sub_nonneg.mpr right'.le)] at gap
    linarith [(ins r).1,g.2]
  · rw [pk]
    exact (ins k).1
  linarith

/-! ## Compare the loads on the right boundary and force a touching pair -/

open OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b62f2ff60cc4f2309795f1b9526f97677a15fd0/proofs/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H1.lean#L40-L43 (via LTS Wiki)
lemma w_ge_one {N : ℕ} {f : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k) (hw : ∀ j, w j = 1 + ∑ k, f k j) (j : Fin N) : 1 ≤ w j := by
  rw [hw j]; exact le_add_of_nonneg_right (sum_nonneg fun k _ => nn k j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b62f2ff60cc4f2309795f1b9526f97677a15fd0/proofs/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H1.lean#L152-L225 (via LTS Wiki)
lemma sum_layer_w {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (valid : IsValidPlacement s)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ univ.filter (fun j => s.layer j = k), w j =
      ((univ.filter (fun j => k ≤ s.layer j)).card : ℝ) := by
  -- Downward induction on `d = N + 1 - k`
  suffices h : ∀ d k, 1 ≤ k → N + 1 - k = d →
      ∑ j ∈ univ.filter (fun j => s.layer j = k), w j =
        ((univ.filter (fun j => k ≤ s.layer j)).card : ℝ) from h (N + 1 - k) k hk rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hgt : N < k := by omega
    have hemp1 : univ.filter (fun j : Fin N => s.layer j = k) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := (valid.1 j).2; omega
    have hemp2 : univ.filter (fun j : Fin N => k ≤ s.layer j) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := (valid.1 j).2; omega
    simp [hemp1, hemp2]
  | succ d ih =>
    intro k hk hd
    have hstep := ih (k + 1) (by omega) (by omega)
    have hsplit_card :
        (univ.filter (fun j : Fin N => k ≤ s.layer j)).card =
        (univ.filter (fun j : Fin N => s.layer j = k)).card +
        (univ.filter (fun j : Fin N => k + 1 ≤ s.layer j)).card := by
      have hunion :
          univ.filter (fun j : Fin N => k ≤ s.layer j) =
          univ.filter (fun j : Fin N => s.layer j = k) ∪
          univ.filter (fun j : Fin N => k + 1 ≤ s.layer j) := by
        ext j; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
      have hdisj : Disjoint (univ.filter (fun j : Fin N => s.layer j = k))
          (univ.filter (fun j : Fin N => k + 1 ≤ s.layer j)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [hsplit_card, Nat.cast_add, ← hstep]
    have hsum_w :
        ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), w j =
        ((univ.filter (fun j : Fin N => s.layer j = k)).card : ℝ) +
        ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), ∑ u, f u j := by
      conv_lhs =>
        arg 2; ext j; rw [hw j]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_w]
    congr 1
    rw [Finset.sum_comm]
    have hfilter :
        ∑ u : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), f u j =
        ∑ u ∈ univ.filter (fun u : Fin N => s.layer u = k + 1),
          ∑ j ∈ univ.filter (fun j : Fin N => s.layer j = k), f u j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro u _ hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      by_contra hne
      have := (edge u j hne).1; omega
    rw [hfilter]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [← wt u (by omega)]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j _ hj
    simp only [mem_filter, mem_univ, true_and] at hj
    by_contra hne
    have := (edge u j hne).1; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b62f2ff60cc4f2309795f1b9526f97677a15fd0/proofs/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H1.lean#L8368-L8383 (via LTS Wiki)
lemma layer_nonempty_below {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w : Fin N → ℝ}
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j - 1 / 2) (s.x j + 1 / 2) ∧
      p j k ∈ Set.Icc (s.x k - 1 / 2) (s.x k + 1 / 2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    {u : Fin N} {m : ℕ} (hm1 : 1 ≤ m) (hmu : m ≤ s.layer u) :
    (univ.filter fun j : Fin N => s.layer j = m).Nonempty := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmu
  induction d generalizing u with
  | zero => exact ⟨u, mem_filter.mpr ⟨mem_univ u, by omega⟩⟩
  | succ d ih =>
    obtain ⟨b, hfb, _⟩ := support (w_ge_one nn hw) wt (by omega : 1 < s.layer u)
    have hb : s.layer u = s.layer b + 1 := (edge u b hfb).1
    exact ih (u := b) (by omega) (by omega)

lemma east_order (s : Stack n) (valid : IsValidPlacement s)
    (k : ℕ) (a b : Fin n) (ha : s.layer a = k) (hb : s.layer b = k)
    (A : ∀ j, s.layer j = k → s.x j ≤ s.x a)
    (B : ∀ j, s.layer j = k → s.x j ≤ s.x b) : a = b := by
  by_contra ne
  have gap := valid.2 a b ne (ha.trans hb.symm)
  rw [le_antisymm (B a ha) (A b hb),sub_self,abs_zero] at gap
  norm_num at gap

lemma row_load (s : Stack n) (f p : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (i : Fin n) :
    w i + ((univ.filter fun k => s.layer k = s.layer i).card : ℝ) - 1 ≤
      ((univ.filter fun k => s.layer i ≤ s.layer k).card : ℝ) := by
  let R := univ.filter fun k => s.layer k = s.layer i
  have h : i ∈ R := mem_filter.mpr ⟨mem_univ i,rfl⟩
  rw [← sum_layer_w valid edge hw wt _ (valid.1 i).1,← sum_erase_add _ _ h]
  have le : ((R.erase i).card : ℝ) ≤ ∑ j ∈ R.erase i, w j := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := R.erase i) (f := fun _ => (1:ℝ)) (g := w)
        (fun j _ => w_ge_one nn hw j))
  have e : (R.card : ℝ) = (R.erase i).card + (1:ℝ) := by
    exact_mod_cast (card_erase_add_one h).symm
  change w i + (R.card:ℝ) - 1 ≤ _ + w i
  linarith

lemma east_rows (s : Stack n) (f p : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (i : Fin n) :
    ∃ t : ℕ → Fin n, ∀ k, 1 ≤ k → k ≤ s.layer i →
      s.layer (t k) = k ∧ ∀ j, s.layer j = k → s.x j ≤ s.x (t k) := by
  classical
  have atLevel (k : ℕ) : ∃ j, 1 ≤ k → k ≤ s.layer i →
      s.layer j = k ∧ ∀ r, s.layer r = k → s.x r ≤ s.x j := by
    by_cases cond : 1 ≤ k ∧ k ≤ s.layer i
    · obtain ⟨j,h,up⟩ := exists_max_image _ s.x
        (layer_nonempty_below nn edge hw wt cond.1 cond.2)
      exact ⟨j,fun _ _ => ⟨(mem_filter.mp h).2,
        fun r e => up r (mem_filter.mpr ⟨mem_univ r,e⟩)⟩⟩
    exact ⟨i,fun h e => (cond ⟨h,e⟩).elim⟩
  exact Classical.axiomOfChoice atLevel

lemma first_toll (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0)
    (many : 2 ≤ (univ.filter (fun j => s.layer j = 1)).card)
    (a : Fin n) (la : s.layer a = 2) (strict : s.x b < s.x a) :
    w a ≤ (n:ℝ)-1 ∧ q a ≤ 1 - (w a+1/2)/((n:ℝ)-1) := by
  have fee := row_load s f p w valid nn edge hw wt b
  rw [hb,show univ.filter (fun j => 1 ≤ s.layer j) = univ by ext j; simp [(valid.1 j).1],
      card_univ,Fintype.card_fin] at fee
  have two : (2:ℝ) ≤ (univ.filter (fun j => s.layer j = 1)).card := by exact_mod_cast many
  have bound : w b ≤ (n:ℝ)-1 := by linarith
  obtain ⟨le,drop⟩ := transfer valid nn edge hw hq wt mom (show s.layer a = s.layer b + 1 by omega)
    (fun j nz => right j (by have := (edge a j nz).1; omega))
  have d : w a ≤ w b := by linarith [drop strict]
  rw [min_eq_left d,zero,zero_add] at le
  have discount := div_le_div_of_nonneg_left (show 0 ≤ w a+1/2 by linarith [w_ge_one nn hw a])
    (show 0 < w b from zero_lt_one.trans_le (w_ge_one nn hw b)) bound
  exact ⟨d.trans bound,le.trans (sub_le_sub_left discount _)⟩

/-- The uppermost half-length requires a charge of at least 1/(2w)
from the marked block's own weight. -/
lemma own_cost (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (i : Fin n) :
    s.x i + 1/2 ≤ q i + 1 - (1/2)/w i := by
  have pos : 0 < w i := zero_lt_one.trans_le (w_ge_one nn hw i)
  have sum : (∑ k, f k i) * (s.x i-1/2) ≤ ∑ k, f k i * p k i := by
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    by_cases h : f k i = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (edge k i h).2.2.1 (nn k i)
  have cmp : (1/2)/w i ≤ q i - (s.x i-1/2) := by
    rw [div_le_iff₀ pos,mul_comm, mul_sub,hq,hw]
    linarith
  linarith

/- A trace through the rightmost blocks below the mark has to
experience a load increase larger than half a block. The comparison
does not require the mark to maximize reach over the other layers. -/
set_option maxHeartbeats 900000 in
lemma reset (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0)
    (many : 2 ≤ (univ.filter (fun j => s.layer j = 1)).card)
    (a : Fin n) (la : s.layer a = 2) (strict : s.x b < s.x a)
    (east : ∀ k, s.layer k = 2 → s.x k ≤ s.x a)
    (i : Fin n) (hi : 2 ≤ s.layer i) (big : 12 ≤ n)
    (bank :
    ∀ (n : ℕ) (hn : 0 < n) (h : ℕ) (U Y : ℕ → ℝ),
      12 ≤ n → 2 ≤ h → U 1 = n-1 → Y 1 = 0 →
      (∀ k, 1 ≤ k → k ≤ h → 1 ≤ U k) →
      (∀ k, 1 ≤ k → k < h → U (k+1) ≤ U k + 1/2) →
      (∀ k, 1 ≤ k → k < h → Y (k+1) ≤ Y k + 1 - (min (U (k+1)) (U k) + 1/2)/U k) →
      ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧
        Y h + 1 - (1/2)/U h ≤ overhang hn t) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    ∃ u v : Fin n, 2 < s.layer u ∧ s.layer u < s.layer i ∧
      s.layer u = s.layer v + 1 ∧
      (∀ k, s.layer k = s.layer u → s.x k ≤ s.x u) ∧
      (∀ k, s.layer k = s.layer v → s.x k ≤ s.x v) ∧
      w v + 1/2 < w u := by
  intro B C credit no
  obtain ⟨r,hr⟩ := east_rows s f p w nn edge hw wt i
  let S := (Icc 2 (s.layer i)).filter (fun k => s.x i ≤ s.x (r k))
  have incl : s.layer i ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,(hr _ (by omega) le_rfl).2 i rfl⟩
  obtain ⟨h,hh,earliest⟩ := exists_min_image S id ⟨_,incl⟩
  obtain ⟨range,far⟩ := mem_filter.mp hh
  obtain ⟨lo,up⟩ := mem_Icc.mp range
  have one := w_ge_one nn hw
  have rows (k : ℕ) (l : 2 ≤ k) (e : k ≤ h) :
      s.layer (r k) = k ∧ ∀ j, s.layer j = k → s.x j ≤ s.x (r k) := hr k (by omega) (e.trans up)
  have r2 := rows 2 le_rfl lo
  have start := first_toll s f p w q valid nn edge hw hq wt mom b hb right zero many a la strict
  have ra := east_order s valid 2 _ a r2.1 la r2.2 east
  let U (k : ℕ) := if k = 1 then (n:ℝ)-1 else w (r k)
  let Y (k : ℕ) := if k = 1 then 0 else q (r k)
  have pos (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ h) : 1 ≤ U k := by
    unfold U
    split
    · have : (12:ℝ) ≤ n := by exact_mod_cast big
      linarith
    exact one _
  have adv (k : ℕ) (l : 2 ≤ k) (e : k < h) :
      q (r (k+1)) ≤ q (r k)+1 - (min (w (r (k+1))) (w (r k))+1/2)/w (r k) ∧
      (s.x (r k) < s.x (r (k+1)) → 1 + w (r (k+1)) ≤ w (r k)) := by
    obtain ⟨l1,right'⟩ := rows k l e.le
    have l2 := (rows (k+1) (by omega) e).1
    exact transfer valid nn edge hw hq wt mom (by omega)
      (fun j nz => right' j (by have := (edge _ _ nz).1; omega))
  have step (k : ℕ) (l : 1 ≤ k) (e : k < h) :
      Y (k+1) ≤ Y k + 1 - (min (U (k+1)) (U k)+1/2)/U k := by
    by_cases eq : k = 1
    · subst k
      simpa [U,Y,ra,min_eq_left start.1] using start.2
    simp only [Y,U,if_neg eq,if_neg (by omega : k+1 ≠ 1)]
    exact (adv k (by omega) e).1
  by_contra bad
  have slow (k : ℕ) (l : 1 ≤ k) (e : k < h) : U (k+1) ≤ U k + 1/2 := by
    by_cases eq : k = 1
    · subst k
      simp only [U,show (1:ℕ)+1 = 2 from rfl,if_pos rfl,if_neg (by decide : (2:ℕ) ≠ 1),ra]
      linarith [start.1]
    simp only [U,if_neg eq,if_neg (by omega : k+1 ≠ 1)]
    obtain ⟨l1,a1⟩ := rows k (by omega) e.le
    obtain ⟨l2,a2⟩ := rows (k+1) (by omega) e
    by_cases stop : k+1 = h
    · have low : s.x (r k) < s.x (r (k+1)) := by
        rw [stop]
        refine lt_of_lt_of_le ?_ far
        by_contra! v
        have g : h ≤ k := earliest k (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,v⟩)
        omega
      linarith [(adv k (by omega) e).2 low]
    exact le_of_not_gt fun g => bad ⟨r (k+1),r k,by omega,by omega,by omega,
      fun j l => a2 j (l.trans l2),fun j l => a1 j (l.trans l1),g⟩
  have hn : 0 < n := by omega
  obtain ⟨t,ok,⟨u,_,uniq⟩,score⟩ := bank n hn h U Y big lo (if_pos rfl) (if_pos rfl) pos slow step
  have oneBase : (univ.filter (fun j => t.layer j = 1)).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact (uniq j (mem_filter.mp hj).2).trans (uniq k (mem_filter.mp hk).2).symm
  have smaller : (univ.filter (fun j => t.layer j = 1)).card < B :=
    lt_of_le_of_lt oneBase many
  have lose := no n hn t 0 ok (Or.inr ⟨rfl,smaller⟩) (Or.inl (sub_self _).symm)
  simp only [U,Y,if_neg (by omega : h ≠ 1)] at score
  linarith [own_cost s f p w q nn edge hw hq (r h)]

/- Before the first upward jump of the eastern loads there must
already have been a pair of touching blocks in the east. The whole
prefix from row two to this first pair carries unsplit end loads. -/
set_option maxHeartbeats 870000 in
lemma latch (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i : Fin n)
    (opt : ∀ t : Stack n, t.layer = s.layer → IsBalanced t → t.x i ≤ s.x i)
    (b : Fin n) (hb : s.layer b = 1)
    (right : ∀ j, s.layer j = 1 → s.x j ≤ s.x b)
    (zero : q b = 0)
    (a : Fin n) (la : s.layer a = 2) (qa : q a = s.x b + 1/2)
    (fa : f a b = w a) (pa : p a b = q a)
    (sole : ∀ k, f a k ≠ 0 → k = b)
    (last : ∀ k, s.layer k = 2 → s.x k ≤ s.x a)
    (jump :
    ∃ u v : Fin n, 2 < s.layer u ∧ s.layer u < s.layer i ∧
      s.layer u = s.layer v + 1 ∧
      (∀ k, s.layer k = s.layer u → s.x k ≤ s.x u) ∧
      (∀ k, s.layer k = s.layer v → s.x k ≤ s.x v) ∧
      w v + 1/2 < w u) :
    let route (b a : Fin n) := f a b ≠ 0 ∧ s.x a-1/2 < p a b ∧ s.x b-1/2 < p a b
    let east (j : Fin n) := ∀ k, s.layer k = s.layer j → s.x k ≤ s.x j
    let endLoad (j : Fin n) := ∃ d, q j = s.x d + 1/2 ∧ f j d = w j ∧
      p j d = q j ∧ (∀ k, f j k ≠ 0 → k = d)
    let touch (j : Fin n) := ∃ k, s.layer k = s.layer j ∧ s.x k+1 = s.x j
    ∃ u v, 2 < s.layer u ∧ s.layer u < s.layer i ∧
      s.layer u = s.layer v + 1 ∧ east u ∧ east v ∧ w v + 1/2 < w u ∧
    ∃ j, 2 ≤ s.layer j ∧ s.layer j ≤ s.layer v ∧ east j ∧ endLoad j ∧
      Relation.ReflTransGen route b j ∧ touch j ∧
      ∀ k, 2 ≤ s.layer k → s.layer k < s.layer j → east k →
        endLoad k ∧ Relation.ReflTransGen route b k ∧ ¬touch k := by
  intro route east endLoad touch
  obtain ⟨u,v,hi,low,y,eu,ev,gain⟩ := jump
  refine ⟨u,v,hi,low,y,eu,ev,gain,?_⟩
  have A : east a := fun k e => last k (e.trans la)
  have pin : endLoad a := ⟨b,qa,fa,pa,sole⟩
  have start : Relation.ReflTransGen route b a := by
    have ins := (interior _ _ _ _ _ (fun j => nn j a) (fun j d => (edge _ _ d).2.2)
      (hw a) (hq a)).1
    exact Relation.ReflTransGen.single ⟨fa.trans_ne
      (zero_lt_one.trans_le (w_ge_one nn hw a)).ne',by linarith,by linarith⟩
  have step := climb s f p w q valid nn edge hw hq floor wt mom i opt b hb right zero
  let S := univ.filter (fun j => 2 ≤ s.layer j ∧ s.layer j ≤ s.layer v ∧ east j ∧ touch j)
  have full (l : ℕ) (lo : 2 ≤ l) (up : l ≤ s.layer v)
      (free : ∀ j ∈ S, l ≤ s.layer j) :
      ∀ j, s.layer j = l → east j → endLoad j ∧ Relation.ReflTransGen route b j := by
    induction l, lo using Nat.le_induction with
    | base =>
      intro j lj ej
      have eq := east_order s valid 2 j a lj la (fun k h => ej k (h.trans lj.symm)) last
      subst j
      exact ⟨pin,start⟩
    | succ l lo ih =>
      intro j lj ej
      obtain ⟨r,hr⟩ := east_rows s f p w nn edge hw wt i
      obtain ⟨rl,right'⟩ := hr l (by omega) (by omega)
      have er : east (r l) := fun k h => right' k (h.trans rl)
      obtain ⟨pin',path⟩ := ih (by omega) (fun z h => by have := free z h; omega) _ rl er
      have diff : r l ≠ i := by intro eq; rw [eq] at rl; omega
      have clear : ¬touch (r l) := by
        intro t
        have g := free (r l) (mem_filter.mpr ⟨mem_univ _,by omega,by omega,er,t⟩)
        omega
      obtain ⟨k,lk,_,ek,qk,fk,pk,only,edge'⟩ := step _ path er pin' diff clear
      have eq := east_order s valid (s.layer j) j k rfl (by omega)
        ej (fun d h => ek d (h.trans (by omega)))
      subst j
      exact ⟨⟨r l,qk,fk,pk,only⟩,path.tail edge'⟩
  have ne : S.Nonempty := by
    by_contra empty
    obtain ⟨pv,path⟩ := full (s.layer v) (by omega) le_rfl (fun k h => (empty ⟨k,h⟩).elim)
      v rfl ev
    have diff : v ≠ i := by intro eq; subst v; omega
    have clear : ¬touch v := fun t => empty ⟨v,mem_filter.mpr ⟨mem_univ _,by omega,le_rfl,ev,t⟩⟩
    obtain ⟨k,lk,_,ek,_,fk,_,_,_⟩ := step _ path ev pv diff clear
    have eq := east_order s valid (s.layer u) u k rfl (by omega)
      eu (fun d h => ek d (h.trans (by omega)))
    have bound : f k v ≤ ∑ d, f d v := single_le_sum (f := fun d => f d v)
      (fun d _ => nn d v) (mem_univ k)
    rw [eq] at gain
    rw [hw v] at gain
    linarith
  obtain ⟨j,hj,first⟩ := exists_min_image _ s.layer ne
  obtain ⟨lo,up,ej,tj⟩ := (mem_filter.mp hj).2
  obtain ⟨pj,path⟩ := full _ lo up first j rfl ej
  refine ⟨j,lo,up,ej,pj,path,tj,?_⟩
  intro k kl kj ek
  obtain ⟨p',g⟩ := full _ kl (kj.le.trans up) (fun z h => kj.le.trans (first z h)) k rfl ek
  exact ⟨p',g,fun t => kj.not_ge (first k (mem_filter.mpr
    ⟨mem_univ _,kl,kj.le.trans up,ek,t⟩))⟩

/-! ## Simultaneous tests available in each geometric case -/

lemma cut_tests (s : Stack n) (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ)
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j)
    (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (i b : Fin n) (hb : s.layer b = 1) :
    let B := (univ.filter (fun j => s.layer j = 1)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2 : ℝ) / ((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) :=
      d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
    let cost (A : Finset (Fin n)) (X w q : Fin n → ℝ) (a : Fin n) :=
      let l := fun j => X j - 1/2
      let z := q a - 1
      let H := A ×ˢ (univ : Finset Bool)
      let u (e : Fin n × Bool) := if e.2 then q e.1 else l e.1
      let v (e : Fin n × Bool) := if e.2 then l e.1+2 else q e.1+1
      let K := (H.powerset.filter (fun T => ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
        v j < u k ∨ v k < u j)).sup Finset.card
      let E (i : Fin n) := if z ≤ q i then w i else
        if l i+1 < z then 0 else w i*(q i-l i)/(z-l i)
      let P := (z + 1/2 + ∑ i ∈ A, E i * max (q i) z) / (1 + ∑ i ∈ A, E i)
      (K,P)
    (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) →
    ∀ (k : ℕ) (V : Finset (Fin n)), i ∈ V → (∀ j ∈ V, k < s.layer j) →
    (∀ j d, k < s.layer d → f j d ≠ 0 → (j ∈ V ↔ d ∈ V)) →
    let J := V.filter (fun j => s.layer j = k+1)
    (V.card < n → ∀ d, credit V.card d → ∃ j ∈ J, d < q j) ∧
    (0 < k → ∀ e ∈ J, (∀ j ∈ J, q j ≤ q e) →
      let r := (cost J s.x w q e).1
      let t := (cost J s.x w q e).2
      0 < r ∧ r ≤ J.card ∧ r ≤ (univ.filter (fun j => s.layer j = k)).card ∧
      V.card+r ≤ n ∧ (V.card+r = n → k = 1 ∧ r = B) ∧
      (V.card+r < n → ∀ d, credit (V.card+r) d → d < t)) := by
  intro B C credit cost no k V live high closed J
  constructor
  · intro size d cd
    obtain ⟨j,hj,e,g⟩ := pressure s f p w q valid nn edge hw hq wt mom i no k V
      live high closed size d cd
    exact ⟨j,mem_filter.mpr ⟨hj,e⟩,g⟩
  intro kp e he last r t
  obtain ⟨p,l,le,_,size,eq,cmp⟩ := barriers s f p w q valid nn edge hw hq wt mom i ⟨b,hb⟩
    no k V live high closed kp e (mem_filter.mp he).1 (mem_filter.mp he).2
    (fun j h u => last _ (mem_filter.mpr ⟨h,u⟩))
  exact ⟨p,l,le,size,eq,cmp⟩

end Overhang

/-- A scalar comparison for chains whose loads have no upward jump
of more than half a block. No stack or contact data are assumed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (h : ℕ) (U Y : ℕ → ℝ),
    12 ≤ n → 2 ≤ h → U 1 = n-1 → Y 1 = 0 →
    (∀ k, 1 ≤ k → k ≤ h → 1 ≤ U k) →
    (∀ k, 1 ≤ k → k < h → U (k+1) ≤ U k + 1/2) →
    (∀ k, 1 ≤ k → k < h → Y (k+1) ≤ Y k + 1 - (min (U (k+1)) (U k) + 1/2)/U k) →
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧
      Y h + 1 - (1/2)/U h ≤ overhang hn t

/-- Isolated rightmost base. Of the terminals in row two only a
can load b, and the upper contact graph must be connected. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s : Stack n) (i a b c : Fin n)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ),
    let X := s.x
    let L := s.layer
    let R k := (univ.filter (fun j => L j=k)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2:ℝ)/((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) := d=C n-C m ∨
      ((247≤m ∨ 495≤n) ∧ d=(n-(m:ℝ)-3/2)/((n:ℝ)-1))
    let E j := Set.Icc (X j-1/2) (X j+1/2)
    let east j := ∀ k, L k=L j → X k≤X j
    32≤n → 10≤L i → 2≤R 1 → R 1≤R 2 → 2≤R 3 → IsValidPlacement s →
    (70≤n → Real.log n-39/50<X i+1/2) →
    13857/5000+(C n-C 32)<X i+1/2 →
    (∀ d m : ℕ, 3+d*(d+1)*(2*d+1)=3*m → m≤n → (d:ℝ)/2+(C n-C m)<X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → t.x i≤X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → X i≤t.x i →
      ∑ j, Real.exp (t.x j) ≤ ∑ j, Real.exp (X j)) →
    (∀ j k, 0≤f j k) → (∀ j k, f j k≠0 → L j=L k+1 ∧ p j k∈E j ∧ p j k∈E k) →
    (∀ j, w j=1+∑ k, f k j) → (∀ j, w j*q j=X j+∑ k, f k j*p k j) →
    (∀ j, L j=1 → q j≤0) → (∀ j, 1<L j → ∑ k, f j k=w j) →
    (∀ j, 1<L j → ∑ k, f j k*p j k=w j*q j) →
    L b=1 → east b → L a=2 → east a → L c=2 → c≠a →
    (∀ j, L j=2 → j≠a → X j≤X c) →
    X b<X a → q a=X b+1/2 → q b=0 → f a b=w a → w b=1+w a+f c b →
    (∃ u v j k, L u<L i ∧ L u=L v+1 ∧ east u ∧ east v ∧ w v+1/2<w u ∧
      2≤L j ∧ L j≤L v ∧ east j ∧ L k=L j ∧ X k+1=X j) →
    (∀ V : Finset (Fin n), i∈V → (∀ j∈V, 1<L j) →
      (∀ j k, 1<L k → f j k≠0 → (j∈V ↔ k∈V)) →
      a∈V ∧ (V≠univ.filter (fun j => 1<L j) → c∉V ∧ 0<f c b ∧ q c<0 ∧
        ∀ d, 0≤d → credit (V.card+R 1) d → d*(1+w a)< -f c b*p c b)) →
    (X c+1/2<q a-1 ∧ f c b=0 ∧ (R 1:ℝ)*(1+w a)<n) →
    ∀ r : ℝ, r<X i →
    ∃ (m : ℕ) (h : 0<m) (t : Stack m) (d : ℝ), IsBalanced t ∧
      (m<n ∨ (m=n ∧ (univ.filter (fun j => t.layer j=1)).card<R 1)) ∧
      credit m d ∧ r+1/2<overhang h t+d

/-- The second terminal c is split between b and western supports.
It transmits positive load at the seam and at its own left endpoint. -/
def H3 : Prop :=
  ∀ (n : ℕ) (s : Stack n) (i a b c : Fin n)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ),
    let X := s.x
    let L := s.layer
    let R k := (univ.filter (fun j => L j=k)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2:ℝ)/((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) := d=C n-C m ∨
      ((247≤m ∨ 495≤n) ∧ d=(n-(m:ℝ)-3/2)/((n:ℝ)-1))
    let E j := Set.Icc (X j-1/2) (X j+1/2)
    let east j := ∀ k, L k=L j → X k≤X j
    32≤n → 10≤L i → 2≤R 1 → R 1≤R 2 → 2≤R 3 → IsValidPlacement s →
    (70≤n → Real.log n-39/50<X i+1/2) →
    13857/5000+(C n-C 32)<X i+1/2 →
    (∀ d m : ℕ, 3+d*(d+1)*(2*d+1)=3*m → m≤n → (d:ℝ)/2+(C n-C m)<X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → t.x i≤X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → X i≤t.x i →
      ∑ j, Real.exp (t.x j) ≤ ∑ j, Real.exp (X j)) →
    (∀ j k, 0≤f j k) → (∀ j k, f j k≠0 → L j=L k+1 ∧ p j k∈E j ∧ p j k∈E k) →
    (∀ j, w j=1+∑ k, f k j) → (∀ j, w j*q j=X j+∑ k, f k j*p k j) →
    (∀ j, L j=1 → q j≤0) → (∀ j, 1<L j → ∑ k, f j k=w j) →
    (∀ j, 1<L j → ∑ k, f j k*p j k=w j*q j) →
    L b=1 → east b → L a=2 → east a → L c=2 → c≠a →
    (∀ j, L j=2 → j≠a → X j≤X c) →
    X b<X a → q a=X b+1/2 → q b=0 → f a b=w a → w b=1+w a+f c b →
    (∃ u v j k, L u<L i ∧ L u=L v+1 ∧ east u ∧ east v ∧ w v+1/2<w u ∧
      2≤L j ∧ L j≤L v ∧ east j ∧ L k=L j ∧ X k+1=X j) →
    (∀ V : Finset (Fin n), i∈V → (∀ j∈V, 1<L j) →
      (∀ j k, 1<L k → f j k≠0 → (j∈V ↔ k∈V)) →
      a∈V ∧ (V≠univ.filter (fun j => 1<L j) → c∉V ∧ 0<f c b ∧ q c<0 ∧
        ∀ d, 0≤d → credit (V.card+R 1) d → d*(1+w a)< -f c b*p c b)) →
    (0<f c b ∧ f c b<w c ∧ p c b=q a-1 ∧ w b*q a=1/2+f c b) →
    ∀ r : ℝ, r<X i →
    ∃ (m : ℕ) (h : 0<m) (t : Stack m) (d : ℝ), IsBalanced t ∧
      (m<n ∨ (m=n ∧ (univ.filter (fun j => t.layer j=1)).card<R 1)) ∧
      credit m d ∧ r+1/2<overhang h t+d

/-- The second terminal c is carried entirely by b. A minimum
cover of the demands then requires fewer bases than terminals. -/
def H4 : Prop :=
  ∀ (n : ℕ) (s : Stack n) (i a b c : Fin n)
    (f p : Fin n → Fin n → ℝ) (w q : Fin n → ℝ),
    let X := s.x
    let L := s.layer
    let R k := (univ.filter (fun j => L j=k)).card
    let C (m : ℕ) := ∑ j ∈ range m, (1/2:ℝ)/((j:ℝ)+1)
    let credit (m : ℕ) (d : ℝ) := d=C n-C m ∨
      ((247≤m ∨ 495≤n) ∧ d=(n-(m:ℝ)-3/2)/((n:ℝ)-1))
    let E j := Set.Icc (X j-1/2) (X j+1/2)
    let east j := ∀ k, L k=L j → X k≤X j
    32≤n → 10≤L i → 2≤R 1 → R 1≤R 2 → 2≤R 3 → IsValidPlacement s →
    (70≤n → Real.log n-39/50<X i+1/2) →
    13857/5000+(C n-C 32)<X i+1/2 →
    (∀ d m : ℕ, 3+d*(d+1)*(2*d+1)=3*m → m≤n → (d:ℝ)/2+(C n-C m)<X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → t.x i≤X i) →
    (∀ t : Stack n, t.layer=L → IsBalanced t → X i≤t.x i →
      ∑ j, Real.exp (t.x j) ≤ ∑ j, Real.exp (X j)) →
    (∀ j k, 0≤f j k) → (∀ j k, f j k≠0 → L j=L k+1 ∧ p j k∈E j ∧ p j k∈E k) →
    (∀ j, w j=1+∑ k, f k j) → (∀ j, w j*q j=X j+∑ k, f k j*p k j) →
    (∀ j, L j=1 → q j≤0) → (∀ j, 1<L j → ∑ k, f j k=w j) →
    (∀ j, 1<L j → ∑ k, f j k*p j k=w j*q j) →
    L b=1 → east b → L a=2 → east a → L c=2 → c≠a →
    (∀ j, L j=2 → j≠a → X j≤X c) →
    X b<X a → q a=X b+1/2 → q b=0 → f a b=w a → w b=1+w a+f c b →
    (∃ u v j k, L u<L i ∧ L u=L v+1 ∧ east u ∧ east v ∧ w v+1/2<w u ∧
      2≤L j ∧ L j≤L v ∧ east j ∧ L k=L j ∧ X k+1=X j) →
    (∀ V : Finset (Fin n), i∈V → (∀ j∈V, 1<L j) →
      (∀ j k, 1<L k → f j k≠0 → (j∈V ↔ k∈V)) →
      a∈V ∧ (V≠univ.filter (fun j => 1<L j) → c∉V ∧ 0<f c b ∧ q c<0 ∧
        ∀ d, 0≤d → credit (V.card+R 1) d → d*(1+w a)< -f c b*p c b)) →
    (R 1<R 2 ∧ f c b=w c ∧ q a-1≤q c) →
    ∀ r : ℝ, r<X i →
    ∃ (m : ℕ) (h : 0<m) (t : Stack m) (d : ℝ), IsBalanced t ∧
      (m<n ∨ (m=n ∧ (univ.filter (fun j => t.layer j=1)).card<R 1)) ∧
      credit m d ∧ r+1/2<overhang h t+d

open Overhang

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H4 := by
  intro bank isolated split full n r i f₀ p₀ w₀ q₀ X Y A₀ R U C big tall bases count
    valid₀ _ _ nn₀ edge₀ hw₀ hq₀ floor₀ wt₀ mom₀ _ three _ _ _ _ loglow floor32 parabolic _ _ _
  have ok := OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.recover valid₀ nn₀ edge₀ hw₀ hq₀ floor₀ wt₀ mom₀
  obtain ⟨s,ly,balanced,gain,low,opt,fine,extreme'⟩ := extreme r ok i
  let B := (univ.filter (fun j => s.layer j = 1)).card
  let S := univ.filter (fun j => 1 < s.layer j)
  let A := univ.filter (fun j => s.layer j = 2)
  let credit (m : ℕ) (d : ℝ) :=
    d = C n - C m ∨ ((247 ≤ m ∨ 495 ≤ n) ∧ d = (n-(m:ℝ)-3/2)/((n:ℝ)-1))
  have baseEq : B = R 1 := by unfold B; rw [ly]
  have many : 2 ≤ B := bases.trans_eq baseEq.symm
  have more : B ≤ A.card := by rw [baseEq]; unfold A; rw [ly]; exact count
  have hi : 10 ≤ s.layer i := by rw [ly]; exact tall
  have high : 1 < s.layer i := by omega
  have row3 : 2 ≤ (univ.filter (fun j => s.layer j = 3)).card := by
    rw [ly]
    by_contra! h
    obtain ⟨u,v,hu,hv,gt⟩ := three
    have e : u = v := card_le_one.mp (show (univ.filter (fun j => r.layer j = 3)).card ≤ 1
      by omega) u (mem_filter.mpr ⟨mem_univ _,hu⟩) v (mem_filter.mpr ⟨mem_univ _,hv⟩)
    rw [e] at gt
    linarith
  by_contra fail
  have no : (∀ (M : ℕ) (h : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t →
        (M < n ∨ (M = n ∧ (univ.filter (fun j => t.layer j = 1)).card < B)) →
        credit M d → overhang h t + d < s.x i + 1/2) := by
    intro M h t d good small cd
    by_contra! lose
    rw [baseEq] at small
    exact fail ⟨M,h,t,d,good,small,cd,(add_le_add gain le_rfl).trans lose⟩
  obtain ⟨r',lt,bound⟩ := uniform_gap s i no
  obtain ⟨valid,w,v,data⟩ := (balance_test s).mp balanced
  let P (a : Fin n) := univ.filter fun k => s.layer k = s.layer a ∧ s.x k < s.x a
  let K (w v u : Fin n → ℝ) (A B : Finset (Fin n)) :=
    if (∑ k ∈ A, w k) ≤ (∑ l ∈ B, (w l-1)) then ∑ k ∈ A, v k else ∑ l ∈ B, u l
  let D (w v u : Fin n → ℝ) (i j : Fin n) :=
    if s.layer i = s.layer j + 1 then
      K w v u (insert i (P i)) (insert j (P j)) - K w v u (P i) (insert j (P j)) -
        K w v u (insert i (P i)) (P j) + K w v u (P i) (P j)
    else 0
  let f := D w w (fun j => w j-1)
  let m := D w v (fun j => v j-s.x j)
  let p (j k : Fin n) := m j k / f j k
  let q (j : Fin n) := v j / w j
  obtain ⟨nn,hit,hw,tor,fl,wt,rm⟩ := data
  have lev (j k : Fin n) (nz : f j k ≠ 0) : s.layer j = s.layer k+1 := by
    by_contra e
    exact nz (if_neg e)
  obtain ⟨edge,hq,floor,mom⟩ := actual s f m w v nn lev hit hw tor fl rm
  obtain ⟨b,hb,right'⟩ := exists_max_image (univ.filter fun j => s.layer j = 1) s.x
    (card_pos.mp (zero_lt_two.trans_le many))
  have lb := (mem_filter.mp hb).2
  have right (j : Fin n) (h : s.layer j = 1) : s.x j ≤ s.x b :=
    right' j (mem_filter.mpr ⟨mem_univ _,h⟩)
  have two : ∃ j, s.layer j = 2 := by
    obtain ⟨j,h⟩ := card_pos.mp ((zero_lt_two.trans_le many).trans_le more)
    exact ⟨j,(mem_filter.mp h).2⟩
  obtain ⟨a,la,xb,qa,qb,sole,fa,pa,eastA,pos,upper,lower,_,priced,_,_,_,_,gap⟩ :=
    critical s f p w q valid nn edge hw hq floor wt mom i high opt b lb right two no
  have last (j : Fin n) (l : s.layer j = 2) : s.x j ≤ s.x a := by
    by_cases e : j = a
    · rw [e]
    linarith [(eastA j l e).1]
  obtain ⟨c,hc,ca,far,only,ec,pc,bw,tq,miss,part,both⟩ := profile s f p w q valid nn edge
    hw hq wt mom b lb right a la qa qb fa pa eastA upper many more lower priced gap
  have dom := dominance s f p w q valid nn edge hw hq wt mom i b lb right a c la ca qa pa fa
    pos upper (fun j l ja jc => (far j (mem_filter.mpr ⟨mem_univ _,l⟩) ja jc).2) only pc tq no
  have jump := reset s f p w q valid nn edge hw hq wt mom b lb right qb many a la xb last
    i (by omega) (by omega) bank no
  have path := latch s f p w q valid nn edge hw hq floor wt mom i opt b lb right qb a la qa fa
    pa sole last jump
  have atB (j : Fin n) (ly' : s.layer j = s.layer b) : s.x j ≤ s.x b :=
    right j (ly'.trans lb)
  have atA (j : Fin n) (ly' : s.layer j = s.layer a) : s.x j ≤ s.x a :=
    last j (ly'.trans la)
  have lc := (mem_filter.mp hc).2
  have second (j : Fin n) (l : s.layer j = 2) (ne : j ≠ a) : s.x j ≤ s.x c := by
    by_cases e : j = c
    · rw [e]
    linarith [(far j (mem_filter.mpr ⟨mem_univ j,l⟩) ne e).1]
  have log' (h : 70 ≤ n) : Real.log n - 39/50 < s.x i+1/2 :=
    (loglow h).trans_le (add_le_add gain le_rfl)
  have floor' := floor32.trans_le (add_le_add gain le_rfl)
  have para' (d m : ℕ) (e : 3+d*(d+1)*(2*d+1)=3*m) (l : m≤n) :
      (d:ℝ)/2+(C n-C m)<s.x i := (parabolic d m e l).trans_le gain
  let east (j : Fin n) := ∀ k, s.layer k = s.layer j → s.x k ≤ s.x j
  have jam : ∃ u v j k, s.layer u < s.layer i ∧ s.layer u = s.layer v+1 ∧
      east u ∧ east v ∧ w v+1/2 < w u ∧
      2 ≤ s.layer j ∧ s.layer j ≤ s.layer v ∧ east j ∧
      s.layer k = s.layer j ∧ s.x k+1 = s.x j := by
    obtain ⟨u,d,_,l,y,eu,ed,h,j,lo,le,ej,_,_,⟨k,y',t⟩,_⟩ := path
    exact ⟨u,d,j,k,l,y,eu,ed,h,lo,le,ej,y',t⟩
  have deny : ¬ ∃ (M : ℕ) (h : 0<M) (t : Stack M) (d : ℝ), IsBalanced t ∧
      (M<n ∨ (M=n ∧ (univ.filter (fun j => t.layer j=1)).card<B)) ∧
      credit M d ∧ r'+1/2<overhang h t+d := by
    rintro ⟨M,h,t,d,g,e,l,x⟩
    exact x.not_ge (bound M h t d g e l)
  apply deny
  by_cases off : s.x c+1/2 < q a-1
  · obtain ⟨absent,_,light⟩ := miss off
    exact isolated n s i a b c f p w q big hi many more row3 valid log' floor' para'
      opt fine nn edge hw hq floor wt mom lb atB la atA lc ca second xb qa qb fa bw jam dom
      ⟨off,absent,light⟩ r' lt
  by_cases left : q c < q a-1
  · obtain ⟨pos',less,_,root⟩ := part left (le_of_not_gt off)
    have loc := (pc pos'.ne').trans (max_eq_right left.le)
    exact split n s i a b c f p w q big hi many more row3 valid log' floor' para'
      opt fine nn edge hw hq floor wt mom lb atB la atA lc ca second xb qa qb fa bw jam dom
      ⟨pos',less,loc,root⟩ r' lt
  obtain ⟨extra,same,_,_⟩ := both (le_of_not_gt left)
  exact full n s i a b c f p w q big hi many more row3 valid log' floor' para'
      opt fine nn edge hw hq floor wt mom lb atB la atA lc ca second xb qa qb fa bw jam dom
      ⟨extra,same,le_of_not_gt left⟩ r' lt

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1_H4_R1
