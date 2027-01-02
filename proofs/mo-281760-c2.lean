import OMAStatements.S_mo_281760_c2

open OMA.S_mo_281760_c2
noncomputable section
namespace Counterexample

abbrev Z := Multiplicative ℤ

def points : Cells Z Z where
  rank n := if n = 0 then 1 else 0
  bounded := ⟨0, fun _ hn => if_neg (Nat.ne_of_gt hn)⟩
  disk _ _ _ := 1

lemma dim {n : ℕ} (i : Fin (points.rank n)) : n = 0 := by
  by_contra h
  have := i.isLt
  simp [points, h] at this

lemma insideZero (t : Disk 0) : Inside t := by
  intro i
  change 0 < t i
  rw [stdSimplex.eq_one_of_unique (X := Fin 1) t i]
  exact zero_lt_one

lemma cw : IsFreeCW points where
  action _ := continuous_of_discreteTopology
  free g x h := mul_right_cancel (show g * x = 1 * x by rw [one_mul]; exact h)
  proper K hK := by
    have h := isCompact_iff_finite.mp hK
    refine ((h.prod h).image (fun p : Z × Z => p.1 * p.2⁻¹)).subset ?_
    rintro g ⟨x,hx,hgx⟩
    exact ⟨(g * x,x), ⟨hgx,hx⟩, mul_inv_cancel_right g x⟩
  continuous _ _ := continuous_const
  embedding n i := by
    obtain rfl := dim i
    exact Topology.IsEmbedding.of_subsingleton _
  attaching n i t h := by
    obtain rfl := dim i
    exact (h (insideZero t)).elim
  cover x := ⟨0, ⟨0, by decide⟩, x, default, insideZero _, mul_one x⟩
  disjoint n i g t m j h u _ _ he := by
    obtain rfl := dim i
    obtain rfl := dim j
    change g * 1 = h * 1 at he
    exact ⟨rfl, congrArg (Fin.val (n := 1)) (@Subsingleton.elim (Fin 1) inferInstance i j), mul_right_cancel he⟩
  weak S _ := isClosed_discrete S
  locallyFinite x := by
    refine ⟨{x}, isOpen_discrete _, rfl, fun n i => (Set.finite_singleton x).subset ?_⟩
    rintro g ⟨t, ht⟩
    change g * 1 = x at ht
    exact (mul_one g).symm.trans ht

def D : Incidence Z points.rank := fun _ _ _ => 0

lemma cellular : Cellular points D := by
  intro n i
  exact (Nat.succ_ne_zero n (dim i)).elim

def gen : Z := Multiplicative.ofAdd 1

def diff : GR Z := MonoidAlgebra.single gen 1 - MonoidAlgebra.single 1 1

lemma diff_ne : diff ≠ 0 := by
  intro e
  have h := congrArg (fun a : GR Z => a.coeff gen) (sub_eq_zero.mp e)
  have hg : (1 : Z) ≠ gen := by decide
  simp [hg] at h

def a : Co Z points.rank 0 := fun _ => diff

lemma cycle : cob D 0 a = 0 := by
  funext i
  exact (Nat.succ_ne_zero 0 (dim i)).elim

lemma free : FreeSpan D 0 a := by
  have h : Boundary D 0 (fun i => a i - a i * 1) := by
    funext i
    simp
  refine ⟨a, cycle, ⟨1,h⟩, ⟨1,h⟩, ?_⟩
  intro s hs
  have eq : diff * s = 0 := congrFun (show (fun i => a i * s) = 0 from hs) ⟨0, by decide⟩
  exact (mul_eq_zero.mp eq).resolve_left diff_ne

abbrev H : Subgroup Z := ⊤

lemma killed : push H diff = 0 := by
  have h : QuotientGroup.mk' H gen = 1 := (QuotientGroup.eq_one_iff (N := H) gen).mpr (Subgroup.mem_top _)
  unfold diff
  rw [map_sub]
  change MonoidAlgebra.mapDomain (QuotientGroup.mk' H) (MonoidAlgebra.single gen (1 : ℤ)) -
    MonoidAlgebra.mapDomain (QuotientGroup.mk' H) (MonoidAlgebra.single 1 1) = 0
  rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, h, map_one, sub_self]

end Counterexample
open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281760_c2.main) := by
  intro claim
  obtain ⟨b, _, _, ⟨s, hs⟩, inj⟩ := claim Z Z points cw D cellular H 0 a cycle free
  apply one_ne_zero (α := GR (Z ⧸ H))
  apply inj 1
  change (fun i => b i - transfer H a i * s) = 0 at hs
  change (fun i => b i * 1) = 0
  simp only [transfer, a, killed, zero_mul, sub_zero] at hs
  simpa only [mul_one] using hs

end
