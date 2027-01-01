import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
/-!
# Two-neighbourhood sparse halves at ordered density 3/16

Every finite triangle-free graph at ordered density 2m/n² ≤ 3/16 has
an actual floor-half spanning at most n²/50 edges. Isolated vertices,
odd orders and equality are included. Also, density up to 4/21 suffices
if a vertex has degree at least 2n/7. The latter is the independent-set
estimate of Razborov, Lemma 4.1 (arXiv:2104.09406).

For the principal 3/16 result, delete the union of two independently
sampled open neighbourhoods. Write p=2m/n², V for degree variance,
s for the surviving mass, e for its ordered energy and t=2s−1.
Neighbourhoods of adjacent vertices are disjoint, so
E s = (1−p)²+V and E e ≤ p(1−2p)²+(−4+8p+8/7)V.
With a=1149/35840, b=9/70 and K=22/35, these two inequalities
select a pair i,j satisfying e ≤ a+bt−K(d_i+d_j−2p)². If s≥1/2,
the surviving graph is under a calibrated deletion-price potential.
Otherwise the variance correction pays for restoring the missing mass.

The potential and price use 16 rational grid regions. All 168 cap,
partial and whole polynomial cases (247 exact Bernstein leaves) and all
17 affine support-line knot inequalities are checked in Lean's kernel.
Rational pipage rounding gives the actual finite set with no loss.
No unmerged dependency, external certificate oracle or numerical solver
is assumed by this file. The two remaining hypotheses distinguish small
and large maximum degree above the respective ordered density cutoffs.

Thanks: Cui Xinghui, certXiv:2612.00160 Thm 1.2, for the deletion
potential approach and prior 0.184 region; @damred for the independently
selectable price and the earlier 0.18710582 construction, the new
two-centre selection, variance compensation and this formalization.
Finite rounding follows merged work of @bigdegenenergy and @damred
(#260573). This is not a full solution or an optimality claim.
-/

namespace OMA.R_Erdos128_erdos_128_R42

/- # Complementary fillings for two independent shores
An exact deterministic weighted statement, valid for *any* simple graph
and arbitrary nonnegative capacities. The two opposite policies are
averaged with the other's fill fraction. -/
namespace ComplementaryShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V F : Type} [Fintype V] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
private abbrev W (V F:Type):=V→ F
private def total (x:W V F):F:=∑i,x i
private def part (w:W V F)(S:Finset V)(i:V):F:=if i∈S then w i else 0
private def form (G:SimpleGraph V)(x y:W V F):F:=∑i,∑j,if G.Adj i j then x i*y j else 0
private def E (G:SimpleGraph V)(x:W V F):F:=form G x x/2
private def mass (w:W V F)(S:Finset V):F:=∑i∈S,w i
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem partMass (w:W V F)(S:Finset V):total (part w S)=mass w S:=by
  classical
  unfold total part mass;rw[←Finset.sum_filter];simp
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem plus (G:SimpleGraph V)(x y z:W V F):
    form G (fun i=>x i+y i) z=form G x z+form G y z:=by
  unfold form;rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
  rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j <;> simp[a,add_mul]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem scale (G:SimpleGraph V)(p:F)(x y:W V F):
    form G (fun i=>p*x i) y=p*form G x y:=by
  unfold form;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j <;> simp[a,mul_assoc]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem flip (G:SimpleGraph V)(x y:W V F):form G x y=form G y x:=by
  unfold form;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j
  · simp [a,a.symm,mul_comm]
  · have ne:¬G.Adj j i:=fun h=>a h.symm
    simp[a,ne]
theorem nonneg (G:SimpleGraph V){x y:W V F}(hx:∀i,0≤ x i)(hy:∀i,0≤ y i):
    0≤ form G x y:=by
  unfold form;exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>by split_ifs;exact mul_nonneg (hx i) (hy j);rfl))
omit [Fintype V] [IsStrictOrderedRing F] in
theorem partNN (w:W V F)(wn:∀i,0≤ w i)(S:Finset V)(i:V):0≤ part w S i:=by
  classical
  by_cases h:i∈S <;> simp[part,h,wn]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem stableForm (G:SimpleGraph V)(w:W V F)(S:Finset V)
    (st:∀i∈S,∀j∈S,¬G.Adj i j):form G (part w S) (part w S)=0:=by
  classical
  unfold form;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:G.Adj i j
  · by_cases hi:i∈S
    · have hj:j∉S:=fun hj=>st i hi j hj a;simp[part,a,hj]
    · simp[part,a,hi]
  · simp[a]
private def take (w:W V F)(S D:Finset V)(p:F)(i:V):F:=part w S i+p*part w D i
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem takeTotal (w:W V F)(S D:Finset V)(p:F):
    total (take w S D p)=mass w S+p*mass w D:=by
  unfold total take;rw[sum_add_distrib,←mul_sum]
  exact congrArg₂ (·+·) (partMass w S) (congrArg (p*·) (partMass w D))
omit [Fintype V] in
theorem takeBox (w:W V F)(wn:∀i,0≤ w i)(S D:Finset V)(sd:Disjoint S D)(p:F)
    (pp:0≤ p)(pq:p≤1)(i:V):0≤ take w S D p i ∧ take w S D p i≤ w i:=by
  classical
  by_cases si:i∈S
  · have di:i∉D:=Finset.disjoint_left.mp sd si;simp[take,part,si,di,wn]
  · by_cases di:i∈D
    · simpa only[take,part,if_neg si,if_pos di,zero_add] using
        And.intro (mul_nonneg pp (wn i)) (mul_le_of_le_one_left (wn i) pq)
    · simp[take,part,si,di,wn]
theorem takeE (G:SimpleGraph V)(w:W V F)(S D:Finset V)(p:F)
    (st:∀i∈S,∀j∈S,¬G.Adj i j):
    E G (take w S D p)=p*form G (part w S) (part w D)+p^2*E G (part w D):=by
  let x:=part w S
  let y:=part w D
  have xx:form G x x=0:=stableForm G w S st
  change form G (fun i=>x i+p*y i) (fun i=>x i+p*y i)/2=_
  rw[plus,flip G x,plus,scale,flip G y x,xx,zero_add,scale,flip G y,plus,scale]
  change _=p*form G x y+p^2*(form G y y/2)
  ring
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem massPartition (w:W V F)(A B D:Finset V)(ab:Disjoint A B)(ad:Disjoint A D)
    (bd:Disjoint B D)(cover:A∪B∪D=univ):
    mass w A+mass w B+mass w D=total w:=by
  classical
  unfold mass total;rw[←sum_union ab,←sum_union (Finset.disjoint_union_left.mpr ⟨ad,bd⟩),cover]
end
end ComplementaryShore32

/- # Exact two-step neighbourhood loads
Symmetry gives the second moment identity used by neighbourhood deletion. -/
namespace DensityLoad41
open Finset SimpleGraph ComplementaryShore32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def load (G:SimpleGraph V)(w:V→ℚ)(i:V):ℚ:=∑j,if G.Adj i j then w j else 0
private def two (G:SimpleGraph V)(w:V→ℚ)(i:V):ℚ:=load G (fun j=>w j*load G w j) i
theorem nonnegLoad (G:SimpleGraph V)(w:V→ℚ)(wn:∀i,0≤ w i)(i:V):0≤ load G w i:=by
  unfold load
  apply sum_nonneg;intro j _;split_ifs;exact wn j;rfl
theorem neqLoad (G:SimpleGraph V)(w:V→ℚ)(wn:∀i,0≤ w i){i j:V}(ij:G.Adj i j):w j≤ load G w i:=by
  let f:V→ℚ:=fun k=>if G.Adj i k then w k else 0
  have fz (k:V):0≤ f k:=by dsimp only[f];split_ifs;exact wn k;rfl
  have e:=Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun k _=>fz k) (Finset.mem_univ j)
  simpa only[f,if_pos ij,load] using e
theorem formLoad (G:SimpleGraph V)(x y:V→ℚ):form G x y=∑i,x i*load G y i:=by
  unfold load form
  apply sum_congr rfl;intro i _
  rw[mul_sum]
  apply sum_congr rfl;intro j _
  by_cases ij:G.Adj i j <;> simp[ij]
theorem moment (G:SimpleGraph V)(w:V→ℚ):
    (∑i,w i*two G w i)=∑i,w i*(load G w i)^2:=by
  change (∑i,w i*load G (fun j=>w j*load G w j) i)=_
  rw[←formLoad,ComplementaryShore32.flip,formLoad]
  apply sum_congr rfl;intro i _;ring
theorem zeroTwo (G:SimpleGraph V)(w:V→ℚ)(wn:∀i,0≤ w i){i:V}(dz:load G w i=0):two G w i=0:=by
  unfold two load
  apply sum_eq_zero;intro j _
  by_cases adj:G.Adj i j
  · have e:=neqLoad G w wn adj
    have zj:w j=0:=le_antisymm (e.trans_eq dz) (wn j)
    simp[adj,zj]
  · simp[adj]
private def marked (G:SimpleGraph V)(i:V):Finset V:=univ.filter (G.Adj i)
theorem markedSum (G:SimpleGraph V)(w:V→ℚ)(i:V):
    total (part w (marked G i))=load G w i:=by
  rw[partMass];simp only[mass,marked,Finset.sum_filter,load]
theorem markedCross (G:SimpleGraph V)(w:V→ℚ)(i:V):
    form G (part w (marked G i)) w=two G w i:=by
  rw[formLoad];unfold two load
  apply sum_congr rfl;intro j _
  by_cases ij:G.Adj i j <;> simp[part,marked,ij]
end
end DensityLoad41

/- # Exact fractional deletion and strict support descent
The elementary triangle-free neighbourhood lemma follows the earlier
merged sparse-seed implementation. -/
namespace DensityLoad41
open Finset SimpleGraph ComplementaryShore32
open scoped Classical
noncomputable section
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]


variable {V:Type} [Fintype V]
theorem markedStable (G:SimpleGraph V)(tri:G.CliqueFree 3)(i:V):
    ∀j∈marked G i,∀k∈marked G i,¬G.Adj j k:=by
  intro j hj k hk jk
  exact not_adj_of_cliqueFree_three tri (Finset.mem_filter.mp hj).2 jk (Finset.mem_filter.mp hk).2
private def shrink (G:SimpleGraph V)(w:V→ℚ)(i:V)(r:ℚ)(j:V):ℚ:=
  w j+(-r)*part w (marked G i) j
theorem shrinkBox (G:SimpleGraph V)(w:V→ℚ)(wn:∀j,0≤ w j)(i:V){r:ℚ}(rz:0≤ r)(ro:r≤1)(j:V):
    0≤ shrink G w i r j ∧ shrink G w i r j≤ w j:=by
  by_cases a:j∈marked G i
  · simp only[shrink,part,if_pos a]
    constructor
    · nlinarith only[mul_nonneg (sub_nonneg.mpr ro) (wn j)]
    · nlinarith only[mul_nonneg rz (wn j)]
  · simp[shrink,part,a,wn]
theorem shrinkTotal (G:SimpleGraph V)(w:V→ℚ)(i:V)(r:ℚ):
    total (shrink G w i r)=total w-r*load G w i:=by
  unfold total shrink
  rw[sum_add_distrib,←mul_sum]
  change _+(-r)*total (part w (marked G i))=_
  rw[markedSum];ring
theorem shrinkForm (G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(i:V)(r:ℚ):
    form G (shrink G w i r) (shrink G w i r)=form G w w-2*r*two G w i:=by
  let b:=part w (marked G i)
  have st:form G b b=0:=stableForm G w _ (markedStable G tri i)
  have right (u:V→ℚ):form G u (fun j=>w j+(-r)*b j)=form G u w+(-r)*form G u b:=by
    calc _=form G (fun j=>w j+(-r)*b j) u:=ComplementaryShore32.flip G _ _
         _=form G w u+(-r)*form G b u:=by rw[plus,scale]
         _=_:=by rw[ComplementaryShore32.flip G w u,ComplementaryShore32.flip G b u]
  change form G (fun j=>w j+(-r)*b j) (fun j=>w j+(-r)*b j)=_
  rw[plus,scale,right,right,st,ComplementaryShore32.flip G w b]
  dsimp only[b];rw[markedCross];ring
private def supp (w:V→ℚ):Finset V:=univ.filter (fun j=>0< w j)
theorem shrinkSupp (G:SimpleGraph V)(w:V→ℚ)(wn:∀j,0≤ w j)(i:V)(di:0< load G w i):
    (supp (shrink G w i 1)).card<(supp w).card:=by
  have active:∃j,G.Adj i j ∧ 0< w j:=by
    by_contra! h
    have z:load G w i=0:=by
      unfold load
      apply sum_eq_zero;intro j _
      by_cases a:G.Adj i j
      · simp[a,le_antisymm (h j a) (wn j)]
      · simp[a]
    linarith only[di,z]
  obtain ⟨j,ij,jp⟩:=active
  apply Finset.card_lt_card
  have sub:supp (shrink G w i 1)⊆supp w:=by
    intro k hk
    simpa only[supp,mem_filter,mem_univ,true_and] using
      ((Finset.mem_filter.mp hk).2.trans_le (shrinkBox G w wn i (r:=1) (by norm_num) (by norm_num) k).2)
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨j,by simpa[supp] using jp,?_⟩
  have jm:j∈marked G i:=by simp[marked,ij]
  simp[supp,shrink,part,jm]
end
end DensityLoad41

/- # Finite product sampling with rational masses
Expectations are unnormalized sums until a unit-mass hypothesis is used. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def av (w f:V→ℚ):ℚ:=∑i,w i*f i
private def pair (w:V→ℚ)(f:V→ V→ℚ):ℚ:=av w (fun i=>av w (fun j=>f i j))
theorem av_congr(w:V→ℚ){f g:V→ℚ}(h:∀i,f i=g i):av w f=av w g:=congrArg (av w) (funext h)
theorem pair_congr(w:V→ℚ){f g:V→ V→ℚ}(h:∀i j,f i j=g i j):pair w f=pair w g:=by
  apply av_congr;intro i;apply av_congr;exact h i
theorem av_mono{w f g:V→ℚ}(wn:∀i,0≤ w i)(h:∀i,f i≤ g i):av w f≤ av w g:=
  sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (wn i))
theorem pair_mono{w:V→ℚ}{f g:V→ V→ℚ}(wn:∀i,0≤ w i)(h:∀i j,f i j≤ g i j):pair w f≤ pair w g:=
  av_mono wn (fun i=>av_mono wn (h i))
theorem av_const(w:V→ℚ)(c:ℚ):av w (fun _=>c)=c*total w:=by
  unfold av total;rw[←sum_mul,mul_comm]
theorem av_add(w f g:V→ℚ):av w (fun i=>f i+g i)=av w f+av w g:=by
  unfold av;simp only[mul_add,sum_add_distrib]
theorem av_sub(w f g:V→ℚ):av w (fun i=>f i-g i)=av w f-av w g:=by
  unfold av;simp only[mul_sub,sum_sub_distrib]
theorem av_scale(w f:V→ℚ)(c:ℚ):av w (fun i=>c*f i)=c*av w f:=by
  unfold av;rw[mul_sum];apply sum_congr rfl;intro i _;ring
theorem swap(w:V→ℚ)(f:V→ V→ℚ):av w (fun i=>av w (fun j=>f i j))=av w (fun j=>av w (fun i=>f i j)):=by
  unfold av;simp only[mul_sum];rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem pair_swap(w:V→ℚ)(f:V→ V→ℚ):pair w f=pair w (fun j i=>f i j):=swap w f
theorem pair_prod(w f g:V→ℚ):pair w (fun i j=>f i*g j)=av w f*av w g:=by
  unfold pair;simp only[av_scale];calc
    av w (fun i=>f i*av w g)=av w (fun i=>av w g*f i):=av_congr _ (fun i=>mul_comm ..)
    _=av w f*av w g:=by rw[av_scale,mul_comm]
theorem av_pair(w:V→ℚ)(f:V→ V→ V→ℚ):
    av w (fun i=>pair w (fun k l=>f i k l))=pair w (fun k l=>av w (fun i=>f i k l)):=by
  unfold pair
  rw[swap w (fun i k=>av w (fun l=>f i k l))]
  apply av_congr;intro k;exact swap w (fun i l=>f i k l)
theorem pair_pair(w:V→ℚ)(f:V→ V→ V→ V→ℚ):
    pair w (fun i j=>pair w (fun k l=>f i j k l))=pair w (fun k l=>pair w (fun i j=>f i j k l)):=by
  calc _ = av w (fun i=>pair w (fun k l=>av w (fun j=>f i j k l))):=av_congr _ (fun i=>av_pair w (fun j k l=>f i j k l))
       _ = _:=av_pair w (fun i k l=>av w (fun j=>f i j k l))
theorem pair_const(w:V→ℚ)(h:total w=1)(c:ℚ):pair w (fun _ _=>c)=c:=by simp[pair,av_const,h]
theorem pair_add(w:V→ℚ)(f g:V→ V→ℚ):pair w (fun i j=>f i j+g i j)=pair w f+pair w g:=by simp[pair,av_add]
theorem pair_sub(w:V→ℚ)(f g:V→ V→ℚ):pair w (fun i j=>f i j-g i j)=pair w f-pair w g:=by simp[pair,av_sub]
theorem pair_scale(w:V→ℚ)(c:ℚ)(f:V→ V→ℚ):pair w (fun i j=>c*f i j)=c*pair w f:=by simp[pair,av_scale]
theorem pair_fst(w f:V→ℚ)(h:total w=1):pair w (fun i _=>f i)=av w f:=by simp[pair,av_const,h]
theorem pair_snd(w f:V→ℚ)(h:total w=1):pair w (fun _ j=>f j)=av w f:=by simp[pair,av_const,h]
theorem av_exists {w f:V→ℚ}(wn:∀i,0≤ w i)(mass:total w=1){c:ℚ}(h:av w f≤ c):
    ∃i,f i≤ c:=by
  classical
  by_contra! hbad
  have pos:∃i,0< w i:=by
    by_contra! hz
    have e:total w=0:=sum_eq_zero (fun i _=>le_antisymm (hz i) (wn i))
    linarith
  obtain ⟨i,hi⟩:=pos
  have less:av w (fun _=>c)< av w f:=sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_left (le_of_lt (hbad j)) (wn j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hbad i) hi⟩
  rw[av_const,mass,mul_one]at less;linarith
theorem pair_exists {w:V→ℚ}{f:V→ V→ℚ}(wn:∀i,0≤ w i)(mass:total w=1){c:ℚ}(h:pair w f≤ c):
    ∃i j,f i j≤ c:=by
  obtain ⟨i,hi⟩:=av_exists wn mass h
  obtain ⟨j,hj⟩:=av_exists wn mass hi
  exact ⟨i,j,hj⟩
end
end DensityPair42

/- # Two independently sampled antineighbourhoods
On an edge the endpoints' open neighbourhoods are disjoint. The expected
surviving ordered energy is therefore controlled by a cubic in the degree. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def edgeBit(G:SimpleGraph V)(k i:V):ℚ:=if G.Adj k i then 1 else 0
private def anti(G:SimpleGraph V)(k i:V):ℚ:=1-edgeBit G k i
private def rest(G:SimpleGraph V)(w:V→ℚ)(i j k:V):ℚ:=w k*(anti G k i*anti G k j)
omit [Fintype V] in
theorem edgeSym(G:SimpleGraph V)(k l:V):edgeBit G k l=edgeBit G l k:=by
  by_cases e:G.Adj k l
  · simp[edgeBit,e,e.symm]
  · have ne:¬G.Adj l k:=fun h=>e h.symm;simp[edgeBit,e,ne]
omit [Fintype V] in
theorem edgeNN(G:SimpleGraph V)(k l:V):0≤ edgeBit G k l:=by unfold edgeBit;split <;> norm_num
theorem av_bit(G:SimpleGraph V)(w:V→ℚ)(k:V):av w (edgeBit G k)=load G w k:=by
  unfold av edgeBit load;apply sum_congr rfl;intro i _;by_cases e:G.Adj k i <;> simp[e]
theorem av_anti(G:SimpleGraph V)(w:V→ℚ)(mass:total w=1)(k:V):av w (anti G k)=1-load G w k:=by
  change av w (fun i=>1-edgeBit G k i)=_;rw[av_sub,av_const,mass,av_bit];ring
theorem av_common(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(mass:total w=1){k l:V}(kl:G.Adj k l):
    av w (fun i=>anti G k i*anti G l i)=1-load G w k-load G w l:=by
  calc _ = av w (fun i=>1-edgeBit G k i-edgeBit G l i):=by
              apply av_congr;intro i
              by_cases ik:G.Adj k i <;> by_cases il:G.Adj l i
              · exact (not_adj_of_cliqueFree_three tri kl il ik).elim
              all_goals simp[anti,edgeBit,ik,il]
       _ = _:=by rw[av_sub,av_sub,av_const,mass,av_bit,av_bit];ring
omit [Fintype V] in
theorem boxRest(G:SimpleGraph V)(w:V→ℚ)(wn:∀k,0≤ w k)(i j k:V):
    0≤ rest G w i j k ∧ rest G w i j k≤ w k:=by
  by_cases ik:G.Adj k i <;> by_cases jk:G.Adj k j <;> simp[rest,anti,edgeBit,ik,jk,wn]
theorem upperSize(G:SimpleGraph V)(w:V→ℚ)(wn:∀k,0≤ w k)(i j:V):
    total (rest G w i j)≤ total w:=sum_le_sum (fun k _=>(boxRest G w wn i j k).2)
theorem loSize(G:SimpleGraph V)(w:V→ℚ)(wn:∀k,0≤ w k)(mass:total w=1)(i j:V):
    1-load G w i-load G w j≤ total (rest G w i j):=by
  calc _=av w (fun k=>1-edgeBit G i k-edgeBit G j k):=by rw[av_sub,av_sub,av_const,mass,av_bit,av_bit];ring
       _≤_:=by
         apply av_mono wn;intro k
         rw[edgeSym G i k,edgeSym G j k]
         by_cases ik:G.Adj k i <;> by_cases jk:G.Adj k j <;> norm_num[anti,edgeBit,ik,jk]
theorem meanSize(G:SimpleGraph V)(w:V→ℚ)(mass:total w=1):
    pair w (fun i j=>total (rest G w i j))=av w (fun k=>(1-load G w k)^2):=by
  calc _=av w (fun k=>pair w (fun i j=>anti G k i*anti G k j)) :=
           (av_pair w (fun k i j=>anti G k i*anti G k j)).symm
       _=_:=by apply av_congr;intro k;rw[pair_prod,av_anti _ _ mass];ring
theorem formRest(G:SimpleGraph V)(w:V→ℚ)(i j:V):
    form G (rest G w i j) (rest G w i j)=pair w (fun k l=>edgeBit G k l*
      ((anti G k i*anti G l i)*(anti G k j*anti G l j))):=by
  unfold form pair av rest;simp only[mul_sum]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _
  by_cases a:G.Adj k l <;> simp[a,edgeBit];ring
theorem meanExact(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(mass:total w=1):
    pair w (fun i j=>form G (rest G w i j) (rest G w i j))=
        pair w (fun k l=>edgeBit G k l*(1-load G w k-load G w l)^2):=by
  calc _=pair w (fun i j=>pair w (fun k l=>edgeBit G k l*((anti G k i*anti G l i)*(anti G k j*anti G l j)))):=
           pair_congr w (formRest G w)
       _=pair w (fun k l=>pair w (fun i j=>edgeBit G k l*((anti G k i*anti G l i)*(anti G k j*anti G l j)))):=pair_pair w _
       _=_:=by
         apply pair_congr;intro k l
         rw[pair_scale,pair_prod]
         by_cases kl:G.Adj k l
         · rw[av_common G tri w mass kl];ring
         · simp[edgeBit,kl]
theorem arm(G:SimpleGraph V)(w f:V→ℚ):
    pair w (fun k l=>edgeBit G k l*f k)=av w (fun k=>load G w k*f k):=by
  apply av_congr;intro k
  calc _=av w (fun l=>f k*edgeBit G k l):=av_congr _ (fun l=>mul_comm ..)
       _=_:=by rw[av_scale,av_bit,mul_comm]
theorem otherArm(G:SimpleGraph V)(w f:V→ℚ):
    pair w (fun k l=>edgeBit G k l*f l)=av w (fun k=>load G w k*f k):=by
  rw[pair_swap];calc _=pair w (fun k l=>edgeBit G k l*f k):=pair_congr _ (fun k l=>by rw[edgeSym G l k])
                     _=_:=arm G w f
theorem meanEnergy(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀k,0≤ w k)(mass:total w=1):
    pair w (fun i j=>form G (rest G w i j) (rest G w i j))≤
      av w (fun k=>load G w k*(1-2*load G w k)^2):=by
  rw[meanExact G tri w mass]
  let f:V→ℚ:=fun k=>(1-2*load G w k)^2
  calc _≤ pair w (fun k l=>(1/2:ℚ)*(edgeBit G k l*f k+edgeBit G k l*f l)):=by
           apply pair_mono wn;intro k l
           dsimp only[f]
           have h:=mul_nonneg (edgeNN G k l) (sq_nonneg (load G w k-load G w l))
           nlinarith only[h]
       _=_:=by rw[pair_scale,pair_add,arm,otherArm];ring
end
end DensityPair42

namespace DensityPair42
private def a:ℚ:=1149/35840
private def b:ℚ:=9/70
private def loss:ℚ:=22/35
theorem regularMargin {p:ℚ}(hp:p≤3/16):
    p*(1-2*p)^2≤ a+b*(2*(1-p)^2-1):=by
  let u:ℚ:=3/16-p
  have uz:0≤ u:=by dsimp only[u];linarith
  have e:a+b*(2*(1-p)^2-1)-p*(1-2*p)^2=4*u^3+(281/140)*u^2+(761/2240)*u:=by unfold a b;dsimp only[u];ring
  nlinarith only[e, sq_nonneg u, mul_nonneg uz (sq_nonneg u),uz]
theorem scalarAverage {p v:ℚ}(hp:p≤3/16)(vz:0≤ v):
    p*(1-2*p)^2+(-4+8*p+4*(2/7))*v
      ≤ a+b*(2*((1-p)^2+v)-1)-loss*(2*v):=by
  have s:-4+8*p+4*(2/7)≤2*b-2*loss:=by unfold b loss;linarith
  have q:=mul_le_mul_of_nonneg_right s vz
  linarith only[regularMargin hp,q]
theorem restoreLine {p u v t:ℚ}(hp:p≤3/16)(lo:1-2*(u+v)≤ t):
    a+b*t-loss*((u-p)+(v-p))^2≤1/25+(2/7)*t:=by
  let W:ℚ:=(u-p)+(v-p)
  have w:-t≤2*(W-1/8):=by dsimp only[W];linarith
  have k:=mul_le_mul_of_nonneg_left w (show (0:ℚ)≤2/7-b by norm_num[b])
  have sq:=sq_nonneg (W-1/4)
  change a+b*t-loss*W^2≤_
  unfold a b loss at *;nlinarith only[k,sq]
theorem highBound {d e p:ℚ}(hd:(2:ℚ)/7≤ d)(hD:d≤1/2)(hp:p≤4/21)
    (curve:4*(1-d)^2*e≤((1-d)^2-d^2)*p):e≤1/25:=by
  have z:0≤1-2*d:=by linarith
  have r:=mul_le_mul_of_nonneg_left hp z
  have cm: ((1-d)^2-d^2)*p=(1-2*d)*p:=by ring
  rw[cm]at curve
  have w:0<(1-d)^2:=sq_pos_of_pos (by linarith)
  have f:(1-2*d)*(4/21)≤4*(1-d)^2*(1/25):=by nlinarith only[sq_nonneg (d-2/7),hd]
  by_contra! h
  nlinarith only[curve,r,f,mul_pos w (sub_pos.mpr h)]
end DensityPair42

/- # The variance budget used to avoid degree regularity hypotheses. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def var(w f:V→ℚ)(p:ℚ):ℚ:=av w (fun k=>(f k-p)^2)
theorem varNN{w:V→ℚ}(wn:∀i,0≤ w i)(f:V→ℚ)(p:ℚ):0≤ var w f p:=
  sum_nonneg (fun i _=>mul_nonneg (wn i) (sq_nonneg _))
theorem center(w f:V→ℚ){p:ℚ}(mass:total w=1)(mean:av w f=p):av w (fun k=>f k-p)=0:=by
  rw[av_sub,av_const,mass,mean];ring
theorem pairVar(w f:V→ℚ){p:ℚ}(mass:total w=1)(mean:av w f=p):
    pair w (fun i j=>((f i-p)+(f j-p))^2)=2*var w f p:=by
  calc _ = pair w (fun i j=>(f i-p)^2+(f j-p)^2+2*((f i-p)*(f j-p))):=pair_congr _ (fun i j=>by ring)
       _ = _:=by rw[pair_add,pair_add,pair_scale,pair_prod,pair_fst _ _ mass,pair_snd _ _ mass,center _ _ mass mean];unfold var;ring
theorem shiftedSquare(w f:V→ℚ){p:ℚ}(mass:total w=1)(mean:av w f=p):
    av w (fun k=>(1-f k)^2)=(1-p)^2+var w f p:=by
  calc _=av w (fun k=>(1-p)^2+(-2*(1-p))*(f k-p)+(f k-p)^2):=av_congr _ (fun k=>by ring)
       _=_:=by rw[av_add,av_add,av_const,av_scale,mass,center _ _ mass mean];unfold var;ring
theorem cubic(w f:V→ℚ)(wn:∀i,0≤ w i){p D:ℚ}(mass:total w=1)(mean:av w f=p)(cap:∀i,f i≤ D):
    av w (fun k=>f k*(1-2*f k)^2)≤ p*(1-2*p)^2+(-4+8*p+4*D)*var w f p:=by
  calc _≤ av w (fun k=>p*(1-2*p)^2+(1-8*p+12*p^2)*(f k-p)+(-4+8*p+4*D)*(f k-p)^2):=by
           apply av_mono wn;intro k
           nlinarith only[mul_nonneg (sub_nonneg.mpr (cap k)) (sq_nonneg (f k-p))]
       _=_:=by rw[av_add,av_add,av_const,av_scale,av_scale,mass,center _ _ mass mean];unfold var;ring
theorem selectPair(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀i,0≤ w i)(mass:total w=1){p:ℚ}
    (mean:form G w w=p)(hp:p≤3/16)(small:∀i,load G w i≤2/7):
    ∃i j,form G (rest G w i j) (rest G w i j)≤
      a+b*(2*total (rest G w i j)-1)-loss*((load G w i-p)+(load G w j-p))^2:=by
  let d:=load G w
  have dm:av w d=p:=(formLoad G w w).symm.trans mean
  have e:pair w (fun i j=>form G (rest G w i j) (rest G w i j))≤ p*(1-2*p)^2+(-4+8*p+4*(2/7))*var w d p:=
    (meanEnergy G tri w wn mass).trans (cubic w d wn mass dm small)
  have s:= (meanSize G w mass).trans (shiftedSquare w d mass dm)
  have v:=pairVar w d mass dm
  have q:=scalarAverage hp (varNN wn d p)
  let en:=fun i j=>form G (rest G w i j) (rest G w i j)
  let size:=fun i j=>total (rest G w i j)
  let ww:=fun i j=>((d i-p)+(d j-p))^2
  have criterion:pair w (fun i j=>en i j-(a+b*(2*size i j-1)-loss*ww i j))≤0:=by
    rw[pair_sub,pair_sub,pair_add,pair_const _ mass,pair_scale,pair_sub,pair_scale,pair_const _ mass,pair_scale]
    change pair w en≤_ at e
    change pair w size=_ at s
    change pair w ww=_ at v
    rw[s,v];linarith only[e,q]
  obtain ⟨i,j,h⟩:=pair_exists wn mass criterion
  exact ⟨i,j,sub_nonpos.mp h⟩
end
end DensityPair42

/- # Weighted positive-neighbourhood selection for a deletion potential
This algebraic form treats isolated sites exactly by separating the sign
of the constant comparison term. -/
namespace DensityPrice41
open Finset
variable {V:Type} [Fintype V]
theorem choose (w d q:V→ℚ)(s h H M L:ℚ)(wn:∀i,0≤ w i)(dn:∀i,0≤ d i)
    (sz:(∑i,w i)=s)(degree:(∑i,w i*d i)=h)(two:(∑i,w i*q i)=∑i,w i*(d i)^2)
    (iso:∀i,d i=0→ q i=0)(pos:0< h)(cap:h≤ H)(mz:0≤ L)(ms:M*s=H)(small:L≤ s/2):
    ∃i,0< d i ∧ d i^2+L*(M-d i)-(H-h)/2≤ q i:=by
  classical
  have some : ∃i,0< w i ∧ 0< d i:=by
    by_contra! hno
    have z:(∑i,w i*d i)=0:=by
      apply Finset.sum_eq_zero
      intro i _
      by_cases wp:0< w i
      · rw[le_antisymm (hno i wp) (dn i),mul_zero]
      · rw[le_antisymm (le_of_not_gt wp) (wn i),zero_mul]
    linarith only[z,degree,pos]
  obtain ⟨j,wj,dj⟩:=some
  let K:=L*M-(H-h)/2
  have zw:(∑i,w i*(q i-d i^2))=0:=by simp_rw[mul_sub];rw[sum_sub_distrib,two,sub_self]
  by_contra! none
  by_cases k0:K≤0
  · have key(i:V)(pr:0< d i):q i-d i^2<0:=by
      have n:=none i pr
      have md:=mul_nonneg mz (dn i)
      dsimp only[K]at k0
      nlinarith only[n,k0,md]
    have nw(i:V):w i*(q i-d i^2)≤0:=by
      apply mul_nonpos_of_nonneg_of_nonpos (wn i)
      by_cases pr:0< d i
      · exact (key i pr).le
      · have z:=le_antisymm (le_of_not_gt pr) (dn i);rw[iso i z,z];norm_num
    have st:=Finset.sum_lt_sum (s:=Finset.univ) (g:=fun _:V=>(0:ℚ)) (fun i _=>nw i)
      ⟨j,mem_univ _,mul_neg_of_pos_of_neg wj (key j dj)⟩
    simp only[Finset.sum_const_zero,zw]at st
    exact (lt_irrefl _ st)
  · have bound(i:V):q i-d i^2≤ K-L*d i:=by
      by_cases pr:0< d i
      · have n:=none i pr;dsimp only[K];nlinarith only[n]
      · have z:=le_antisymm (le_of_not_gt pr) (dn i)
        rw[iso i z,z];simp;exact le_of_not_ge k0
    have strong:q j-d j^2< K-L*d j:=by have n:=none j dj;dsimp only[K];nlinarith only[n]
    have st:=Finset.sum_lt_sum (s:=Finset.univ)
      (fun i _=>mul_le_mul_of_nonneg_left (bound i) (wn i))
      ⟨j,mem_univ _,mul_lt_mul_of_pos_left strong wj⟩
    have right:(∑i,w i*(K-L*d i))=s*K-L*h:=by
      simp_rw[mul_sub,show ∀i,w i*(L*d i)=L*(w i*d i) from fun i=>by ring]
      rw[sum_sub_distrib,←sum_mul,←mul_sum,sz,degree]
    rw[zw,right]at st
    have eq:s*K-L*h=(H-h)*(L-s/2):=by
      dsimp only[K]
      calc _ = L*(M*s)-s*(H-h)/2-L*h:=by ring
           _ = _:=by rw[ms];ring
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr cap) (sub_nonpos.mpr small))) (eq ▸ st)
end DensityPrice41

/- # Triangular neighbourhood-deletion potential inequalities
A full deletion needs certification only at degrees at most the remaining
excess above half. The partial step uses the independent-neighbourhood
fraction directly. All constants are rational. -/
namespace DensityPrice41
private structure Cert (c:ℚ)(H P:ℚ→ℚ):Prop where
  zero:H 0=c
  upper:∀t:ℚ,0≤ t→ t≤1→2*(P t)^2*H t≤((1+t)/2)^2
  partialStep:∀t:ℚ,0≤ t→ t≤1→(1+t-2*t*(2*P t-(P t)^2))*H t≤ c*(1+t)
  whole:∀t z:ℚ,0≤ t→ t≤1→0≤ z→ z≤1→
    let s:=(1+t)/2;let d:=t*z/2
    0≤2*s^2*d^2+2*(P t)^2*(H t)^2-2*(P t)^2*s*(H t)*d-s^2*(H t)+s^2*H (t*(1-z))
theorem bounds {c:ℚ}{H P:ℚ→ℚ}(cert:Cert c H P){s t e:ℚ}
    (sh:1/2≤ s)(so:s≤1)(te:t=2*s-1)(bad:c< e)(cap:e≤ H t):
    0< t ∧ t≤1 ∧ (P t)^2*(H t/s)≤ s/2:=by
  have tz:0≤ t:=by linarith
  have tone:t≤1:=by linarith
  have tp:0< t:=by
    by_contra! h
    have z:t=0:=le_antisymm h tz
    rw[z,cert.zero]at cap;linarith
  have su:s=(1+t)/2:=by linarith
  have up:=cert.upper t tz tone;rw[←su]at up
  have sp:0< s:=by linarith
  refine ⟨tp,tone,(le_of_mul_le_mul_right ?_ sp)⟩
  have eq:(P t)^2*(H t/s)*s=(P t)^2*H t:=by rw[mul_assoc,div_mul_cancel₀ _ sp.ne']
  nlinarith only[up,eq]
theorem wholeStep {c:ℚ}{H P:ℚ→ℚ}(cert:Cert c H P){s t e q d M:ℚ}(tpos:0< t)(tone:t≤1)
    (te:t=2*s-1)(me:M*s=H t)(dp:0< d)(dc:2*d≤ t)
    (choice:d^2+(P t)^2*M*(M-d)-(H t-e)/2≤ q):
    e-2*q≤ H (2*(s-d)-1):=by
  let z:=2*d/t
  have dz:0≤ z:=div_nonneg (by linarith) tpos.le
  have oz:z≤1:=(div_le_one₀ tpos).mpr dc
  have zd:t*z=2*d:=by dsimp only[z];field_simp
  have su:(1+t)/2=s:=by linarith
  have ed:t*(1-z)=2*(s-d)-1:=by nlinarith only[zd,te]
  have p:=cert.whole t z tpos.le tone dz oz
  dsimp only at p
  rw[su,zd,ed]at p
  have q':H t-2*(d^2+(P t)^2*M*(M-d))≤ H (2*(s-d)-1):=by
    have tmp:0≤ s^2*(2*d^2+2*(P t)^2*M^2-2*(P t)^2*M*d-H t+H (2*(s-d)-1)):=by
      calc 0≤_:=p
           _=s^2*(2*d^2+2*(P t)^2*M^2-2*(P t)^2*M*d-H t+H (2*(s-d)-1)):=by rw[←me];ring
    have ss:0< s^2:=sq_pos_of_pos (by linarith)
    have qe:=nonneg_of_mul_nonneg_right tmp ss
    nlinarith only[qe]
  linarith only[choice,q']
theorem finalStep {c:ℚ}{H P:ℚ→ℚ}(cert:Cert c H P){s t e q d M r:ℚ}(tpos:0< t)(tone:t≤1)
    (te:t=2*s-1)(me:M*s=H t)(_dp:0< d)(rd:r*d=t/2)(rz:0≤ r)(ro:r≤1)
    (cap:e≤ H t)(choice:d^2+(P t)^2*M*(M-d)-(H t-e)/2≤ q):
    e-2*r*q≤ c:=by
  have p:=cert.partialStep t tpos.le tone
  have e1:H t-t*(2*P t-(P t)^2)*M≤ c:=by
    have c0:s*(H t-t*(2*P t-(P t)^2)*M-c)≤0:=by
      calc _=((1+t-2*t*(2*P t-(P t)^2))*H t-c*(1+t))/2:=by rw[←me,te];ring
           _≤0:=by linarith only[p]
    linarith only[nonpos_of_mul_nonpos_right c0 (by linarith only[tpos,te]:0< s)]
  have e2:d*((2*P t-(P t)^2)*M)-(H t-e)/2≤ q:=by nlinarith only[choice,sq_nonneg (d-(P t)*M)]
  have rr:=mul_le_mul_of_nonneg_left e2 rz
  have gg:=mul_nonneg (sub_nonneg.mpr ro) (sub_nonneg.mpr cap)
  have f:r*(d*((2*P t-(P t)^2)*M))=(t/2)*((2*P t-(P t)^2)*M):=by rw[←rd];ring
  nlinarith only[e1,rr,gg,f]
end DensityPrice41

/- # Neighbourhood-deletion induction for any nonnegative rational capacity
The method is due to Cui Xinghui. Our signed selector restricts the full
potential test to degrees d ≤ s−1/2, and handles all other degrees by
one final fractional independent-neighbourhood step. No denominator or
common-weight restrictions occur in the weighted theorem. -/
namespace DensityPrice41
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem scaleTotal (w:V→ℚ)(p:ℚ):total (fun i=>p*w i)=p*total w:=by
  unfold total;rw[Finset.mul_sum]
theorem scaleSquare (G:SimpleGraph V)(w:V→ℚ)(p:ℚ):
    form G (fun i=>p*w i) (fun i=>p*w i)=p^2*form G w w:=by
  rw[scale,ComplementaryShore32.flip G w,scale];ring
theorem already (G:SimpleGraph V)(w:V→ℚ)(wn:∀j,0≤ w j)(sh:1/2≤ total w):
    ∃x:V→ℚ,(∀j,0≤ x j ∧ x j≤ w j) ∧ total x=1/2 ∧ form G x x≤ form G w w:=by
  classical
  let p:=1/(2*total w)
  have sp:0< total w:=by linarith
  have dens:0<2*total w:=by linarith
  have lo:0≤ p:=div_nonneg (by norm_num) dens.le
  have hi:p≤1:=(div_le_one₀ dens).mpr (by linarith)
  refine ⟨fun i=>p*w i,fun i=>⟨mul_nonneg lo (wn i),mul_le_of_le_one_left (wn i) hi⟩,?_,?_⟩
  · rw[scaleTotal];dsimp only[p];field_simp
  · rw[scaleSquare]
    exact mul_le_of_le_one_left (ComplementaryShore32.nonneg G wn wn)
      (by nlinarith only[mul_le_mul hi hi lo (by norm_num:0≤(1:ℚ))])
theorem arbitrary (G:SimpleGraph V)(tri:G.CliqueFree 3){H P:ℚ→ℚ}{c:ℚ}(cert:Cert c H P)(cz:0≤ c)
    (w:V→ℚ)(wn:∀j,0≤ w j)(sh:1/2≤ total w)(so:total w≤1)(hcap:form G w w≤ H (2*total w-1)):
    ∃x:V→ℚ,(∀j,0≤ x j ∧ x j≤ w j) ∧ total x=1/2 ∧ form G x x≤ c:=by
  classical
  suffices all : ∀k:ℕ,∀u:V→ℚ,(supp u).card=k→(∀j,0≤ u j)→1/2≤ total u→ total u≤1→
    form G u u≤ H (2*total u-1)→∃x:V→ℚ,(∀j,0≤ x j ∧ x j≤ u j) ∧ total x=1/2 ∧ form G x x≤ c by
    exact all _ w rfl wn sh so hcap
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u ku un uh uo hc
    let s:=total u;let t:=2*s-1;let e:=form G u u
    let M:=H t/s
    change e≤ H t at hc
    by_cases small:e≤ c
    · obtain ⟨x,box,mass,en⟩:=already G u un uh
      exact ⟨x,box,mass,en.trans small⟩
    have ep:c< e:=lt_of_not_ge small
    have hs:0< s:=by change 0< total u;linarith
    have me:M*s=H t:=div_mul_cancel₀ _ hs.ne'
    obtain ⟨tp,tone,ms⟩:=DensityPrice41.bounds cert uh uo (show t=2*s-1 from rfl) ep hc
    have mz:0≤ M:=div_nonneg ((cz.trans ep.le).trans hc) hs.le
    obtain ⟨i,dp,ch⟩:=DensityPrice41.choose u (load G u) (two G u) s e (H t) M ((P t)^2*M) un (nonnegLoad G u un)
      rfl (formLoad G u u).symm (moment G u) (fun j=>zeroTwo G u un) (lt_of_le_of_lt cz ep) hc (mul_nonneg (sq_nonneg _) mz) me ms
    let d:=load G u i;let q:=two G u i
    change 0< d at dp
    change d^2+(P t)^2*M*(M-d)-(H t-e)/2≤ q at ch
    by_cases large:2*d≤ t
    · let u':=shrink G u i 1
      have box:=shrinkBox G u un i (r:=1) (by norm_num) (by norm_num)
      have st:total u'=s-d:=by simpa only[u',one_mul] using shrinkTotal G u i 1
      have de:form G u' u'=e-2*q:=by simpa only[u',mul_one] using shrinkForm G tri u i 1
      have sc:1/2≤ total u':=by rw[st];change 2*d≤2*s-1 at large;linarith
      have sl:total u'≤1:=by rw[st];change s≤1 at uo;linarith
      have en:form G u' u'≤ H (2*total u'-1):=by
        rw[de,st];exact wholeStep cert tp tone rfl me dp large ch
      have smaller:(supp u').card< k:=ku ▸ shrinkSupp G u un i dp
      obtain ⟨x,xb,mass,en⟩:=ih _ smaller u' rfl (fun j=>(box j).1) sc sl en
      exact ⟨x,fun j=>⟨(xb j).1,(xb j).2.trans (box j).2⟩,mass,en⟩
    · let r:=t/(2*d)
      have rp:0≤ r:=div_nonneg tp.le (by linarith)
      have ro:r≤1:=(div_le_one₀ (by linarith:0<2*d)).mpr ((lt_of_not_ge large).le)
      have rd:r*d=t/2:=by dsimp only[r];field_simp
      refine ⟨shrink G u i r,shrinkBox G u un i rp ro,?_,?_⟩
      · rw[shrinkTotal];change s-r*d=1/2;rw[rd];dsimp only[t];ring
      · rw[shrinkForm G tri];exact finalStep cert tp tone rfl me dp rd rp ro hc ch
end
end DensityPrice41

/- # Exact two-shore certificate at arbitrary capacity
Write a,b,d for the two independent shore masses and the outside mass,
and M for the weight of all edges incident to the outside, counting
inside edges once. The two complementary trials have a winner with
energy ≤ (T/2-a)(T/2-b) M/d² ≤ M/4. The stronger expression detects
unequal shores. The upper bound does not require the graph triangle-free. -/
namespace ComplementaryShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V F:Type} [Fintype V] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
private def incident (G:SimpleGraph V)(w:W V F)(A B D:Finset V):F:=
  form G (part w A) (part w D)+form G (part w B) (part w D)+E G (part w D)
theorem incidentNN (G:SimpleGraph V)(w:W V F)(nn:∀i,0≤ w i)(A B D:Finset V):
    0≤ incident G w A B D:=by
  unfold incident E
  have nA:=partNN w nn A
  have nB:=partNN w nn B
  have nD:=partNN w nn D
  exact add_nonneg (add_nonneg (nonneg G nA nD) (nonneg G nB nD)) (div_nonneg (nonneg G nD nD) (by norm_num))
theorem prob {a b d T:F}(total:a+b+d=T)(leA:a≤ T/2)(leB:b≤ T/2)(pos:0< d):
    let p:=(T/2-a)/d
    let q:=(T/2-b)/d
    0≤ p ∧ p≤1 ∧ 0≤ q ∧ q≤1 ∧ p+q=1 ∧ a+p*d=T/2 ∧ b+q*d=T/2 ∧
       d^2*(4*p*q)=d^2-(a-b)^2:=by
  dsimp only
  have one: (T/2-a)/d+(T/2-b)/d=1:=by rw[←add_div,div_eq_one_iff_eq pos.ne'];linarith
  have pl:=div_nonneg (sub_nonneg.mpr leA) pos.le
  have ql:=div_nonneg (sub_nonneg.mpr leB) pos.le
  refine ⟨pl,by linarith,ql,by linarith,one,?_,?_,?_⟩
  · rw[div_mul_cancel₀ _ pos.ne'];ring
  · rw[div_mul_cancel₀ _ pos.ne'];ring
  · field_simp [pos.ne'];rw[←total];ring
theorem curve (G:SimpleGraph V)(w:W V F)(nn:∀i,0≤ w i)(A B D:Finset V)
    (ab:Disjoint A B)(ad:Disjoint A D)(bd:Disjoint B D)(cover:A∪B∪D=univ)
    (stA:∀i∈A,∀j∈A,¬G.Adj i j)(stB:∀i∈B,∀j∈B,¬G.Adj i j)
    (leA:mass w A≤ total w/2)(leB:mass w B≤ total w/2)(pos:0< mass w D):
    ∃f:W V F,(∀i,0≤ f i∧f i≤ w i) ∧ total f=total w/2 ∧
      4*E G f≤ incident G w A B D ∧
      4*(mass w D)^2*E G f≤((mass w D)^2-(mass w A-mass w B)^2)*incident G w A B D:=by
  classical
  let a:=mass w A;let b:=mass w B;let d:=mass w D;let T:=total w
  let p:=(T/2-a)/d;let q:=(T/2-b)/d
  let X:=form G (part w A) (part w D);let Y:=form G (part w B) (part w D)
  let Z:=E G (part w D);let M:=incident G w A B D
  have mg:M=X+Y+Z:=rfl
  have mp:0≤ M:=incidentNN G w nn A B D
  obtain ⟨pl,pu,ql,qu,one,sa,sb,shape⟩:=prob (massPartition w A B D ab ad bd cover) leA leB pos
  change p+q=1 at one
  change a+p*d=T/2 at sa
  change b+q*d=T/2 at sb
  change d^2*(4*p*q)=d^2-(a-b)^2 at shape
  let A':=take w A D p;let B':=take w B D q
  have ea:E G A'=p*X+p^2*Z:=takeE G w A D p stA
  have eb:E G B'=q*Y+q^2*Z:=takeE G w B D q stB
  have balance:q*E G A'+p*E G B'=p*q*M:=by
    rw[ea,eb,mg]
    have o: q*p^2*Z+p*q^2*Z = p*q*Z:=by calc
      _ = p*q*Z*(p+q):=by ring
      _ = _:=by rw[one,mul_one]
    nlinarith only[o]
  have pq:4*(p*q)≤1:=by nlinarith only[sq_nonneg (p-q),congrArg (fun x:F=>x^2) one]
  have finish (x:F)(h:x≤ p*q*M):4*x≤ M ∧ 4*d^2*x≤(d^2-(a-b)^2)*M:=by
    have u:=mul_le_mul_of_nonneg_right pq mp
    have v:=mul_le_mul_of_nonneg_left h (sq_nonneg d)
    refine ⟨by linarith,?_⟩
    rw[←shape];nlinarith only[v]
  by_cases h:E G A'≤ E G B'
  · have h':E G A'≤ p*q*M:=by
      have l:=mul_le_mul_of_nonneg_left h pl
      have eq:(p+q)*E G A'=E G A':=by rw[one,one_mul]
      nlinarith only[l,eq,balance]
    exact ⟨A',takeBox w nn A D ad p pl pu,by rw[takeTotal];exact sa,finish _ h'⟩
  · have h':E G B'≤ p*q*M:=by
      have l:=mul_le_mul_of_nonneg_left (le_of_not_ge h) ql
      have eq:(p+q)*E G B'=E G B':=by rw[one,one_mul]
      nlinarith only[l,eq,balance]
    exact ⟨B',takeBox w nn B D bd q ql qu,by rw[takeTotal];exact sb,finish _ h'⟩
end
end ComplementaryShore32

/- # Finite weighted mass and ordered adjacency forms for a bipartite core. -/
namespace ShoreForm31
open Finset
open scoped Classical
noncomputable section
variable {V:Type}
private abbrev W (V:Type):=V→ℚ
private def mass(w:W V)(S:Finset V):ℚ:=∑x∈S,w x
private def on(w:W V)(S:Finset V)(x:V):ℚ:=if x∈S then w x else 0
private def N(R:V→ V→ Prop)(S:Finset V)(v:V):Finset V:=S.filter (R v)
private def d(w:W V)(R:V→ V→ Prop)(S:Finset V)(v:V):ℚ:=mass w (N R S v)
private def cross(w:W V)(R:V→ V→ Prop)(S T:Finset V):ℚ:=∑x∈S,w x*d w R T x
private def massU [Fintype V](w:W V):ℚ:=∑x,w x
private def F [Fintype V](R:V→ V→ Prop)(f g:W V):ℚ:=∑x,∑y,if R x y then f x*g y else 0
lemma nn (w:W V)(s:Finset V)(wn:∀i,0≤ w i):0≤ mass w s:=Finset.sum_nonneg fun i _=>wn i
lemma mono (w:W V)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t):mass w s≤ mass w t:=Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _=>wn i)
lemma partition (w:W V){s t:Finset V}(h:s⊆t):mass w s+mass w (t\s)=mass w t:=by
  unfold mass;rw[add_comm,Finset.sum_sdiff h]
lemma split (w:W V)(s t:Finset V):mass w (s∩t)+mass w (s\t)=mass w s:=by
  have h:=partition w (Finset.inter_subset_left : s∩t⊆s)
  have q:s\(s∩t)=s\t:=by ext x;simp only[mem_sdiff,mem_inter];tauto
  rwa[q] at h
lemma massUnion (w:W V){s t:Finset V}(h:Disjoint s t):mass w (s∪t)=mass w s+mass w t:=Finset.sum_union h
lemma meanOn [Fintype V](w:W V)(s:Finset V):massU (on w s)=mass w s:=by
  unfold massU on mass;rw[←Finset.sum_filter];simp
lemma dnon (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):0≤ d w R s v:=nn _ _ wn
lemma dbound (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):d w R s v≤ mass w s:=mono _ wn (Finset.filter_subset _ _)
lemma dsub(w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t)(v:V):d w R s v≤ d w R t v:=mono _ wn (fun _ hi=>mem_filter.mpr ⟨h (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
lemma cum (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){a b s t:Finset V}(ab:a⊆b)(st:s⊆t):cross w R a s≤ cross w R b t:=by
  unfold cross
  calc
   _≤∑x∈a,w x*d w R t x:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (dsub _ _ wn st i) (wn i)
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg ab (fun i _ _=>mul_nonneg (wn i) (dnon _ _ wn _ _))
lemma non (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s t:Finset V):0≤ cross w R s t:=Finset.sum_nonneg fun i _=>mul_nonneg (wn i) (dnon _ _ wn _ _)
lemma emptyCross (w:W V)(R:V→ V→ Prop)(s t:Finset V)(e:∀x∈s,∀y∈t,¬R x y):cross w R s t=0:=by
  apply Finset.sum_eq_zero;intro x hx
  have h : N R t x=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun z hz=>e x hx z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
  simp[d,h,mass]
lemma complement (w:W V)(R:V→ V→ Prop)(s t:Finset V):cross w R s t+cross w (fun x y=>¬R x y) s t=mass w s*mass w t:=by
  unfold cross mass;rw[←Finset.sum_add_distrib,Finset.sum_mul];apply Finset.sum_congr rfl;intro x _
  rw[←mul_add];congr 1
  have di:Disjoint (N R t x) (N (fun u v=>¬R u v) t x):=by
    apply Finset.disjoint_left.mpr;intro z a b;simp only[N,mem_filter] at a b;exact b.2 a.2
  have co: N R t x∪N (fun u v=>¬R u v) t x=t:=by ext z;simp only[N,mem_union,mem_filter];by_cases e:R x z <;> simp[e]
  have hh:=massUnion w di;rw[co]at hh;exact hh.symm
lemma missing (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){s t a b:Finset V}(sa:s⊆a)(tb:t⊆b)(e:∀x∈s,∀y∈t,¬R x y):
 mass w s*mass w t≤ mass w a*mass w b-cross w R a b:=by
  have h:=cum w (fun x y=>¬R x y) wn sa tb
  have k:=complement w R s t;have l:=complement w R a b;have z:=emptyCross w R s t e;linarith
lemma double [Fintype V](w:W V)(R:V→ V→ Prop)(s t:Finset V):F R (on w s) (on w t)=cross w R s t:=by
  have filter (S:Finset V)(f:W V) : (∑i,if i∈S then f i else 0)=∑i∈S,f i:=by rw[←Finset.sum_filter];simp
  unfold cross;rw[←filter];unfold F
  apply Finset.sum_congr rfl;intro x _
  by_cases xs:x∈s
  · rw[if_pos xs];unfold d mass;rw[←filter (N R t x) w,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro y _;by_cases yt:y∈t <;> by_cases e:R x y <;> simp [on,xs,yt,e,N]
  · simp [on,xs]
lemma flip [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(f g:W V):F R f g=F R g f:=by
  unfold F;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro y _;apply Finset.sum_congr rfl;intro x _
  by_cases e:R x y
  · simp [e,(sy _ _).mp e,mul_comm]
  · simp [e,mt (sy _ _).mpr e]
lemma crossFlip [Fintype V](w:W V)(R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(s t:Finset V):cross w R s t=cross w R t s:=by
  simpa only[double] using flip R sy (on w s) (on w t)
lemma leftAdd [Fintype V](R:V→ V→ Prop)(f g k:W V):F R (fun x=>f x+g x) k=F R f k+F R g k:=by
  unfold F;rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro x _;rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,add_mul]
lemma leftScale [Fintype V](R:V→ V→ Prop)(t:ℚ)(f k:W V):F R (fun x=>t*f x) k=t*F R f k:=by
  unfold F;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,mul_assoc]
lemma rightAdd [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(f g k:W V):F R f (fun x=>g x+k x)=F R f g+F R f k:=by
  rw[flip R sy f _,leftAdd,flip R sy g f,flip R sy k f]
lemma rightScale [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(t:ℚ)(f k:W V):F R f (fun x=>t*k x)=t*F R f k:=by
  rw[flip R sy f _,leftScale,flip R sy k f]
lemma formMon [Fintype V](R:V→ V→ Prop){f g h k:W V}(fn:∀i,0≤ f i)(hn:∀i,0≤ h i)(fg:∀i,f i≤ g i)(hk:∀i,h i≤ k i):F R f h≤ F R g k:=by
  apply Finset.sum_le_sum;intro x _;apply Finset.sum_le_sum;intro y _;by_cases e:R x y
  · simp only[e,if_true];exact mul_le_mul (fg x) (hk y) (hn y) ((fn x).trans (fg x))
  · simp[e]
lemma crossRow (w:W V)(R:V→ V→ Prop)(s t:Finset V){k:ℚ}(wn:∀i,0≤ w i)(le:∀x∈s,d w R t x≤ k):cross w R s t≤ k*mass w s:=by
  unfold cross mass;rw[Finset.mul_sum];apply Finset.sum_le_sum;intro x hx;rw[mul_comm k];exact mul_le_mul_of_nonneg_left (le _ hx) (wn _)
lemma crossUnionL (w:W V)(R:V→ V→ Prop){a b:Finset V}(t:Finset V)(h:Disjoint a b):cross w R (a∪b) t=cross w R a t+cross w R b t:=Finset.sum_union h
lemma crossPartL (w:W V)(R:V→ V→ Prop){s t:Finset V}(B:Finset V)(h:s⊆t):cross w R s B+cross w R (t\s) B=cross w R t B:=by unfold cross;rw[add_comm,Finset.sum_sdiff h]
lemma crossUnionR [Fintype V](w:W V)(R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(s:Finset V){a b:Finset V}(h:Disjoint a b):cross w R s (a∪b)=cross w R s a+cross w R s b:=by rw[crossFlip w R sy s _,crossUnionL _ _ _ h,crossFlip w R sy a s,crossFlip w R sy b s]
end
end ShoreForm31

/- Lossless fixed-size pipage rounding, extracted from the merged
@bigdegenenergy and @damred sparse-seed / pentagon-edit rounding argument.
We expose its exact requested-cardinality statement on an induced shore, so
the output avoids a marked separator even when the ambient order is odd. -/
namespace SeparatorRound32
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem exactK {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩


end SeparatorRound32

/- # Edge counting for biclique cores with one-sided attachments
A marked set may have arbitrary internal triangle-free edges.
Finite graph Mantel uses the standard Mathlib Turán theorem. -/
namespace PairedCoreCount32
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def cnt (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
omit [DecidableEq V] in
theorem cnt_comm (A B : Finset V) : cnt G A B = cnt G B A := by
  classical
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : G.Adj a b
  · simp [hab,hab.symm]
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp [hab,hba]
theorem cnt_union {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cnt G (A∪B) C = cnt G A C + cnt G B C := by
  classical
  unfold cnt
  rw [Finset.sum_union h]
theorem cnt_square {A B : Finset V} (h : Disjoint A B) :
    cnt G (A∪B) (A∪B) = cnt G A A + 2 * cnt G B A + cnt G B B := by
  rw [cnt_union G h, cnt_comm G A (A ∪ B), cnt_comm G B (A ∪ B), cnt_union G h,
    cnt_union G h, cnt_comm G A B]
  omega
omit [DecidableEq V] in
theorem cnt_self (A:Finset V):cnt G A A=2*(G.induce (A:Set V)).edgeSet.ncard:=
  (SeparatorRound32.two_mul_induce G A).symm
omit [DecidableEq V] in
theorem cnt_zero {A B:Finset V} (h:∀x∈A,∀y∈B,¬G.Adj x y):cnt G A B=0:=by
  classical
  unfold cnt
  apply Finset.sum_eq_zero
  intro x hx
  have hc : B.filter (G.Adj x)=∅ := Finset.filter_eq_empty_iff.mpr (h x hx)
  rw[hc,Finset.card_empty]
theorem cnt_biUnion {K:Type} [Fintype K] (F:K→ Finset V)
    (df:∀i j,i≠j→ Disjoint (F i) (F j)) (X:Finset V):
    cnt G X (univ.biUnion F)=∑i,cnt G X (F i):=by
  classical
  rw[cnt_comm]
  unfold cnt
  rw[Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact cnt_comm G (F i) X
  · intro i _ j _ ne
    exact df i j ne
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mantel (G:SimpleGraph V) (tri:G.CliqueFree 3) (T:Finset V):4*(G.induce (T:Set V)).edgeSet.ncard≤ T.card^2:=by
 classical
 let H:=G.induce (T:Set V)
 have cl:H.CliqueFree (2+1):=SimpleGraph.CliqueFree.comap ⟨SimpleGraph.Copy.induce G _⟩ tri
 have e:=cl.card_edgeFinset_le
 let n:=Fintype.card (T:Set V)
 have mode:n%2<2:=Nat.mod_lt _ (by decide)
 change H.edgeFinset.card≤(n^2-(n%2)^2)*(2-1)/(2*2)+(n%2).choose 2 at e
 rw[Nat.choose_eq_zero_of_lt mode]at e
 simp only[Nat.reduceSub,mul_one,Nat.reduceMul,add_zero]at e
 change 4*H.edgeSet.ncard≤ T.card^2
 rw[←H.coe_edgeFinset,Set.ncard_coe_finset]
 have nEq:n=T.card:=Fintype.card_coe _
 have k:=Nat.div_mul_le_self (n^2-(n%2)^2) 4;rw[←nEq];omega
end PairedCoreCount32

/- # Integral graph transfer for complementary independent shores -/
namespace ComplementaryShore32
open Finset SimpleGraph PairedCoreCount32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
private abbrev unit (V:Type):W V ℚ:=fun _=>1
omit [Fintype V] [DecidableEq V] in
@[simp] theorem unitMass(S:Finset V):mass (unit V) S=(S.card:ℚ):=by simp[mass,unit]
omit [DecidableEq V] in
@[simp] theorem unitTotal:total (unit V)=(Fintype.card V:ℚ):=by simp[total,unit]
theorem unitForm(G:SimpleGraph V)[DecidableRel G.Adj](A B:Finset V):
    form G (part (unit V) A) (part (unit V) B)=(cnt G A B:ℚ):=by
  classical
  have row(i:V): (∑j,if G.Adj i j then part (unit V) A i*part (unit V) B j else 0)=
      if i∈A then ((B.filter (G.Adj i)).card:ℚ) else 0:=by
    by_cases h:i∈A
    · rw[if_pos h]
      have ent(j:V): (if G.Adj i j then part (unit V) A i*part (unit V) B j else 0)=
          if j∈B ∧ G.Adj i j then (1:ℚ) else 0:=by
        by_cases a:G.Adj i j <;> by_cases b:j∈B <;> simp[part,unit,h,a,b]
      simp_rw[ent];rw[←Finset.sum_filter];simp
      congr 1;ext j;simp
    · simp [part,h]
  unfold form cnt;push_cast
  calc _ = ∑i, if i∈A then ((B.filter (G.Adj i)).card:ℚ) else 0 := by
             apply Finset.sum_congr rfl;intro i _
             apply Eq.trans _ (row i)
             apply Finset.sum_congr rfl;intro j _
             by_cases h:G.Adj i j <;> simp[h]
       _ = _ := by rw[←Finset.sum_filter];simp
theorem unitIncident(G:SimpleGraph V)[DecidableRel G.Adj](A B D:Finset V):
    incident G (unit V) A B D=
      ((cnt G A D+cnt G B D+(G.induce (D:Set V)).edgeSet.ncard:ℕ):ℚ):=by
  unfold incident E
  rw[unitForm,unitForm,unitForm,cnt_self];push_cast;ring
theorem roundAtMost (G:SimpleGraph V)[DecidableRel G.Adj](f:W V ℚ)
    (box:∀i,0≤ f i ∧ f i≤1)(k:ℕ)(enough:(k:ℚ)≤ total f):
    ∃S:Finset V,S.card=k ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ E G f:=by
  classical
  have nn:0≤ total f:=sum_nonneg (fun i _=>(box i).1)
  let p:ℚ:=k/total f
  have pl:0≤ p:=div_nonneg (Nat.cast_nonneg _) nn
  have pu:p≤1:=by
    by_cases eq:total f=0
    · simp[p,eq]
    exact (div_le_one₀ (lt_of_le_of_ne nn (Ne.symm eq))).mpr enough
  have sz:p*total f=(k:ℚ):=by
    by_cases eq:total f=0
    · have kk:(k:ℚ)=0:=le_antisymm (eq ▸ enough) (by positivity)
      simp[p,eq,kk]
    exact div_mul_cancel₀ _ eq
  let x:W V ℚ:=fun i=>p*f i
  have xbox(i:V):0≤ x i ∧ x i≤1:=⟨mul_nonneg pl (box i).1,by
    change p*f i≤1
    exact (mul_le_of_le_one_left (box i).1 pu).trans (box i).2⟩
  have size:∑i,x i=(k:ℚ):=by change ∑i,p*f i=_;rw[←Finset.mul_sum];exact sz
  obtain ⟨S,cs,r⟩:=SeparatorRound32.exactK G k (Fintype.card V) x (Finset.card_filter_le ..) xbox size
  have cntEq:((∑u∈S,(S.filter (G.Adj u)).card:ℕ):ℚ)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    exact_mod_cast (SeparatorRound32.two_mul_induce G S).symm
  rw[cntEq]at r
  have rc : 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ form G x x:=by
    apply r.trans_eq;unfold form
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    by_cases h:G.Adj i j <;> simp[h]
  have ef:0≤ form G f f:=nonneg G (fun i=>(box i).1) (fun i=>(box i).1)
  have ss:p^2≤1:=by nlinarith only[mul_le_mul pu pu pl (by decide : (0:ℚ)≤1)]
  have en:=mul_le_mul_of_nonneg_right ss ef
  have eq:form G x x=p^2*form G f f:=by change form G (fun i=>p*f i) (fun i=>p*f i)=_;rw[scale,flip G f,scale];ring
  rw[eq]at rc
  exact ⟨S,cs,by unfold E;linarith only[rc,en]⟩
end
end ComplementaryShore32

/- # Exact finite-graph transfer without asymptotic loss
Uniform site capacities followed by rational pipage rounding produce an
actual floor-half for every finite order. -/
namespace DensityPrice41
open Finset SimpleGraph ComplementaryShore32 PairedCoreCount32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem unitEdges (G:SimpleGraph V):form G (unit V) (unit V)=2*(G.edgeSet.ncard:ℚ):=by
  classical
  have full:cnt G univ univ=2*G.edgeSet.ncard:=by
    have eq (i:V):univ.filter (G.Adj i)=G.neighborFinset i:=by ext v;simp
    unfold cnt;simp_rw[eq,SimpleGraph.card_neighborFinset_eq_degree]
    have z:=G.sum_degrees_eq_twice_card_edges
    have same:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
    omega
  have one:part (unit V) univ=unit V:=by funext i;simp[part]
  have e:=unitForm G (univ:Finset V) univ;rw[one,full]at e;exact_mod_cast e
theorem finite (G:SimpleGraph V)(tri:G.CliqueFree 3){H P:ℚ→ℚ}(cert:Cert (1/25) H P)
    (low:2*(G.edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2*H 1):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  let n:ℚ:=Fintype.card V
  by_cases z:Fintype.card V=0
  · have eq:((G.induce ((∅:Finset V):Set V)).edgeSet.ncard)=0:=by
      have e:=SeparatorRound32.two_mul_induce G (∅:Finset V);simp at e
      exact e
    refine ⟨(∅:Finset V),by simp[z],?_⟩
    rw[eq];simp
  have np:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero z
  let w:V→ℚ:=fun i=>(1/n)*(unit V i)
  have nn(i:V):0≤ w i:=by dsimp only[w,unit];positivity
  have mass:total w=1:=by dsimp only[w];rw[scaleTotal,unitTotal];change 1/n*n=1;field_simp
  have e:form G w w≤ H (2*total w-1):=by
    rw[mass];norm_num
    dsimp only[w];rw[scaleSquare,unitEdges]
    change 2*(G.edgeSet.ncard:ℚ)≤ n^2*H 1 at low
    have t:=mul_le_mul_of_nonneg_left low (show 0≤(1/n)^2 from sq_nonneg _)
    calc _ ≤ (1/n)^2*(n^2*H 1):=t
         _ = H 1:=by field_simp
  obtain ⟨x,box,half,en⟩:=arbitrary G tri cert (by norm_num) w nn (by rw[mass];norm_num) (by rw[mass]) e
  let y:V→ℚ:=fun i=>n*x i
  have boxy(i:V):0≤ y i ∧ y i≤1:=by
    refine ⟨mul_nonneg np.le (box i).1,?_⟩
    calc y i ≤ n*w i:=mul_le_mul_of_nonneg_left (box i).2 np.le
         _ = 1:=by dsimp only[w,unit];field_simp
  have size:total y=n/2:=by dsimp only[y];rw[scaleTotal,half];ring
  have need:((Fintype.card V/2:ℕ):ℚ)≤ total y:=by
    rw[size];dsimp only[n];apply (le_div_iff₀ (by norm_num)).mpr;exact_mod_cast Nat.div_mul_le_self (Fintype.card V) 2
  obtain ⟨S,cs,ce⟩:=roundAtMost G y boxy _ need
  have b:=mul_le_mul_of_nonneg_left en (sq_nonneg n)
  have twoE:2*E G y=n^2*form G x x:=by dsimp only[y,E];rw[scaleSquare];ring
  have qty:50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[ce,twoE,b]
  dsimp only[n] at qty
  exact ⟨S,cs,by exact_mod_cast qty⟩
end
end DensityPrice41

/- # Clipping and restoring mass, and the known large-independent-set case. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def Good(G:SimpleGraph V)(w:V→ℚ):Prop:=∃f:V→ℚ,(∀i,0≤ f i ∧ f i≤ w i) ∧ total f=1/2 ∧ form G f f≤1/25
theorem loadMono(G:SimpleGraph V){x y:V→ℚ}(h:∀i,x i≤ y i)(k:V):
    load G x k≤ load G y k:=by
  apply sum_le_sum;intro j _;by_cases g:G.Adj k j <;> simp[g,h]
theorem formBound(G:SimpleGraph V){v x:V→ℚ}{D:ℚ}(vn:∀i,0≤ v i)(deg:∀i,load G x i≤ D):
    form G v x≤ D*total v:=by
  rw[formLoad,mul_comm];unfold total;rw[sum_mul]
  exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (deg i) (vn i))
theorem repair(G:SimpleGraph V)(w u:V→ℚ)(box:∀i,0≤ u i ∧ u i≤ w i)(mw:total w=1)
    (sh:total u≤1/2)(cap:∀i,load G w i≤2/7)
    (bound:form G u u≤1/25+(2/7)*(2*total u-1)):Good G w:=by
  let s:=total u
  let z:ℚ:=(1/2-s)/(1-s)
  have dp:0<1-s:=by dsimp only[s];linarith
  have zh:0≤ z:=div_nonneg (sub_nonneg.mpr sh) dp.le
  have zl:z≤1:=(div_le_one₀ dp).mpr (by linarith)
  have zm:z*(1-s)=1/2-s:=div_mul_cancel₀ _ dp.ne'
  let v:=fun i=>z*(w i-u i)
  let x:=fun i=>u i+v i
  have vn(i:V):0≤ v i:=mul_nonneg zh (sub_nonneg.mpr (box i).2)
  have xb(i:V):0≤ x i ∧ x i≤ w i:=by
    have le:=mul_le_mul_of_nonneg_right zl (sub_nonneg.mpr (box i).2)
    dsimp only[x,v];exact ⟨add_nonneg (box i).1 (vn i),by linarith only[le]⟩
  have vm:total v=1/2-s:=by
    change total (fun i=>z*(w i-u i))=_
    rw[DensityPrice41.scaleTotal]
    have sub:total (fun i=>w i-u i)=total w-total u:=by unfold total;rw[sum_sub_distrib]
    rw[sub,mw];exact zm
  have xm:total x=1/2:=by
    change (∑i,(u i+v i))=1/2;rw[sum_add_distrib]
    change s+total v=1/2;rw[vm];ring
  have vu:=formBound G vn (fun i=>(loadMono G (fun j=>(box j).2) i).trans (cap i))
  have vx:=formBound G vn (fun i=>(loadMono G (fun j=>(xb j).2) i).trans (cap i))
  have identity:form G x x=form G u u+form G v u+form G v x:=by
    calc _=form G u x+form G v x:=plus G u v x
         _=form G x u+form G v x:=by rw[ComplementaryShore32.flip G u x]
         _=_:=by change form G (fun i=>u i+v i) u+_= _;rw[plus]
  refine ⟨x,xb,xm,?_⟩
  rw[vm]at vu vx;change form G u u≤1/25+(2/7)*(2*s-1) at bound
  linarith only[bound,identity,vu,vx]
theorem majorIndependent(G:SimpleGraph V)(w:V→ℚ)(wn:∀i,0≤ w i)(A:Finset V)
    (st:∀i∈A,∀j∈A,¬G.Adj i j)(large:1/2≤ mass w A):Good G w:=by
  let r:ℚ:=(1/2)/mass w A
  have mp:0< mass w A:=by linarith
  have rz:0≤ r:=div_nonneg (by norm_num) mp.le
  have ro:r≤1:=(div_le_one₀ mp).mpr large
  let x:=fun i=>r*part w A i
  have box(i:V):0≤ x i ∧ x i≤ w i:=by
    by_cases h:i∈A
    · simp only[x,part,if_pos h];exact ⟨mul_nonneg rz (wn i),mul_le_of_le_one_left (wn i) ro⟩
    · simp[x,part,h,wn]
  refine ⟨x,box,?_,?_⟩
  · change total (fun i=>r*part w A i)=_;rw[DensityPrice41.scaleTotal,partMass];exact div_mul_cancel₀ _ mp.ne'
  · change form G (fun i=>r*part w A i) (fun i=>r*part w A i)≤_
    rw[DensityPrice41.scaleSquare,stableForm G w A st];norm_num
theorem largeDegree(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀i,0≤ w i)(mw:total w=1)
    (p:form G w w≤4/21)(i:V)(hd:2/7≤ load G w i):Good G w:=by
  let A:=marked G i
  let D:Finset V:=Aᶜ
  have st:=markedStable G tri i
  have am:mass w A=load G w i:=(partMass w A).symm.trans (markedSum G w i)
  by_cases big:1/2≤ mass w A
  · exact majorIndependent G w wn A st big
  have ad:Disjoint A D:=Finset.disjoint_left.mpr (fun k hk hd=>(Finset.mem_compl.mp hd) hk)
  have cv:A∪(∅:Finset V)∪D=univ:=by simp[D]
  have em:mass w ∅=0:=by simp[mass]
  have dm:mass w D=1-mass w A:=by
    have q:=massPartition w A ∅ D (by simp) ad (by simp) cv
    rw[em,mw]at q;linarith
  have cpos:0< mass w D:=by rw[dm];linarith
  have la:mass w A≤ total w/2:=by rw[mw];linarith
  have lb:mass w ∅≤ total w/2:=by rw[mw,em];norm_num
  have st0:∀v∈(∅:Finset V),∀j∈(∅:Finset V),¬G.Adj v j:=by simp
  obtain ⟨f,box,sz,_,q⟩:=curve G w wn A ∅ D (by simp) ad (by simp) cv st st0 la lb cpos
  have splitw:w=fun j=>part w A j+part w D j:=by
    funext j;by_cases h:j∈A <;> simp[part,D,h]
  let X:=part w A;let Y:=part w D
  have id:form G w w=2*form G X Y+form G Y Y:=by
    calc _=form G X w+form G Y w:=by nth_rw 1 [splitw];exact plus G X Y w
         _=form G w X+form G w Y:=by rw[ComplementaryShore32.flip G X w,ComplementaryShore32.flip G Y w]
         _=(form G X X+form G Y X)+(form G X Y+form G Y Y):=by
              congr 1 <;> nth_rw 1 [splitw] <;> rw[plus]
         _=_:=by rw[stableForm G w A st,ComplementaryShore32.flip G Y X];ring
  have z0:form G (part w ∅) Y=0:=by simp[form,part]
  have inc:incident G w A ∅ D=form G w w/2:=by
    change form G X Y+form G (part w ∅) Y+form G Y Y/2=_
    rw[z0];linarith only[id]
  rw[inc,dm,em,sub_zero]at q
  rw[mw]at sz
  exact ⟨f,box,sz,highBound (hd.trans_eq am.symm) (le_of_not_ge big) p (by unfold E at q;linarith only[q])⟩
end
end DensityPair42

/- # Verified homogeneous Horner reparametrization
Integer linear substitutions and addition on finite homogeneous coefficient
vectors, with coefficients in any space admitting a chosen rational linear
evaluation. In two variables, coordinates of the unit interval will be
(1−t,t). All executable operations below are ordinary kernel-reducible Lean. -/
namespace Bernstein41
private structure Lin (A:Type) where
  z:A
  add:A→ A→ A
  mul:Int→ A→ A
private structure Laws {A:Type}(o:Lin A)(f:A→ℚ):Prop where
  zero:f o.z=0
  add:∀a b,f (o.add a b)=f a+f b
  mul:∀k a,f (o.mul k a)=(k:ℚ)*f a
private def zi:Lin Int:=⟨0,(·+·),(·*·)⟩
theorem ziLaws:Laws zi (fun n:Int=>(n:ℚ)):=by
  constructor <;> simp[zi]
private def hom {A:Type}(f:A→ℚ)(x y:ℚ):List A→ℚ
  | []=>0
  | a::as=>f a*x^as.length+y*hom f x y as
theorem appendZ {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(v:List A):
    hom f x y (v++[o.z])=x*hom f x y v:=by
  induction v with
  | nil=>simp[hom,laws.zero]
  | cons a as ih=>simp only[List.cons_append,hom,List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
                  rw[ih];ring
theorem scaleV {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(k:Int)(v:List A):
    hom f x y (v.map (o.mul k))=(k:ℚ)*hom f x y v:=by
  induction v with
  | nil=>simp[hom]
  | cons a as ih=>simp only[List.map_cons,hom,List.length_map,laws.mul,ih];ring
theorem zipV {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(v w:List A)(len:v.length=w.length):
    hom f x y (List.zipWith o.add v w)=hom f x y v+hom f x y w:=by
  induction v generalizing w with
  | nil=>cases w with | nil=>simp[hom] | cons a as=>simp at len
  | cons a as ih=>
    cases w with
    | nil=>simp at len
    | cons b bs=>
      have e:as.length=bs.length:=by simpa using len
      simp only[List.zipWith_cons_cons,hom,List.length_zipWith,e,Nat.min_self,laws.add,ih bs e];ring
private def linear {A:Type}(o:Lin A)(a b:Int)(v:List A):List A:=
  List.zipWith o.add ((v.map (o.mul a))++[o.z]) (o.z::v.map (o.mul b))
theorem linearLen {A:Type}(o:Lin A)(a b:Int)(v:List A):(linear o a b v).length=v.length+1:=by
  simp[linear]
theorem linearVal {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(a b:Int)(v:List A):
    hom f x y (linear o a b v)=((a:ℚ)*x+(b:ℚ)*y)*hom f x y v:=by
  unfold linear
  rw[zipV o f laws x y _ _ (by simp),appendZ o f laws,scaleV o f laws]
  simp only[hom,laws.zero,zero_mul,zero_add,scaleV o f laws];ring
theorem singletonVal {A:Type}(f:A→ℚ)(x y:ℚ)(a:A):hom f x y [a]=f a:=by simp[hom]
private def combine {A:Type}(o:Lin A)(a b c d:Int):List A→ List Int × List A
  | []=>([1],[])
  | a'::as=>
    let v:=combine o a b c d as
    (linear zi a b v.1,List.zipWith o.add (v.1.map (fun k=>o.mul k a')) (linear o c d v.2))
theorem combineLen {A:Type}(o:Lin A)(a b c d:Int)(v:List A):
    (combine o a b c d v).1.length=v.length+1 ∧ (combine o a b c d v).2.length=v.length:=by
  induction v with
  | nil=>exact ⟨rfl,rfl⟩
  | cons u us ih=>simp[combine,linearLen,ih.1,ih.2]
theorem scalarV {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(u:A)(ks:List Int):
    hom f x y (ks.map (fun k=>o.mul k u))=f u*hom (fun k:Int=>(k:ℚ)) x y ks:=by
  induction ks with
  | nil=>simp[hom]
  | cons a as ih=>simp only[List.map_cons,hom,List.length_map,laws.mul,ih];ring
theorem combineVal {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(x y:ℚ)(a b c d:Int)(v:List A):
    hom (fun k:Int=>(k:ℚ)) x y (combine o a b c d v).1=((a:ℚ)*x+(b:ℚ)*y)^v.length ∧
    hom f x y (combine o a b c d v).2=hom f ((a:ℚ)*x+(b:ℚ)*y) ((c:ℚ)*x+(d:ℚ)*y) v:=by
  induction v with
  | nil=>simp[combine,hom]
  | cons u us ih=>
    have lens:((combine o a b c d us).1.map (fun k=>o.mul k u)).length=(linear o c d (combine o a b c d us).2).length:=by
      rw[List.length_map,linearLen,(combineLen o a b c d us).1,(combineLen o a b c d us).2]
    constructor
    · simp only[combine,List.length_cons,linearVal zi _ ziLaws,ih.1,pow_succ];ring
    · simp only[combine,zipV o f laws x y _ _ lens,scalarV o f laws,linearVal o f laws,ih.1,ih.2,hom]
theorem homNN {A:Type}(f:A→ℚ){x y:ℚ}(hx:0≤ x)(hy:0≤ y)(p:List A)(ok:∀i∈p,0≤ f i):
    0≤ hom f x y p:=by
  induction p with
  | nil=>rfl
  | cons h t ih=>
    exact add_nonneg (mul_nonneg (ok h (List.mem_cons_self ..)) (pow_nonneg hx _))
      (mul_nonneg hy (ih (fun a ha=>ok a (List.mem_cons_of_mem _ ha))))
end Bernstein41

/- # Exact two-variable homogeneous positivity certificates
Each split covers the nonnegative coordinate cone by the two dyadic
subcones. Endpoints are included, and no continuity argument is used. -/
namespace Bernstein41
private abbrev Row:=List Int
private abbrev Mat:=List Row
private def plusR:Row→ Row→ Row
  | [],b=>b
  | a::as,[]=>a::as
  | a::as,b::bs =>(a+b)::plusR as bs
theorem plusNil (r:Row):plusR r []=r:=by cases r <;> rfl
private def ops:Lin Row:=⟨[],plusR,fun k r=>r.map (k*·)⟩
private def fixR:Nat→ Row→ Row
  | 0,_=>[]
  | n+1,[]=>0::fixR n []
  | n+1,h::t=>h::fixR n t
theorem fixLength (n:Nat)(r:Row):(fixR n r).length=n:=by
  induction n generalizing r with
  | zero=>rfl
  | succ k ih=>cases r <;> simp[fixR,ih]
theorem fixId (r:Row):fixR r.length r=r:=by induction r with | nil=>rfl | cons h t ih=>simp[fixR,ih]
theorem fixPlus (n:Nat)(r s:Row):
    fixR n (plusR r s)=List.zipWith (·+·) (fixR n r) (fixR n s):=by
  induction n generalizing r s with
  | zero=>rfl
  | succ k ih=>
    cases r with
    | nil=>
      cases s with
      | nil=>simpa only[plusR,fixR,List.zipWith_cons_cons,Int.zero_add,List.cons.injEq,true_and] using congrArg (List.cons (0:Int)) (ih [] [])
      | cons a t=>simpa only[plusR,fixR,List.zipWith_cons_cons,Int.zero_add] using congrArg (List.cons a) (ih [] t)
    | cons a t=>
      cases s with
      | nil=>simpa only[plusR,plusNil,fixR,List.zipWith_cons_cons,Int.add_zero] using congrArg (List.cons a) (ih t [])
      | cons b u=>simp only[plusR,fixR,List.zipWith_cons_cons,ih]
theorem fixScale (n:Nat)(k:Int)(r:Row):fixR n (r.map (k*·))=(fixR n r).map (k*·):=by
  induction n generalizing r with
  | zero=>rfl
  | succ n ih=>
    cases r with
    | nil=>simpa only[fixR,List.map_nil,List.map_cons,Int.mul_zero] using congrArg (List.cons (0:Int)) (ih [])
    | cons a t=>simp[fixR,ih]
private def evr (m:Nat)(x y:ℚ)(r:Row):ℚ:=hom (fun k:Int=>(k:ℚ)) x y (fixR (m+1) r)
theorem rowLaws (m:Nat)(x y:ℚ):Laws ops (evr m x y):=by
  constructor
  · have zz(n:Nat):hom (fun k:Int=>(k:ℚ)) x y (fixR n [])=0:=by
      induction n with | zero=>rfl | succ n ih=>simp[fixR,hom,ih]
    exact zz _
  · intro a b;unfold ops evr;rw[fixPlus]
    exact zipV zi _ ziLaws _ _ _ _ (by rw[fixLength,fixLength])
  · intro k a;unfold ops evr;rw[fixScale];exact scaleV zi _ ziLaws _ _ _ _
private def ev (m:Nat)(a:Mat)(x y u v:ℚ):ℚ:=hom (evr m u v) x y a
private def tTrans (a b c d:Int)(p:Mat):Mat:=(combine ops a b c d p).2
private def zTrans (m:Nat)(a b c d:Int)(p:Mat):Mat:=
  p.map fun r=>(combine zi a b c d (fixR (m+1) r)).2
theorem mapHom {A B:Type}(f:A→ℚ)(g:B→ℚ)(k:A→ B)(eq:∀a,g (k a)=f a)(x y:ℚ)(v:List A):
    hom g x y (v.map k)=hom f x y v:=by
  induction v with | nil=>rfl | cons a as ih=>simp[hom,eq,ih]
theorem tVal (m:Nat)(p:Mat)(a b c d:Int)(x y u v:ℚ):
    ev m (tTrans a b c d p) x y u v=ev m p ((a:ℚ)*x+(b:ℚ)*y) ((c:ℚ)*x+(d:ℚ)*y) u v:=
  (combineVal ops _ (rowLaws m u v) x y a b c d p).2
theorem zVal (m:Nat)(p:Mat)(a b c d:Int)(x y u v:ℚ):
    ev m (zTrans m a b c d p) x y u v=ev m p x y ((a:ℚ)*u+(b:ℚ)*v) ((c:ℚ)*u+(d:ℚ)*v):=by
  unfold ev zTrans
  apply mapHom
  intro r
  let k:=fixR (m+1) r;let f:=(combine zi a b c d k).2
  have len:f.length=m+1:=((combineLen zi a b c d k).2).trans (fixLength ..)
  have fr:fixR (m+1) f=f:=len ▸ fixId f
  change hom (fun n:Int=>(n:ℚ)) u v (fixR (m+1) f)=_
  rw[fr]
  exact (combineVal zi _ ziLaws u v a b c d k).2
private def nonnegMat (p:Mat):Bool:=p.all (fun r=>r.all (fun i=>decide (0≤ i)))
theorem nonnegEval (m:Nat)(p:Mat)(ok:nonnegMat p=true){x y u v:ℚ}
    (hx:0≤ x)(hy:0≤ y)(hu:0≤ u)(hv:0≤ v):0≤ ev m p x y u v:=by
  have rows:=List.all_eq_true.mp ok
  apply homNN _ hx hy;intro r hr
  have rz:=List.all_eq_true.mp (rows r hr)
  have fx(n:Nat)(a:Row)(nn:∀i∈a,0≤ i):∀i∈fixR n a,0≤ i:=by
    induction n generalizing a with
    | zero=>simp[fixR]
    | succ k ih=>
      cases a with
      | nil=>simp only[fixR,List.mem_cons,forall_eq_or_imp];exact ⟨le_rfl,ih [] (by simp)⟩
      | cons b bs=>
        simp only[fixR,List.mem_cons,forall_eq_or_imp]
        exact ⟨nn b (List.mem_cons_self ..),ih bs (fun i hi=>nn i (List.mem_cons_of_mem _ hi))⟩
  apply homNN _ hu hv;intro i hi
  exact_mod_cast fx (m+1) r (fun j hj=>of_decide_eq_true (rz j hj)) i hi
private inductive CertTree where
  | leaf
  | ts (l r:CertTree)
  | zs (l r:CertTree)
  deriving Repr
private def treeCheck (m:Nat)(τ:CertTree)(p:Mat):Bool:=match τ with
  | .leaf=>nonnegMat p
  | .ts l r=>treeCheck m l (tTrans 2 1 0 1 p) && treeCheck m r (tTrans 1 0 1 2 p)
  | .zs l r=>treeCheck m l (zTrans m 2 1 0 1 p) && treeCheck m r (zTrans m 1 0 1 2 p)
theorem treeSound (m:Nat)(τ:CertTree)(p:Mat)(ok:treeCheck m τ p=true){x y u v:ℚ}
    (hx:0≤ x)(hy:0≤ y)(hu:0≤ u)(hv:0≤ v):0≤ ev m p x y u v:=by
  induction τ generalizing p x y u v with
  | leaf=>exact nonnegEval m p ok hx hy hu hv
  | ts l r il ir=>
    rw[treeCheck,Bool.and_eq_true]at ok
    obtain ⟨hl,hr⟩:=ok
    by_cases h:y≤ x
    · have a:=il _ hl (show 0≤(x-y)/2 by linarith) hy hu hv
      rw[tVal]at a;convert a using 2 <;> ring
    · have a:=ir _ hr hx (show 0≤(y-x)/2 by linarith) hu hv
      rw[tVal]at a;convert a using 2 <;> ring
  | zs l r il ir=>
    rw[treeCheck,Bool.and_eq_true]at ok
    obtain ⟨hl,hr⟩:=ok
    by_cases h:v≤ u
    · have a:=il _ hl hx hy (show 0≤(u-v)/2 by linarith) hv
      rw[zVal]at a;convert a using 2 <;> ring
    · have a:=ir _ hr hx hy hu (show 0≤(v-u)/2 by linarith)
      rw[zVal]at a;convert a using 2 <;> ring
end Bernstein41

/- # Bridge from homogeneous controls to ordinary powers
The same exact reparametrization evaluated at (1,t),(1,z) recovers the
power expansion at (1−t,t),(1−z,z). -/
namespace Bernstein41
private def powerMat (m:Nat)(p:Mat):Mat:=zTrans m 1 (-1) 0 1 (tTrans 1 (-1) 0 1 p)
theorem powerVal (m:Nat)(p:Mat)(t z:ℚ):
    ev m (powerMat m p) 1 t 1 z=ev m p (1-t) t (1-z) z:=by
  unfold powerMat
  rw[zVal,tVal]
  norm_num only[Int.cast_one,Int.cast_neg,Int.cast_zero,mul_one,one_mul,zero_mul,zero_add,neg_one_mul]
  simp only[sub_eq_add_neg]
private def hor (x:ℚ):List Int→ℚ
  | []=>0
  | a::as=>(a:ℚ)+x*hor x as
private def hor2 (t z:ℚ):Mat→ℚ
  | []=>0
  | a::as=>hor z a+t*hor2 t z as
theorem horVal (x:ℚ)(a:Row):hom (fun i:Int=>(i:ℚ)) 1 x a=hor x a:=by
  induction a with
  | nil=>rfl
  | cons h t ih=>simp only[hom,hor,one_pow,mul_one,ih]
private def shaped (m:Nat)(p:Mat):Bool:=p.all (fun r=>decide (r.length=m+1))
theorem hor2Val (m:Nat)(p:Mat)(t z:ℚ)(shape:shaped m p=true):ev m p 1 t 1 z=hor2 t z p:=by
  unfold ev
  induction p with
  | nil=>rfl
  | cons a as ih=>
    have h: a.length=m+1 ∧ shaped m as=true:=by simpa only[shaped,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]using shape
    have q:evr m 1 z a=hor z a:=by
      unfold evr;rw[←h.1,fixId];exact horVal z a
    simp only[hom,hor2,one_pow,mul_one,q,ih h.2]
theorem powerNN (m:Nat)(tape:CertTree)(p b:Mat)(hd:treeCheck m tape p=true)
    (link:powerMat m p=b)(shape:shaped m b=true){t z:ℚ}
    (ht:0≤ t)(hT:t≤1)(hz:0≤ z)(hZ:z≤1):0≤ hor2 t z b:=by
  rw[←hor2Val m b t z shape,←link,powerVal]
  exact treeSound m tape p hd (sub_nonneg.mpr hT) ht (sub_nonneg.mpr hZ) hz
end Bernstein41

/- # Exact precomputed one-dimensional linear maps
Reusing the checked maps of the monomial basis makes each two-variable
box transition a pair of finite integer matrix multiplications. -/
namespace Bernstein41
private def sumWith {A:Type}(f:A→ℚ):List A→ List ℚ→ℚ
 | a::as,w::ws=>f a*w+sumWith f as ws
 | _,_=>0
theorem sumScale {A:Type}(f:A→ℚ)(q:ℚ)(a:List A)(b:List ℚ):
    sumWith f a (b.map (q*·))=q*sumWith f a b:=by
  induction a generalizing b with
  | nil=>simp[sumWith]
  | cons u us ih=>cases b with
    | nil=>simp[sumWith]
    | cons h t=>simp only[List.map_cons,sumWith,ih];ring
private def mon (n:Nat)(x y:ℚ):List ℚ:=match n with
 | 0=>[]
 | k+1=>x^k::(mon k x y).map (y*·)
theorem monVal {A:Type}(f:A→ℚ)(p:List A)(x y:ℚ):
    sumWith f p (mon p.length x y)=hom f x y p:=by
  induction p with|nil=>rfl|cons a as ih=>simp only[List.length_cons,mon,sumWith,sumScale,ih,hom]
private def dotMap {A:Type}(o:Lin A)(n:Nat):List Row→ List A→ List A
 | k::ks,p::ps=>List.zipWith o.add (k.map (fun i=>o.mul i p)) (dotMap o n ks ps)
 | _,_=>List.replicate n o.z
theorem dotLen {A:Type}(o:Lin A)(n:Nat)(k:List Row)(p:List A)(sh:∀r∈k,r.length=n):
    (dotMap o n k p).length=n:=by
  induction k generalizing p with
  | nil=>simp[dotMap]
  | cons u us ih=>cases p with
    | nil=>simp[dotMap]
    | cons h t=>
      simp only[dotMap,List.length_zipWith,List.length_map,sh u (List.mem_cons_self ..),
        ih t (fun a ha=>sh a (List.mem_cons_of_mem _ ha)),Nat.min_self]
theorem homZeros {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(n:Nat)(x y:ℚ):
    hom f x y (List.replicate n o.z)=0:=by
  induction n with|zero=>rfl|succ k ih=>simp[List.replicate_succ,hom,laws.zero,ih]
theorem dotVal {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(n:Nat)(k:List Row)(p:List A)(x y:ℚ)
    (sh:∀r∈k,r.length=n):
    hom f x y (dotMap o n k p)=sumWith f p (k.map (hom (fun i:Int=>(i:ℚ)) x y)):=by
  induction k generalizing p with
  | nil=>cases p <;> simp[dotMap,sumWith,homZeros o f laws]
  | cons u us ih=>cases p with
    | nil=>simp[dotMap,sumWith,homZeros o f laws]
    | cons a as=>
      have shk:∀s∈us,s.length=n:=fun s hs=>sh s (List.mem_cons_of_mem _ hs)
      have e:(u.map (fun i=>o.mul i a)).length=(dotMap o n us as).length:=by
        rw[List.length_map,sh u (List.mem_cons_self ..),dotLen o n us as shk]
      simp only[dotMap,List.map_cons,sumWith,zipV o f laws x y _ _ e,scalarV o f laws,ih as shk]
private def basis:Nat→ List Row
 | 0=>[]
 | k+1=>(1::List.replicate k 0)::(basis k).map (fun r=>(0:Int)::r)
theorem castZeros (k:Nat)(x y:ℚ):hom (fun i:Int=>(i:ℚ)) x y (List.replicate k 0)=0:=
  homZeros zi _ ziLaws k x y
theorem basisVals(n:Nat)(x y:ℚ):
    (basis n).map (hom (fun i:Int=>(i:ℚ)) x y)=mon n x y:=by
  induction n with
  | zero=>rfl
  | succ k ih=>
    simp only[basis,mon,List.map_cons,hom,List.length_replicate,Int.cast_one,one_mul,castZeros,mul_zero,add_zero]
    rw[←ih,List.map_map,List.map_map]
    congr 1;apply List.map_congr_left;intro r _;simp[hom]
private def basisMat (n:Nat)(a b c d:Int):Mat:= (basis n).map (fun r=>(combine zi a b c d r).2)
private structure Kernel (n:Nat)(a b c d:Int)(k:Mat):Prop where
  shape:∀r∈k,r.length=n
  vals:∀x y:ℚ,k.map (hom (fun i:Int=>(i:ℚ)) x y)=mon n ((a:ℚ)*x+(b:ℚ)*y) ((c:ℚ)*x+(d:ℚ)*y)
theorem kernelGood (n:Nat)(a b c d:Int)(k:Mat)(h:k=basisMat n a b c d)
    (sh:k.all (fun r=>decide (r.length=n))=true):Kernel n a b c d k:=by
  refine ⟨fun r hr=>of_decide_eq_true (List.all_eq_true.mp sh r hr),?_⟩
  intro x y
  rw[h,basisMat,List.map_map,←basisVals]
  apply List.map_congr_left;intro r _
  exact (combineVal zi _ ziLaws x y a b c d r).2
theorem dotToSub {A:Type}(o:Lin A)(f:A→ℚ)(laws:Laws o f)(n:Nat)(p:List A)(k:Mat)
    (a b c d:Int)(ok:Kernel n a b c d k)(len:p.length=n)(x y:ℚ):
    hom f x y (dotMap o n k p)=hom f ((a:ℚ)*x+(b:ℚ)*y) ((c:ℚ)*x+(d:ℚ)*y) p:=by
  rw[dotVal o f laws n k p x y ok.shape,ok.vals,←len,monVal]
private def matX (n:Nat)(k:Mat)(p:Mat):Mat:=dotMap ops n k p
private def matZ (m:Nat)(k:Mat)(p:Mat):Mat:=p.map (fun r=>dotMap zi (m+1) k (fixR (m+1) r))
theorem matXVal (m n:Nat)(k p:Mat)(a b c d:Int)(ok:Kernel n a b c d k)(len:p.length=n)(x y u v:ℚ):
    ev m (matX n k p) x y u v=ev m p ((a:ℚ)*x+(b:ℚ)*y) ((c:ℚ)*x+(d:ℚ)*y) u v:=
  dotToSub ops _ (rowLaws m u v) n p k a b c d ok len x y
theorem matZVal (m:Nat)(k p:Mat)(a b c d:Int)(ok:Kernel (m+1) a b c d k)(x y u v:ℚ):
    ev m (matZ m k p) x y u v=ev m p x y ((a:ℚ)*u+(b:ℚ)*v) ((c:ℚ)*u+(d:ℚ)*v):=by
  unfold ev matZ;apply mapHom;intro r
  let row:=fixR (m+1) r;let f:=dotMap zi (m+1) k row
  have len:f.length=m+1:=dotLen zi _ k row ok.shape
  have idr:fixR (m+1) f=f:=len ▸ fixId f
  change hom (fun n:Int=>(n:ℚ)) u v (fixR (m+1) f)=_
  rw[idr]
  exact dotToSub zi _ ziLaws (m+1) row k a b c d ok (fixLength ..) u v
end Bernstein41

/- # Exact tensor products of linear forms for short piecewise potentials -/
namespace DensityCell41
open Bernstein41
private abbrev Pair:=Int×Int
private def lv (s:Pair)(x y:ℚ):ℚ:=(s.1:ℚ)*x+(s.2:ℚ)*y
private def prodL:List Pair→ Row
  | []=>[1]
  | h::t=>linear zi h.1 h.2 (prodL t)
private def prodV (x y:ℚ):List Pair→ℚ
  | []=>1
  | h::t=>lv h x y*prodV x y t
theorem prodLen (a:List Pair):(prodL a).length=a.length+1:=by
  induction a with|nil=>rfl|cons h t ih=>simp only[prodL,linearLen,ih,List.length_cons]
theorem prodVal (a:List Pair)(x y:ℚ):hom (fun i:Int=>(i:ℚ)) x y (prodL a)=prodV x y a:=by
  induction a with|nil=>simp[prodL,prodV,hom]|cons t ts ih=>simp only[prodL,prodV,linearVal zi _ ziLaws,ih,lv]
private structure Term where
  c:Int
  X:List Pair
  Y:List Pair
  deriving Repr
private def asMat (t:Term):Mat:=(prodL t.X).map fun i=>(prodL t.Y).map ((t.c*i)*·)
private def asVal (t:Term)(x y z u:ℚ):ℚ:=(t.c:ℚ)*prodV x y t.X*prodV z u t.Y
theorem asLen (t:Term):(asMat t).length=t.X.length+1:=by rw[asMat,List.length_map,prodLen]
theorem asMatVal (m:Nat)(t:Term)(h:t.Y.length=m)(x y z u:ℚ):
    ev m (asMat t) x y z u=asVal t x y z u:=by
  let v:=prodL t.Y
  have vl:v.length=m+1:=h ▸ prodLen t.Y
  have row (i:Int):evr m z u (v.map ((t.c*i)*·))=((t.c:ℚ)*prodV z u t.Y)*(i:ℚ):=by
    let r:=v.map ((t.c*i)*·)
    have rl:r.length=m+1:=by dsimp only[r];rw[List.length_map,vl]
    have fr:fixR (m+1) r=r:=rl ▸ fixId r
    change hom (fun k:Int=>(k:ℚ)) z u (fixR (m+1) r)=_
    rw[fr];change hom (fun k:Int=>(k:ℚ)) z u (v.map (zi.mul (t.c*i)))=_
    rw[scaleV zi _ ziLaws];dsimp only[v];rw[prodVal,Int.cast_mul];ring
  have aux(a:Row):hom (fun i:Int=>((t.c:ℚ)*prodV z u t.Y)*(i:ℚ)) x y a=
      ((t.c:ℚ)*prodV z u t.Y)*hom (fun i:Int=>(i:ℚ)) x y a:=by
    induction a with|nil=>simp[hom]|cons i is ih=>simp only[hom,ih];ring
  unfold ev asMat asVal
  rw[mapHom _ _ _ row,aux,prodVal];ring
private def compile (n:Nat):List Term→ Mat
  | []=>List.replicate (n+1) []
  | t::ts=>List.zipWith ops.add (asMat t) (compile n ts)
private def val (x y z u:ℚ):List Term→ℚ
  | []=>0
  | t::ts=>asVal t x y z u+val x y z u ts
theorem compileLen (n:Nat)(a:List Term)(h:∀t∈a,t.X.length=n):(compile n a).length=n+1:=by
  induction a with
  | nil=>simp[compile]
  | cons t ts ih=>simp only[compile,List.length_zipWith,asLen,h t (List.mem_cons_self ..),ih (fun s sh=>h s (List.mem_cons_of_mem _ sh)),Nat.min_self]
theorem compileVal (n m:Nat)(a:List Term)(h:∀t∈a,t.X.length=n ∧ t.Y.length=m)(x y z u:ℚ):
    ev m (compile n a) x y z u=val x y z u a:=by
  induction a with
  | nil=>exact homZeros ops _ (rowLaws m z u) _ x y
  | cons t ts ih=>
    have hts:∀j∈ts,j.X.length=n ∧ j.Y.length=m:=fun j hj=>h j (List.mem_cons_of_mem _ hj)
    have ht:=h t (List.mem_cons_self ..)
    have lens:(asMat t).length=(compile n ts).length:=by rw[asLen,ht.1,compileLen n ts (fun j hj=>(hts j hj).1)]
    change hom _ x y (List.zipWith ops.add (asMat t) (compile n ts))=_
    rw[zipV ops _ (rowLaws m z u) x y _ _ lens]
    change ev m (asMat t) x y z u+ev m (compile n ts) x y z u=_
    rw[asMatVal _ _ ht.2,ih hts];rfl
private def check (n m:Nat)(a:List Term)(tr:CertTree):Bool:=
  a.all (fun t=>decide (t.X.length=n) && decide (t.Y.length=m)) && treeCheck m tr (compile n a)
theorem checkVal (n m:Nat)(a:List Term)(tr:CertTree)(ok:check n m a tr=true){x y z u:ℚ}
    (hx:0≤ x)(hy:0≤ y)(hz:0≤ z)(hu:0≤ u):0≤ val x y z u a:=by
  rw[check,Bool.and_eq_true]at ok
  have hs:∀t∈a,t.X.length=n ∧ t.Y.length=m:=by
    intro t ht;have hh:=List.all_eq_true.mp ok.1 t ht
    simpa only[Bool.and_eq_true,decide_eq_true_eq]using hh
  rw[←compileVal n m a hs];exact treeSound m tr _ ok.2 hx hy hz hu
end DensityCell41

/- # Exact deletion-polynomial compiler -/
namespace DensityCell41
private def e:Pair:=(1,1)
private def av (a:Pair)(x:ℚ):ℚ:=lv a (1-x) x
theorem evOne (x:ℚ):lv e (1-x) x=1:=by simp [e,lv]
private def capTerms (K D:Int)(S A V:Pair):List Term:=
  [⟨D^3,[S,S,e],[]⟩,⟨-8*K^2,[V,V,A],[]⟩]
private def parTerms (D:Int)(S T A V:Pair):List Term:=
  [⟨D^3,[S,e,e,e],[]⟩,⟨-25*D^2,[S,A,e,e],[]⟩,
   ⟨100*D,[T,V,A,e],[]⟩,⟨-50,[T,V,V,A],[]⟩]
private def bigTerms (K D:Int)(S T A V J B:Pair):List Term:=
  [⟨2*D^4,[S,S,T,T,e],[e,e]⟩, ⟨-4*D^4,[S,S,T,e,e],[e,J]⟩,
   ⟨2*D^4,[S,S,e,e,e],[J,J]⟩, ⟨32*K^4,[V,V,A,A,e],[e,e]⟩,
   ⟨-8*K^2*D,[V,V,S,A,T],[e,e]⟩, ⟨8*K^2*D,[V,V,S,A,e],[e,J]⟩,
   ⟨-4*K^2*D^3,[S,S,A,e,e],[e,e]⟩, ⟨4*K^2*D^3,[S,S,e,e,e],[B,e]⟩]
theorem capEval (K D:Int)(S A V:Pair)(x y:ℚ):
    val (1-x) x (1-y) y (capTerms K D S A V)=
    (D:ℚ)^3*(av S x)^2-8*(K:ℚ)^2*(av V x)^2*av A x:=by
  simp only [capTerms,val,asVal,prodV,evOne,av]
  push_cast
  ring
theorem parEval (D:Int)(S T A V:Pair)(x y:ℚ):
    val (1-x) x (1-y) y (parTerms D S T A V)=
    (D:ℚ)^3*av S x-25*(D:ℚ)^2*av S x*av A x+
    100*(D:ℚ)*av T x*av V x*av A x-50*av T x*(av V x)^2*av A x:=by
  simp only [parTerms,val,asVal,prodV,evOne,av]
  push_cast
  ring
theorem bigEval (K D:Int)(S T A V J B:Pair)(x y:ℚ):
    val (1-x) x (1-y) y (bigTerms K D S T A V J B)=
    2*(D:ℚ)^4*(av S x)^2*(av T x-av J y)^2+
    32*(K:ℚ)^4*(av V x)^2*(av A x)^2-
    8*(K:ℚ)^2*(D:ℚ)*(av V x)^2*av S x*av A x*(av T x-av J y)-
    4*(K:ℚ)^2*(D:ℚ)^3*(av S x)^2*av A x+
    4*(K:ℚ)^2*(D:ℚ)^3*(av S x)^2*av B y:=by
  simp only [bigTerms,val,asVal,prodV,evOne,av]
  push_cast
  ring
end DensityCell41

namespace DensityAffine42
open Bernstein41 DensityCell41
private def coefficients:List Int:=[4000000, 4499963, 5142137, 5806083, 6423557, 7232567, 8041577, 8850587, 9659597, 10468607, 11392970, 12487479, 13456947, 14399723, 15139133, 16070562, 17589399]
private def prices:List Int:=[99999876, 100004814, 99999770, 99999702, 98029238, 103389048, 105373004, 100923104, 107005340, 100674564, 99999276, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000]
private def d:Int:=100000000
private def k:Nat:=16
private def idx (i:Nat):Pair:=(i,i+1)
private def sh (i:Nat):Pair:=(k+i,k+i+1)
private def adjacent (v:List Int)(i:Nat):Pair:=(v[i]?.getD 0,v[i+1]?.getD 0)
private def cap (i:Nat):List Term:=capTerms k d (sh i) (adjacent coefficients i) (adjacent prices i)
private def par (i:Nat):List Term:=parTerms d (sh i) (idx i) (adjacent coefficients i) (adjacent prices i)
private def big (i j:Nat):List Term:=bigTerms k d (sh i) (idx i) (adjacent coefficients i) (adjacent prices i) (idx j) (adjacent coefficients j)
private def capTape:List CertTree:=[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf]
private def parTape:List CertTree:=[.leaf,(.ts .leaf (.ts .leaf (.ts .leaf .leaf))),(.ts (.ts (.ts .leaf .leaf) .leaf) .leaf),.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf]
private def bigTape:List (List CertTree):=[[.leaf],[.leaf,.leaf],[.leaf,.leaf,.leaf],[(.zs .leaf (.zs .leaf .leaf)),.leaf,.leaf,.leaf],[(.ts .leaf .leaf),(.zs (.zs (.ts (.zs (.ts .leaf .leaf) .leaf) (.zs .leaf (.ts (.zs .leaf .leaf) .leaf))) (.ts .leaf (.zs (.ts (.zs .leaf .leaf) (.zs .leaf .leaf)) (.ts .leaf (.zs .leaf .leaf))))) .leaf),.leaf,.leaf,.leaf],[.leaf,(.zs (.zs .leaf (.ts (.zs .leaf (.ts .leaf .leaf)) .leaf)) (.zs (.ts (.zs (.ts (.zs (.ts .leaf .leaf) (.ts .leaf .leaf)) .leaf) (.ts (.zs .leaf .leaf) (.zs .leaf .leaf))) .leaf) (.ts (.zs (.ts .leaf (.zs .leaf .leaf)) .leaf) (.zs .leaf (.ts (.zs .leaf .leaf) .leaf))))),(.zs (.ts .leaf (.zs (.ts .leaf .leaf) .leaf)) .leaf),.leaf,.leaf,.leaf],[.leaf,.leaf,(.zs (.zs .leaf .leaf) (.ts .leaf .leaf)),(.zs (.zs .leaf (.zs .leaf (.zs .leaf .leaf))) .leaf),.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,(.zs (.zs .leaf (.zs .leaf (.ts (.zs .leaf (.ts .leaf .leaf)) .leaf))) (.zs (.ts (.zs (.ts .leaf .leaf) (.ts .leaf .leaf)) .leaf) (.ts .leaf (.zs (.ts .leaf .leaf) (.ts .leaf (.zs .leaf .leaf)))))),(.ts .leaf (.ts .leaf .leaf)),.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,(.ts (.ts .leaf .leaf) .leaf),(.ts (.ts .leaf .leaf) .leaf),.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf],[.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf]]
private def capTree(i:Nat):CertTree:=capTape[i]?.getD .leaf
private def parTree(i:Nat):CertTree:=parTape[i]?.getD .leaf
private def bigTree(i j:Nat):CertTree:=((bigTape[i]?.getD [])[j]?).getD .leaf
private def checkRow(i:Nat):Bool:=check 3 0 (cap i) (capTree i) && check 4 0 (par i) (parTree i) && (List.range (i+1)).all (fun j=>check 5 2 (big i j) (bigTree i j))
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row00:checkRow 0=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row01:checkRow 1=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row02:checkRow 2=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row03:checkRow 3=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row04:checkRow 4=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row05:checkRow 5=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row06:checkRow 6=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row07:checkRow 7=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row08:checkRow 8=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row09:checkRow 9=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row10:checkRow 10=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row11:checkRow 11=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row12:checkRow 12=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row13:checkRow 13=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row14:checkRow 14=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem row15:checkRow 15=true:=by decide +kernel
end DensityAffine42

namespace DensityAffine42
theorem table(i:Nat)(hi:i<16):checkRow i=true:=by
  interval_cases i
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end DensityAffine42

/- # A genuine 16-cell grid covering [0,1], including both endpoints -/
namespace DensityAffine42
open DensityCell41
private def place(t:ℚ):Nat:=min ⌊16*t⌋₊ 15
private def localX(t:ℚ):ℚ:=16*t-place t
private def interp (a:List Int)(t:ℚ):ℚ:=av (adjacent a (place t)) (localX t)/(d:ℚ)
private def H:=interp coefficients
private def P:=interp prices
theorem index_bound(t:ℚ):place t<16:=lt_of_le_of_lt (min_le_right ..) (by decide)
theorem index_mono {t u:ℚ}(h:t≤ u):place t≤ place u:=by
  unfold place;exact min_le_min_right _ (Nat.floor_mono (by linarith only[h]))
theorem local_bounds {t:ℚ}(ht:0≤ t)(hT:t≤1):0≤ localX t ∧ localX t≤1:=by
  have f:=Nat.floor_le (show 0≤16*t by linarith only[ht])
  have g:=Nat.lt_floor_add_one (16*t)
  unfold localX place
  by_cases b:⌊16*t⌋₊≤15
  · rw[min_eq_left b];constructor <;> linarith only[f,g]
  · rw[min_eq_right (le_of_not_ge b)]
    norm_num
    have ge:(15:ℚ)≤(⌊16*t⌋₊:ℚ):=by exact_mod_cast le_of_not_ge b
    constructor <;> linarith only[ge,f,hT]
theorem indexValue(t:ℚ):av (idx (place t)) (localX t)=16*t:=by
  simp only [av,lv,idx,localX]
  push_cast
  ring
theorem shoreValue(t:ℚ):av (sh (place t)) (localX t)=16*(1+t):=by
  simp only [av,lv,sh,localX,k]
  push_cast
  ring
theorem potValue(t:ℚ):av (adjacent coefficients (place t)) (localX t)=100000000*H t:=by
  unfold H interp d
  ring
theorem priceValue(t:ℚ):av (adjacent prices (place t)) (localX t)=100000000*P t:=by
  unfold P interp d
  ring
theorem hZero:H 0=1/25:=by norm_num [H,interp,place,localX,coefficients,adjacent,av,lv,d]
theorem hOne:H 1=(17589399:ℚ)/100000000:=by norm_num [H,interp,place,localX,coefficients,adjacent,av,lv,d]
end DensityAffine42

/- # The piecewise-linear deletion-price certificate, joined over all cells -/
namespace DensityAffine42
open DensityCell41
theorem capOK (i:Nat)(hi:i<16):check 3 0 (cap i) (capTree i)=true:=by
  have t:=table i hi
  simp only[checkRow,Bool.and_eq_true]at t
  exact t.1.1
theorem parOK (i:Nat)(hi:i<16):check 4 0 (par i) (parTree i)=true:=by
  have t:=table i hi
  simp only[checkRow,Bool.and_eq_true]at t
  exact t.1.2
theorem bigOK (i j:Nat)(hi:i<16)(hj:j≤ i):check 5 2 (big i j) (bigTree i j)=true:=by
  have t:=table i hi
  simp only[checkRow,Bool.and_eq_true]at t
  exact List.all_eq_true.mp t.2 j (List.mem_range.mpr (by omega))
theorem cert : DensityPrice41.Cert (1/25) H P:=by
  refine ⟨hZero,?_,?_,?_⟩
  · intro t ht hT
    obtain ⟨hz,ho⟩:=local_bounds ht hT
    have v:=checkVal _ _ _ _ (capOK (place t) (index_bound _)) (sub_nonneg.mpr ho) hz
      (show 0≤1-(0:ℚ) by norm_num) (show (0:ℚ)≤0 by norm_num)
    rw[cap,capEval,shoreValue,priceValue,potValue]at v
    norm_num only[k,d,Nat.cast_ofNat,Int.cast_natCast,Int.cast_ofNat]at v
    linarith only[v]
  · intro t ht hT
    obtain ⟨hz,ho⟩:=local_bounds ht hT
    have v:=checkVal _ _ _ _ (parOK (place t) (index_bound _)) (sub_nonneg.mpr ho) hz
      (show 0≤1-(0:ℚ) by norm_num) (show (0:ℚ)≤0 by norm_num)
    rw[par,parEval,shoreValue,indexValue,priceValue,potValue]at v
    norm_num only[k,d,Nat.cast_ofNat,Int.cast_natCast,Int.cast_ofNat]at v
    linarith only[v]
  · intro t z ht hT hz hZ
    let u:=t*(1-z)
    have hu:0≤ u:=mul_nonneg ht (sub_nonneg.mpr hZ)
    have ul:u≤ t:=by dsimp only[u];nlinarith only[mul_nonneg ht hz]
    obtain ⟨xl,xh⟩:=local_bounds ht hT
    obtain ⟨yl,yh⟩:=local_bounds hu (ul.trans hT)
    have v:=checkVal _ _ _ _ (bigOK (place t) (place u) (index_bound _) (index_mono ul))
      (sub_nonneg.mpr xh) xl (sub_nonneg.mpr yh) yl
    rw[big,bigEval,shoreValue,indexValue,indexValue,priceValue,potValue,potValue]at v
    norm_num only[k,d,Nat.cast_ofNat,Int.cast_natCast,Int.cast_ofNat]at v
    change 0≤2*((1+t)/2)^2*(t*z/2)^2+2*(P t)^2*(H t)^2-
      2*(P t)^2*((1+t)/2)*H t*(t*z/2)-((1+t)/2)^2*H t+((1+t)/2)^2*H u
    have du:t-u=t*z:=by dsimp only[u];ring
    have dm:16*t-16*u=16*(t*z):=by linarith only[du]
    rw[dm]at v
    linarith only[v]
end DensityAffine42

/- Global support line for the calibrated deletion potential. -/
namespace DensityPair42
open DensityCell41 DensityAffine42
theorem lineCell (i:Nat)(hi:i<16)(x:ℚ)(hx:0≤ x)(hx':x≤1):
    a+b*((i:ℚ)+x)/16 ≤ DensityCell41.av (adjacent coefficients i) x / 100000000:=by
  interval_cases i <;> norm_num [a,b,DensityCell41.av,lv,adjacent,coefficients] <;> linarith only[hx,hx']
theorem line {t:ℚ}(ht:0≤ t)(hT:t≤1):a+b*t≤ H t:=by
  obtain ⟨h0,h1⟩:=local_bounds ht hT
  have v:=lineCell (place t) (index_bound _) (localX t) h0 h1
  have eq:((place t:ℚ)+localX t)/16=t:=by unfold localX;ring
  change _≤ DensityCell41.av (adjacent coefficients (place t)) (localX t)/(100000000:ℚ)
  calc a+b*t = a+b*((place t:ℚ)+localX t)/16:=by nth_rw 1 [←eq];ring
       _ ≤ _:=v
end DensityPair42

/- # The 3/16 theorem for every normalized rationally weighted triangle-free graph. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem weighted(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀i,0≤ w i)(mw:total w=1)
    (low:form G w w≤3/16):Good G w:=by
  by_cases sm:∀i,load G w i≤2/7
  · obtain ⟨i,j,h⟩:=selectPair G tri w wn mw rfl low sm
    let u:=rest G w i j
    let p:=form G w w
    let t:=2*total u-1
    let W:=(load G w i-p)+(load G w j-p)
    have box:=boxRest G w wn i j
    have cap:form G u u≤ a+b*t-loss*W^2:=h
    have uz:∀k,0≤ u k:=fun k=>(box k).1
    have so:total u≤1:=(upperSize G w wn i j).trans_eq mw
    by_cases half:1/2≤ total u
    · have tz:0≤ t:=by dsimp only[t];linarith
      have tone:t≤1:=by dsimp only[t];linarith
      have g:=line tz tone
      have pos:0≤ loss*W^2:=mul_nonneg (by norm_num[loss]) (sq_nonneg _)
      have good:form G u u≤ DensityAffine42.H t:=by linarith only[cap,g,pos]
      obtain ⟨f,fb,sz,e⟩:=DensityPrice41.arbitrary G tri DensityAffine42.cert (by norm_num) u uz half so good
      exact ⟨f,fun k=>⟨(fb k).1,(fb k).2.trans (box k).2⟩,sz,e⟩
    · have d:=loSize G w wn mw i j
      have tl:1-2*(load G w i+load G w j)≤ t:=by change _≤ total u at d;dsimp only[t];linarith
      exact repair G w u box mw (le_of_not_ge half) sm (cap.trans (restoreLine low tl))
  · push Not at sm
    obtain ⟨i,hi⟩:=sm
    exact largeDegree G tri w wn mw (low.trans (by norm_num)) i hi.le
end
end DensityPair42

/- # Finite rounding, with no error term or divisibility hypothesis. -/
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32 DensityLoad41 DensityPrice41
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem constDeg(G:SimpleGraph V)(u:ℚ)(i:V):
    load G (fun j=>u*unit V j) i=u*(G.degree i:ℚ):=by
  classical
  unfold load
  have eq:(∑j,if G.Adj i j then u*unit V j else 0)=∑j∈G.neighborFinset i,u:=by
    have eq:univ.filter (G.Adj i)=G.neighborFinset i:=by ext v;simp
    rw[←eq,sum_filter];simp only[unit,mul_one]
  rw[eq];simp[mul_comm]
theorem roundGood(G:SimpleGraph V){n:ℚ}(np:0< n)(nc:n=(Fintype.card V:ℚ))
    (ok:Good G (fun i=>(1/n)*(unit V i))):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  obtain ⟨x,box,half,en⟩:=ok
  let y:V→ℚ:=fun i=>n*x i
  have boxy(i:V):0≤ y i ∧ y i≤1:=by
    refine ⟨mul_nonneg np.le (box i).1,?_⟩
    calc y i ≤ n*((1/n)*unit V i):=mul_le_mul_of_nonneg_left (box i).2 np.le
         _ = 1:=by dsimp only[unit];field_simp
  have size:total y=n/2:=by dsimp only[y];rw[scaleTotal,half];ring
  have need:((Fintype.card V/2:ℕ):ℚ)≤ total y:=by
    rw[size,nc];apply (le_div_iff₀ (by norm_num)).mpr;exact_mod_cast Nat.div_mul_le_self (Fintype.card V) 2
  obtain ⟨S,cs,ce⟩:=roundAtMost G y boxy _ need
  have bnd:=mul_le_mul_of_nonneg_left en (sq_nonneg n)
  have twoE:2*E G y=n^2*form G x x:=by dsimp only[y,E];rw[scaleSquare];ring
  have qty:50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[ce,twoE,bnd]
  rw[nc]at qty;exact ⟨S,cs,by exact_mod_cast qty⟩
theorem finite(G:SimpleGraph V)(tri:G.CliqueFree 3)
    (situ:32*G.edgeSet.ncard≤3*(Fintype.card V)^2 ∨
       (21*G.edgeSet.ncard≤2*(Fintype.card V)^2 ∧ ∃i,2*Fintype.card V≤7*G.degree i)):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  let n:ℚ:=Fintype.card V
  by_cases z:Fintype.card V=0
  · have eq:((G.induce ((∅:Finset V):Set V)).edgeSet.ncard)=0:=by
      have e:=SeparatorRound32.two_mul_induce G (∅:Finset V);simp at e
      exact e
    refine ⟨(∅:Finset V),by simp[z],?_⟩;rw[eq];simp
  have np:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero z
  let w:V→ℚ:=fun i=>(1/n)*(unit V i)
  have nn(i:V):0≤ w i:=by dsimp only[w,unit];positivity
  have mw:total w=1:=by dsimp only[w];rw[scaleTotal,unitTotal];change 1/n*n=1;field_simp
  have normalized:n^2*form G w w=2*(G.edgeSet.ncard:ℚ):=by
    dsimp only[w];rw[scaleSquare,unitEdges];field_simp
  apply roundGood G np rfl
  change Good G w
  have pos:0< n^2:=sq_pos_of_pos np
  rcases situ with lo|⟨hi,i,dd⟩
  · have rat:32*(G.edgeSet.ncard:ℚ)≤3*n^2:=by dsimp only[n];exact_mod_cast lo
    apply weighted G tri w nn mw
    apply le_of_mul_le_mul_left _ pos
    linarith only[rat,normalized]
  · have rat:21*(G.edgeSet.ncard:ℚ)≤2*n^2:=by dsimp only[n];exact_mod_cast hi
    have de:2*n≤7*(G.degree i:ℚ):=by dsimp only[n];exact_mod_cast dd
    have pp:form G w w≤4/21:=by apply le_of_mul_le_mul_left _ pos;linarith only[rat,normalized]
    apply largeDegree G tri w nn mw pp i
    dsimp only[w];rw[constDeg]
    apply le_of_mul_le_mul_left _ np
    have eq:n*(1/n*(G.degree i:ℚ))=G.degree i:=by field_simp
    linarith only[eq,de]
end
end DensityPair42

/- # The 3/16 ordered-density region, with a large-degree extension to 4/21. -/
open Finset SimpleGraph
open scoped Classical
private def Sparse {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Set V,
 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private theorem finish {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V)(c:S.card=Fintype.card V/2)
 (e:50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Sparse G:=by
  refine ⟨S,?_,e⟩;rw[Set.ncard_coe_finset,c];omega
/-- Residual ordered density above 3/16, with every degree below 2n/7. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V), G.CliqueFree 3 →
  3*(Fintype.card V)^2<32*G.edgeSet.ncard → (∀i,7*G.degree i<2*Fintype.card V) → Sparse G
/-- Residual ordered density above 4/21 with a vertex of degree at least 2n/7. -/
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V), G.CliqueFree 3 →
  2*(Fintype.card V)^2<21*G.edgeSet.ncard → (∃i,2*Fintype.card V≤7*G.degree i) → Sparse G
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
  intro small large V inst G bad tri
  classical
  suffices s:Sparse G by obtain ⟨S,c,e⟩:=s;exact (not_lt_of_ge e) (bad S c)
  by_cases low:32*G.edgeSet.ncard≤3*(Fintype.card V)^2
  · obtain ⟨S,c,e⟩:=DensityPair42.finite G tri (Or.inl low);exact finish G S c e
  · by_cases sm:∀i,7*G.degree i<2*Fintype.card V
    · exact small V G tri (lt_of_not_ge low) sm
    · push Not at sm
      by_cases mid:21*G.edgeSet.ncard≤2*(Fintype.card V)^2
      · obtain ⟨S,c,e⟩:=DensityPair42.finite G tri (Or.inr ⟨mid,sm⟩);exact finish G S c e
      · exact large V G tri (lt_of_not_ge mid) sm

end OMA.R_Erdos128_erdos_128_R42
