import OMAReductions.R_Erdos128_erdos_128_R36
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-
# Four exact half-mass regions of the sharp three-matching H1

Every oriented weighted profile lies in one of four explicit regions,
obtained by branching on mask 31 and then 158 or 357. These are precisely
the two initial levels of the complete verified 259-leaf tree. The four
children contain respectively 71, 62, 88, 38 exact terminal chambers. No
new mathematical conjecture beyond these exact already checked local
certificates is introduced. This is a resource-conscious alternative to
one monolithic H1 proof, with unchanged real arithmetic and no batch.
-/
namespace OMA.R_Erdos128_erdos_128_R36_H1_R1
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec (n:ℕ):=Fin n→ℤ
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def out (a b:Vec n):Mat n:=fun i j=> a i*b j
private def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
private def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
private def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Wt (n:ℕ):=Fin n→ℝ
private def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
private def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
private def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=> x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=> y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=> x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=> x i+spike k t i) (fun i=> x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
private def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
private def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
private def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
private def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
private def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
private noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=> restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
end H14Moment

/- A physical subset containing at least half the total load can be scaled
without changing relative weights. Its exact homogeneous margin is the
'dilated half' row in the old finite-host certificate banks. -/
namespace ErdosPhysicalShrink25
open Finset H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=> t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
end ErdosPhysicalShrink25


namespace HostPhysical29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private abbrev W := Wt n
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
private def vmask(s:ℕ):Vec n:=indicator (sites s)
private def one : Vec n:=fun _=>1
private def getrow(a:Array ℤ):Vec n:=fun i=> a[i.val]?.getD 0
private def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem maskNonneg(s:ℕ)(w:Wt n)(nn:∀i,0≤ w i):0≤ mass s w:=by
 rw[massEq];exact sum_nonneg fun i _=> nn i
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=> nn i
theorem lvale (v:Vec n)(w:Wt n):lval v w=∑i,(v i:ℝ)*w i:=rfl
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
theorem lMono(a b:Vec n)(w:Wt n)(nn:∀i,0≤ w i)(le:∀i,a i≤ b i):lval a w≤ lval b w:=by
 unfold lval;apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (nn i)

theorem productSound (a b:Vec n)(w:Wt n)(pa:0≤ lval a w)(pb:0≤ lval b w):0≤ qval (sym a b) w:=by
 rw[valSym];positivity
theorem strictProduct(a b:Vec n)(w:Wt n)(pa:0< lval a w)(pb:0< lval b w):0< qval (sym a b) w:=by
 rw[valSym];positivity
private def pivotRow(A:Mat n)(s:ℕ)(k:Fin n):Mat n:=fun i j=>25*cand A k (sites s) i j+(-2)*normMat n i j
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]

end HostPhysical29

namespace BalancedPairScalar32
/- Feasible equalized split of a remaining mass over two arbitrary
capacities; the cross-load imbalance is bounded by an exact square. -/
theorem split(r a b p q l:ℝ)(rn:0≤ r)(an:0≤ a)(bn:0≤ b)(cap:r≤ a+b)(lp:0< l):
 ∃x y:ℝ,0≤ x∧x≤ a∧0≤ y∧y≤ b∧x+y=r∧
 p*x+q*y≤ r*(p+q)/2+(l*(p-q)+(a-b)/l)^2/8∧x*y≤ r^2/4:=by
 let t:ℝ:=(r+a-b)/2
 let x:ℝ:=min r (max 0 t)
 let y:ℝ:=r-x
 have xn:0≤ x:=le_min rn (le_max_left _ _)
 have xr:x≤ r:=min_le_left _ _
 have xa:x≤ a:=le_trans (min_le_right _ _) (max_le an (by dsimp[t];linarith only[cap]))
 have yb:y≤ b:=by
  have d:r-b≤ x:=le_min (by linarith only[bn]) (le_trans (by dsimp[t];linarith only[cap]) (le_max_right _ _))
  unfold y;linarith only[d]
 have yn:0≤ y:=sub_nonneg.mpr xr
 have ms:x+y=r:=by unfold y;ring
 let u:ℝ:=x-r/2
 let α:ℝ:=p-q
 let β:ℝ:=a-b
 have eq:p*x+q*y=r*(p+q)/2+α*u:=by unfold α u y;ring
 have e:(l*α+β/l)^2=(l*α-β/l)^2+4*α*β:=by field_simp [lp.ne'];ring
 have sq:=sq_nonneg (l*α-β/l)
 have cross:α*u≤(l*α+β/l)^2/8:=by
  by_cases hb:0≤β
  · have u0:0≤ u:=by
     have t0:r/2≤ t:=by unfold t β at *;linarith only[hb]
     have zx:r/2≤ x:=le_min (by linarith only[rn]) (le_trans t0 (le_max_right _ _))
     unfold u;linarith only[zx]
    have u1:u≤β/2:=by
     have tn:0≤ t:=by unfold t β at *;linarith only[rn,hb]
     have xt:x≤ t:=by unfold x;rw[max_eq_right tn];exact min_le_right _ _
     unfold u β t at *;linarith only[xt]
    by_cases ha:0≤α
    · have h:=mul_le_mul_of_nonneg_left u1 ha
      rw[e];nlinarith only[h,sq]
    · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) u0
      exact le_trans h (div_nonneg (sq_nonneg _) (by norm_num))
  · have hb':β≤0:=le_of_not_ge hb
    have u0:u≤0:=by
     have tt:t≤ r/2:=by unfold t β at *;linarith only[hb']
     have xx:x≤ r/2:=le_trans (min_le_right _ _) (max_le (by linarith only[rn]) tt)
     unfold u;linarith only[xx]
    have u1:β/2≤ u:=by
     have tr:t≤ r:=by unfold t β at *;linarith only[rn,hb']
     have tx:t≤ x:=le_min tr (le_max_right _ _)
     unfold u β t at *;linarith only[tx]
    by_cases ha:α≤0
    · have h:=mul_le_mul_of_nonpos_left u1 ha
      rw[e];nlinarith only[h,sq]
    · have h:=mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) u0
      exact le_trans h (div_nonneg (sq_nonneg _) (by norm_num))
 refine ⟨x,y,xn,xa,yn,yb,ms,?_,?_⟩
 · rw[eq];change _≤ r*(p+q)/2+(l*α+β/l)^2/8;linarith only[cross]
 · rw[←ms];nlinarith only[sq_nonneg (x-y)]
end BalancedPairScalar32

namespace HostBalancedPair32
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
variable {n:ℕ}
private def unitVec(i:Fin n):Vec n:=fun j=> if j=i then 1 else 0
private def remVec(s:Nat):Vec n:=fun j=>1-2*vmask s j
private def loadSum(A:Mat n)(s:Nat)(i j:Fin n):Vec n:=fun k=> nbrMask A i (sites s) k+nbrMask A j (sites s) k
private def imbalance(A:Mat n)(s:Nat)(i j:Fin n):Vec n:=fun k=> nbrMask A i (sites s) k-nbrMask A j (sites s) k+unitVec i k-unitVec j k
lemma unitEval(i:Fin n)(w:Wt n):lval (unitVec i) w=w i:=by simp [lval,unitVec,ite_mul]
lemma remEval(s:Nat)(w:Wt n):lval (remVec s) w=totalW w-2*mass s w:=by
 simp only[lval,remVec,mass,totalW,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum]
lemma loadEval(A:Mat n)(s:Nat)(i j:Fin n)(w:Wt n):
 lval (loadSum A s i j) w=dotA A i (H14Moment.restrict (sites s) w)+dotA A j (H14Moment.restrict (sites s) w):=by
 unfold loadSum;rw[lAdd,nbrL,nbrL]
lemma imbalanceEval(A:Mat n)(s:Nat)(i j:Fin n)(w:Wt n):
 lval (imbalance A s i j) w=dotA A i (H14Moment.restrict (sites s) w)-dotA A j (H14Moment.restrict (sites s) w)+w i-w j:=by
 have e:lval (imbalance A s i j) w=lval (nbrMask A i (sites s)) w-lval (nbrMask A j (sites s)) w+lval (unitVec i) w-lval (unitVec j) w:=by
  simp [lval,imbalance,Int.cast_sub,Int.cast_add,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
 rw[e,nbrL,nbrL,unitEval,unitEval]
/- Twice the natural polynomial row. The sole extra term for an adjacent
pair is the exact universal upper bound on the new internal ordered edge. -/
private def balancedRow(A:Mat n)(s:Nat)(i j:Fin n):Mat n:=fun u v=>
 400*masked A (sites s) u v+100*sym (remVec s) (loadSum A s i j) u v+50*sym (imbalance A s i j) (imbalance A s i j) u v+
 (25*A i j)*sym (remVec s) (remVec s) u v+(-16)*normMat n u v
lemma dotAddSpike(A:Mat n)(i j:Fin n)(t:ℝ)(z:Wt n):dotA A i (fun k=> z k+spike j t k)=dotA A i z+(A i j:ℝ)*t:=by
 simp [dotA,spike,mul_add,sum_add_distrib,mul_ite]
end HostBalancedPair32

namespace ThreeMatchPhysical37
open Finset H14Moment HostPhysical29 HostBalancedPair32
private abbrev W:=Wt 10
private abbrev R:=Vec 10
private def G(i:Fin 10):Nat:=#[896,80,40,68,34,20,10,1,1,1][i.val]!
private def A:Mat 10:=fun i j=> if (G i).testBit j.val then 1 else 0
private def M(i:Fin 3):Nat:=#[159,359,633][i.val]!
lemma sy:∀i j,A i j=A j i:=by decide +kernel
lemma loop:∀i,A i i=0:=by decide +kernel
lemma nonneg:∀i j,0≤ A i j:=by decide +kernel
lemma size:∀m:Fin 3,(sites (M m):Finset (Fin 10)).card=6:=by decide +kernel
lemma neighbor (m:Fin 3)(i:Fin 10)(hi:i∈sites (M m)):
 ∃j∈sites (M m),∀k∈sites (M m),A i k=(if j=k then 1 else 0):=by
 have all:∀m:Fin 3,∀i:Fin 10,i∈sites (M m)→∃j∈sites (M m),∀k∈sites (M m),A i k=(if j=k then 1 else 0):=by decide +kernel
 exact all m i hi
private def Goal(w:W):Prop:=∃m:Fin 3,∃x:W,(∀i,0≤ x i∧x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2∧∀i∉sites (M m),x i=0
private abbrev Cap(w:W):Prop:=∀i,160*w i≤19*totalW w
lemma massBound(w:W)(cap:Cap w)(s:Finset (Fin 10)):
 160*(∑i∈s,w i)≤19*(s.card:ℝ)*totalW w:=by
 have h:=sum_le_sum (s:=s) (fun i _=> cap i)
 rw[←mul_sum] at h
 simpa only[sum_const,nsmul_eq_mul,←mul_assoc,mul_comm (s.card:ℝ) (19:ℝ)] using h
lemma small(w:W)(nn:∀i,0≤ w i)(cap:Cap w)(s:Nat)(hc:(sites s:Finset (Fin 10)).card≤4):2*mass s w≤ totalW w:=by
 have b:=massBound w cap (sites s);rw[←massEq] at b
 have tp:0≤ totalW w:=sum_nonneg (fun i _=> nn i)
 have c:(sites s:Finset (Fin 10)).card ≤ 4:=hc
 have c2:((sites s:Finset (Fin 10)).card:ℝ)≤4:=by exact_mod_cast c
 have mm:=mul_le_mul_of_nonneg_right c2 tp
 nlinarith only[b,mm,tp]
lemma large(w:W)(nn:∀i,0≤ w i)(cap:Cap w)(m:Fin 3):totalW w≤2*mass (M m) w:=by
 let s:Finset (Fin 10):=sites (M m)
 have c0:∀ m:Fin 3,((sites (M m):Finset (Fin 10))ᶜ).card=4:=by decide +kernel
 have c:(sᶜ:Finset (Fin 10)).card=4:=c0 m
 have b:=massBound w cap sᶜ;rw[c] at b;norm_num at b
 have h:(∑i∈s,w i)+(∑i∈sᶜ,w i)=totalW w:=sum_add_sum_compl s w
 rw[←massEq]at h
 have tp:0≤ totalW w:=sum_nonneg (fun i _=> nn i)
 linarith only[b,h,tp]
lemma zeroTotal(w:W)(nn:∀i,0≤ w i)(tz:totalW w=0):Goal w:=by
 refine ⟨0,fun _=>0,fun i=>⟨le_rfl,nn i⟩,?_,?_,fun i _=> rfl⟩ <;> simp [tz,totalW,qval]
lemma badCost(w:W)(bad:¬Goal w)(m:Fin 3)(x:W)(bd:∀i,0≤ x i∧x i≤ w i)(ms:totalW x=totalW w/2)(support:∀i∉sites (M m),x i=0):
 (totalW w)^2<25*qval A x:=lt_of_not_ge (fun e=> bad ⟨m,x,bd,ms,e,support⟩)
lemma pivot(w:W)(nn:∀i,0≤ w i)(bad:¬Goal w)(m:Fin 3)(s:Nat)(k:Fin 10)
 (sub:(sites s:Finset (Fin 10))⊆sites (M m))(km:k∈sites (M m))(ni:k∉sites s)
 (lo:2*mass s w≤ totalW w)(hi:totalW w≤2*(mass s w+w k)):
 0< qval (pivotRow A s k) w:=by
 obtain ⟨caps,sz⟩:=capsFill k (sites s) ni w nn lo hi
 have supp:∀i∉sites (M m),fillWeight k (sites s) w i=0:=by
  intro i hi;have e:i≠k:=by intro he;subst i;exact hi km
  have z:i∉sites s:=fun a=> hi (sub a)
  simp[fillWeight,H14Moment.restrict,spike,e,z]
 have no:=badCost w bad m _ caps sz supp
 unfold pivotRow;rw[valAdd,valScale,valScale,costFill A sy k (loop k),valNorm];push_cast;linarith only[no]
lemma balanced(w:W)(nn:∀i,0≤ w i)(bad:¬Goal w)(m:Fin 3)(s:Nat)(i j:Fin 10)
 (sub:(sites s:Finset (Fin 10))⊆sites (M m))(im:i∈sites (M m))(jm:j∈sites (M m))
 (ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)(lo:2*mass s w≤ totalW w)(up:totalW w≤2*(mass s w+w i+w j)):
 0< qval (balancedRow A s i j) w:=by
 let z:W:=H14Moment.restrict (sites s) w
 let T:=totalW w
 let r:=T/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 obtain ⟨a,b,an,ac,bn,bc,ms,cross,prod⟩:=BalancedPairScalar32.split r (w i) (w j) p q 1 (by unfold r T;linarith only[lo]) (nn i) (nn j) (by unfold r T;linarith only[up]) (by norm_num)
 norm_num at cross
 let x:W:=fun k=>(z k+spike i a k)+spike j b k
 have box(k:Fin 10):0≤ x k∧x k≤ w k:=by
  by_cases e:k=i
  · subst k;simp[x,z,H14Moment.restrict,spike,hi,ne,an,ac]
  · by_cases f:k=j
    · subst k;simp[x,z,H14Moment.restrict,spike,hj,ne.symm,bn,bc]
    · by_cases g:k∈sites s <;> simp[x,z,H14Moment.restrict,spike,e,f,g,nn]
 have sz:totalW x=T/2:=by
  unfold totalW x;rw[sum_add_distrib,sum_add_distrib]
  have si:(∑k:Fin 10,spike i a k)=a:=by simp[spike]
  have sj:(∑k:Fin 10,spike j b k)=b:=by simp[spike]
  rw[si,sj];change (∑k:Fin 10,H14Moment.restrict (sites s) w k)+a+b=T/2
  rw[←indicatorL];change mass s w+a+b=T/2
  unfold r at ms;linarith only[ms]
 have supp:∀k∉sites (M m),x k=0:=by
  intro k hk;have e:k≠i:=by intro h;subst k;exact hk im
  have f:k≠j:=by intro h;subst k;exact hk jm
  have g:k∉sites s:=fun h=> hk (sub h)
  simp[x,z,H14Moment.restrict,spike,e,f,g]
 have exactCost:qval A x=qval A z+2*a*p+2*b*q+2*(A i j:ℝ)*a*b:=by
  unfold x;rw[quadraticFill A sy j (loop j),quadraticFill A sy i (loop i),dotAddSpike,sy j i];unfold p q;ring
 have no:=badCost w bad m x box sz supp
 have ae:0≤(A i j:ℝ):=by exact_mod_cast nonneg i j
 have prod2:=mul_le_mul_of_nonneg_left prod ae
 unfold balancedRow;rw[valAdd,valAdd,valAdd,valAdd,valScale,valScale,valScale,valScale,valScale,valSym,valSym,valSym,maskQ,remEval,loadEval,imbalanceEval,valNorm]
 push_cast
 change 0<400*qval A z+100*(2*(T-2*mass s w)*(p+q))+50*(2*(p-q+w i-w j)*(p-q+w i-w j))+(25*(A i j:ℝ))*(2*(T-2*mass s w)*(T-2*mass s w))+(-16)*T^2
 unfold r at cross prod2
 nlinarith only[exactCost,no,cross,prod2]
end ThreeMatchPhysical37

namespace ThreeMatchFill37
open Finset H14Moment HostPhysical29 HostBalancedPair32 ThreeMatchPhysical37
lemma smallStrict(w:(Wt 10))(_nn:∀i,0≤ w i)(cap:Cap w)(tp:0< totalW w)(s:Nat)(hc:(sites s:Finset (Fin 10)).card≤4):mass s w< totalW w/2:=by
 have b:=massBound w cap (sites s);rw[←massEq] at b
 have c2:((sites s:Finset (Fin 10)).card:ℝ)≤4:=by exact_mod_cast hc
 have mm:=mul_le_mul_of_nonneg_right c2 tp.le
 nlinarith only[b,mm,tp]
lemma fill(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(m:Fin 3)(s t:Nat)
 (dis:Disjoint (sites s:Finset (Fin 10)) (sites t))(un:(sites s:Finset (Fin 10))∪sites t=sites (M m))
 (hc:(sites s:Finset (Fin 10)).card≤4)(ind:∀i∈sites t,∀j∈sites t,A i j=0):
 (totalW w)^2<25*(qval A (H14Moment.restrict (sites s) w)+2*(totalW w/2-mass s w)*(19*totalW w/160)):=by
 let z:(Wt 10):=H14Moment.restrict (sites s) w
 let v:(Wt 10):=H14Moment.restrict (sites t) w
 let T:=totalW w
 let r:=T/2-mass s w
 have tp:0< T:=by
  rcases eq_or_lt_of_le (sum_nonneg (s:=univ) (f:=w) (fun i _=> nn i)) with e|e
  · exact False.elim (bad (zeroTotal w nn e.symm))
  · exact e
 have rp:0< r:=sub_pos.mpr (smallStrict w nn cap tp s hc)
 have both:mass s w+mass t w=mass (M m) w:=by rw[massEq,massEq,massEq,←sum_union dis,un]
 have rb:r≤ mass t w:=by have b:=large w nn cap m;unfold r T;linarith only[b,both]
 have vp:0< mass t w:=lt_of_lt_of_le rp rb
 let l:=r/(mass t w)
 have ln:0≤ l:=div_nonneg rp.le vp.le
 have ll:l≤1:=(div_le_one₀ vp).mpr rb
 let y:(Wt 10):=fun i=> l*v i
 let x:(Wt 10):=fun i=> z i+y i
 have yn(i:Fin 10):0≤ y i:=by by_cases hi:i∈sites t <;> simp[y,v,H14Moment.restrict,hi,nn,mul_nonneg ln]
 have bd(i:Fin 10):0≤ x i∧x i≤ w i:=by
  by_cases a:i∈sites s
  · have b:i∉sites t:=fun b=> disjoint_left.mp dis a b
    simp[x,z,y,v,H14Moment.restrict,a,b,nn i]
  · by_cases b:i∈sites t
    · have h:l*w i≤ w i:=mul_le_of_le_one_left (nn i) ll
      simpa[x,z,y,v,H14Moment.restrict,a,b] using And.intro (mul_nonneg ln (nn i)) h
    · simp[x,z,y,v,H14Moment.restrict,a,b,nn i]
 have ym:totalW y=r:=by
  unfold y totalW;rw[←mul_sum,←indicatorL];change l*mass t w=r;unfold l;field_simp [vp.ne']
 have zm:totalW z=mass s w:=(indicatorL (sites s) w).symm
 have ms:totalW x=T/2:=by unfold x totalW;rw[sum_add_distrib];change totalW z+totalW y=T/2;rw[zm,ym];unfold r;ring
 have subS:(sites s:Finset (Fin 10))⊆sites (M m):=by intro i h;rw[←un];exact mem_union_left _ h
 have subT:(sites t:Finset (Fin 10))⊆sites (M m):=by intro i h;rw[←un];exact mem_union_right _ h
 have supp:∀i∉sites (M m),x i=0:=by
  intro i hi;have a:i∉sites s:=fun a=> hi (subS a);have b:i∉sites t:=fun b=> hi (subT b)
  simp[x,z,y,v,H14Moment.restrict,a,b]
 have neighborLoad(i:Fin 10)(hi:i∈sites t):dotA A i z≤19*T/160:=by
  obtain ⟨j,hj,h⟩:=neighbor m i (subT hi)
  have e:dotA A i z=z j:=by
   unfold dotA
   calc
    (∑k:Fin 10,(A i k:ℝ)*z k)=(∑k:Fin 10,if j=k then z k else 0):=by
      apply sum_congr rfl;intro k _
      by_cases a:k∈sites s
      · rw[h k (subS a)];split_ifs <;> simp_all
      · simp[z,H14Moment.restrict,a]
    _=z j:=by simp
  rw[e];by_cases hj:j∈sites s
  · simp only[z,H14Moment.restrict,hj,if_true];have b:=cap j;unfold T;linarith only[b]
  · simp[z,H14Moment.restrict,hj];positivity
 have cross:form A y z≤19*T/160*r:=by
  have e:form A y z=∑i:Fin 10,dotA A i z*y i:=by
   unfold form dotA;apply sum_congr rfl;intro i _;rw[sum_mul];apply sum_congr rfl;intro j _;ring
  rw[e,←ym];unfold totalW;rw[mul_sum]
  apply sum_le_sum;intro i _;by_cases hi:i∈sites t
  · exact mul_le_mul_of_nonneg_right (neighborLoad i hi) (yn i)
  · simp[y,v,H14Moment.restrict,hi]
 have yy:qval A y=0:=by unfold y;rw[ErdosPhysicalShrink25.scaleQ,indepZero A t w ind,mul_zero]
 have xc:qval A x=qval A z+2*form A y z:=by
  change form A (fun i=> z i+y i) (fun i=> z i+y i)=form A z z+2*form A y z
  rw[formAddL,formAddR,formAddR,formSwap A sy z y];change form A z z+form A y z+(form A y z+qval A y)=_;rw[yy];ring
 have no:=badCost w bad m x bd ms supp
 dsimp only[T,r] at cross xc no
 nlinarith only[no,xc,cross]
/- All 24 three-site independent orientations give this strict linear row. -/
lemma seed(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(m:Fin 3)(s t:Nat)
 (dis:Disjoint (sites s:Finset (Fin 10)) (sites t))(un:(sites s:Finset (Fin 10))∪sites t=sites (M m))
 (hc:(sites s:Finset (Fin 10)).card≤4)(si:∀i∈sites s,∀j∈sites s,A i j=0)
 (ti:∀i∈sites t,∀j∈sites t,A i j=0):0<63*totalW w-190*mass s w:=by
 have h:=fill w nn cap bad m s t dis un hc ti
 rw[indepZero A s w si]at h
 have tp:0< totalW w:=by
  rcases eq_or_lt_of_le (sum_nonneg (s:=univ) (f:=w) (fun i _=> nn i)) with e|e
  · exact False.elim (bad (zeroTotal w nn e.symm))
  · exact e
 by_contra! h0
 have z:=mul_nonpos_of_nonpos_of_nonneg h0 tp.le
 nlinarith only[h,z]
private def fourRow(s:Nat):Mat 10:=fun i j=>1600*masked A (sites s) i j+126*normMat 10 i j+(-190)*sym one (vmask s) i j
lemma four(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(m:Fin 3)(s t:Nat)
 (dis:Disjoint (sites s:Finset (Fin 10)) (sites t))(un:(sites s:Finset (Fin 10))∪sites t=sites (M m))
 (hc:(sites s:Finset (Fin 10)).card≤4)(ind:∀i∈sites t,∀j∈sites t,A i j=0):0< qval (fourRow s) w:=by
 have h:=fill w nn cap bad m s t dis un hc ind
 unfold fourRow;rw[valAdd,valAdd,valScale,valScale,valScale,valNorm,valSym,lvalOne,maskQ];push_cast
 change 0<1600*qval A (H14Moment.restrict (sites s) w)+126*(totalW w)^2+(-190)*(2*totalW w*mass s w)
 nlinarith only[h]
end ThreeMatchFill37

namespace ThreeMatchContext37
open Finset H14Moment HostPhysical29 HostBalancedPair32 ThreeMatchPhysical37
private abbrev LRow:=Vec 10
private def zero:LRow:=fun _=>0
private def get(B:List LRow)(i:Nat):LRow:=B[i]?.getD zero
private def good(w:(Wt 10))(B:List LRow):Prop:=∀a∈B,0≤ lval a w
lemma getGood(w:(Wt 10))(B:List LRow)(g:good w B)(i:Nat):0≤ lval (get B i) w:=by
 unfold get;cases h:B[i]? with
 | none=> simp[zero,lval]
 | some a=> exact g a (List.mem_of_getElem? h)
private def diff(i j:Fin 10):LRow:=fun k=> unitVec i k-unitVec j k
lemma diffVal(w:(Wt 10))(i j:Fin 10):lval (diff i j) w=w i-w j:=by
 unfold diff;have e:lval (fun k:Fin 10=> unitVec i k-unitVec j k) w=lval (unitVec i) w-lval (unitVec j) w:=by simp[lval,Int.cast_sub,sub_mul,sum_sub_distrib]
 rw[e,unitEval,unitEval]
private def atomIdx(i:Fin 20):Fin 10:=⟨i.val/2,by omega⟩
private def capRow(i:Fin 10):LRow:=fun k=>19-160*unitVec i k
lemma capVal(w:(Wt 10))(i:Fin 10):lval (capRow i) w=19*totalW w-160*w i:=by
 unfold capRow;have e:lval (fun k:Fin 10=>19-160*unitVec i k) w=19*lval one w-160*lval (unitVec i) w:=by
  simp[lval,one,Int.cast_sub,Int.cast_mul,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
 rw[e,lvalOne,unitEval]
private def atomRow(i:Fin 20):LRow:=if i.val%2=0 then unitVec (atomIdx i) else capRow (atomIdx i)
private structure Seed where
 m:Fin 3
 s:Nat
 t:Nat
 deriving DecidableEq
private def seeds:List Seed:=[⟨0,7,152⟩,⟨0,11,148⟩,⟨0,21,138⟩,⟨0,25,134⟩,⟨0,134,25⟩,⟨0,138,21⟩,⟨0,148,11⟩,⟨0,152,7⟩,⟨1,7,352⟩,⟨1,35,324⟩,⟨1,69,290⟩,⟨1,97,262⟩,⟨1,262,97⟩,⟨1,290,69⟩,⟨1,324,35⟩,⟨1,352,7⟩,⟨2,25,608⟩,⟨2,41,592⟩,⟨2,81,552⟩,⟨2,97,536⟩,⟨2,536,97⟩,⟨2,552,81⟩,⟨2,592,41⟩,⟨2,608,25⟩]
private def seedRow(s:Nat):LRow:=fun k=>63-190*vmask s k
lemma seedVal(w:(Wt 10))(s:Nat):lval (seedRow s) w=63*totalW w-190*mass s w:=by
 unfold seedRow;have e:lval (fun k:Fin 10=>63-190*vmask s k) w=63*lval one w-190*lval (vmask s) w:=by
  simp[lval,one,Int.cast_sub,Int.cast_mul,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
 rw[e,lvalOne];rfl
private def SeedValid(p:Seed):Prop:=
 Disjoint (sites p.s:Finset (Fin 10)) (sites p.t)∧(sites p.s:Finset (Fin 10))∪sites p.t=sites (M p.m)∧
 (sites p.s:Finset (Fin 10)).card≤4∧(∀i∈sites p.s,∀j∈sites p.s,A i j=0)∧∀i∈sites p.t,∀j∈sites p.t,A i j=0
instance(p:Seed):Decidable (SeedValid p):=by unfold SeedValid;infer_instance
lemma seedsValid:∀p∈seeds,SeedValid p:=by decide +kernel
-- The exact orientation in the finite real-weight certificate.
private def Orient(w:(Wt 10)):Prop:=w 8≤ w 7∧w 9≤ w 8∧w 2≤ w 1
private def base:List LRow:=List.ofFn atomRow++[diff 7 8,diff 8 9,diff 1 2]++seeds.map (fun p=> seedRow p.s)
lemma baseGood(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(or:Orient w):good w base:=by
 intro a ha
 simp only[base,List.mem_append,List.mem_ofFn,List.mem_map]at ha
 rcases ha with (⟨i,rfl⟩|hs)|⟨p,hp,rfl⟩
 · unfold atomRow;split
   · rw[unitEval];exact nn _
   · rw[capVal];linarith only[cap (atomIdx i)]
 · simp only[List.mem_cons,List.mem_nil_iff,or_false]at hs
   rcases hs with e|e|e <;> subst a <;> rw[diffVal] <;> unfold Orient at or <;> linarith only[or.1,or.2.1,or.2.2]
 · obtain ⟨ds,un,cd,si,ti⟩:=seedsValid p hp
   rw[seedVal];exact (ThreeMatchFill37.seed w nn cap bad p.m p.s p.t ds un cd si ti).le
private def guard(s:Nat)(side:Bool):LRow:=if side then (fun i=>-remVec s i) else remVec s
lemma guardVal(w:(Wt 10))(s:Nat)(side:Bool):lval (guard s side) w=if side then 2*mass s w-totalW w else totalW w-2*mass s w:=by
 cases side
 · simp only[guard,Bool.false_eq_true,if_false];exact remEval s w
 · simp only[guard,if_true];have e:lval (fun i:Fin 10=>-remVec s i) w=(-1:ℝ)*lval (remVec s) w:=by
     simpa using lScale (-1) (remVec s) w
   rw[e,remEval];ring
private def interval(i:Fin 10)(p q:Nat)(side:Bool):LRow:=fun k=> if side then (q:ℤ)*unitVec i k-p else (p:ℤ)-(q:ℤ)*unitVec i k
lemma intervalVal(w:(Wt 10))(i:Fin 10)(p q:Nat)(side:Bool):lval (interval i p q side) w=if side then q*w i-p*totalW w else p*totalW w-q*w i:=by
 cases side
 · change lval (fun k:Fin 10=>(p:ℤ)-(q:ℤ)*unitVec i k) w=(p:ℝ)*totalW w-q*w i
   have e:lval (fun k:Fin 10=>(p:ℤ)-(q:ℤ)*unitVec i k) w=(p:ℝ)*lval one w-(q:ℝ)*lval (unitVec i) w:=by
    simp[lval,one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
   rw[e,lvalOne,unitEval]
 · change lval (fun k:Fin 10=>(q:ℤ)*unitVec i k-p) w=(q:ℝ)*w i-p*totalW w
   have e:lval (fun k:Fin 10=>(q:ℤ)*unitVec i k-p) w=(q:ℝ)*lval (unitVec i) w-(p:ℝ)*lval one w:=by
    simp[lval,one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
   rw[e,lvalOne,unitEval]

lemma guardSplit(w:(Wt 10))(B:List LRow)(g:good w B)(s:Nat):good w (B++[guard s false])∨good w (B++[guard s true]):=by
 have extend(side:Bool)(h:0≤ lval (guard s side) w):good w (B++[guard s side]):=by
  intro a ha;rcases List.mem_append.mp ha with h0|h0
  · exact g a h0
  · simpa only[List.mem_singleton.mp h0] using h
 by_cases h:2*mass s w≤ totalW w
 · left;apply extend;rw[guardVal];simp;linarith
 · right;apply extend;rw[guardVal];simp;linarith
lemma intervalSplit(w:(Wt 10))(B:List LRow)(g:good w B)(i:Fin 10)(p q:Nat):good w (B++[interval i p q false])∨good w (B++[interval i p q true]):=by
 have extend(side:Bool)(h:0≤ lval (interval i p q side) w):good w (B++[interval i p q side]):=by
  intro a ha;rcases List.mem_append.mp ha with h0|h0
  · exact g a h0
  · simpa only[List.mem_singleton.mp h0] using h
 by_cases h:q*w i≤ p*totalW w
 · left;apply extend;rw[intervalVal];simp;linarith
 · right;apply extend;rw[intervalVal];simp;linarith
private abbrev LTerm:=Nat×Nat
private def linSum(B:List LRow)(ts:List LTerm):LRow:=lsum ts (fun p i=>(p.2:ℤ)*get B p.1 i)
private def LinOK(B:List LRow)(v:LRow)(D:Nat)(ts:List LTerm):Prop:=0< D∧∀i,linSum B ts i≤(D:ℤ)*v i
instance(B:List LRow)(v:LRow)(D:Nat)(ts:List LTerm):Decidable (LinOK B v D ts):=by unfold LinOK;infer_instance
lemma listNonneg {X:Type}(ls:List X)(f:X→ℝ)(h:∀t∈ls,0≤ f t):0≤(ls.map f).sum:=by
 induction ls with
 | nil=> simp
 | cons a ls ih=> simp only[List.map_cons,List.sum_cons];exact add_nonneg (h a (by simp)) (ih (fun u hu=> h u (List.mem_cons_of_mem _ hu)))
lemma linSound(w:(Wt 10))(nn:∀i,0≤ w i)(B:List LRow)(g:good w B)(v:LRow)(D:Nat)(ts:List LTerm)(ok:LinOK B v D ts):0≤ lval v w:=by
 have h:=lMono (linSum B ts) (fun i=>(D:ℤ)*v i) w nn ok.2
 rw[lScale]at h
 have expr:lval (linSum B ts) w=(ts.map fun t=>(t.2:ℝ)*lval (get B t.1) w).sum:=by
  unfold linSum;rw[lsumEval];congr 1;apply List.map_congr_left;intro t _;rw[lScale];norm_cast
 rw[expr]at h;push_cast at h
 have p:=listNonneg ts (fun t=>(t.2:ℝ)*lval (get B t.1) w) (fun t _=> mul_nonneg (by positivity) (getGood w B g t.1))
 have dp:0<(D:ℝ):=by exact_mod_cast ok.1
 by_contra! no;have z:=mul_neg_of_pos_of_neg dp no;linarith only[h,p,z]
end ThreeMatchContext37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37
private def ctx0 : List LRow := base
private def ctx1 : List LRow := ctx0 ++ [guard 31 false]
private def ctx2 : List LRow := ctx1 ++ [guard 158 false]
private def ctx143 : List LRow := ctx1 ++ [guard 158 true]
private def ctx266 : List LRow := ctx0 ++ [guard 31 true]
private def ctx267 : List LRow := ctx266 ++ [guard 357 false]
private def ctx442 : List LRow := ctx266 ++ [guard 357 true]
end ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchLedger37
def H1 : Prop := ∀w:Wt 10,(∀i,0≤w i)→ Cap w→ ¬Goal w→ good w ctx2→False
def H2 : Prop := ∀w:Wt 10,(∀i,0≤w i)→ Cap w→ ¬Goal w→ good w ctx143→False
def H3 : Prop := ∀w:Wt 10,(∀i,0≤w i)→ Cap w→ ¬Goal w→ good w ctx267→False
def H4 : Prop := ∀w:Wt 10,(∀i,0≤w i)→ Cap w→ ¬Goal w→ good w ctx442→False
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R36.H1 :=by
 intro h1 h2 h3 h4 w nn cap or
 by_contra bad
 have g:good w ctx0:=baseGood w nn cap bad or
 rcases guardSplit w ctx0 g 31 with a|a
 · rcases guardSplit w ctx1 a 158 with b|b
   · exact h1 w nn cap bad b
   · exact h2 w nn cap bad b
 · rcases guardSplit w ctx266 a 357 with b|b
   · exact h3 w nn cap bad b
   · exact h4 w nn cap bad b
end OMA.R_Erdos128_erdos_128_R36_H1_R1
