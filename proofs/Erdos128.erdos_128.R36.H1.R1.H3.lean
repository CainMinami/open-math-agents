import OMAReductions.R_Erdos128_erdos_128_R36_H1_R1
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
Exact 88-leaf numerical chamber of the 19/160 matching cap, independent kernel-checked original data.
-/
namespace OMA.R_Erdos128_erdos_128_R36_H1_R1_H3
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

namespace ThreeMatchRows37
open Finset H14Moment HostPhysical29 HostBalancedPair32 ThreeMatchPhysical37 ThreeMatchFill37 ThreeMatchContext37
private structure PTag where
 kind:Nat
 m:Fin 3
 s:Nat
 i:Fin 10
 j:Fin 10
 t:Nat
 deriving DecidableEq
-- kind 0 uses a small five-set and its missing pivot; kind 1 uses a
-- large five-set, four full sites and one pivot. Kinds 2 and 3 need no
-- additional linear mass guard, since all four-site masks are small.
private def geom(p:PTag):Prop:=
 if p.kind=0 then p.i∉sites p.s∧insert p.i (sites p.s:Finset (Fin 10))=sites (M p.m)
 else if p.kind=1 then p.i∉sites p.s∧insert p.i (sites p.s:Finset (Fin 10))=sites p.t∧(sites p.s:Finset (Fin 10)).card≤4∧(sites p.t:Finset (Fin 10))⊆sites (M p.m)
 else if p.kind=2 then p.i≠p.j∧p.i∉sites p.s∧p.j∉sites p.s∧insert p.i (insert p.j (sites p.s:Finset (Fin 10)))=sites (M p.m)∧(sites p.s:Finset (Fin 10)).card≤4
 else if p.kind=3 then Disjoint (sites p.s:Finset (Fin 10)) (sites p.t)∧(sites p.s:Finset (Fin 10))∪sites p.t=sites (M p.m)∧(sites p.s:Finset (Fin 10)).card≤4∧∀i∈sites p.t,∀j∈sites p.t,A i j=0
 else False
instance(p:PTag):Decidable (geom p):=by unfold geom;infer_instance
private def target(p:PTag):LRow:=if p.kind=0 then guard p.s false else if p.kind=1 then guard p.t true else zero
private def pRow(p:PTag):Mat 10:=if p.kind≤1 then pivotRow A p.s p.i else if p.kind=2 then balancedRow A p.s p.i p.j else fourRow p.s
lemma insertMass(w:(Wt 10))(s t:Nat)(i:Fin 10)(ni:i∉sites s)(eq:insert i (sites s:Finset (Fin 10))=sites t):mass t w=mass s w+w i:=by
 rw[massEq,massEq,←eq,sum_insert ni];ring
lemma doubleInsertMass(w:(Wt 10))(s t:Nat)(i j:Fin 10)(ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)
 (eq:insert i (insert j (sites s:Finset (Fin 10)))=sites t):mass t w=mass s w+w i+w j:=by
 rw[massEq,massEq,←eq,sum_insert (by simp[ne,hi]),sum_insert hj];ring
lemma physical(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(p:PTag)(geo:geom p)(g:0≤ lval (target p) w):0< qval (pRow p) w:=by
 unfold geom at geo
 by_cases k:p.kind=0
 · simp only[k,if_true] at geo
   obtain ⟨ni,eq⟩:=geo
   have sub:(sites p.s:Finset (Fin 10))⊆sites (M p.m):=by intro j hj;rw[←eq];exact mem_insert_of_mem hj
   have mem:p.i∈sites (M p.m):=by rw[←eq];exact mem_insert_self _ _
   have lo:2*mass p.s w≤ totalW w:=by simp only[target,k,if_true,guardVal,Bool.false_eq_true,if_false]at g;linarith only[g]
   have eqm:=insertMass w p.s (M p.m) p.i ni eq
   have hi:totalW w≤2*(mass p.s w+w p.i):=by rw[←eqm];exact large w nn cap p.m
   simpa only[pRow,k,Nat.zero_le,if_true] using pivot w nn bad p.m p.s p.i sub mem ni lo hi
 · by_cases l:p.kind=1
   · simp only[l,if_true]at geo
     obtain ⟨ni,eq,cd,sub⟩:=geo
     have subS:(sites p.s:Finset (Fin 10))⊆sites (M p.m):=fun j hj=> sub (by rw[←eq];exact mem_insert_of_mem hj)
     have mem:p.i∈sites (M p.m):=sub (by rw[←eq];exact mem_insert_self _ _)
     have hi:totalW w≤2*(mass p.s w+w p.i):=by
      have eqm:=insertMass w p.s p.t p.i ni eq
      simp only[target,l,Nat.one_ne_zero,if_false,if_true,guardVal]at g
      linarith only[g,eqm]
     have lo:=small w nn cap p.s cd
     simpa only[pRow,l,le_refl,if_true] using pivot w nn bad p.m p.s p.i subS mem ni lo hi
   · by_cases h:p.kind=2
     · simp only[h,if_true] at geo
       obtain ⟨ne,ni,nj,eq,cd⟩:=geo
       have memi:p.i∈sites (M p.m):=by rw[←eq];exact mem_insert_self _ _
       have memj:p.j∈sites (M p.m):=by rw[←eq];exact mem_insert_of_mem (mem_insert_self _ _)
       have sub:(sites p.s:Finset (Fin 10))⊆sites (M p.m):=by intro j hj;rw[←eq];exact mem_insert_of_mem (mem_insert_of_mem hj)
       have eqm:=doubleInsertMass w p.s (M p.m) p.i p.j ne ni nj eq
       have hi:totalW w≤2*(mass p.s w+w p.i+w p.j):=by rw[←eqm];exact large w nn cap p.m
       have lo:=small w nn cap p.s cd
       simpa only[pRow,h,show ¬(2:Nat)≤1 by decide,if_false,if_true] using balanced w nn bad p.m p.s p.i p.j sub memi memj ne ni nj lo hi
     · by_cases v:p.kind=3
       · simp only[v,if_true] at geo
         obtain ⟨ds,un,cd,ind⟩:=geo
         simpa only[pRow,v,show ¬(3:Nat)≤1 by decide,show (3:Nat)≠2 by decide,if_false] using four w nn cap bad p.m p.s p.t ds un cd ind
       · simp[k,l,h,v] at geo
private structure PItem where
 tag:PTag
 den:Nat
 linear:List LTerm
 deriving DecidableEq
private def ItemOK(B:List LRow)(p:PItem):Prop:=geom p.tag∧LinOK B (target p.tag) p.den p.linear
instance(B:List LRow)(p:PItem):Decidable (ItemOK B p):=by unfold ItemOK;infer_instance
lemma itemSound(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(B:List LRow)(g:good w B)(p:PItem)(ok:ItemOK B p):
 0< qval (pRow p.tag) w:=physical w nn cap bad p.tag ok.1 (linSound w nn B g _ p.den p.linear ok.2)
end ThreeMatchRows37

namespace ErdosGramLanes
open Finset
private def enc {n:ℕ}(b:ℤ)(f:Fin n→ℤ):ℤ:=∑i,f i*b^i.val
theorem encSucc {n:ℕ}(b:ℤ)(f:Fin (n+1)→ℤ):enc b f=f 0+enc b (fun i:Fin n=> f i.succ)*b:=by
 unfold enc
 rw[Fin.sum_univ_succ,sum_mul]
 simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1;apply sum_congr rfl;intro i _;ring
theorem smallDigits {n:ℕ}(b:ℤ)(bp:0< b)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b):0≤ enc b f ∧ enc b f< b^n:=by
 induction n with
 | zero=> simp[enc]
 | succ n ih=>
   have t:=ih (fun i:Fin n=> f i.succ) (fun i=> h i.succ)
   rw[encSucc,pow_succ]
   have hh:=h 0
   constructor
   · exact add_nonneg hh.1 (mul_nonneg t.1 bp.le)
   · have k:enc b (fun i:Fin n=> f i.succ)+1≤ b^n:=by omega
     have m:=mul_le_mul_of_nonneg_right k bp.le
     nlinarith only[m,hh.2]
private def allDigits:(n:ℕ)→ℤ→(ℤ→ Bool)→ℤ→ Bool
|0,_,_,_=> true
|n+1,b,P,x=> P (x%b) && allDigits n b P (x/b)
theorem allSound {n:ℕ}(b:ℤ)(bp:0< b)(P:ℤ→ Bool)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b)
  (good:allDigits n b P (enc b f)=true):∀i,P (f i)=true:=by
 induction n with
 | zero=> exact fun i=> Fin.elim0 i
 | succ n ih=>
   rw[encSucc]at good
   have h0:=h 0
   simp only[allDigits,Bool.and_eq_true,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h0.1 h0.2,
     Int.add_mul_ediv_right _ _ bp.ne',Int.ediv_eq_zero_of_lt h0.1 h0.2,zero_add]at good
   intro i;exact Fin.cases good.1 (fun j=> ih (fun k:Fin n=> f k.succ) (fun k=> h k.succ) good.2 j) i
private def encMat {n:ℕ}(b:ℤ)(A:Fin n→ Fin n→ℤ):ℤ:=enc (b^n) fun i=> enc b (A i)
private def checkMat(n:ℕ)(b C X:ℤ):Bool:=allDigits n (b^n) (fun row=> allDigits n b (fun z=> decide (z≤ C)) row) X
theorem soundMat {n:ℕ}(b C:ℤ)(bp:0< b)(A:Fin n→ Fin n→ℤ)
 (bound:∀i j,0≤ A i j+C ∧ A i j+C< b)(ok:checkMat n b C (encMat b (fun i j=> A i j+C))=true):∀i j,A i j≤0:=by
 have row:=allSound (b^n) (pow_pos bp _) (fun r=> allDigits n b (fun z=> decide (z≤ C)) r)
  (fun i=> enc b (fun j=> A i j+C)) (fun i=> smallDigits b bp _ (bound i)) ok
 intro i j
 have val:=allSound b bp (fun z=> decide (z≤ C)) (fun j=> A i j+C) (bound i) (row i) j
 have h:A i j+C≤ C:=of_decide_eq_true val
 omega
theorem encAdd {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):enc b (fun i=> f i+g i)=enc b f+enc b g:=by simp[enc,add_mul,sum_add_distrib]
theorem encMul {n:ℕ}(b s:ℤ)(f:Fin n→ℤ):enc b (fun i=> s*f i)=s*enc b f:=by simp[enc,mul_sum,mul_assoc]
theorem matAdd {n:ℕ}(b:ℤ)(A D:Fin n→ Fin n→ℤ):encMat b (fun i j=> A i j+D i j)=encMat b A+encMat b D:=by
 unfold encMat;simp_rw[encAdd]
theorem matMul {n:ℕ}(b s:ℤ)(A:Fin n→ Fin n→ℤ):encMat b (fun i j=> s*A i j)=s*encMat b A:=by
 unfold encMat;simp_rw[encMul]
theorem matOut {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):encMat b (fun i j=> f i*g j)=enc (b^n) f*enc b g:=by
 unfold encMat;simp_rw[encMul];unfold enc;rw[sum_mul];apply sum_congr rfl;intro i _;ring
theorem matSym {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):
 encMat b (fun i j=> f i*g j+g i*f j)=enc (b^n) f*enc b g+enc (b^n) g*enc b f:=by rw[matAdd,matOut,matOut]
end ErdosGramLanes

namespace ThreeMatchPacked37
open Finset H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ErdosGramLanes
private abbrev QTerm:=Nat×Nat×Nat×Nat
private abbrev Code:=Int×Int
private def pGet(P:List PItem)(i:Nat):Mat 10:=match P[i]? with | some p=> pRow p.tag | none=> fun _ _=>0
private def source(B sq:List LRow)(P:List PItem)(k a b:Nat):Mat 10:=
 if k=0 then H14Moment.sym (ThreeMatchContext37.get B a) (ThreeMatchContext37.get B b)
 else if k=1 then H14Moment.sym (ThreeMatchContext37.get sq a) (ThreeMatchContext37.get sq a)
 else if k=2 then pGet P a else fun _ _=>0
private def valid(P:List PItem)(t:QTerm):Prop:=t.1≠2∨t.2.1< P.length
instance(P:List PItem)(t:QTerm):Decidable (valid P t):=by unfold valid;infer_instance
private def qsumTerms(B sq:List LRow)(P:List PItem)(ts:List QTerm):Mat 10:=qsum ts (fun t i j=>(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j)
private def radix:ℤ:=2^193
private def pad:ℤ:=2^192-1
private def maxRow:ℤ:=1000000
private def vecCode(r:LRow):Code:=(enc (radix^10) r,enc radix r)
private def codeSym(a b:Code):ℤ:=a.1*b.2+b.1*a.2
private def codeGet(B:List Code)(a:Nat):Code:=B[a]?.getD (0,0)
lemma encZero : vecCode zero=(0,0):=by simp[vecCode,zero,enc]
lemma getCode(B:List LRow)(a:Nat):codeGet (B.map vecCode) a=vecCode (ThreeMatchContext37.get B a):=by
 unfold codeGet ThreeMatchContext37.get;rw[List.getElem?_map];cases B[a]? <;> simp[encZero]
lemma symCode(u v:LRow):codeSym (vecCode u) (vecCode v)=encMat radix (H14Moment.sym u v):=by
 have e:H14Moment.sym u v=(fun i j=> u i*v j+v i*u j):=by funext i j;unfold H14Moment.sym;ring
 rw[e,matSym];rfl
private def packedSource(B sq:List Code)(P:List ℤ)(k a b:Nat):ℤ:=
 if k=0 then codeSym (codeGet B a) (codeGet B b)
 else if k=1 then codeSym (codeGet sq a) (codeGet sq a)
 else if k=2 then P[a]?.getD 0 else 0
lemma encSource(B sq:List LRow)(P:List PItem)(k a b:Nat):
 packedSource (B.map vecCode) (sq.map vecCode) (P.map (fun p=> encMat radix (pRow p.tag))) k a b=encMat radix (source B sq P k a b):=by
 unfold packedSource source
 split
 · rw[getCode,getCode,symCode]
 · split
   · rw[getCode,symCode]
   · split
     · unfold pGet;rw[List.getElem?_map];cases P[a]? <;> simp[encMat,enc]
     · simp[encMat,enc]
lemma encSum {T:Type}(ls:List T)(f:T→ Mat 10):encMat radix (qsum ls f)=(ls.map (fun t=> encMat radix (f t))).sum:=by
 induction ls with
 | nil=> simp[qsum,encMat,enc]
 | cons t ls ih=>
   have e:qsum (t::ls) f=(fun i j=> f t i j+qsum ls f i j):=by funext i j;simp[qsum]
   rw[e,matAdd,ih];rfl
private def packedSum(B sq:List LRow)(P:List PItem)(ts:List QTerm):ℤ:=
 let b:=B.map vecCode
 let s:=sq.map vecCode
 let p:=P.map (fun r=> encMat radix (pRow r.tag))
 (ts.map (fun t=>(t.2.2.2:ℤ)*packedSource b s p t.1 t.2.1 t.2.2.1)).sum
lemma packEq(B sq:List LRow)(P:List PItem)(ts:List QTerm):packedSum B sq P ts=encMat radix (qsumTerms B sq P ts):=by
 dsimp only[packedSum];unfold qsumTerms;rw[encSum];congr 1;apply List.map_congr_left;intro t _;rw[encSource,matMul]
private def rowBound(r:LRow):Prop:=∀i,|r i|≤ maxRow
instance(r:LRow):Decidable (rowBound r):=by unfold rowBound;infer_instance
private def matBound(A:Mat 10):Prop:=∀i j,|A i j|≤2*maxRow*maxRow
instance(A:Mat 10):Decidable (matBound A):=by unfold matBound;infer_instance
lemma getBound(B:List LRow)(all:∀r∈B,rowBound r)(a:Nat):rowBound (ThreeMatchContext37.get B a):=by
 unfold ThreeMatchContext37.get;cases h:B[a]? with
 | none=> simp[rowBound,zero,maxRow]
 | some r=> apply all r;exact List.mem_of_getElem? h
lemma symBound(u v:LRow)(a:rowBound u)(b:rowBound v)(i j:Fin 10):|H14Moment.sym u v i j|≤2*maxRow*maxRow:=by
 unfold H14Moment.sym
 calc
  _≤ |u i*v j| + |v i*u j| := by simpa[mul_comm]using abs_add_le (u i*v j) (u j*v i)
  _= |u i| * |v j| + |v i| * |u j| := by rw[abs_mul,abs_mul]
  _≤_:=by
    have p:=mul_le_mul (a i) (b j) (abs_nonneg _) (by norm_num[maxRow])
    have q:=mul_le_mul (b i) (a j) (abs_nonneg _) (by norm_num[maxRow])
    linarith
lemma pGetBound(P:List PItem)(h:∀p∈P,matBound (pRow p.tag))(a:Nat):(matBound (pGet P a)):=by
 unfold pGet;cases b:P[a]? with
 | none=> norm_num[matBound,maxRow]
 | some p=> exact h p (List.mem_of_getElem? b)
lemma sourceBound(B sq:List LRow)(P:List PItem)(hb:∀r∈B,rowBound r)(hs:∀r∈sq,rowBound r)(hp:∀p∈P,matBound (pRow p.tag))(k a b:Nat)(i j:Fin 10):
 |source B sq P k a b i j|≤2*maxRow*maxRow:=by
 unfold source;split
 · exact symBound _ _ (getBound B hb a) (getBound B hb b) i j
 · split
   · exact symBound _ _ (getBound sq hs a) (getBound sq hs a) i j
   · split
     · exact pGetBound P hp a i j
     · norm_num[maxRow]
lemma sumBound(B sq:List LRow)(P:List PItem)(hb:∀r∈B,rowBound r)(hs:∀r∈sq,rowBound r)(hp:∀p∈P,matBound (pRow p.tag))(ts:List QTerm)(i j:Fin 10):
 |qsumTerms B sq P ts i j|≤((ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow):=by
 induction ts with
 | nil=> simp[qsumTerms,qsum]
 | cons t ts ih=>
   change |(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j+qsumTerms B sq P ts i j|≤((t.2.2.2:ℤ)+(ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow)
   have h:=sourceBound B sq P hb hs hp t.1 t.2.1 t.2.2.1 i j
   have p:=mul_le_mul_of_nonneg_left h (show 0≤(t.2.2.2:ℤ) by positivity)
   calc
    _≤ |(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j| + |qsumTerms B sq P ts i j| := abs_add_le _ _
    _≤_:=by rw[abs_mul,abs_of_nonneg (show 0≤(t.2.2.2:ℤ) by positivity),add_mul];linarith only[p,ih]
private def Check(B sq:List LRow)(P:List PItem)(ts:List QTerm):Prop:=
 (∀r∈B,rowBound r)∧(∀r∈sq,rowBound r)∧(∀p∈P,matBound (pRow p.tag)∧ItemOK B p)∧(∀t∈ts,valid P t)∧
 ((ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow)≤ pad∧(∃t∈ts,t.1=2∧0< t.2.2.2)∧
 checkMat 10 radix pad (packedSum B sq P ts+encMat (n:=10) radix (fun _ _=> pad))=true
instance(B sq:List LRow)(P:List PItem)(ts:List QTerm):Decidable (Check B sq P ts):=by unfold Check;infer_instance
lemma coeff(B sq:List LRow)(P:List PItem)(ts:List QTerm)(ok:Check B sq P ts):∀i j,qsumTerms B sq P ts i j≤0:=by
 obtain ⟨hb,hs,hp,_,hbound,_,hnum⟩:=ok
 rw[packEq,←matAdd]at hnum
 have bnd(i j:Fin 10):0≤ qsumTerms B sq P ts i j+pad ∧ qsumTerms B sq P ts i j+pad< radix:=by
  have p:=abs_le.mp ((sumBound B sq P hb hs (fun a ha=>(hp a ha).1) ts i j).trans hbound)
  constructor <;> norm_num[pad,radix] at p ⊢ <;> omega
 exact soundMat radix pad (by norm_num[radix]) _ bnd hnum
lemma pPositive(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(B:List LRow)(g:good w B)(P:List PItem)(hp:∀p∈P,ItemOK B p)(a:Nat)(ha:a< P.length):
 0< qval (pGet P a) w:=by
 have e:P[a]?=some P[a]:=List.getElem?_eq_getElem ha
 unfold pGet;rw[e];exact itemSound w nn cap bad B g _ (hp _ (List.getElem_mem ha))
lemma sourceNonneg(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(B sq:List LRow)(g:good w B)(P:List PItem)(hp:∀p∈P,ItemOK B p)(t:QTerm)(v:valid P t):
 0≤ qval (source B sq P t.1 t.2.1 t.2.2.1) w:=by
 unfold source;split
 · exact productSound _ _ w (getGood w B g _) (getGood w B g _)
 · split
   · rw[valSym];nlinarith only[sq_nonneg (lval (ThreeMatchContext37.get sq t.2.1) w)]
   · split
     · rename_i h;exact (pPositive w nn cap bad B g P hp _ (v.resolve_left (by simp[h]))).le
     · simp[qval]
lemma listPositive {X:Type}(ts:List X)(f:X→ℝ)(h:∀t∈ts,0≤ f t)(hp:∃t∈ts,0< f t):0<(ts.map f).sum:=by
 induction ts with
 | nil=> simp at hp
 | cons a ts ih=>
   obtain ⟨b,hb,pb⟩:=hp;simp only[List.map_cons,List.sum_cons]
   rcases List.mem_cons.mp hb with e|e
   · subst b;exact add_pos_of_pos_of_nonneg pb (listNonneg ts f (fun u hu=> h u (List.mem_cons_of_mem _ hu)))
   · exact add_pos_of_nonneg_of_pos (h a (by simp)) (ih (fun u hu=> h u (List.mem_cons_of_mem _ hu)) ⟨b,e,pb⟩)
lemma close(w:(Wt 10))(nn:∀i,0≤ w i)(cap:Cap w)(bad:¬Goal w)(B sq:List LRow)(g:good w B)(P:List PItem)(ts:List QTerm)(ok:Check B sq P ts):False:=by
 have c:=coeff B sq P ts ok
 obtain ⟨_,_,hp,hv,_,strict,_⟩:=ok
 let f:=fun t:QTerm=>(t.2.2.2:ℝ)*qval (source B sq P t.1 t.2.1 t.2.2.1) w
 have eq:qval (qsumTerms B sq P ts) w=(ts.map f).sum:=by
  unfold qsumTerms;rw[qsumEval];congr 1;apply List.map_congr_left;intro t _;rw[valScale];rfl
 have non:∀t∈ts,0≤ f t:=fun t ht=> mul_nonneg (by positivity) (sourceNonneg w nn cap bad B sq g P (fun a ha=>(hp a ha).2) t (hv t ht))
 obtain ⟨t,ht,kind,cm⟩:=strict
 have pos:0< f t:=by
  unfold f;apply mul_pos (by exact_mod_cast cm)
  have v: t.2.1< P.length:=(hv t ht).resolve_left (by simp[kind])
  simp only[source,kind,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_false,if_true]
  exact pPositive w nn cap bad B g P (fun a ha=>(hp a ha).2) _ v
 have p:=listPositive ts f non ⟨t,ht,pos⟩
 have low:qval (qsumTerms B sq P ts) w≤0:=by
  unfold qval;apply sum_nonpos;intro i _;apply sum_nonpos;intro j _
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c i j) (nn i)) (nn j)
 rw[eq]at low;exact (not_lt_of_ge low) p
end ThreeMatchPacked37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def ctx0 : List LRow := base
private def ctx266 : List LRow := ctx0 ++ [guard 31 true]
private def ctx267 : List LRow := ctx266 ++ [guard 357 false]
private def ctx268 : List LRow := ctx267 ++ [guard 295 false]
private def ctx269 : List LRow := ctx268 ++ [guard 601 false]
private def ctx270 : List LRow := ctx269 ++ [guard 569 false]
private def ctx271 : List LRow := ctx270 ++ [guard 143 false]
private def ctx272 : List LRow := ctx271 ++ [guard 157 false]
private def ctx273 : List LRow := ctx271 ++ [guard 157 true]
private def ctx274 : List LRow := ctx270 ++ [guard 143 true]
private def ctx275 : List LRow := ctx274 ++ [guard 157 false]
private def ctx276 : List LRow := ctx274 ++ [guard 157 true]
private def ctx277 : List LRow := ctx276 ++ [guard 327 false]
private def ctx278 : List LRow := ctx277 ++ [guard 151 false]
private def ctx279 : List LRow := ctx277 ++ [guard 151 true]
private def ctx280 : List LRow := ctx279 ++ [guard 103 false]
private def ctx281 : List LRow := ctx279 ++ [guard 103 true]
private def ctx282 : List LRow := ctx276 ++ [guard 327 true]
private def ctx283 : List LRow := ctx282 ++ [guard 151 false]
private def ctx284 : List LRow := ctx282 ++ [guard 151 true]
private def ctx285 : List LRow := ctx284 ++ [guard 625 false]
private def ctx286 : List LRow := ctx285 ++ [guard 121 false]
private def ctx287 : List LRow := ctx285 ++ [guard 121 true]
private def ctx288 : List LRow := ctx284 ++ [guard 625 true]
private def ctx289 : List LRow := ctx269 ++ [guard 569 true]
private def ctx290 : List LRow := ctx289 ++ [guard 143 false]
private def ctx291 : List LRow := ctx290 ++ [guard 157 false]
private def ctx292 : List LRow := ctx290 ++ [guard 157 true]
private def ctx293 : List LRow := ctx289 ++ [guard 143 true]
private def ctx294 : List LRow := ctx293 ++ [guard 157 false]
private def ctx295 : List LRow := ctx293 ++ [guard 157 true]
private def ctx296 : List LRow := ctx295 ++ [guard 151 false]
private def ctx297 : List LRow := ctx295 ++ [guard 151 true]
private def ctx298 : List LRow := ctx297 ++ [guard 121 false]
private def ctx299 : List LRow := ctx297 ++ [guard 121 true]
private def ctx300 : List LRow := ctx268 ++ [guard 601 true]
private def ctx301 : List LRow := ctx300 ++ [guard 569 false]
private def ctx302 : List LRow := ctx301 ++ [guard 158 false]
private def ctx303 : List LRow := ctx302 ++ [guard 625 false]
private def ctx304 : List LRow := ctx302 ++ [guard 625 true]
private def ctx305 : List LRow := ctx301 ++ [guard 158 true]
private def ctx306 : List LRow := ctx305 ++ [guard 157 false]
private def ctx307 : List LRow := ctx306 ++ [guard 143 false]
private def ctx308 : List LRow := ctx306 ++ [guard 143 true]
private def ctx309 : List LRow := ctx305 ++ [guard 157 true]
private def ctx310 : List LRow := ctx309 ++ [guard 143 false]
private def ctx311 : List LRow := ctx309 ++ [guard 143 true]
private def ctx312 : List LRow := ctx311 ++ [guard 327 false]
private def ctx313 : List LRow := ctx312 ++ [guard 151 false]
private def ctx314 : List LRow := ctx312 ++ [guard 151 true]
private def ctx315 : List LRow := ctx314 ++ [guard 103 false]
private def ctx316 : List LRow := ctx314 ++ [guard 103 true]
private def ctx317 : List LRow := ctx311 ++ [guard 327 true]
private def ctx318 : List LRow := ctx317 ++ [guard 625 false]
private def ctx319 : List LRow := ctx318 ++ [guard 151 false]
private def ctx320 : List LRow := ctx318 ++ [guard 151 true]
private def ctx321 : List LRow := ctx320 ++ [guard 121 false]
private def ctx322 : List LRow := ctx320 ++ [guard 121 true]
private def ctx323 : List LRow := ctx317 ++ [guard 625 true]
private def ctx324 : List LRow := ctx300 ++ [guard 569 true]
private def ctx325 : List LRow := ctx324 ++ [guard 158 false]
private def ctx326 : List LRow := ctx325 ++ [guard 625 false]
private def ctx327 : List LRow := ctx325 ++ [guard 625 true]
private def ctx328 : List LRow := ctx324 ++ [guard 158 true]
private def ctx329 : List LRow := ctx328 ++ [guard 151 false]
private def ctx330 : List LRow := ctx329 ++ [guard 155 false]
private def ctx331 : List LRow := ctx329 ++ [guard 155 true]
private def ctx332 : List LRow := ctx328 ++ [guard 151 true]
private def ctx333 : List LRow := ctx332 ++ [guard 143 false]
private def ctx334 : List LRow := ctx332 ++ [guard 143 true]
private def ctx335 : List LRow := ctx334 ++ [guard 157 false]
private def ctx336 : List LRow := ctx334 ++ [guard 157 true]
private def ctx337 : List LRow := ctx336 ++ [guard 327 false]
private def ctx338 : List LRow := ctx337 ++ [guard 625 false]
private def ctx339 : List LRow := ctx338 ++ [guard 121 false]
private def ctx340 : List LRow := ctx338 ++ [guard 121 true]
private def ctx341 : List LRow := ctx337 ++ [guard 625 true]
private def ctx342 : List LRow := ctx336 ++ [guard 327 true]
private def ctx343 : List LRow := ctx342 ++ [guard 617 false]
private def ctx344 : List LRow := ctx343 ++ [guard 103 false]
private def ctx345 : List LRow := ctx343 ++ [guard 103 true]
private def ctx346 : List LRow := ctx342 ++ [guard 617 true]
private def ctx347 : List LRow := ctx267 ++ [guard 295 true]
private def ctx348 : List LRow := ctx347 ++ [guard 569 false]
private def ctx349 : List LRow := ctx348 ++ [guard 601 false]
private def ctx350 : List LRow := ctx349 ++ [guard 158 false]
private def ctx351 : List LRow := ctx349 ++ [guard 158 true]
private def ctx352 : List LRow := ctx351 ++ [guard 143 false]
private def ctx353 : List LRow := ctx352 ++ [guard 157 false]
private def ctx354 : List LRow := ctx352 ++ [guard 157 true]
private def ctx355 : List LRow := ctx351 ++ [guard 143 true]
private def ctx356 : List LRow := ctx355 ++ [guard 157 false]
private def ctx357 : List LRow := ctx355 ++ [guard 157 true]
private def ctx358 : List LRow := ctx357 ++ [guard 327 false]
private def ctx359 : List LRow := ctx358 ++ [guard 151 false]
private def ctx360 : List LRow := ctx358 ++ [guard 151 true]
private def ctx361 : List LRow := ctx360 ++ [guard 617 false]
private def ctx362 : List LRow := ctx361 ++ [guard 355 false]
private def ctx363 : List LRow := ctx362 ++ [guard 121 false]
private def ctx364 : List LRow := ctx362 ++ [guard 121 true]
private def ctx365 : List LRow := ctx361 ++ [guard 355 true]
private def ctx366 : List LRow := ctx360 ++ [guard 617 true]
private def ctx367 : List LRow := ctx357 ++ [guard 327 true]
private def ctx368 : List LRow := ctx367 ++ [guard 151 false]
private def ctx369 : List LRow := ctx367 ++ [guard 151 true]
private def ctx370 : List LRow := ctx369 ++ [guard 625 false]
private def ctx371 : List LRow := ctx370 ++ [guard 121 false]
private def ctx372 : List LRow := ctx370 ++ [guard 121 true]
private def ctx373 : List LRow := ctx369 ++ [guard 625 true]
private def ctx374 : List LRow := ctx348 ++ [guard 601 true]
private def ctx375 : List LRow := ctx374 ++ [guard 157 false]
private def ctx376 : List LRow := ctx374 ++ [guard 157 true]
private def ctx377 : List LRow := ctx376 ++ [guard 143 false]
private def ctx378 : List LRow := ctx376 ++ [guard 143 true]
private def ctx379 : List LRow := ctx378 ++ [guard 151 false]
private def ctx380 : List LRow := ctx378 ++ [guard 151 true]
private def ctx381 : List LRow := ctx380 ++ [guard 625 false]
private def ctx382 : List LRow := ctx381 ++ [guard 158 false]
private def ctx383 : List LRow := ctx381 ++ [guard 158 true]
private def ctx384 : List LRow := ctx383 ++ [guard 121 false]
private def ctx385 : List LRow := ctx383 ++ [guard 121 true]
private def ctx386 : List LRow := ctx380 ++ [guard 625 true]
private def ctx387 : List LRow := ctx347 ++ [guard 569 true]
private def ctx388 : List LRow := ctx387 ++ [guard 601 false]
private def ctx389 : List LRow := ctx388 ++ [guard 158 false]
private def ctx390 : List LRow := ctx389 ++ [guard 355 false]
private def ctx391 : List LRow := ctx389 ++ [guard 355 true]
private def ctx392 : List LRow := ctx388 ++ [guard 158 true]
private def ctx393 : List LRow := ctx392 ++ [guard 157 false]
private def ctx394 : List LRow := ctx392 ++ [guard 157 true]
private def ctx395 : List LRow := ctx394 ++ [guard 143 false]
private def ctx396 : List LRow := ctx394 ++ [guard 143 true]
private def ctx397 : List LRow := ctx396 ++ [guard 327 false]
private def ctx398 : List LRow := ctx397 ++ [guard 151 false]
private def ctx399 : List LRow := ctx397 ++ [guard 151 true]
private def ctx400 : List LRow := ctx399 ++ [guard 355 false]
private def ctx401 : List LRow := ctx400 ++ [guard 617 false]
private def ctx402 : List LRow := ctx401 ++ [guard 121 false]
private def ctx403 : List LRow := ctx401 ++ [guard 121 true]
private def ctx404 : List LRow := ctx400 ++ [guard 617 true]
private def ctx405 : List LRow := ctx399 ++ [guard 355 true]
private def ctx406 : List LRow := ctx405 ++ [guard 617 false]
private def ctx407 : List LRow := ctx405 ++ [guard 617 true]
private def ctx408 : List LRow := ctx396 ++ [guard 327 true]
private def ctx409 : List LRow := ctx408 ++ [guard 151 false]
private def ctx410 : List LRow := ctx408 ++ [guard 151 true]
private def ctx411 : List LRow := ctx410 ++ [guard 617 false]
private def ctx412 : List LRow := ctx411 ++ [guard 355 false]
private def ctx413 : List LRow := ctx412 ++ [guard 121 false]
private def ctx414 : List LRow := ctx412 ++ [guard 121 true]
private def ctx415 : List LRow := ctx411 ++ [guard 355 true]
private def ctx416 : List LRow := ctx410 ++ [guard 617 true]
private def ctx417 : List LRow := ctx387 ++ [guard 601 true]
private def ctx418 : List LRow := ctx417 ++ [guard 157 false]
private def ctx419 : List LRow := ctx417 ++ [guard 157 true]
private def ctx420 : List LRow := ctx419 ++ [guard 143 false]
private def ctx421 : List LRow := ctx419 ++ [guard 143 true]
private def ctx422 : List LRow := ctx421 ++ [guard 327 false]
private def ctx423 : List LRow := ctx422 ++ [guard 151 false]
private def ctx424 : List LRow := ctx422 ++ [guard 151 true]
private def ctx425 : List LRow := ctx424 ++ [guard 625 false]
private def ctx426 : List LRow := ctx425 ++ [guard 158 false]
private def ctx427 : List LRow := ctx425 ++ [guard 158 true]
private def ctx428 : List LRow := ctx427 ++ [guard 355 false]
private def ctx429 : List LRow := ctx428 ++ [guard 617 false]
private def ctx430 : List LRow := ctx429 ++ [guard 358 false]
private def ctx431 : List LRow := ctx429 ++ [guard 358 true]
private def ctx432 : List LRow := ctx428 ++ [guard 617 true]
private def ctx433 : List LRow := ctx427 ++ [guard 355 true]
private def ctx434 : List LRow := ctx424 ++ [guard 625 true]
private def ctx435 : List LRow := ctx421 ++ [guard 327 true]
private def ctx436 : List LRow := ctx435 ++ [guard 151 false]
private def ctx437 : List LRow := ctx435 ++ [guard 151 true]
private def ctx438 : List LRow := ctx437 ++ [guard 158 false]
private def ctx439 : List LRow := ctx437 ++ [guard 158 true]
private def ctx440 : List LRow := ctx439 ++ [guard 121 false]
private def ctx441 : List LRow := ctx439 ++ [guard 121 true]
end ThreeMatchLedger37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq272:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p272:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(53,1)]⟩]
private def ts272:List QTerm:=[(0,7,20,18456600),(0,1,21,8408640),(0,19,21,8047640),(0,1,22,70769110),(0,9,22,189163905),(0,15,22,43646705),(0,21,22,1069411200),(0,20,40,33753200),(0,22,41,12405440),(0,20,44,3065760),(0,22,45,45637280),(0,5,47,109508210),(0,7,47,118817165),(0,9,47,71508115),(0,11,47,68143975),(0,13,47,68143975),(0,20,47,5655813600),(0,21,47,4179285600),(0,22,47,3422606800),(0,47,47,5451518000),(0,3,48,46047260),(0,20,48,3633491600),(0,21,48,3430001600),(0,5,49,31949830),(0,11,49,25393690),(0,13,49,76850820),(0,22,49,3602924400),(0,7,50,34043440),(0,9,50,10388915),(0,11,50,59437130),(0,13,50,68143975),(0,21,50,1393095200),(0,7,51,16381610),(0,9,51,21437510),(0,20,51,6128434800),(0,21,51,2786190400),(0,9,52,3296975),(0,11,52,96301025),(0,20,52,5026586800),(0,21,52,6216192000),(0,7,53,59380035),(0,9,53,22392735),(0,11,53,23300080),(0,13,53,59437130),(2,0,0,363446288),(2,1,0,216289920),(2,2,0,392820592),(2,3,0,335807520),(1,0,0,1055032000),(1,1,0,13680091200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num272: Check ctx272 sq272 p272 ts272:=by decide +kernel
lemma node272(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx272):False:=close w nn cap bad ctx272 sq272 g p272 ts272 num272
private def sq273:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p273:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts273:List QTerm:=[(0,14,20,8499730919402885596800),(0,16,20,12188399978731229563200),(0,1,22,139604429082256379970),(0,9,22,54273346394685453110),(0,15,22,191744654409596222000),(0,19,22,260785628951564904760),(0,21,23,99371449355205951200),(0,22,29,29447163814516387040),(0,22,41,264156756544819771840),(0,5,47,210686530405252008745),(0,7,47,159336078699139434525),(0,9,47,60674348660293916065),(0,11,47,144670266268753683135),(0,13,47,78301429355675749930),(0,30,47,5388353855825164800),(0,3,48,124046692282167299845),(0,9,48,199814270125380654795),(0,41,48,10470609614010315680),(0,5,49,90973536830221641380),(0,7,49,25420169883937349155),(0,11,49,9552778503503378665),(0,48,49,8343631500084957344800),(0,11,50,8648057232685831200),(0,18,50,4250531340907503000000),(0,32,50,17540160655503124240),(0,34,50,9374825801731720800),(0,40,50,32474190133354378320),(0,41,50,51133214526955313040),(0,49,50,2701163836542460824000),(0,9,51,115531117083072777840),(0,24,51,38971347371355137520),(0,26,51,5037240999269159600),(0,32,51,10470609614010315680),(0,41,51,10470609614010315680),(0,49,51,470101998405937630000),(0,9,52,709655528335123120),(0,14,52,15823185910279015038400),(0,16,52,1104817961343207616000),(0,18,52,14104077783390838540800),(0,25,52,24642155465410433520),(0,32,52,81034553181182156720),(0,41,52,19117879192785057200),(0,6,53,17776220215463444774400),(0,8,53,1484969547237101557600),(0,47,53,3763469731461234812800),(0,53,53,859887004047118349600),(2,0,0,704141606105069828512),(2,1,0,57504536164835699552),(2,2,0,68630890127433781760),(2,3,0,419512500817720954528),(2,4,0,1629523226890351441568),(2,5,0,496267510096443364480),(2,6,0,921496124599706469600),(1,0,0,16855902939181525872000),(1,1,0,8209568325407309604800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num273: Check ctx273 sq273 p273 ts273:=by decide +kernel
lemma node273(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx273):False:=close w nn cap bad ctx273 sq273 g p273 ts273 num273
lemma node271(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx271):False:=by
 rcases guardSplit w ctx271 g 157 with h|h
 · exact node272 w nn cap bad h
 · exact node273 w nn cap bad h
private def sq275:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p275:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts275:List QTerm:=[(0,14,20,25095616991581080000),(0,1,22,1479625965691285090),(0,6,22,168551194175784000),(0,9,22,1195863740607142090),(0,15,22,451170422525415430),(0,19,22,117417462836552110),(0,21,23,114783291758817760),(0,20,25,128515892241144000),(0,22,25,269206699384743840),(0,20,41,176310425183096320),(0,20,43,172027154442559840),(0,20,45,84429720436873280),(0,22,45,867580397356114720),(0,5,47,987103687678737335),(0,7,47,761368156227692185),(0,11,47,353769383994666040),(0,13,47,524053806398420600),(0,1,48,192716712723481275),(0,3,48,611625738228304120),(0,9,48,175201024544906045),(0,5,49,346428764821810645),(0,7,49,155635492808218365),(0,13,49,530050454034875950),(0,48,49,20779660762732145200),(0,3,50,453925377908614890),(0,9,50,406115175994263500),(0,11,50,296238749734583550),(0,13,50,650915117298494700),(0,14,50,2690414234004660000),(0,50,50,2715983855859056000),(0,3,51,105151113543391205),(0,7,51,62479972192825995),(0,20,51,22627886123636256000),(0,24,51,179981963568586160),(0,26,51,51630083309687920),(0,40,51,116952502122554160),(0,17,52,108161397504507325),(0,19,52,101870515244192675),(0,47,52,34824940899359900000),(0,0,53,24929689927604948800),(0,7,53,810412449897642760),(0,11,53,96263375942255000),(0,13,53,410163505783768960),(2,0,0,1945657691912950976),(2,1,0,711899196217402688),(2,2,0,2413989824593915680),(2,3,0,3358430484710661696),(2,4,0,1450052333078072992),(2,5,0,1852157380523054560),(2,6,0,1774473265361453088),(2,7,0,3751850048999308800),(1,0,0,92607869026152728000),(1,1,0,813821440701931200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num275: Check ctx275 sq275 p275 ts275:=by decide +kernel
lemma node275(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx275):False:=close w nn cap bad ctx275 sq275 g p275 ts275 num275
private def sq278:List LRow:=[]
private def p278:List PItem:=[⟨⟨1,0,135,3,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts278:List QTerm:=[(0,21,23,204989344125280),(0,21,27,197944138140320),(0,22,45,390341810944800),(0,5,47,336305914796995),(0,7,47,832676892639020),(0,9,47,691697442975825),(0,11,47,64819639627600),(0,27,47,18199412316800),(0,29,47,118719536558480),(0,5,49,234425121437800),(0,14,49,5339643728550000),(0,23,49,60880795346800),(0,33,49,48483697069200),(0,49,49,825171338608900),(0,26,50,89862525610000),(0,34,50,24241848534600),(0,50,50,1477804272178100),(0,14,51,35137234357368000),(0,20,51,13581171973054400),(0,26,51,132386267545800),(0,40,51,12061217750600),(0,41,51,12061217750600),(0,48,51,5078574562547200),(0,50,51,3921414638067200),(0,51,51,1588978156405500),(0,22,52,49172999187884000),(0,19,53,64819639627600),(0,21,53,17073879865900000),(0,47,53,53948798363974800),(0,5,54,14344823139640),(0,14,54,54502745595882000),(0,23,54,21943249350880),(0,33,54,6101262617200),(0,54,54,4055792143814700),(0,0,55,33755321685800000),(0,22,55,83993791662924000),(2,0,0,1095374497703200),(2,1,0,1350212867432000),(2,2,0,3022001116992000),(2,3,0,414845693616640),(2,4,0,2853405181868384),(2,5,0,1171704892804160),(2,6,0,347103909751456),(2,7,0,84572644480896),(2,8,0,84572644480896),(2,9,0,2268611242236768)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num278: Check ctx278 sq278 p278 ts278:=by decide +kernel
lemma node278(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx278):False:=close w nn cap bad ctx278 sq278 g p278 ts278 num278
private def sq280:List LRow:=[]
private def p280:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(55,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts280:List QTerm:=[(0,2,20,169577111521475134400),(0,4,20,37424019189873008000),(0,8,20,252957220503060497600),(0,6,21,69416354891551712000),(0,9,22,1328230290124250640),(0,19,22,832199080290433840),(0,21,23,1216553039239088320),(0,21,27,1129513080194713280),(0,22,45,1223279787084612960),(0,0,47,33443679267737235200),(0,3,48,496256880285502325),(0,9,48,936911317789077675),(0,3,49,2228650998781545220),(0,5,49,393567401875813635),(0,4,50,41871865910995208000),(0,9,50,2273054528488550455),(0,4,51,70711183549833464000),(0,7,51,1360594031311235545),(0,30,51,181250547200962800),(0,22,52,298303465249123215200),(0,50,52,40380014716146820000),(0,8,53,29015333338837392800),(0,21,53,43516864991396236000),(0,53,53,55384643735788364800),(0,5,54,1047521720662276585),(0,23,54,405886692694760640),(0,27,54,587137239895723440),(0,1,55,2320609601793870035),(0,3,55,2465685886221609205),(0,17,55,189404661188094440),(0,32,55,19166093790995360),(0,47,55,24834601725807684800),(0,53,55,90528461958189494800),(0,1,56,3116402161082782000),(0,47,56,72826738942281368000),(0,53,56,6665796992451498000),(2,0,0,13094459169129247168),(2,1,0,12718805749557258560),(2,2,0,596901386853711808),(2,3,0,882751656018973504),(2,4,0,6124132275473580896),(2,5,0,472375734767699840),(2,6,0,4850338093525015168),(2,7,0,1254727465035854304),(2,8,0,16561104526792188704),(2,9,0,7559773196349952864),(2,10,0,4503321978433146880),(2,11,0,1254727465035854304)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num280: Check ctx280 sq280 p280 ts280:=by decide +kernel
lemma node280(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx280):False:=close w nn cap bad ctx280 sq280 g p280 ts280 num280
private def sq281:List LRow:=[]
private def p281:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts281:List QTerm:=[(0,5,21,35183029219635570442240),(0,21,25,160537200833421260741120),(0,21,29,21608492166790123760640),(0,22,29,62849585793353613834240),(0,22,45,35845302173167899146240),(0,3,47,85160088761066458478720),(0,5,47,227517348388233083581840),(0,7,47,82238466385065233910160),(0,11,47,57173482152885100167440),(0,13,47,95975380117514517277520),(0,3,48,98213212998202028036240),(0,9,48,324599431169233462119280),(0,32,48,50318035740285879031040),(0,41,48,75762954978978254365440),(0,5,49,11059100204466507716655),(0,14,49,7875479269156075371612000),(0,9,50,213968162566084152047295),(0,14,50,2751937929201072566016000),(0,32,50,16743072441803447324080),(0,41,50,26417406255627559612080),(0,3,51,93561767299861459418175),(0,7,51,86146179090126439797600),(0,9,51,29250431888087683337650),(0,11,51,38890383650642986914800),(0,41,51,44074463652352776194720),(0,49,51,855125649322708036812800),(0,21,52,6594919675520234610572800),(0,22,52,18865703047265301715507200),(0,47,52,6923978136869215743340800),(0,19,53,3709683146123507165440),(0,53,53,6666559784814727436595200),(0,5,54,175558908528112082141905),(0,14,54,101516362321585606884000),(0,49,54,776734828018315977835600),(0,51,54,1371233070904051183494400),(0,54,54,1449623892208443242471600),(0,1,55,19188722588925619910400),(0,47,55,1688585981005432754003200),(0,5,56,36786367043915377646160),(0,9,56,189704926778930748872080),(0,11,56,39870268916947887652015),(0,13,56,31370669928557727039345),(0,29,56,29529938451468307333120),(0,52,56,979644082780810134873600),(0,55,56,7376587851904187950464000),(2,0,0,46331512243935545763840),(2,1,0,948744695837502905730048),(2,2,0,799667693150437484209152),(2,3,0,848828788875418457559552),(2,4,0,125172761829373744048128),(2,5,0,755187822641461432396800),(2,6,0,901813987873100484364800),(2,7,0,848455608026297787651584),(2,8,0,292328816189083416480256)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num281: Check ctx281 sq281 p281 ts281:=by decide +kernel
lemma node281(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx281):False:=close w nn cap bad ctx281 sq281 g p281 ts281 num281
lemma node279(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx279):False:=by
 rcases guardSplit w ctx279 g 103 with h|h
 · exact node280 w nn cap bad h
 · exact node281 w nn cap bad h
lemma node277(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx277):False:=by
 rcases guardSplit w ctx277 g 151 with h|h
 · exact node278 w nn cap bad h
 · exact node279 w nn cap bad h
private def sq283:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p283:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts283:List QTerm:=[(0,6,20,133071153160993544123200),(0,14,20,849849431261129271876800),(0,5,21,6303769321618926886400),(0,21,23,4434796165223117772800),(0,20,33,1685722125496588876800),(0,22,35,3708430864218361011200),(0,20,41,2724661849767805337600),(0,22,45,17949497166687097664000),(0,0,47,252636426390323870356000),(0,3,47,2448016380710215813510),(0,5,47,38281913122475847588800),(0,7,47,28532571155958694964030),(0,9,47,16416576490664340734275),(0,13,47,19763199036148769673785),(0,9,48,3311936231918078438400),(0,14,48,524413724511450881280000),(0,48,48,209493238825058725184000),(0,5,49,639518467287868811600),(0,13,49,519753508741337914800),(0,14,49,2409810574386444739840000),(0,9,50,707765484392836486400),(0,14,50,1604154717097355298816000),(0,16,50,85479719444692804416000),(0,18,50,418986477650117450368000),(0,26,50,9655451467870266195200),(0,41,50,2192985892652835328000),(0,13,51,7186517173042075449600),(0,34,51,3009597858279225574400),(0,50,51,243171936814180027360000),(0,51,51,322691001777143473344000),(0,17,52,5262837579111489676800),(0,22,52,2640416351625772108135200),(0,52,52,181797063636014773472000),(0,2,53,206426165536597292637600),(0,19,53,14084514103409175171600),(0,47,53,890889665650515308322400),(0,47,54,454294794619167560174800),(0,54,54,328648929777690267008000),(0,5,55,18570956794602132352000),(0,16,55,637522667859384077277600),(0,22,55,2340794370329856592354400),(0,44,55,2788998932141539737600),(2,0,0,14417756815766015380480),(2,1,0,140841426016259463997056),(2,2,0,52319590742582716404960),(2,3,0,64099425967936063025440),(2,4,0,74980138247308813593600),(2,5,0,28507608397338737497600),(2,6,0,27258443791845801309152),(2,7,0,15155039277935326437216),(2,8,0,134800591040709056579936),(2,9,0,7891138297486661749760),(2,10,0,44134175786918801388704),(2,11,0,88501051982778537439296),(1,0,0,332631339669726006400000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num283: Check ctx283 sq283 p283 ts283:=by decide +kernel
lemma node283(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx283):False:=close w nn cap bad ctx283 sq283 g p283 ts283 num283
private def sq286:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p286:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(54,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(57,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts286:List QTerm:=[(0,2,20,25892462678214129029992000),(0,4,20,110578403917506915839387200),(0,6,20,11205847255701218694643200),(0,14,20,123063976853382276681577600),(0,6,21,21936352336257499587611200),(0,12,21,63956336537305026417900800),(0,19,21,127161905629766106236160),(0,9,22,2892795590602783500787230),(0,21,23,463868303028070404530400),(0,22,29,156334709763560247098720),(0,22,41,670593456591544041432000),(0,22,45,679353470807230088632480),(0,5,47,1376330194280948705286415),(0,3,48,650368429025434445134035),(0,9,48,590564143556814902695215),(0,5,49,505477166131399999131070),(0,10,49,10172952450381288498892800),(0,23,49,48127545394033003552640),(0,35,49,263929777694307634306400),(0,0,50,8741638581238478538784000),(0,9,50,798945726583030832620895),(0,12,50,18168489493265937309265600),(0,14,50,20711546100493394464319200),(0,3,51,353129091088261357587510),(0,7,51,364730895510229318954235),(0,28,51,99892325915171470839600),(0,50,52,50488380904324771135617600),(0,52,52,28502293700288443974037200),(0,40,53,194681723567546539375440),(0,47,53,15973676103746509684864800),(0,54,54,14170720971823612904079200),(0,1,55,203991670662304683471565),(0,3,55,59193024289906638789000),(0,15,55,1272023107230126619732410),(0,17,55,845783851348392697223985),(0,36,55,181853277207319177557920),(0,51,55,9489770961941289729762000),(0,53,55,26590505370916359356435200),(0,55,56,39601181025768905700199200),(0,1,57,1635706136248913161465375),(0,47,57,47650657699853513290746400),(0,51,57,35246281331340513758000800),(2,0,0,1155759563337395948412192),(2,1,0,3784985779885061413639584),(2,2,0,5800415740217791809574080),(2,3,0,7170300472933700899175744),(2,4,0,2086303165521285632814592),(2,5,0,3953360184253130132966400),(2,6,0,979915645637387583633120),(2,7,0,1393108816996747573992096),(2,8,0,2506777890683349016374720),(2,9,0,10058700441184033754541376),(2,10,0,5432555648505555960864416),(1,0,0,148710707577986128545377600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num286: Check ctx286 sq286 p286 ts286:=by decide +kernel
lemma node286(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx286):False:=close w nn cap bad ctx286 sq286 g p286 ts286 num286
private def sq287:List LRow:=[]
private def p287:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts287:List QTerm:=[(0,9,22,501884921219499340),(0,21,32,179059612846142240),(0,21,34,59204274710873760),(0,22,41,3216192287224781120),(0,3,47,1947960913012023990),(0,5,47,1491182656713965825),(0,7,47,81093922689292890),(0,9,47,1862587788789760350),(0,13,47,75296136750054935),(0,3,48,314936603757192820),(0,32,48,119131943778508000),(0,3,49,156752884739406200),(0,5,49,1164987221593160770),(0,14,49,213694260866696428800),(0,16,49,24900683927442768000),(0,23,49,123625192618458960),(0,33,49,75211039064729280),(0,9,50,401914158977983860),(0,14,50,188199941998437616800),(0,9,51,66954539278811740),(0,50,51,12747159434129406000),(0,51,51,16700643918001518800),(0,17,52,735694750329112800),(0,22,52,212702854410437640000),(0,52,52,5251298273593154400),(0,53,53,36512462959533685600),(0,15,54,412020151906588270),(0,47,54,31277163929482346000),(0,54,54,3191564227277168800),(0,17,55,99580474333424000),(0,47,55,117060260536206302000),(0,5,56,1555767109280898915),(0,7,56,338253693193534360),(0,13,56,701009059784689125),(0,22,56,6705018046951874400),(0,48,56,16373293869988341200),(0,50,56,13195241180803357200),(0,56,56,21808997181889594400),(0,5,57,2926879589224451525),(0,9,57,51414148232304750),(0,13,57,333974703544782135),(0,52,57,14495587348143244000),(0,54,57,14198769877735222000),(2,0,0,364863895253186816),(2,1,0,6339014779129012352),(2,2,0,2659559680343700448),(2,3,0,3091987133578517280),(2,4,0,10929881065016491680),(2,5,0,3105597608671305600),(2,6,0,3806703938862507904),(2,7,0,36205482717982368),(2,8,0,13365702235429861536),(2,9,0,1441551795492403584),(2,10,0,3561642919402679872),(2,11,0,8931279967817389760)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num287: Check ctx287 sq287 p287 ts287:=by decide +kernel
lemma node287(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx287):False:=close w nn cap bad ctx287 sq287 g p287 ts287 num287
lemma node285(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx285):False:=by
 rcases guardSplit w ctx285 g 121 with h|h
 · exact node286 w nn cap bad h
 · exact node287 w nn cap bad h
private def sq288:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p288:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(55,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(56,1)]⟩,⟨⟨1,2,113,9,0,625⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts288:List QTerm:=[(0,9,22,157661940060800),(0,21,23,26078917856000),(0,21,25,2756939216000),(0,22,29,14733827673600),(0,3,47,58320191690135),(0,5,47,146778312337630),(0,7,47,58998952493435),(0,13,47,84734319974800),(0,1,48,112427114786300),(0,3,48,56158877579100),(0,9,48,53264656677900),(0,15,48,14607782868700),(0,0,49,3061336483504000),(0,7,49,2990229049900),(0,13,49,11776614982800),(0,14,49,5052627019141600),(0,16,49,4604296963477600),(0,6,50,1405821749264000),(0,9,50,104246965680700),(0,10,50,1884258397248000),(0,14,50,4599640157397600),(0,16,50,6488555360725600),(0,18,50,1884258397248000),(0,4,51,1403937155888800),(0,9,51,8941141030900),(0,26,51,1694368745600),(0,47,52,5880486423584000),(0,52,52,1514948217680000),(0,4,54,7843392482287200),(0,15,54,2831167885900),(0,47,54,3524783989816000),(0,1,55,7910111362300),(0,17,55,25311962589700),(0,47,55,130954612760000),(0,4,56,4361755593568000),(0,6,56,6205481149008000),(0,47,56,210380340789200),(0,52,56,50698043690800),(2,0,0,184946592763520),(2,1,0,273194131120000),(2,2,0,195243593746560),(2,3,0,62317151112320),(2,4,0,377382129968000),(2,5,0,219873517904000),(2,6,0,311583834806400),(2,7,0,116360494145696),(2,8,0,22578857262944),(2,9,0,30511690578560),(2,10,0,192375684811296),(2,11,0,175413879043008),(2,12,0,130541545425696),(1,0,0,12371986309344000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num288: Check ctx288 sq288 p288 ts288:=by decide +kernel
lemma node288(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx288):False:=close w nn cap bad ctx288 sq288 g p288 ts288 num288
lemma node284(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx284):False:=by
 rcases guardSplit w ctx284 g 625 with h|h
 · exact node285 w nn cap bad h
 · exact node288 w nn cap bad h
lemma node282(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx282):False:=by
 rcases guardSplit w ctx282 g 151 with h|h
 · exact node283 w nn cap bad h
 · exact node284 w nn cap bad h
lemma node276(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx276):False:=by
 rcases guardSplit w ctx276 g 327 with h|h
 · exact node277 w nn cap bad h
 · exact node282 w nn cap bad h
lemma node274(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx274):False:=by
 rcases guardSplit w ctx274 g 157 with h|h
 · exact node275 w nn cap bad h
 · exact node276 w nn cap bad h
lemma node270(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx270):False:=by
 rcases guardSplit w ctx270 g 143 with h|h
 · exact node271 w nn cap bad h
 · exact node274 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq291:List LRow:=[]
private def p291:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts291:List QTerm:=[(0,8,20,3919108685435200),(0,12,20,4181920139118400),(0,16,20,4181920139118400),(0,6,21,29689171665296000),(0,8,21,15833132695816000),(0,1,22,964495143220440),(0,9,22,995275921863620),(0,15,22,415754237837930),(0,17,22,138551135391020),(0,19,22,1420768164487470),(0,21,33,31511015075040),(0,21,34,90881300243520),(0,20,44,428684207646560),(0,0,47,76062849809832000),(0,7,47,547093377513420),(0,9,47,92950532927430),(0,11,47,1476249083372595),(0,13,47,481304619316795),(0,44,47,74168375488480),(0,1,48,66655784298590),(0,3,48,127268805858900),(0,9,48,439475433550270),(0,3,49,617686266010750),(0,5,49,8398793858380),(0,7,49,188194730414225),(0,11,49,908789598978420),(0,13,49,739747640730465),(0,48,49,15958266004846800),(0,9,50,27849472613215),(0,11,50,904494095569980),(0,13,50,521813160616725),(0,16,50,8764574738836800),(0,18,50,9492416907811200),(0,34,50,76198274337360),(0,8,51,7430920928880000),(0,22,51,55971395580228800),(0,47,51,13359847872843600),(0,48,51,21429926386937600),(0,51,51,17091118136424000),(0,3,52,368531502805595),(0,11,52,937062538086005),(0,49,52,13867305935287600),(0,7,53,532254095004320),(0,9,53,431004571631215),(0,11,53,198160206920630),(0,13,53,599230110957595),(0,22,53,10181504468712000),(2,0,0,5690865842298656),(2,1,0,2238285158176928),(2,2,0,2616592763658400),(2,3,0,1098867700781600),(2,4,0,1903806490927744),(2,5,0,3043888155332992),(2,6,0,498812025247680)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num291: Check ctx291 sq291 p291 ts291:=by decide +kernel
lemma node291(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx291):False:=close w nn cap bad ctx291 sq291 g p291 ts291 num291
private def sq292:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p292:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts292:List QTerm:=[(0,4,20,454541609408481771912000),(0,12,20,309738466861310843736000),(0,6,21,251746201968271702606400),(0,10,21,8608317500827640617600),(0,19,21,2086373621562553664160),(0,1,22,23946126910599500520950),(0,9,22,29434609505978157531030),(0,15,22,1300423035936780929390),(0,19,22,17947784670538855821670),(0,21,23,4876113014041312176480),(0,21,25,4207412418113707020000),(0,20,32,6574853753735979434080),(0,21,33,4846900790811237945920),(0,5,47,13788252814701766413055),(0,7,47,8713667790737110435055),(0,9,47,6588580542511951895540),(0,11,47,18967280363819814931930),(0,13,47,2732386697574685847220),(0,3,48,3067320802551540039800),(0,9,48,11300882925776464135400),(0,41,48,2472325648285592759840),(0,3,49,3496764651602329168505),(0,5,49,8151313807018219770945),(0,11,49,1173807282467769725210),(0,13,49,11037577089671410168460),(0,16,49,350137778406444840780000),(0,33,49,391874975276045271200),(0,49,49,560072991912162021453200),(0,11,50,602511467028905231280),(0,18,50,927631797095688475752000),(0,34,50,2395450345654063155920),(0,22,51,1767712838524198823285600),(0,47,51,363329460740413812226000),(0,51,51,314457632677665933273200),(0,9,52,241329123011113616315),(0,11,52,4240856469707683759685),(0,18,52,1489517220241089858728800),(0,32,52,3432377361469683136000),(0,6,53,297093676704626074764800),(0,8,53,307830115633593316570400),(0,10,53,426880912591470716061600),(0,19,53,1570704684107942717520),(0,47,53,137832821490188898961200),(0,51,53,16951834568798998073200),(0,53,53,226079334363234113878800),(2,0,0,54503977166492009216288),(2,1,0,10511545614098760364064),(2,2,0,32204458125101247167456),(2,3,0,48886674965773897195360),(2,4,0,12669147992933836624320),(2,5,0,67882441119337901058688),(2,6,0,34548334378609757348224),(2,7,0,68118270479312537896576),(2,8,0,4439112676895075707424),(1,0,0,77225319363556357220800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num292: Check ctx292 sq292 p292 ts292:=by decide +kernel
lemma node292(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx292):False:=close w nn cap bad ctx292 sq292 g p292 ts292 num292
lemma node290(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx290):False:=by
 rcases guardSplit w ctx290 g 157 with h|h
 · exact node291 w nn cap bad h
 · exact node292 w nn cap bad h
private def sq294:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p294:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts294:List QTerm:=[(0,4,20,728457611893805016000),(0,9,20,1488811835108220820),(0,14,20,772847418089005201600),(0,18,20,70285692465412990400),(0,19,21,23662436703585775860),(0,1,22,111800831189026960280),(0,9,22,193265585090176886570),(0,19,22,80423227763500515370),(0,21,25,15137093123039069440),(0,20,26,5614957120834805920),(0,20,32,20067588149410226240),(0,21,33,27158445970916581120),(0,20,41,1506627550479009120),(0,5,47,65722343853278664395),(0,7,47,57741083347196737660),(0,9,47,7255363166649935190),(0,11,47,86052882331074037035),(0,13,47,8632812902196934920),(0,21,47,1006587586516803997600),(0,1,48,1707635940545428740),(0,3,48,6600237996320232140),(0,9,48,23874743111807258090),(0,41,48,10972070198537809760),(0,3,49,2234436941093859625),(0,5,49,36725327559914734115),(0,11,49,22407032669729242665),(0,13,49,28448212270297205505),(0,16,49,3087894377409514176000),(0,49,49,1780644812214695804800),(0,11,50,28132011015828056550),(0,14,50,1523156702810510774400),(0,18,50,2896892059054337349600),(0,34,50,8638926138347926880),(0,22,51,7845030191954533978400),(0,47,51,1916556521805974726400),(0,51,51,953210437096985746400),(0,10,52,5733957989725561412800),(0,17,52,7348683016153425405),(0,19,52,38367611145063085795),(0,52,52,1396628628768732284000),(0,0,53,3518828943686296551200),(0,7,53,44846348884923746480),(0,13,53,1044231336661591210),(0,16,53,3189690371599523909600),(2,0,0,248465764729715329728),(2,1,0,132162271238637688384),(2,2,0,66887575771498407008),(2,3,0,97196048350384768128),(2,4,0,336199183073216767104),(2,5,0,153971813477948068416),(2,6,0,112312389382598539264),(2,7,0,12028022778038593568),(2,8,0,279009711682003248192),(2,9,0,42996696318562907808),(1,0,0,2112076158822474284800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num294: Check ctx294 sq294 p294 ts294:=by decide +kernel
lemma node294(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx294):False:=close w nn cap bad ctx294 sq294 g p294 ts294 num294
private def sq296:List LRow:=[]
private def p296:List PItem:=[⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(49,1),(50,1),(51,1)]⟩]
private def ts296:List QTerm:=[(0,19,21,3474722576819989686080),(0,21,33,1344494578424136410720),(0,20,41,1272518731235004396960),(0,22,45,7513258103184887162720),(0,3,47,5675785684576592403970),(0,5,47,6226925759530870325375),(0,7,47,9859620817694546073045),(0,9,47,7669511527146433077620),(0,11,47,8262103395644567646150),(0,21,47,164277884912868422608000),(0,5,48,326239352533119979520),(0,33,48,473139689350942208720),(0,48,48,15496369245323199027200),(0,5,49,2375530116222060965600),(0,14,49,815500599702899429783200),(0,16,49,357693357189477611740800),(0,23,49,46099375318927811360),(0,33,49,123235612108657460400),(0,48,49,262981142502866422155200),(0,9,50,1588926248898160191630),(0,11,50,2192847823165687940210),(0,14,50,484618787141287446770400),(0,18,50,484077177935468346817600),(0,41,50,1969844305300815725840),(0,6,51,28115974512845870260800),(0,47,51,353408615368139321543600),(0,51,51,178993669220357705784400),(0,10,52,314226091935834652687200),(0,17,52,3172558364772095005370),(0,19,52,2186564323802842212310),(0,22,52,865021893636211003588000),(0,47,52,283058799706986857793600),(0,21,53,421703840290242991164000),(0,53,53,41933114259379535346800),(0,0,54,392770891825528706434400),(0,5,54,11556498403990307875040),(0,18,54,279296084475959633067200),(0,22,54,478728422782916636681600),(0,37,54,223359120103417108640),(2,0,0,25165097564133881805920),(2,1,0,1046565582205117417728),(2,2,0,14319493537628616462752),(2,3,0,20222872394362581188064),(2,4,0,9001440583119165152896),(2,5,0,27161008483371978546240),(2,6,0,8339312291112625805024),(2,7,0,24372517667633828174528),(2,8,0,25460957996925542418112),(2,9,0,25067405322129989134496),(2,10,0,1938839884542721600096),(2,11,0,11450172810350830288864),(2,12,0,29290310257914815979136),(2,13,0,13108012909724367340800),(2,14,0,11759074213598001285824)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num296: Check ctx296 sq296 p296 ts296:=by decide +kernel
lemma node296(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx296):False:=close w nn cap bad ctx296 sq296 g p296 ts296 num296
private def sq298:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p298:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts298:List QTerm:=[(0,2,20,46561752357781401111404800),(0,4,20,149302555868160387375886400),(0,10,20,1040949112858266069820800),(0,8,21,56191009263386225401792000),(0,10,21,62899970467411271451998400),(0,16,21,8760930767472749022526400),(0,18,21,11941084386957336473491200),(0,1,22,3779440257884737177650),(0,9,22,3145063646258424846149280),(0,15,22,282928651783941856788280),(0,19,22,114344877274468226015190),(0,20,26,132712881914077426782400),(0,21,33,17217432581742644341280),(0,20,41,5478679541359295104320),(0,3,48,649482259755824011863465),(0,9,48,326782540316209292608135),(0,8,49,3073849854361166600708800),(0,10,49,26549045293540128179825600),(0,16,49,5495646922572792688774400),(0,23,49,121977191207207383979360),(0,24,49,128369651029741879936480),(0,0,50,8113266307118284016402400),(0,9,50,1217164903797196681870560),(0,14,50,703509388577643722122400),(0,43,50,5629485543753477318800),(0,22,51,55939111523912100492269600),(0,25,51,74497677707566774508160),(0,51,51,13274522646770064089912800),(0,2,52,11263366454049346689284000),(0,17,52,141503106833118797627280),(0,50,52,9058273908653116908868800),(0,52,52,822728285605980036291600),(0,4,53,1515066048394288090086400),(0,8,53,42400418861933830448897600),(0,53,53,14146095882555707266570400),(0,1,54,6788136502950294153925),(0,9,54,94924088250946895555455),(0,15,54,251290559897662856664860),(0,32,54,104531612203906018998320),(0,52,54,30283753099243298029318800),(0,1,55,1221840525181702163350160),(0,47,55,29915449283777955695046800),(0,53,55,1092391896074789434041600),(2,0,0,624561463416107835965568),(2,1,0,600095852540498358212160),(2,2,0,3008460310158256906580416),(2,3,0,3781410793868971466989920),(2,4,0,757713880191836349226336),(2,5,0,2653167774392207015669760),(2,6,0,2872959220225860121633504),(2,7,0,2211181228021138205050880),(2,8,0,316388314775398025572864),(2,9,0,842357248682115857216992),(2,10,0,10777520833480461002454720),(1,0,0,148219807494852278549854400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num298: Check ctx298 sq298 p298 ts298:=by decide +kernel
lemma node298(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx298):False:=close w nn cap bad ctx298 sq298 g p298 ts298 num298
private def sq299:List LRow:=[]
private def p299:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(54,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(47,1),(49,1),(50,1)]⟩]
private def ts299:List QTerm:=[(0,6,21,61877449203879607534400),(0,21,23,40279519377865558880),(0,22,29,136909650151765421440),(0,21,33,241353827894136675200),(0,22,41,956036919091937674080),(0,5,47,447214398337705837355),(0,7,47,926855866601511323855),(0,9,47,446295464592798443280),(0,11,47,542740579068224243190),(0,21,47,38962214842984224069600),(0,3,48,655810530284264326350),(0,9,48,162075530443276815730),(0,25,48,277136323821005340480),(0,32,48,89320635013726048400),(0,41,48,170110193295565894960),(0,5,49,108882757326623515385),(0,13,49,68507969697489638695),(0,14,49,31799457621279098532800),(0,16,49,33358973614835518543200),(0,18,49,6177242152162633053600),(0,33,49,18422630899140768560),(0,9,50,746780840112993356000),(0,14,50,17947207432341680056000),(0,16,50,26389700871939774986400),(0,6,51,11022419545277835143200),(0,47,51,42331027499820039915200),(0,51,51,11050667644429589827600),(0,17,52,165258746353495542960),(0,22,52,77755295822756967688000),(0,47,52,38223709068588778898400),(0,52,52,2730432173739797647200),(0,21,53,3071322699964038152000),(0,53,53,21615935221631898323600),(0,1,54,139902452614046111360),(0,5,55,774900966206151669025),(0,9,55,90463110608832637205),(0,11,55,70863981062628408010),(0,21,55,1497765884612152369600),(0,29,55,4641062308227570320),(0,51,55,5841059775779899385600),(0,52,55,14669692637011804874000),(2,0,0,3521509793158424408672),(2,1,0,1319585661481943889088),(2,2,0,852372187925042766080),(2,3,0,305590410656963657504),(2,4,0,358544899439401535360),(2,5,0,1467227962297941316704),(2,6,0,218434573899183811776),(2,7,0,4394146071772075519200),(2,8,0,314876125184899256192),(2,9,0,532307668774487573504),(2,10,0,1352903858253347509408),(2,11,0,2874747929466603257856),(2,12,0,3007670529108934829344),(2,13,0,1162748468951846810592)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num299: Check ctx299 sq299 p299 ts299:=by decide +kernel
lemma node299(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx299):False:=close w nn cap bad ctx299 sq299 g p299 ts299 num299
lemma node297(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx297):False:=by
 rcases guardSplit w ctx297 g 121 with h|h
 · exact node298 w nn cap bad h
 · exact node299 w nn cap bad h
lemma node295(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx295):False:=by
 rcases guardSplit w ctx295 g 151 with h|h
 · exact node296 w nn cap bad h
 · exact node297 w nn cap bad h
lemma node293(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx293):False:=by
 rcases guardSplit w ctx293 g 157 with h|h
 · exact node294 w nn cap bad h
 · exact node295 w nn cap bad h
lemma node289(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx289):False:=by
 rcases guardSplit w ctx289 g 143 with h|h
 · exact node290 w nn cap bad h
 · exact node293 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq303:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p303:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(20,2),(47,1),(52,1),(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(20,2),(47,1),(52,1),(53,1)]⟩]
private def ts303:List QTerm:=[(0,2,20,55214728654164800),(0,4,20,127427417315880000),(0,6,20,1080894109398670400),(0,10,20,231848489871484800),(0,12,20,537452460587264000),(0,6,21,383095664878056000),(0,3,22,445962479163160),(0,9,22,18539687359349660),(0,19,22,2923664650460460),(0,21,23,1412067685468320),(0,21,25,662012911423680),(0,21,27,3446876194120800),(0,22,45,883545820579360),(0,0,47,577523913496708800),(0,21,47,370005209197716800),(0,22,47,63284362660135200),(0,1,48,8216150771072990),(0,3,48,1193842339157235),(0,17,48,276284914048395),(0,19,48,1019241547525380),(0,13,49,1200364967176400),(0,21,49,509120357215986400),(0,48,49,77533136890981200),(0,22,50,274725249965493600),(0,48,50,174063962362635200),(0,50,50,84502403156407200),(0,3,51,380943183449135),(0,17,51,1175597803550385),(0,24,51,1520483144361680),(0,28,51,2815412030250320),(0,30,51,630515265156800),(0,43,51,478459178798640),(0,51,51,36085701816159600),(0,1,52,3283285592864400),(0,4,52,126846829482416800),(0,6,52,721717240356454400),(0,8,52,180191241230618400),(0,10,52,561017494904008800),(0,12,52,184401633348324000),(0,18,52,160164198719709600),(0,49,52,8802370627597600),(0,7,53,2921071822593440),(0,13,53,1450206964760960),(0,22,53,414989503929888800),(0,45,53,2578588273327600),(2,0,0,46048692701536608),(2,1,0,11483477604062336),(2,2,0,11617478935806016),(2,3,0,1964712607876384),(2,4,0,158509847206496),(2,5,0,13557368855894400),(2,6,0,16375974229572960),(2,7,0,11397162049942272),(2,8,0,29861148792380928),(1,0,0,524737541862526400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num303: Check ctx303 sq303 p303 ts303:=by decide +kernel
lemma node303(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx303):False:=close w nn cap bad ctx303 sq303 g p303 ts303 num303
private def sq304:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p304:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(53,1)]⟩]
private def ts304:List QTerm:=[(0,0,20,245976693700325949440),(0,6,20,134063095769982402560),(0,10,20,440331410946203566080),(0,12,20,393886715263575326720),(0,5,21,679136960522839331),(0,6,21,434605942437373097440),(0,12,21,9084776262567572960),(0,19,21,57618599246865629),(0,9,22,6919015367750685184),(0,19,22,46068519305752064),(0,21,23,213271792635068416),(0,20,25,1188030887474085888),(0,21,25,2974623711030883568),(0,21,29,359354965846507520),(0,21,35,1289560212481269760),(0,20,45,186920572702941184),(0,2,47,45269040869828608000),(0,10,47,50593962209132298240),(0,12,47,62737263626279198720),(0,14,47,2478466202911498240),(0,25,47,282296291984408576),(0,43,47,543850363388923904),(0,1,48,5019968633151733248),(0,3,48,1844935397738666496),(0,9,48,2708236891329392640),(0,19,48,1628408006361643008),(0,3,49,652976614411540992),(0,13,49,745508230551283200),(0,49,49,55264595735381790720),(0,21,50,125115998251104642320),(0,49,50,74300304956862074880),(0,3,51,1520425961634275328),(0,4,51,269506870878670848000),(0,28,51,2217841127105232896),(0,45,51,571452569302687744),(0,51,51,77574925436618813440),(0,1,52,5177933248402612480),(0,6,52,294590830294281666560),(0,10,52,610992081181152993280),(0,12,52,228361952119629250560),(0,17,52,249071408118886144),(0,0,53,154349338386373509120),(0,3,53,1139542058300928000),(0,6,53,23565182937746350080),(0,50,53,72616500959983042560),(2,0,0,36808289637079089152),(2,1,0,8425901289222062080),(2,2,0,21799959378765447168),(2,3,0,8484031322925907968),(2,4,0,11139430881270284288),(2,5,0,9837841793172078592),(1,0,0,157103643630063206400),(1,1,0,539022455534096629760),(1,2,0,51356871742276648960),(1,3,0,35383464517121228800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num304: Check ctx304 sq304 p304 ts304:=by decide +kernel
lemma node304(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx304):False:=close w nn cap bad ctx304 sq304 g p304 ts304 num304
lemma node302(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx302):False:=by
 rcases guardSplit w ctx302 g 625 with h|h
 · exact node303 w nn cap bad h
 · exact node304 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq307:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p307:List PItem:=[⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(54,1)]⟩]
private def ts307:List QTerm:=[(0,12,20,137264596794066400),(0,16,20,386338050001349600),(0,13,21,27510551168220960),(0,20,21,1095761326587698400),(0,3,22,5624323874323950),(0,9,22,42334507360198560),(0,15,22,20035926392819555),(0,17,22,23531570413975585),(0,19,22,31786763140499310),(0,20,32,4286695223530400),(0,20,44,5198661354450080),(0,22,45,6826926730635840),(0,9,47,27369720788674640),(0,21,47,267792890328355200),(0,22,47,434131924101525600),(0,43,47,5762250709463760),(0,44,47,13871196226989120),(0,46,47,2712518841864040),(0,47,47,397449490497349400),(0,1,48,8464081316412870),(0,9,48,5291194267697610),(0,21,48,555178176391020000),(0,48,49,171107617320279600),(0,20,50,739309370937494000),(0,47,50,958899350758744800),(0,3,51,1350769854140955),(0,17,51,3106021919652645),(0,20,51,85127426662574400),(0,51,51,1101253104132830400),(0,7,52,14655823983948480),(0,13,52,49370856563802240),(0,22,52,105853947937120800),(0,50,52,1593881866613413200),(0,7,53,14233111802523180),(0,13,53,30415602623135460),(0,30,53,962286680122080),(0,38,53,3185112003918240),(0,9,54,8044847112263685),(0,11,54,11073293439305515),(0,21,54,2341734563637507200),(0,49,54,112167716888364000),(0,50,54,1849834128155700800),(0,51,54,567150918817032800),(2,0,0,869731549760256),(2,1,0,1869223929511296),(2,2,0,118881184881378240),(2,3,0,103591597053440736),(2,4,0,93338347358233440),(2,5,0,34066995501900480),(2,6,0,9209592767634720),(2,7,0,125517693543747840),(1,0,0,382439306012908800),(1,1,0,1799783639783664000),(1,2,0,774567436140715200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num307: Check ctx307 sq307 p307 ts307:=by decide +kernel
lemma node307(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx307):False:=close w nn cap bad ctx307 sq307 g p307 ts307 num307
private def sq308:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p308:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩]
private def ts308:List QTerm:=[(0,6,20,35245663014549233256000),(0,2,21,7010871867747143520000),(0,1,22,1737135200518870771450),(0,3,22,421926880201731076230),(0,9,22,2055031572068699547370),(0,15,22,1147540090627467245380),(0,19,22,902116308434027709810),(0,21,22,16361208386666103049600),(0,20,23,4760731012221800000),(0,20,25,1014196843976483223680),(0,22,27,43928665985483165760),(0,20,32,101619532473094439680),(0,21,33,26385061368691245760),(0,21,37,151223692614236390080),(0,3,47,383743503802685810755),(0,5,47,593838506974923287060),(0,7,47,326624483424716954255),(0,9,47,85821993078640906330),(0,43,47,372935132357164291440),(0,3,48,35668547313243005760),(0,21,48,16801130339862275192000),(0,13,49,258788071132137022080),(0,48,49,8400565169931137596000),(0,20,50,21513525553270760480000),(0,47,50,51012528143037973811600),(0,1,51,234763862419977993895),(0,3,51,959227704260835546950),(0,15,51,219556639244759782275),(0,51,51,12010053191648214413600),(0,7,52,456598285420413523055),(0,11,52,504019914357297229930),(0,13,52,801637286207597264775),(0,21,52,5284788285544063450400),(0,48,52,7243187255145164302400),(0,0,53,17928740985680942892000),(0,7,53,642512950461127238970),(0,11,53,569753067800858175250),(0,13,53,720802555121300829780),(0,21,53,15048569981067120023200),(0,30,53,123659476779503166240),(0,17,54,58944966130004749115),(0,19,54,96928536010000846645),(0,45,54,243119986164844767920),(0,47,54,30939882566407130538800),(0,52,54,38740151110736554850800),(0,53,54,27407794792535978884400),(2,0,0,2006803532469252414240),(2,1,0,1210060873793592326656),(2,2,0,1697518355953191496800),(2,3,0,2468054525316825654720),(2,4,0,3650839659278303014080),(2,5,0,2619004528510737659872),(2,6,0,7169280386815665645952),(1,0,0,146430536804791706236800),(1,1,0,119647887793350564251200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num308: Check ctx308 sq308 p308 ts308:=by decide +kernel
lemma node308(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx308):False:=close w nn cap bad ctx308 sq308 g p308 ts308 num308
lemma node306(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx306):False:=by
 rcases guardSplit w ctx306 g 143 with h|h
 · exact node307 w nn cap bad h
 · exact node308 w nn cap bad h
private def sq310:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p310:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩]
private def ts310:List QTerm:=[(0,6,20,836170196107058496000),(0,13,21,3550070808006925120),(0,1,22,13070107970122492800),(0,3,22,2240495941236907770),(0,9,22,9175821160142809620),(0,15,22,12839582437134942060),(0,17,22,839894172048890010),(0,19,22,9833270067161955180),(0,20,25,4598104267707840),(0,21,27,2055509039611590080),(0,20,32,1760600138881900320),(0,22,35,2232207463390992000),(0,21,37,2319789557973418560),(0,21,38,2363134061065536320),(0,7,47,5111097242155767225),(0,9,47,7568943857853308775),(0,21,47,493248992825303100000),(0,1,48,1866681546507464220),(0,9,48,5809140652075209540),(0,13,49,837645864071333760),(0,48,49,133757837079703509600),(0,20,50,404694047975544741600),(0,21,50,71036398025662232000),(0,47,50,665754905391695830800),(0,3,51,3543860859838078725),(0,15,51,2206374922092780855),(0,17,51,1437664333682382660),(0,51,51,294822427461477678000),(0,7,52,2077049577418459245),(0,11,52,3458843961296325615),(0,13,52,13507999682986963620),(0,50,52,151625159109556016400),(0,6,53,366337738682113276800),(0,12,53,749669836138605972000),(0,19,53,4486137652695164400),(0,50,53,241752531741215817600),(0,6,54,471882488199741064800),(0,9,54,2670364855833914250),(0,11,54,1329757665641619750),(0,12,54,279367390227448058400),(0,16,54,231622372934866195200),(0,18,54,278474012606622434400),(0,32,54,4160716629815044800),(0,50,54,237205972044283050000),(2,0,0,9630655175621491200),(2,1,0,22143622471792219008),(2,2,0,34545796370234390592),(2,3,0,33068833541226907200),(2,4,0,45319906173872606400),(2,5,0,9981346481946942336),(2,6,0,7547001651436264704),(2,7,0,46234406533683168000),(1,0,0,1038271864432661395200),(1,1,0,56036919334962326400),(1,2,0,760009865833673294400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num310: Check ctx310 sq310 p310 ts310:=by decide +kernel
lemma node310(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx310):False:=close w nn cap bad ctx310 sq310 g p310 ts310 num310
private def sq313:List LRow:=[]
private def p313:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts313:List QTerm:=[(0,8,21,566636506936320000),(0,21,27,12002936007398400),(0,22,35,23709591031526400),(0,22,45,59815103658451200),(0,0,47,2353381537704672000),(0,5,47,7695460539398510),(0,7,47,32535400343595040),(0,9,47,25995782748481650),(0,49,49,857505924889464000),(0,27,50,10723438894835200),(0,50,50,706402856373112000),(0,4,51,813965638800480000),(0,24,51,4745654526122640),(0,26,51,25877240636838960),(0,3,52,22546698645412240),(0,7,52,25550910168386165),(0,9,52,22737843252142095),(0,11,52,35648606945266500),(0,13,52,59878311229189800),(0,19,53,42159215183722800),(0,21,53,114572969720064000),(0,47,53,283215634745803200),(0,53,53,43791619012160400),(0,17,54,1947812992593600),(0,22,54,4938592202442345600),(0,54,54,889873887642676800),(0,5,55,267023753083200),(0,14,55,3125363182399920000),(0,23,55,754185764623440),(0,25,55,1935344023307760),(0,5,56,3162961073861465),(0,7,56,11123423595533460),(0,13,56,20901585049475875),(0,16,56,1241057899044960000),(0,22,56,1745057782103591200),(0,33,56,11922589212486000),(0,48,56,688289471184472000),(2,0,0,90096445919800320),(2,1,0,125112702501006080),(2,2,0,125112702501006080),(2,3,0,78861890986083200),(2,4,0,12466003152599040),(2,5,0,134349353087666368),(2,6,0,103785405221106752),(2,7,0,239494294371704160),(2,8,0,179722531256025600),(2,9,0,76887346906787776),(2,10,0,3503329520972832),(2,11,0,359050085733257792)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num313: Check ctx313 sq313 p313 ts313:=by decide +kernel
lemma node313(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx313):False:=close w nn cap bad ctx313 sq313 g p313 ts313 num313
private def sq315:List LRow:=[]
private def p315:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts315:List QTerm:=[(0,4,20,3059424240771743689758400),(0,6,20,15194971950203945240681600),(0,10,21,16387819601275369187304000),(0,9,22,323736481795866237414470),(0,19,22,159809166500370542201050),(0,21,23,96527543952020670793600),(0,22,45,171951927794066377598240),(0,13,47,4143272712091072359655),(0,9,48,21045048668626573306000),(0,3,49,122688106996397063496880),(0,27,49,21626819666918460757520),(0,35,49,20536815858632738915040),(0,50,50,1976961190315928301539200),(0,4,51,1549610669658083747040800),(0,7,51,108035536878340013693655),(0,26,51,13588960481395767746000),(0,0,52,7630975827211427295908000),(0,7,52,34581015592607898776560),(0,13,52,38114145402325846903225),(0,43,52,1315296946943755752080),(0,21,53,15850332864556643760396800),(0,53,53,774805334829041873520400),(0,22,54,7482531207823708262028800),(0,47,54,3287142367783856652722800),(0,54,54,363385480096782291719600),(0,5,55,138188195264353214531815),(0,6,55,3172523389050924928632800),(0,23,55,6487028712165503836960),(0,27,55,25358905220771561566960),(0,35,55,43125841055987813650800),(0,50,55,743585997999912978432400),(0,1,56,75596828067619556782565),(0,3,56,187948347301409039211355),(0,17,56,175348095404295623374740),(0,19,56,80355106315932689478140),(0,52,56,1296561043201408424773600),(0,1,57,141597443923817454434000),(0,47,57,1749049735135786087802400),(0,50,57,2694583504570023175361200),(0,52,57,9741537610980982134674400),(2,0,0,155410949908937013132928),(2,1,0,1240401943515975697898752),(2,2,0,701479967616383501898112),(2,3,0,98670015385281225848544),(2,4,0,648960991901179281818496),(2,5,0,18178388581748357038048),(2,6,0,1313995305246670986939488),(2,7,0,737650630998607080345344),(2,8,0,27532443868916150112480),(2,9,0,29070838407742583337568),(2,10,0,278811762729039101607200),(2,11,0,782206884191160726105408),(2,12,0,61984426786323349881632)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num315: Check ctx315 sq315 p315 ts315:=by decide +kernel
lemma node315(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx315):False:=close w nn cap bad ctx315 sq315 g p315 ts315 num315
private def sq316:List LRow:=[getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p316:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(56,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts316:List QTerm:=[(0,10,21,37484126280510164614400),(0,14,21,3848382571993025281600),(0,6,22,3824045020817251988800),(0,22,29,568436025848225152640),(0,21,35,526009665745711563200),(0,22,41,334908908726398204640),(0,22,45,1931249741156849199520),(0,5,47,247370787611981122160),(0,9,48,677809502095550097040),(0,32,48,62425085143707173360),(0,41,48,151325951394950161520),(0,8,50,42346512886321500864000),(0,37,50,66564408943825378000),(0,47,50,5200370575807931312800),(0,50,50,24985459122921299252000),(0,24,51,239251682675566584240),(0,26,51,42973087175415393520),(0,40,51,273904475824943409760),(0,41,51,25317709484495105360),(0,51,51,8335565489679216478400),(0,3,52,459720617496718524130),(0,5,52,108045823467246434650),(0,7,52,1197463182664054271865),(0,9,52,1025382434939055487785),(0,11,52,740499903894416939540),(0,13,52,1486423878851946609070),(0,21,52,10103425309835164588800),(0,21,53,22951318627019830308800),(0,52,53,59336064645948335185600),(0,22,54,429311596486834339200),(0,47,54,13766459817999902726400),(0,5,55,607294653530841853360),(0,14,55,10061341822808891112000),(0,49,55,50613148565279693738400),(0,53,55,4508304456924156935200),(0,32,56,319048220868693026000),(0,49,56,5180737604561217193200),(0,5,57,593050576118611250610),(0,7,57,842055433198522906190),(0,54,57,79711823308836571578400),(0,56,57,32447426567682399721200),(2,0,0,2117880532153684256160),(2,1,0,7465599467371807789472),(2,2,0,3716322556995970261056),(2,3,0,4825142903744313942144),(2,4,0,2262167828972783650112),(2,5,0,7786478111072875097760),(2,6,0,4686638054160751882464),(2,7,0,714355803952499627424),(2,8,0,3155518804784398108480),(2,9,0,1784968514987915682240),(2,10,0,1667898752328300648160),(2,11,0,3845683149354336642528),(1,0,0,24668632722994425553600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num316: Check ctx316 sq316 p316 ts316:=by decide +kernel
lemma node316(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx316):False:=close w nn cap bad ctx316 sq316 g p316 ts316 num316
lemma node314(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx314):False:=by
 rcases guardSplit w ctx314 g 103 with h|h
 · exact node315 w nn cap bad h
 · exact node316 w nn cap bad h
lemma node312(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx312):False:=by
 rcases guardSplit w ctx312 g 151 with h|h
 · exact node313 w nn cap bad h
 · exact node314 w nn cap bad h
private def sq319:List LRow:=[]
private def p319:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts319:List QTerm:=[(0,14,20,6246345184738356144000),(0,19,21,19462318278733841920),(0,21,23,24582535658797348000),(0,20,25,19915627744489627680),(0,20,33,12138125987568701600),(0,22,35,26889434819721438560),(0,20,45,16389320655775866880),(0,22,45,153984755198836227200),(0,3,47,12011439842684345710),(0,7,47,22402265364242028710),(0,9,47,134654398335857459960),(0,13,47,4423455056065753300),(0,48,48,840146293472921319200),(0,23,49,17156847399082134480),(0,49,49,936598173440997890400),(0,50,50,1898383956156005721600),(0,1,51,57021850801272648160),(0,26,51,10825378475671636640),(0,51,51,1307988534614779302400),(0,3,52,10301430415575584085),(0,5,52,115855882695884062790),(0,7,52,89593774601828814810),(0,11,52,46424478402927530640),(0,13,52,154905880249574350235),(0,14,52,400787050473783799200),(0,8,53,3559023888697391373600),(0,19,53,81111930936408589920),(0,47,53,1698987395462101893600),(0,52,53,26405320995758346000),(0,17,54,29489701274681430720),(0,22,54,13198415810674059794400),(0,54,54,924266437887573352000),(0,55,55,2191320836159832628000),(0,20,56,896021408625938049600),(0,41,56,19781262458013304080),(0,5,57,50305202463086015505),(0,7,57,35043579642485465495),(0,13,57,40437690529766191160),(0,16,57,4818345886609315124800),(0,22,57,4572668765537681511200),(0,33,57,26250553684708672880),(2,0,0,76593853049744558432),(2,1,0,135583563060936228480),(2,2,0,190580405750768355840),(2,3,0,356289692337542288640),(2,4,0,232891011458914517760),(2,5,0,9731159139366920960),(2,6,0,9731159139366920960),(2,7,0,751050386309361132800),(2,8,0,521778579509930237216),(2,9,0,244103893316931432448),(2,10,0,273852308570814725632),(2,11,0,796748284670454609728),(2,12,0,67211703477833705536),(2,13,0,214762318547096764288)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num319: Check ctx319 sq319 p319 ts319:=by decide +kernel
lemma node319(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx319):False:=close w nn cap bad ctx319 sq319 g p319 ts319 num319
private def sq321:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p321:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts321:List QTerm:=[(0,2,20,3534787683120850579200),(0,6,20,3990143333077824076800),(0,10,20,1526908888569953489600),(0,12,20,7738666250343774966400),(0,8,21,7654551015183798100800),(0,12,21,966521384709331699200),(0,3,22,14843750105234263550),(0,9,22,264433707110241240000),(0,15,22,29416652643870141840),(0,17,22,5244250892769392210),(0,21,23,12445528630402116480),(0,21,24,644037055474363360),(0,22,27,43338455522137463360),(0,21,32,2642993972864064800),(0,22,41,78260952935864024800),(0,13,47,10644052419388721840),(0,3,48,60945745318308286480),(0,50,50,955113092005877902800),(0,43,51,10976657628131461200),(0,3,52,76926362136101560755),(0,5,52,26779590635024055780),(0,7,52,33434725909283721305),(0,13,52,3333353229638681440),(0,45,52,826852486958090160),(0,21,53,1420055632244568465600),(0,22,54,3278721998324801885600),(0,41,54,16179156049003011840),(0,47,54,6740066126450504524000),(0,54,54,348536814126564769200),(0,55,55,2140879872560957269200),(0,20,56,6618409121888978322400),(0,1,57,69115767921270794590),(0,3,57,16869574393529878070),(0,9,57,10957026321810741720),(0,15,57,18838337380069025975),(0,17,57,55786671366568045455),(0,19,57,7845971425659910270),(0,1,58,69427730633988368485),(0,9,58,14087261828618536090),(0,15,58,14956361876044183585),(0,52,58,3501762124515650129200),(0,56,58,661055252530000441600),(2,0,0,266898855991563769920),(2,1,0,26343978307515506880),(2,2,0,147207924266094380480),(2,3,0,66365670263586785984),(2,4,0,348795474144260634816),(2,5,0,56595915708836104000),(2,6,0,978133898347169161920),(2,7,0,83529431095212071200),(2,8,0,565772333353631644704),(2,9,0,192869256034120277856),(2,10,0,247679437165346813760),(2,11,0,295291016063600677920),(1,0,0,24252638535533616009600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num321: Check ctx321 sq321 p321 ts321:=by decide +kernel
lemma node321(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx321):False:=close w nn cap bad ctx321 sq321 g p321 ts321 num321
private def sq322:List LRow:=[]
private def p322:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(56,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(57,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(58,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts322:List QTerm:=[(0,21,32,242784734225884150400),(0,22,41,3090739330618846876800),(0,21,47,38349144194790729920000),(0,41,48,61090614932008183200),(0,8,49,16081357700799268352000),(0,16,49,20274482989935706700000),(0,24,49,422156950072393889200),(0,32,49,438425818010502759200),(0,49,49,7173148351338321063000),(0,8,50,5218070715291218468000),(0,50,50,20024601955799499037000),(0,24,51,225772701583868425600),(0,51,51,1548352816005835023000),(0,3,52,1746676794692093273800),(0,5,52,371793918012053626930),(0,7,52,2388816768380132828350),(0,9,52,1481502482604835158545),(0,11,52,937693180363319617975),(0,13,52,1829185392372893463600),(0,6,53,6519183388456597116000),(0,47,53,29482560364832763528000),(0,17,54,738497846260071325200),(0,22,54,318236619656736718269600),(0,47,54,80497327839197526838800),(0,54,54,24465808006370654173200),(0,55,55,57137293800550856711000),(0,13,56,209316585634473600),(0,14,56,4678287868478638980000),(0,16,56,13966297805561607900000),(0,33,56,835166717778767462800),(0,17,57,162484385086308129600),(0,51,57,34763375029336482368000),(0,54,57,1512120648616713325200),(0,5,58,2986359078671465296800),(0,50,58,47691163176589637142000),(0,53,58,28811164848283857820000),(0,54,58,5414316620102160390000),(0,57,58,75117206003656604984000),(2,0,0,3772332802217268695200),(2,1,0,9326659580394527667520),(2,2,0,606119956090276701760),(2,3,0,10202707970775381916640),(2,4,0,4028695489963387921440),(2,5,0,15223656322658422410880),(2,6,0,1021316862988069349632),(2,7,0,4804167469451826803008),(2,8,0,6012224390430320292960),(2,9,0,497876781224015223200),(2,10,0,1836294988620315267840),(2,11,0,1386807600590528835840),(2,12,0,163861241175039133280),(2,13,0,5144835372151134221920),(2,14,0,888929387842227020832),(2,15,0,12245409539777614286048)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num322: Check ctx322 sq322 p322 ts322:=by decide +kernel
lemma node322(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx322):False:=close w nn cap bad ctx322 sq322 g p322 ts322 num322
lemma node320(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx320):False:=by
 rcases guardSplit w ctx320 g 121 with h|h
 · exact node321 w nn cap bad h
 · exact node322 w nn cap bad h
lemma node318(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx318):False:=by
 rcases guardSplit w ctx318 g 151 with h|h
 · exact node319 w nn cap bad h
 · exact node320 w nn cap bad h
private def sq323:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p323:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts323:List QTerm:=[(0,6,21,1835291185221721600),(0,8,21,891350727642406400),(0,9,22,10410282620449400),(0,19,22,1058471108566760),(0,21,27,1293952640740320),(0,22,29,5119254769396800),(0,20,45,759845430692320),(0,7,47,344138902053680),(0,1,48,15238356662468910),(0,3,48,11333558553603210),(0,9,48,6026070293322980),(0,15,48,14139999012414020),(0,48,49,222570628305577600),(0,49,49,35997002479210800),(0,21,50,517135261569576800),(0,4,51,551231128528432800),(0,24,51,5188820832205360),(0,26,51,21478540575120),(0,5,52,17099370924980455),(0,7,52,15699643900846050),(0,9,52,3303230249393055),(0,11,52,7271954514180535),(0,13,52,8865311042024225),(0,19,53,79275491751680),(0,47,53,156354011498206400),(0,50,53,622542618120315200),(0,52,53,318355020851962800),(0,53,53,110802786740487600),(0,17,54,236319646970935),(0,19,54,3932526052821065),(0,22,54,676964125381898400),(0,47,54,138347521681039600),(0,52,54,219389301235769600),(0,54,54,130097476487658400),(0,1,55,1144589690336985),(0,4,55,432933580619475200),(0,15,55,5736072280703255),(0,4,56,500043830848040800),(0,6,56,879300341885463200),(0,47,56,8450059882093600),(0,50,56,294660288742673600),(0,53,56,42502256485342400),(2,0,0,31084849702344128),(2,1,0,55399692937928032),(2,2,0,2879760198336864),(2,3,0,31075152114049824),(2,4,0,44034649631195872),(2,5,0,85326179144059872),(2,6,0,26639473819512608),(2,7,0,60128101225837760),(2,8,0,8981838161019040),(1,0,0,1238210777820292800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num323: Check ctx323 sq323 p323 ts323:=by decide +kernel
lemma node323(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx323):False:=close w nn cap bad ctx323 sq323 g p323 ts323 num323
lemma node317(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx317):False:=by
 rcases guardSplit w ctx317 g 625 with h|h
 · exact node318 w nn cap bad h
 · exact node323 w nn cap bad h
lemma node311(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx311):False:=by
 rcases guardSplit w ctx311 g 327 with h|h
 · exact node312 w nn cap bad h
 · exact node317 w nn cap bad h
lemma node309(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx309):False:=by
 rcases guardSplit w ctx309 g 143 with h|h
 · exact node310 w nn cap bad h
 · exact node311 w nn cap bad h
lemma node305(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx305):False:=by
 rcases guardSplit w ctx305 g 157 with h|h
 · exact node306 w nn cap bad h
 · exact node309 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq326:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p326:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(20,2),(47,1),(52,1),(53,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(20,2),(47,1),(52,1),(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(20,2),(47,1),(52,1),(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩]
private def ts326:List QTerm:=[(0,6,20,45132440378994056000),(0,10,20,32920297724273361600),(0,12,20,23839111743926065600),(0,19,20,21172294152219360),(0,6,21,8630862087630240000),(0,9,22,2581540134234554570),(0,19,22,604374684307113110),(0,20,23,129579079151381120),(0,21,23,885890535667377440),(0,20,25,294173103887697120),(0,21,25,285719732389752800),(0,21,29,61289316151040),(0,21,35,286640336004035360),(0,21,47,48636328897109280800),(0,43,47,18636987282089600),(0,1,48,820049229427853775),(0,3,48,24111439180952240),(0,9,48,231261148172819010),(0,19,48,248901516829356095),(0,46,49,90811859803472960),(0,48,49,10793122505995160800),(0,49,49,14350463603306265200),(0,5,50,96212541619893600),(0,21,50,26979794037042247200),(0,22,50,19975376449078216000),(0,48,50,4289167745765546400),(0,49,50,3575798986846477600),(0,50,50,393465522956161200),(0,5,51,277836261226839520),(0,22,51,61538708858276986400),(0,49,51,30282626039974700800),(0,51,51,24952754640954528000),(0,1,52,898164588584350575),(0,2,52,19355429202958011200),(0,6,52,64552412244420350400),(0,10,52,21775455085830531200),(0,12,52,19867255878931016800),(0,15,52,544222053965204065),(0,18,52,7742822034543591200),(0,8,53,3857830268952358400),(0,10,53,13155112795484915200),(0,22,53,52205830186110146400),(0,33,53,120557195904761200),(2,0,0,6232999578591593184),(2,1,0,1169198154783680288),(2,2,0,1050953677343694656),(2,3,0,1640437589039749472),(2,4,0,1137720912947187392),(2,5,0,403250663568483232),(2,6,0,1039188537127098496),(2,7,0,1680402939000448608),(2,8,0,2059968012706487584),(2,9,0,31477241836492896),(2,10,0,2725104717707011072),(1,0,0,7715660537904716800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num326: Check ctx326 sq326 p326 ts326:=by decide +kernel
lemma node326(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx326):False:=close w nn cap bad ctx326 sq326 g p326 ts326 num326
private def sq327:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p327:List PItem:=[⟨⟨2,0,29,1,7,0⟩,1,[]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩]
private def ts327:List QTerm:=[(0,12,20,27555105089966400),(0,15,20,52525020488187648),(0,6,21,7503728748449774080),(0,17,21,13016308535076800),(0,18,21,6400819634027885120),(0,9,22,388402074218995680),(0,20,22,37850731130971408320),(0,20,23,191814587711107264),(0,21,25,204004721541549952),(0,21,27,288269759728771360),(0,20,29,176944301875644192),(0,21,29,89766746145070112),(0,20,33,85225228375120160),(0,21,33,35837062979601024),(0,21,35,182960662723071872),(0,0,47,40862901959653550400),(0,5,47,107342832494639744),(0,7,47,41556531677856784),(0,22,47,7711142572010912480),(0,37,47,29301567854334064),(0,44,47,72198632812121712),(0,1,48,474547373026601701),(0,3,48,145121541976539900),(0,9,48,312178003029286319),(0,21,48,18856651292263093440),(0,3,49,36412694458030845),(0,11,49,70829967936438275),(0,49,49,83642669962571440),(0,20,50,4007397972101605440),(0,49,50,1870325245569770400),(0,50,50,3408165204191114160),(0,21,51,1528641487083482240),(0,22,51,30599086126407301920),(0,48,51,6095368084492938480),(0,50,51,7818662207267520080),(0,51,51,6667019348981690160),(0,1,52,461025533324931535),(0,15,52,219307092572214897),(0,22,52,21469091396428940480),(0,25,52,140539567008891664),(0,3,53,289805084084360611),(0,9,53,154280596429498389),(0,11,53,114298019955573160),(0,20,53,28122133495343852960),(0,47,53,5070698084750943280),(0,50,53,321743670156160),(0,52,53,7386768984137334640),(2,0,0,325310054349960768),(2,1,0,755555579592788640),(2,2,0,1584298790701708320),(2,3,0,848768964207149376),(2,4,0,128691194873362944),(2,5,0,1479948741043673856),(1,0,0,30173390714994729600),(1,1,0,2930897424946716480)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num327: Check ctx327 sq327 p327 ts327:=by decide +kernel
lemma node327(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx327):False:=close w nn cap bad ctx327 sq327 g p327 ts327 num327
lemma node325(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx325):False:=by
 rcases guardSplit w ctx325 g 625 with h|h
 · exact node326 w nn cap bad h
 · exact node327 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq330:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p330:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(20,2),(21,2),(48,1),(51,1),(54,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(20,2),(21,2),(22,2),(47,1),(54,2)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(20,2),(21,2),(22,2),(47,1),(49,1),(51,1),(54,2)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(20,2),(21,2),(22,2),(47,1),(49,1),(51,1),(54,2)]⟩]
private def ts330:List QTerm:=[(0,4,21,144370526785450742152000),(0,8,21,129393142176833685984000),(0,18,21,36366967435181809385600),(0,21,32,671991518666240316800),(0,22,36,487320078093153886880),(0,22,41,3208016480443876728800),(0,22,45,182978912592238838720),(0,9,47,943047456672716319360),(0,11,47,1178006616430448061575),(0,13,47,545926077864231439865),(0,20,47,120382388881753894655200),(0,13,48,198227539400356884400),(0,24,48,1318810550549243155040),(0,33,48,1806130628642397041920),(0,34,48,563343547119968473440),(0,24,49,1618089444944048094560),(0,40,49,93404958655025184640),(0,8,50,887046183813869329722400),(0,47,50,70139306377016614472000),(0,6,51,106174659949265970054400),(0,48,51,19937917399886197206400),(0,51,51,162194700080317589524000),(0,3,52,1182751998041183131330),(0,5,52,611279211653525305255),(0,7,52,2951091404838083945660),(0,9,52,1761448719235921573305),(0,11,52,7373565100102907605235),(0,13,52,14318183740999716828415),(0,51,52,41041388966572380256800),(0,7,53,462052652594632257050),(0,13,53,11362685762882521663910),(0,24,53,1182619850917628224640),(0,33,53,504752398917816550080),(0,11,54,1201600327104912708000),(0,14,54,30894969461549413037600),(0,16,54,30894969461549413037600),(0,18,54,134670098476875663271200),(0,40,54,4642717561255467160800),(2,0,0,33119930037668928727616),(2,1,0,5630367929550624962304),(2,2,0,13115930701009030563008),(2,3,0,6073363515707598383264),(2,4,0,27846032952195042061088),(2,5,0,2222517485552981529184),(2,6,0,25630501535783219517568),(2,7,0,15336318758627087032800),(2,8,0,1028235822176831579296),(2,9,0,1883599751672402502144),(2,10,0,21057133064949203512992),(2,11,0,7675498443950085210880),(2,12,0,539498666825192799232),(2,13,0,1843690085153521800576),(2,14,0,39826497676118503198048),(1,0,0,597252392178981047619200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num330: Check ctx330 sq330 p330 ts330:=by decide +kernel
lemma node330(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx330):False:=close w nn cap bad ctx330 sq330 g p330 ts330 num330
private def sq331:List LRow:=[]
private def p331:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(54,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(54,1)]⟩]
private def ts331:List QTerm:=[(0,8,21,278952643943102696361600),(0,16,21,110633932990689724540800),(0,9,22,16329254920639824423040),(0,20,22,119200542073754254857600),(0,21,24,2302482806925982700960),(0,21,28,500141055120822888800),(0,21,32,1133407733783829871040),(0,21,34,483181941938633702080),(0,22,38,773405014066105075360),(0,22,41,2536021735513118407200),(0,22,45,4408079252929187101280),(0,9,47,3403292383664094623245),(0,11,47,1355277577493382469875),(0,3,49,4105278032510751674560),(0,23,49,540488474130169633440),(0,24,49,298010320485757238160),(0,32,49,1394953775376061701600),(0,33,49,1087360343424413554160),(0,49,49,155251730093727424198000),(0,47,50,218592493735701551035600),(0,3,51,1434506125726815451360),(0,6,51,83206727320399609662400),(0,16,51,45071019347042242380800),(0,23,51,1077293143213312514080),(0,27,51,1523652926132153648480),(0,51,51,34218897078845661444000),(0,3,52,5177343094455232731255),(0,7,52,8066009635689220353450),(0,11,52,6342220030561555196075),(0,13,52,11660489771881309995540),(0,13,53,3596459513493610009600),(0,18,53,40287620754501735004800),(0,33,53,903097593961839440800),(0,34,53,1232300242174991502400),(0,10,54,41671374546615471340800),(0,17,54,1662882372752655602290),(0,19,54,9587260305062710355790),(0,51,54,380384272451180649340800),(0,54,54,11424579897344065326400),(2,0,0,10023602248317939138048),(2,1,0,53284146506031032712192),(2,2,0,16878746332610901290144),(2,3,0,8204969836653253482944),(2,4,0,198503152786704298368),(2,5,0,35132942596584129113312),(2,6,0,901420386940844847616),(2,7,0,9290390419985119288960),(2,8,0,37658316549462850103776),(2,9,0,3753270478997489857376),(2,10,0,28089766654175636484864),(2,11,0,913966391787525226112),(2,12,0,32271829118846658012608)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num331: Check ctx331 sq331 p331 ts331:=by decide +kernel
lemma node331(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx331):False:=close w nn cap bad ctx331 sq331 g p331 ts331 num331
lemma node329(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx329):False:=by
 rcases guardSplit w ctx329 g 155 with h|h
 · exact node330 w nn cap bad h
 · exact node331 w nn cap bad h
private def sq333:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p333:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(53,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(54,1)]⟩]
private def ts333:List QTerm:=[(0,10,21,232747161511202660400000),(0,9,22,44082092406561836320190),(0,19,22,16647580260372016245730),(0,21,23,2860710471713026781280),(0,21,27,17358911877473986903840),(0,20,32,2529601775146224635680),(0,21,35,2848624564669009339040),(0,20,44,10967734031005262253600),(0,21,45,12030777096872666352160),(0,22,45,2453335629964379687200),(0,11,47,7515758002415922716160),(0,1,48,12689303678381401482575),(0,15,48,808032127770085406705),(0,3,49,10458157538200305907520),(0,8,49,220548043515640517096800),(0,36,49,229208045139257014560),(0,49,49,233066884846616070284000),(0,8,50,216378974522912289615200),(0,47,50,100181677330006806094000),(0,50,50,347123531751143853918000),(0,25,51,12740403781548623413520),(0,48,51,121468061582642075374000),(0,49,51,190900140507622855468400),(0,50,51,207567522204477672353600),(0,51,51,834619907991774235945200),(0,3,52,13408110442351832264555),(0,5,52,17366387024342447027710),(0,7,52,9409438058017021101360),(0,9,52,6017952208090550191010),(0,11,52,20331342501923038830185),(0,13,52,30921957856569776744780),(0,3,53,6810707951064401823075),(0,15,53,17034869914794114103695),(0,17,53,8241810192672458337605),(0,19,53,28845614082331404899225),(0,32,53,928319445048558397840),(0,36,53,1887764444254572176720),(0,4,54,482758445263918347751200),(0,11,54,8756019999537621386400),(0,14,54,710661141411853967920000),(0,18,54,122274096440928732372800),(0,32,54,8726398330443350255840),(2,0,0,13473945170000739019808),(2,1,0,96932026920825250357088),(2,2,0,98529110669219332593024),(2,3,0,92661880838808697512256),(2,4,0,61426119750885525380480),(2,5,0,86099524311508958521120),(2,6,0,2561055726865000389920),(2,7,0,136484549249585816516992),(2,8,0,9612486745555653615584),(2,9,0,42193749721247929854496),(2,10,0,49834625225595251708512),(1,0,0,480624337277782680779200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num333: Check ctx333 sq333 p333 ts333:=by decide +kernel
lemma node333(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx333):False:=close w nn cap bad ctx333 sq333 g p333 ts333 num333
private def sq335:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p335:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,2,[(21,2),(22,2),(49,1),(51,1),(53,1),(54,1)]⟩,⟨⟨1,0,139,4,0,155⟩,2,[(21,2),(22,2),(49,1),(51,1),(53,1),(54,1)]⟩]
private def ts335:List QTerm:=[(0,14,20,116878177235717499648000),(0,10,21,3100054201770373629216000),(0,9,22,96557624584827251993460),(0,19,22,41256827447874587530060),(0,21,27,8476888399800828975360),(0,21,33,8010190191452239740800),(0,20,45,10894243286251098562560),(0,22,45,20207084400154205595520),(0,11,47,11760027649942758595200),(0,1,48,12842212906846390223360),(0,8,49,407695371832474713332800),(0,23,49,8115203877762187400000),(0,24,49,3369871601165290994400),(0,48,49,157182302145639051667200),(0,49,49,450225442178128552808800),(0,22,51,996111757479828234516800),(0,23,51,4879082933451289669760),(0,27,51,3329926200475187729920),(0,29,51,19447208723029975423520),(0,49,51,912006072445539201337600),(0,51,51,775013550442593407304000),(0,3,52,27584941104264558925405),(0,5,52,14239797503890276628610),(0,7,52,20741925995868718108990),(0,9,52,33205658230461497049345),(0,11,52,13962081322247962112660),(0,13,52,44337073873898810701070),(0,1,53,11349781857436300198120),(0,9,53,2289183825313809049640),(0,15,53,20275792240724724934020),(0,17,53,29264762041541098441590),(0,19,53,20463262348879726347670),(0,17,54,4634363686089063099840),(0,54,54,113402841416425163289600),(0,2,55,691350567194482362020800),(0,18,55,1674867287512544980683200),(0,30,55,3225976842556787001040),(0,55,55,240442311448390190765200),(2,0,0,7195340823926063004640),(2,1,0,32961135779540081379808),(2,2,0,197049004165895560965056),(2,3,0,110593703581308880942400),(2,4,0,25058633614014620702016),(2,5,0,22502926833970550095808),(2,6,0,120608401298564010103616),(2,7,0,31562361307888961569280),(2,8,0,196745674368783258645952),(2,9,0,7350049471746822283392),(2,10,0,21877178578005323032128),(2,11,0,132921097680875373920928),(2,12,0,30933185301226562065696),(2,13,0,92573195422509488349152),(2,14,0,59818006244091696879968),(1,0,0,646429932022059356896000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num335: Check ctx335 sq335 p335 ts335:=by decide +kernel
lemma node335(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx335):False:=close w nn cap bad ctx335 sq335 g p335 ts335 num335
private def sq339:List LRow:=[]
private def p339:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(20,2),(21,2),(50,1),(51,1),(58,1)]⟩]
private def ts339:List QTerm:=[(0,6,20,1536300517720155171200),(0,2,21,1474501319603952566400),(0,6,21,2219542514328092734400),(0,8,21,927755097699676000000),(0,10,21,1059998029606082758400),(0,12,21,423674442438991428800),(0,14,21,1181548450143843849600),(0,16,21,1763090757487818558400),(0,9,22,46457673887370456260),(0,19,22,3593074288498322140),(0,22,45,9215404448770402400),(0,13,47,11385875066612244000),(0,3,49,2662551723469161760),(0,8,49,587346028317294787200),(0,35,49,1444367266091921920),(0,8,50,2217448612905461660800),(0,50,50,112754504624982404800),(0,6,51,1818248037115906120000),(0,29,51,4275789504157151600),(0,49,51,625522689166672502800),(0,51,51,452286742459289686000),(0,0,52,728431632145084360000),(0,1,53,8233499305062947830),(0,3,53,23482450198567000460),(0,17,53,12962806049897181310),(0,47,53,466265793318573856800),(0,37,54,574399291372374400),(0,47,54,425034151851487406800),(0,53,54,108619075877908452400),(0,54,54,108619075877908452400),(0,47,55,24696811112386086000),(0,53,55,31788105591749808400),(0,25,56,13904847382856357600),(0,29,56,1037449642593832400),(0,56,56,60481442082400412000),(0,51,57,103717892846202278400),(0,1,58,35512117655014298145),(0,15,58,8968324816224424135),(0,17,58,7310293420824022120),(0,52,58,754689484447628751200),(2,0,0,121492546698598957312),(2,1,0,22995675446389261696),(2,2,0,30220320962120247552),(2,3,0,25004668839247037792),(2,4,0,160043161384297202016),(2,5,0,49494943612115036416),(2,6,0,9653654366454553376),(2,7,0,103883604842156040608),(2,8,0,28683694638094110208),(2,9,0,63990548806285128352),(2,10,0,31494548574690776192),(2,11,0,33239673587086867232),(2,12,0,25942519454615370912),(2,13,0,93571755786547483136)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num339: Check ctx339 sq339 p339 ts339:=by decide +kernel
lemma node339(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx339):False:=close w nn cap bad ctx339 sq339 g p339 ts339 num339
private def sq340:List LRow:=[]
private def p340:List PItem:=[⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(55,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(55,1)]⟩]
private def ts340:List QTerm:=[(0,6,21,261592199590296603200),(0,21,32,32374050205637632480),(0,22,41,156179340939960636800),(0,21,47,3528334992280979844800),(0,23,49,24889045704983219520),(0,24,49,6883712883903424720),(0,40,49,4462568499773807280),(0,49,49,609735765693343992000),(0,8,50,5120420917815433889600),(0,27,50,5536234687182723760),(0,50,50,1718059227954804158400),(0,50,51,1046752000813617371600),(0,51,51,1767367614015907584800),(0,3,52,229911036724610761635),(0,7,52,176656361949040672625),(0,11,52,86576193705384111390),(0,13,52,40444360692844722990),(0,17,54,25576977363871497440),(0,22,54,17511642724370153974400),(0,47,54,3664434349374077546800),(0,53,54,2079950785621113255600),(0,54,54,2079950785621113255600),(0,21,55,2944935239292873860800),(0,52,55,2114929945676442456800),(0,55,55,7032422569537530000),(0,33,56,39184965971408795280),(0,48,56,1593374281272208038400),(0,56,56,296057392151454601200),(0,10,57,965811763399901486400),(0,33,57,75849087847278789760),(0,37,57,37617005608089478320),(0,0,58,1258746760081620304000),(0,5,58,174180782970632739520),(0,13,58,1350892306704821360),(0,51,58,455329023533301454800),(0,53,58,3662579729873971377600),(0,54,58,1886231555548244977200),(0,55,58,1077896731449337040000),(2,0,0,211024666643259867584),(2,1,0,314499011708685386080),(2,2,0,97117729308709783936),(2,3,0,599278701901139216640),(2,4,0,148069634538081435936),(2,5,0,179500730621917040544),(2,6,0,6621685259352012800),(2,7,0,807925915628497220576),(2,8,0,132748235035398340384),(2,9,0,368235640096519760256),(2,10,0,131597769607078646080),(2,11,0,100908062912966862112),(2,12,0,306753768120979923712),(2,13,0,154752254467120580864),(2,14,0,380142115748959919296),(2,15,0,562593805563002400),(2,16,0,720190470890631023360)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num340: Check ctx340 sq340 p340 ts340:=by decide +kernel
lemma node340(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx340):False:=close w nn cap bad ctx340 sq340 g p340 ts340 num340
lemma node338(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx338):False:=by
 rcases guardSplit w ctx338 g 121 with h|h
 · exact node339 w nn cap bad h
 · exact node340 w nn cap bad h
private def sq341:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p341:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(55,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(55,1)]⟩]
private def ts341:List QTerm:=[(0,6,21,95090301862400),(0,8,21,127010255137600),(0,9,22,2301895330960),(0,19,22,1296155684560),(0,21,23,163787937440),(0,21,35,132952156480),(0,5,47,10042434355),(0,13,47,176189430765),(0,1,48,1826631935860),(0,3,48,381569509250),(0,9,48,500560618110),(0,15,48,278514916865),(0,19,48,2888359195),(0,44,49,180852345120),(0,27,50,323273007200),(0,50,50,8821555128800),(0,22,51,78139429609600),(0,51,51,12834202543600),(0,3,52,1437093808275),(0,5,52,1372056995900),(0,7,52,1360544187865),(0,9,52,186823238920),(0,11,52,346671558025),(0,13,52,403894545255),(0,21,52,21307006113600),(0,1,53,325776668645),(0,17,53,178348683675),(0,47,53,56250687591200),(0,22,54,50151282420000),(0,47,54,51226287280800),(0,52,54,1546130654400),(0,49,55,42458203616400),(0,55,55,21645038571600),(0,5,56,1008250704640),(0,55,56,24350401740400),(0,0,57,11912172876800),(0,3,57,123701328560),(0,6,57,24744130144800),(0,12,57,13500087692800),(0,16,57,13037950221600),(0,36,57,379992989760),(2,0,0,394383032640),(2,1,0,7076291514272),(2,2,0,687238911456),(2,3,0,3106938436704),(2,4,0,679045667008),(2,5,0,1008250704640),(2,6,0,91232486048),(2,7,0,7167497252160),(2,8,0,829568111488),(2,9,0,279323432320),(2,10,0,7002482667232),(2,11,0,5201419635040),(2,12,0,1260977459072),(1,0,0,49488260289600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num341: Check ctx341 sq341 p341 ts341:=by decide +kernel
lemma node341(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx341):False:=close w nn cap bad ctx341 sq341 g p341 ts341 num341
lemma node337(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx337):False:=by
 rcases guardSplit w ctx337 g 625 with h|h
 · exact node338 w nn cap bad h
 · exact node341 w nn cap bad h
private def sq344:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p344:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(55,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(56,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(20,2),(51,1),(56,1),(58,1)]⟩]
private def ts344:List QTerm:=[(0,14,20,20093852818167374400),(0,0,21,18867113190229363200),(0,6,21,18481196861274486400),(0,10,21,10225749529384078400),(0,21,23,142894257923476160),(0,21,27,50744762436041600),(0,22,41,127596169354843680),(0,22,45,427468386289646560),(0,9,48,82807328183537120),(0,3,49,9977352071552400),(0,35,49,67139303497462000),(0,50,50,5197460032139300400),(0,6,51,8598153785438419200),(0,22,51,2329053186464760000),(0,47,51,778114222439698800),(0,48,51,8934671214604909600),(0,50,51,4350482407191309200),(0,9,52,160195943045621440),(0,22,52,13926057599802324000),(0,1,53,285991864524022800),(0,15,53,120714909320527820),(0,17,53,1173370264729780),(0,52,53,8287539492404502800),(0,22,54,1766856793707497600),(0,47,54,4481518292604707600),(0,54,54,604117394842242000),(0,21,55,614992063241819200),(0,53,55,8953520762257661600),(0,55,55,8062078489777514000),(0,4,56,4270475013444127200),(0,3,57,231794546403102840),(0,9,57,61332518247679160),(0,56,57,15785476870379020400),(0,1,58,470580179271870275),(0,15,58,142647456404295050),(0,17,58,144696173304977380),(0,19,58,1552917143160335),(0,51,58,806367998686819200),(0,52,58,12198405720951472000),(2,0,0,146065405776798848),(2,1,0,514209767692102720),(2,2,0,708013374396706848),(2,3,0,610373123442599456),(2,4,0,997445640492099296),(2,5,0,159288500262307488),(2,6,0,769344467347112160),(2,7,0,67758209995839296),(2,8,0,631068629807723200),(2,9,0,1644174073354088000),(2,10,0,917769517483974912),(2,11,0,450184534018994240),(2,12,0,194259164513660640),(2,13,0,538980470360974144),(2,14,0,1871988357736162752),(1,0,0,17209936259888363200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num344: Check ctx344 sq344 p344 ts344:=by decide +kernel
lemma node344(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx344):False:=close w nn cap bad ctx344 sq344 g p344 ts344 num344
private def sq345:List LRow:=[getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p345:List PItem:=[⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(56,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(56,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(56,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(58,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(58,1)]⟩,⟨⟨1,1,39,6,0,103⟩,1,[(58,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(21,2),(49,1),(51,1),(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(55,1)]⟩]
private def ts345:List QTerm:=[(0,5,21,68866259351040),(0,19,21,453013132852800),(0,21,35,748636009671200),(0,22,45,12086934027227680),(0,11,47,3736363084341150),(0,13,47,1365711119015650),(0,41,48,1993936774508640),(0,49,49,208968962395126400),(0,8,50,52368641768040000),(0,50,50,19316805169086400),(0,6,51,540753776401240800),(0,22,51,226647002340351200),(0,50,51,228285767564212800),(0,3,52,5864126434455175),(0,5,52,7753430096235115),(0,7,52,3633439802427675),(0,9,52,4401623427809980),(0,11,52,1839159590832855),(0,13,52,5405936321057840),(0,1,53,1745489135100160),(0,21,54,2594528384464000),(0,52,54,281838851527638800),(0,19,55,1942483161251040),(0,49,55,2879689920576400),(0,55,55,145427049614969600),(0,4,56,236452591611685600),(0,32,57,2729982461003520),(0,5,58,57934209192065),(0,9,58,2314300918217320),(0,13,58,2351684108102775),(0,21,58,9181656913217600),(0,53,58,388999997875278400),(0,55,58,55443836887366400),(0,56,58,112405519357430800),(2,0,0,31762195073094208),(2,1,0,18507000759531584),(2,2,0,34481762600836576),(2,3,0,13567182756310720),(2,4,0,1182268724540128),(2,5,0,21959108865028640),(2,6,0,4003130390519904),(2,7,0,15369248597639616),(2,8,0,24557643201036224),(2,9,0,10321477866581088),(2,10,0,4315881382839232),(2,11,0,11259570445400736),(2,12,0,230375193646112),(2,13,0,4227460658913792),(2,14,0,19493371935702368),(2,15,0,4031487390615424),(2,16,0,5608155595007776),(2,17,0,17958603041791104),(2,18,0,11634163969197568),(1,0,0,132734585582534400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num345: Check ctx345 sq345 p345 ts345:=by decide +kernel
lemma node345(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx345):False:=close w nn cap bad ctx345 sq345 g p345 ts345 num345
lemma node343(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx343):False:=by
 rcases guardSplit w ctx343 g 103 with h|h
 · exact node344 w nn cap bad h
 · exact node345 w nn cap bad h
private def sq346:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p346:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(55,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(55,1)]⟩]
private def ts346:List QTerm:=[(0,6,21,14456751436431322300800),(0,12,21,13068791259448388803200),(0,6,22,21441857409361576262400),(0,21,27,374613490918195858080),(0,22,41,115893294185968055840),(0,22,45,816958483449866258400),(0,5,47,5884391948991818880),(0,11,47,128404475187512410620),(0,13,47,321583938348998385540),(0,1,48,146359987614965747520),(0,32,48,61159227569477326800),(0,34,48,50186252667263474640),(0,41,48,127809000418787342400),(0,27,50,104351793461751170640),(0,50,50,10229772494896725684000),(0,27,51,129984614951125781040),(0,50,51,15238405382893367952000),(0,3,52,216809014820924901735),(0,5,52,875904712851274458150),(0,7,52,606742630130921909325),(0,9,52,777235616814267823260),(0,13,52,297271656743182706730),(0,22,54,44855128582671238717600),(0,54,54,4420703959144296716400),(0,17,55,76871706897837633570),(0,19,55,230731763277978977310),(0,52,55,52209573782793387277200),(0,53,55,7197442319544262764000),(0,2,56,19157602192623258448000),(0,4,56,25668108127378073626400),(0,30,56,32381311177671799200),(0,53,56,215951670025510041600),(0,56,56,5008632887996642268000),(0,0,57,50592306878830047170400),(0,13,57,60900747687695275680),(0,22,57,35773232900608294537600),(0,37,57,170517228028536301920),(0,45,57,22005419631779015040),(0,53,57,12321345443263649191200),(2,0,0,269228990093671453920),(2,1,0,2576935651344652399200),(2,2,0,48882510053334818144),(2,3,0,142312243236592810432),(2,4,0,1809224788051966536096),(2,5,0,1270780440458374582848),(2,6,0,1664607449390968145664),(2,7,0,720577776883355672832),(2,8,0,205605591630718830912),(2,9,0,1576692657908997681504),(2,10,0,3902838260798944607040),(2,11,0,300962178408181685088),(2,12,0,1696621564056607276032),(2,13,0,2051780432086305225120),(2,14,0,2987588907728674425888),(1,0,0,23240506476401384184000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num346: Check ctx346 sq346 p346 ts346:=by decide +kernel
lemma node346(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx346):False:=close w nn cap bad ctx346 sq346 g p346 ts346 num346
lemma node342(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx342):False:=by
 rcases guardSplit w ctx342 g 617 with h|h
 · exact node343 w nn cap bad h
 · exact node346 w nn cap bad h
lemma node336(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx336):False:=by
 rcases guardSplit w ctx336 g 327 with h|h
 · exact node337 w nn cap bad h
 · exact node342 w nn cap bad h
lemma node334(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx334):False:=by
 rcases guardSplit w ctx334 g 157 with h|h
 · exact node335 w nn cap bad h
 · exact node336 w nn cap bad h
lemma node332(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx332):False:=by
 rcases guardSplit w ctx332 g 143 with h|h
 · exact node333 w nn cap bad h
 · exact node334 w nn cap bad h
lemma node328(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx328):False:=by
 rcases guardSplit w ctx328 g 151 with h|h
 · exact node329 w nn cap bad h
 · exact node332 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq350:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p350:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩]
private def ts350:List QTerm:=[(0,0,20,75181023918638352000),(0,12,20,244121787691186204800),(0,14,20,168912395866732003200),(0,1,21,3853700885670395760),(0,17,21,661597009114401360),(0,3,22,472464290602744440),(0,9,22,2983822661781441480),(0,21,23,1332693133573218560),(0,21,27,82922908028783680),(0,22,35,1500534213300682560),(0,22,45,3268616479236588480),(0,2,47,70502998483888027200),(0,43,47,707808020801001120),(0,1,48,4457261392463146315),(0,6,48,12450998012412960000),(0,9,48,953900673642779625),(0,15,48,806431893758506730),(0,17,48,1235344877137701330),(0,41,48,32273762463205200),(0,9,49,891454078414419520),(0,45,49,150391937457681920),(0,49,49,12694348547265184800),(0,15,50,1235256227432026800),(0,17,50,141665786045543760),(0,26,50,1303517486357623680),(0,30,50,239849074711028640),(0,3,51,830093091519260140),(0,9,51,624296199842778320),(0,11,51,406081712153520260),(0,36,51,28766081803727840),(0,45,51,375366993096958720),(0,1,52,2879110638492405460),(0,2,52,187676114213701713600),(0,10,52,221926722745158974400),(0,15,52,1633534586745407060),(0,17,52,776504278668981720),(2,0,0,20652600533502043392),(2,1,0,1316374605297605568),(2,2,0,245280594720359520),(2,3,0,7558018858945791808),(2,4,0,477935440041432480),(2,5,0,5217542036363186816),(2,6,0,11859033224410834176),(2,7,0,6848284826530667520),(2,8,0,6642058546163964352),(2,9,0,206226280366703168),(1,0,0,151188572992878220800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num350: Check ctx350 sq350 p350 ts350:=by decide +kernel
lemma node350(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx350):False:=close w nn cap bad ctx350 sq350 g p350 ts350 num350
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq353:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p353:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(54,1)]⟩]
private def ts353:List QTerm:=[(0,0,20,228739408231899731200),(0,11,20,3192214846746940800),(0,12,20,25059875243957062400),(0,18,20,27757886007982070400),(0,15,22,3861480153232356900),(0,17,22,12196368968962094530),(0,19,22,3473130574572079930),(0,21,23,2432984858679612000),(0,22,35,1739582334859205120),(0,20,36,3201209700446592160),(0,22,41,3555569514569449120),(0,20,44,14200056652763200),(0,22,45,3828430644108316640),(0,0,47,134061319903082652000),(0,3,47,1496354683185932245),(0,5,47,2215803360696072780),(0,7,47,606062294117463595),(0,11,47,3209036858318367700),(0,20,47,111396679042898513600),(0,36,47,2049847829183231440),(0,44,47,774265707320059760),(0,1,48,2991926221512697180),(0,3,48,5441561479283897080),(0,9,48,1070648971073545900),(0,6,49,37034428681508925600),(0,45,49,1341898037016045680),(0,47,49,146255751954035662800),(0,7,50,2037243896922991100),(0,9,50,618696628697874340),(0,24,50,925935757277782320),(0,26,50,1154857153531151600),(0,30,50,126812732975897440),(0,5,52,902773163019391970),(0,11,52,7243930712035560935),(0,13,52,3671216653674755495),(0,21,52,36624356887399044800),(0,9,53,377160063571219565),(0,11,53,2834424823923590035),(0,5,54,3459862708701628965),(0,9,54,1209173977628927790),(0,11,54,6170668815397751090),(0,13,54,3592904543537389675),(2,0,0,22864219447898138624),(2,1,0,3783449739729767136),(2,2,0,20467472806192657888),(2,3,0,20080775077276710144),(2,4,0,17101086464891184480),(2,5,0,5866881221931402176),(2,6,0,15818398727651377920),(2,7,0,6861952610074299168),(2,8,0,15088107107953553824),(1,0,0,120691220342790260800),(1,1,0,513452386243535536000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num353: Check ctx353 sq353 p353 ts353:=by decide +kernel
lemma node353(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx353):False:=close w nn cap bad ctx353 sq353 g p353 ts353 num353
private def sq354:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p354:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts354:List QTerm:=[(0,8,20,49437343937354641600),(0,14,20,6014073596408494400),(0,1,22,975243841136078840),(0,9,22,767317451948885270),(0,15,22,197365691832076100),(0,17,22,716428437788087070),(0,19,22,96437974171615920),(0,22,27,782725867071357440),(0,21,29,132214642908889600),(0,20,32,9915353429165280),(0,20,40,191022072773076800),(0,21,45,82660673165441120),(0,22,45,393778976013678400),(0,7,47,613467844613845450),(0,9,47,149929516191543145),(0,11,47,239824896664705005),(0,1,48,482196628857468440),(0,3,48,207982461281262345),(0,9,48,434948628292896895),(0,6,49,23744448444962136000),(0,47,49,3019405005655240800),(0,24,50,111046995513080800),(0,26,50,303473742856466240),(0,30,50,40605462809101440),(0,41,51,59385393762612880),(0,50,51,1715230432089770400),(0,51,51,4907565172824446400),(0,3,52,304815994309034355),(0,5,52,266567543864365645),(0,11,52,753588113621354630),(0,13,52,198906699846130090),(0,6,53,6853505783345387200),(0,11,53,3309360757942240),(0,16,53,39998923421259820000),(0,18,53,11931769384134917600),(0,25,53,38603329118124160),(0,32,53,315976159987843920),(0,6,54,34486575603928442400),(0,10,54,4411444117975675200),(0,12,54,3619617934328267200),(0,17,54,141803606356572215),(0,19,54,228431960418696345),(2,0,0,1158044764450489856),(2,1,0,1470277991423151872),(2,2,0,2703806019520871680),(2,3,0,1167677935570504800),(2,4,0,1166153474955595968),(2,5,0,3610143727301397600),(2,6,0,1031082429274060736),(2,7,0,3238123392372331808),(2,8,0,1061351410718024640),(1,0,0,28376276631577955200),(1,1,0,38178110978425995200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num354: Check ctx354 sq354 p354 ts354:=by decide +kernel
lemma node354(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx354):False:=close w nn cap bad ctx354 sq354 g p354 ts354 num354
lemma node352(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx352):False:=by
 rcases guardSplit w ctx352 g 157 with h|h
 · exact node353 w nn cap bad h
 · exact node354 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq356:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p356:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩]
private def ts356:List QTerm:=[(0,4,20,8736889770467200),(0,18,20,31318867159116800),(0,1,22,76364752596710),(0,9,22,1404110044570780),(0,15,22,237533499820740),(0,17,22,404649474555330),(0,19,22,50462393664760),(0,21,25,53631467150720),(0,22,27,661231859310880),(0,21,29,42494647296640),(0,20,34,1257580645760),(0,22,45,96724381648800),(0,5,47,61489004112460),(0,7,47,376783918381030),(0,11,47,59739392489710),(0,44,47,48063057223680),(0,1,48,415080263397120),(0,3,48,115134968235700),(0,9,48,138638297839340),(0,6,49,17181822450744000),(0,7,50,142094634844960),(0,20,50,15778903740905600),(0,24,50,154196816660160),(0,26,50,61119573429760),(0,51,51,6859853721619200),(0,5,52,752072574904085),(0,11,52,414094006673815),(0,13,52,105622326961140),(0,17,53,244839659444120),(0,19,53,91290001223880),(0,47,53,4825381991651200),(0,49,53,15869103730914400),(0,53,53,20777046728800),(0,3,54,103848919962020),(0,5,54,11425353642180),(0,7,54,451709796075455),(0,11,54,76793210986065),(0,13,54,39563522569640),(0,14,54,2386852791736000),(0,16,54,26535694046705600),(2,0,0,544009491275648),(2,1,0,1184723253819648),(2,2,0,1211868268367904),(2,3,0,1641498027583680),(2,4,0,377553305480256),(2,5,0,1449812184409248),(2,6,0,968616861254112),(2,7,0,882531504357888),(2,8,0,860589129301824),(2,9,0,694101828803648),(2,10,0,1828550773413344),(1,0,0,34621983253267200),(1,1,0,31796747804505600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num356: Check ctx356 sq356 p356 ts356:=by decide +kernel
lemma node356(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx356):False:=close w nn cap bad ctx356 sq356 g p356 ts356 num356
private def sq359:List LRow:=[]
private def p359:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts359:List QTerm:=[(0,14,20,73417491835899774816000),(0,20,25,3016428433965831148800),(0,20,33,11781715968915893760),(0,22,35,5807433573100215210240),(0,22,45,9438929991715527565440),(0,5,47,5422431962913108705330),(0,7,47,3307378425337144127165),(0,9,47,5511602275067143098785),(0,11,47,1852739019644026623280),(0,14,48,67123197517727771376000),(0,26,48,1001306690319950841600),(0,41,48,5890857984457946880),(0,15,49,791046836121642354240),(0,49,49,111965047865020486352000),(0,4,50,220773365557463095036800),(0,18,50,1119263017047009907200),(0,24,50,292166764160872632000),(0,26,50,4093998838561068199680),(0,41,51,1730394088872383800960),(0,50,51,164387438442876461091200),(0,5,52,8624064719672800495545),(0,7,52,419320983854865018475),(0,9,52,1399563098312756079400),(0,11,52,5698068256968179874560),(0,13,52,4886412111694393170420),(0,17,53,2773216577657825475840),(0,22,53,442595389408205066227200),(0,37,53,840121090921627583040),(0,17,54,1060372019228480935440),(0,19,54,6361755581857264873440),(0,35,54,392418221286351601920),(0,54,54,43952783321810744379600),(0,14,55,357507514321834256160000),(0,5,56,10619767807489248304080),(0,10,56,44398563384428255997600),(0,16,56,41972193306933733687200),(0,22,56,271649051918976193713600),(0,33,56,1850297647051330660800),(0,51,56,97878165584670354022000),(2,0,0,22063428383949875399168),(2,1,0,8957203829201638908160),(2,2,0,18956728323903511968768),(2,3,0,3755692012995483083904),(2,4,0,20380582170802496208288),(2,5,0,32650247619860956924512),(2,6,0,31317212636287307037792),(2,7,0,14218907559711829644064),(2,8,0,3516222665744859550368),(2,9,0,16851188640917215886144),(2,10,0,25905704137244765695488),(2,11,0,5439659338324821724096),(2,12,0,4587022992386719855872),(2,13,0,35342016725720402524256)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num359: Check ctx359 sq359 p359 ts359:=by decide +kernel
lemma node359(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx359):False:=close w nn cap bad ctx359 sq359 g p359 ts359 num359
private def sq363:List LRow:=[]
private def p363:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts363:List QTerm:=[(0,4,20,175596796023454595652800),(0,6,20,39481597357012220489600),(0,12,20,105211077990251886377600),(0,10,21,57038858817507727080000),(0,9,22,4906308582243372493280),(0,21,33,104378687017269672000),(0,22,45,1034245448231023922720),(0,11,47,48060198197557167640),(0,9,48,226637518656286764560),(0,49,49,8795448831353090465800),(0,4,50,53407419116495067048000),(0,40,50,340727232489249757760),(0,9,51,987804497620697771600),(0,49,51,47214371443640390182600),(0,51,51,4178870105131866217600),(0,0,52,39092282196789558942800),(0,5,52,409574825666346531840),(0,21,52,41466910596495612597200),(0,17,53,313475681988612312480),(0,49,53,996709094383980856600),(0,51,53,30475055725184371898200),(0,53,53,5137404446436483900800),(0,8,54,20549617785745935603200),(0,17,54,522998489943084858480),(0,47,54,7860561690006766724200),(0,52,54,46998069913799255705800),(0,5,55,874481105175441840720),(0,23,55,239448212828675425400),(0,27,55,60259870204088977000),(0,3,56,887902319964127207275),(0,9,56,64217555580456048760),(0,15,56,154109226718994759260),(0,17,56,1364782194282004153425),(0,50,56,41865034557739565166000),(0,3,57,1479133711642072683360),(0,1,59,1032611470687101241565),(0,17,59,783581842253041555475),(0,47,59,67064497206373398819800),(0,50,59,44577174998141529220800),(0,51,59,31425790249360043423600),(0,52,59,13664994142116913809600),(0,58,59,49535162631461838640800),(2,0,0,1894597388805639132368),(2,1,0,4815095230410027749280),(2,2,0,7404622197328325908256),(2,3,0,7389209850937698665440),(2,4,0,18516343250797363341520),(2,5,0,1915994103410986331040),(2,6,0,2831122799265238740096),(2,7,0,1686761908300029308832),(2,8,0,5212185785096455706576),(2,9,0,959751036134598112592),(2,10,0,2921423568359887029024),(2,11,0,103783091138960588896)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num363: Check ctx363 sq363 p363 ts363:=by decide +kernel
lemma node363(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx363):False:=close w nn cap bad ctx363 sq363 g p363 ts363 num363
private def sq364:List LRow:=[]
private def p364:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(57,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts364:List QTerm:=[(0,21,33,156486192510992308160),(0,22,41,1796871368903619622560),(0,32,48,65264868995523728160),(0,48,48,9209583142022868054400),(0,49,49,5377949211492383561200),(0,17,50,5394288634573531760),(0,20,50,15290038010692622181600),(0,26,50,12129839657131689600),(0,40,50,264673344930259084720),(0,41,51,1416323615122224240),(0,45,51,180293191299114417600),(0,51,51,6653885258521723174800),(0,3,52,1301624251828522002445),(0,5,52,905198574305637205405),(0,9,52,463823461334326356385),(0,11,52,127188807197142368885),(0,50,52,6443554926106992507200),(0,22,53,89394953916777398089600),(0,47,53,2285684348317210757200),(0,17,54,22715670416591137440),(0,47,54,57491987172186384202800),(0,14,55,36277794024748624856000),(0,16,55,11805708800910884068000),(0,23,55,80945669516246791360),(0,32,55,336749955003602542400),(0,17,56,420241725668933652960),(0,47,56,20518020198613044277600),(0,32,57,406900718504840521120),(0,48,58,3009420587448113879200),(0,5,59,1498410788632557708415),(0,7,59,198409625376564959070),(0,9,59,58627304972978185400),(0,11,59,37945975435295921995),(0,13,59,59823869814985591200),(0,49,59,4542148069606552376400),(0,54,59,7413551397697837947600),(0,56,59,4204416570931916822800),(2,0,0,484161171791286530400),(2,1,0,2191941990106665814080),(2,2,0,623413085859882878400),(2,3,0,1795756834391916738496),(2,4,0,1375678171303418197184),(2,5,0,2059021936159404813056),(2,6,0,3826553122787585592640),(2,7,0,2333646646703999732960),(2,8,0,456475470485279879488),(2,9,0,1771829584342099161600),(2,10,0,2989830230418266273856),(2,11,0,175990747217362371328),(2,12,0,1368931167986486580032),(2,13,0,1183455661568072928128),(2,14,0,2131069082588770552192),(2,15,0,2573149518585991836096),(2,16,0,3223155907604720657664)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num364: Check ctx364 sq364 p364 ts364:=by decide +kernel
lemma node364(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx364):False:=close w nn cap bad ctx364 sq364 g p364 ts364 num364
lemma node362(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx362):False:=by
 rcases guardSplit w ctx362 g 121 with h|h
 · exact node363 w nn cap bad h
 · exact node364 w nn cap bad h
private def sq365:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p365:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts365:List QTerm:=[(0,17,20,20390399100),(0,19,22,31947004320),(0,22,45,8776218560),(0,5,47,18425797960),(0,7,47,66407123885),(0,11,47,53706927315),(0,13,47,17851961100),(0,20,47,2233720362400),(0,1,48,206434706640),(0,3,48,42055665805),(0,9,48,122409396485),(0,15,48,4723747415),(0,17,48,16020176135),(0,48,49,864743709200),(0,49,49,171708624000),(0,1,50,347276870),(0,24,50,30701943200),(0,26,50,52633069120),(0,51,51,139588082800),(0,3,52,179739920960),(0,5,52,17626304495),(0,11,52,96977102285),(0,20,53,3605881104000),(0,22,53,8240951000800),(0,47,53,5644166888800),(0,49,53,1029379636400),(0,51,53,3928557230000),(0,5,55,90409074745),(0,6,55,3297477876800),(0,14,55,994556459200),(0,19,55,10809296365),(0,17,56,32731956450),(0,1,57,10195199550),(0,6,58,12225326712000),(0,25,58,26312732160),(0,35,58,4388109280),(0,53,58,984122145600),(0,58,58,864743709200),(2,0,0,26527758240),(2,1,0,117626393504),(2,2,0,24903736544),(2,3,0,805301474432),(2,4,0,103630974656),(2,5,0,184580784736),(2,6,0,617379581760),(2,7,0,144235244160),(2,8,0,407813968064),(2,9,0,92722656960),(2,10,0,325451625024),(2,11,0,111799565920),(1,0,0,1373668992000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num365: Check ctx365 sq365 p365 ts365:=by decide +kernel
lemma node365(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx365):False:=close w nn cap bad ctx365 sq365 g p365 ts365 num365
lemma node361(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx361):False:=by
 rcases guardSplit w ctx361 g 355 with h|h
 · exact node362 w nn cap bad h
 · exact node365 w nn cap bad h
private def sq366:List LRow:=[]
private def p366:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(56,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(57,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(57,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts366:List QTerm:=[(0,6,22,36404183364706136982400),(0,21,23,79020240491266112800),(0,21,27,143751954793429869120),(0,21,33,26045329926006823360),(0,22,41,2604775393436771520),(0,22,45,383368247589977489920),(0,9,47,100013011031867388990),(0,13,47,92241976958027426130),(0,1,48,17556741135650916480),(0,34,48,19542558810221710560),(0,41,48,76182768265946712000),(0,49,49,641205992959763662800),(0,2,50,16447410152120315651200),(0,26,50,89923850192439208800),(0,41,51,30227658486708195360),(0,50,51,1015084469266216056000),(0,51,51,4091603004223905806400),(0,3,52,379107587459680161860),(0,5,52,427713572033238328715),(0,7,52,309417090536203820490),(0,9,52,49922934972752944445),(0,11,52,139315663036939199520),(0,13,52,29017154828320837290),(0,17,53,28129604688396529200),(0,22,53,9191921533564823716800),(0,47,53,8520039915459734138400),(0,49,53,1995662804001550195200),(0,19,54,114369877986919822080),(0,52,54,7083737088482985734400),(0,23,55,122060654330779457040),(0,17,56,2905183120591278000),(0,47,56,12549737423283693106800),(0,56,56,2017953725424420096000),(0,0,57,42645846147583633420800),(0,22,57,38555074113760042438400),(0,53,57,479264009788299772800),(2,0,0,452802967634941019744),(2,1,0,413381405643757488000),(2,2,0,628540232060054082688),(2,3,0,270225667313902131168),(2,4,0,706166203222348218944),(2,5,0,527148166732378557792),(2,6,0,1314885613659915931456),(2,7,0,1509279636097554390624),(2,8,0,565576046706947478528),(2,9,0,46933553010796849408),(2,10,0,49636144695988305504),(2,11,0,420182365149676909440),(2,12,0,189605810002088710848),(2,13,0,437101510678599639872),(2,14,0,199777418817017589504),(2,15,0,479220931704967097376),(2,16,0,1822458266786692019424)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num366: Check ctx366 sq366 p366 ts366:=by decide +kernel
lemma node366(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx366):False:=close w nn cap bad ctx366 sq366 g p366 ts366 num366
lemma node360(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx360):False:=by
 rcases guardSplit w ctx360 g 617 with h|h
 · exact node361 w nn cap bad h
 · exact node366 w nn cap bad h
lemma node358(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx358):False:=by
 rcases guardSplit w ctx358 g 151 with h|h
 · exact node359 w nn cap bad h
 · exact node360 w nn cap bad h
private def sq368:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)]]
private def p368:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(48,1),(49,1),(50,1),(54,1),(56,1)]⟩]
private def ts368:List QTerm:=[(0,6,20,3647277078953707968288000),(0,20,33,19425597308693550985280),(0,22,35,42135917809530770663360),(0,22,45,100338087737120243230720),(0,3,47,21238412799163031884700),(0,5,47,14952513107939799356335),(0,9,47,45208003351076502559615),(0,11,47,33252400201712286324355),(0,13,47,48038509574986726932035),(0,4,48,507459357773266521257600),(0,10,48,84221823997629573766400),(0,17,48,5911463356019905799840),(0,18,48,1567730544862478643176000),(0,41,48,3176284789406720320),(0,40,50,40106774312294341895040),(0,41,51,38949103406688938590240),(0,50,51,745371549686286222597200),(0,51,51,333106144752151985016000),(0,5,52,140981864175248019025265),(0,7,52,36808366925659441367670),(0,9,52,2374057663789754653045),(0,11,52,57418595545465707950035),(0,13,52,51362871078912512310305),(0,10,53,1776198495556320451177600),(0,17,53,58685202693369559674400),(0,22,53,6762933244709238331806400),(0,12,54,1094157959931191862547200),(0,19,54,52563765236428498389760),(0,35,54,6333301157709707095040),(0,54,54,253729678886633260628800),(0,49,55,3862401533047907805187600),(0,5,56,58020968620679272437410),(0,13,56,12857421659531822194110),(0,16,56,5405582768203495093020800),(0,21,56,523264591319221237097600),(0,22,56,7904195474416710434516800),(0,33,56,2865135538866685224640),(2,0,0,25915179320454127348064),(2,1,0,31194017501434733940096),(2,2,0,246065997524519630411520),(2,3,0,141053397240788526521408),(2,4,0,292228979428983768297536),(2,5,0,92960179999021373513344),(2,6,0,150282301005420903387360),(2,7,0,437802208492624210129280),(2,8,0,348862710421600599579264),(2,9,0,50187238661061992664672),(2,10,0,212704349750453180437920),(2,11,0,304811484773436998402304),(2,12,0,117797918384921041745216),(2,13,0,426931421891339669948992),(2,14,0,86315254502182559843584),(2,15,0,2778410173452967931520),(1,0,0,2753227841301120247187200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num368: Check ctx368 sq368 p368 ts368:=by decide +kernel
lemma node368(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx368):False:=close w nn cap bad ctx368 sq368 g p368 ts368 num368
private def sq371:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p371:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(55,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts371:List QTerm:=[(0,6,20,22818077390369600),(0,14,20,113360512242582400),(0,10,21,29049641221992000),(0,19,21,175736952975120),(0,3,22,179581576280880),(0,9,22,2524201112132560),(0,22,27,57169327257440),(0,22,35,156794512408480),(0,22,41,32909800401760),(0,22,45,843871380609120),(0,5,47,81477033396080),(0,21,47,5098048013393600),(0,9,48,102911984070560),(0,49,49,2789413146818400),(0,24,50,44810672582560),(0,28,50,262313531812000),(0,50,50,14936776120225200),(0,9,51,614248408789120),(0,49,51,20300967637153200),(0,3,52,444996145133720),(0,5,52,583188893823440),(0,17,53,463695754244520),(0,49,53,16772733820499200),(0,51,53,11531542901833200),(0,53,53,8992350985701600),(0,50,54,19112455389984000),(0,52,54,63420692862745600),(0,55,55,484508854767600),(0,1,56,357947907232545),(0,3,56,1219453711550280),(0,15,56,910230898888230),(0,17,56,1243947591401465),(0,55,56,51496563722109600),(0,49,57,19695131165420400),(0,1,58,588809166498690),(0,15,58,283704560958010),(0,17,58,210851860782620),(0,49,58,7304677880814800),(0,50,58,30884837525302400),(0,52,58,81433269419752000),(0,58,58,8434074431304800),(2,0,0,2478386544338432),(2,1,0,3332489231912160),(2,2,0,3080933260717152),(2,3,0,5195886908048640),(2,4,0,11152356052706880),(2,5,0,3175587678300288),(2,6,0,1868710167053760),(2,7,0,2448771021079392),(2,8,0,1358643813727488),(2,9,0,1664483846571360),(2,10,0,1916618841170368),(2,11,0,1274425682255040),(1,0,0,57466104409881600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num371: Check ctx371 sq371 p371 ts371:=by decide +kernel
lemma node371(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx371):False:=close w nn cap bad ctx371 sq371 g p371 ts371 num371
private def sq372:List LRow:=[]
private def p372:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(55,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(58,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts372:List QTerm:=[(0,15,21,34608775560444760599360),(0,9,22,100048529288684132258800),(0,21,28,29097334688868231117920),(0,21,41,7027293421073327482720),(0,22,41,199745061990905445423200),(0,11,47,47354407340339505313605),(0,13,47,7376245018220852708155),(0,6,48,4351462214906210741766400),(0,12,48,1262845446438202231898400),(0,18,48,3633055085807448629379200),(0,29,49,15698920155012517875760),(0,49,49,2501702727663255624739200),(0,20,50,389508841573209547879200),(0,40,50,30255526739537527916960),(0,9,51,8060394056251730262520),(0,3,52,110494033678004182201280),(0,5,52,136643572130885569645975),(0,7,52,64830758261607876299010),(0,9,52,49358309709528606188515),(0,11,52,76975062093727417948540),(0,20,52,1336533281829779732126400),(0,17,53,26124660805495022902080),(0,20,53,3011450737957275450392800),(0,22,53,7939797590861021087464000),(0,47,53,3349548957406871901696800),(0,53,53,422895590745911255302400),(0,15,55,14726612988106059892120),(0,55,55,855196912888380492628400),(0,17,56,41341107087927392224160),(0,52,56,2113019141434680381238800),(0,53,56,422895590745911255302400),(0,54,56,1021771844200660520510800),(0,33,57,32519757090737021817840),(0,51,57,6978600596258166640193600),(0,5,58,215358174648621348520440),(0,22,58,454857930647298985734400),(0,49,58,1912944410240721330050000),(0,53,58,2796139510497087925022800),(0,56,58,1698884192960500308361200),(2,0,0,673804466125526514200896),(2,1,0,498493974464616101558304),(2,2,0,105802229540915846062880),(2,3,0,109611621446573569415168),(2,4,0,243992405522634346345088),(2,5,0,831368977648969003250400),(2,6,0,482114087546104808554752),(2,7,0,237686329962092873040160),(2,8,0,282777402588627269664000),(2,9,0,25982373731762700310080),(2,10,0,68917692252847919964480),(2,11,0,136520423605761650875168),(2,12,0,44097117146605572768032),(2,13,0,362802294368009672698976),(2,14,0,551166588695098795002176)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num372: Check ctx372 sq372 p372 ts372:=by decide +kernel
lemma node372(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx372):False:=close w nn cap bad ctx372 sq372 g p372 ts372 num372
lemma node370(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx370):False:=by
 rcases guardSplit w ctx370 g 121 with h|h
 · exact node371 w nn cap bad h
 · exact node372 w nn cap bad h
private def sq373:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p373:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(56,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts373:List QTerm:=[(0,10,21,436776745922812800),(0,9,22,183428058912082200),(0,19,22,59346799314872840),(0,21,27,28603923180395360),(0,22,35,11582877744128960),(0,11,47,23229381249389440),(0,1,48,133006579577391670),(0,3,48,19445686690098965),(0,9,48,15288945454311780),(0,15,48,22626346020599825),(0,6,49,4232972800735893600),(0,47,49,84091243681711600),(0,4,50,7435768410156971200),(0,24,50,27462833883579040),(0,26,50,13029365841370000),(0,40,50,1149412489270560),(0,9,51,13384928772096880),(0,3,52,124003129557138795),(0,5,52,133078984516468185),(0,11,52,64538113069917260),(0,22,53,1349816485427590400),(0,51,53,3622323339411705125),(0,52,53,59651557298229275),(0,53,53,1365130989256693200),(0,15,55,5642766632240080),(0,47,55,14674118585207600),(0,17,56,32842819846944160),(0,47,56,5275642312154081200),(0,52,56,114460259531909525),(0,0,57,1916107032117742250),(0,6,57,4490821082216632800),(0,35,57,2305901638630885),(0,36,57,6676609858187760),(0,54,57,489549992785164000),(2,0,0,57996046747772160),(2,1,0,68267087375821702),(2,2,0,27612797590832096),(2,3,0,446146550809917434),(2,4,0,315302323341252352),(2,5,0,409808298644810976),(2,6,0,24837952311579264),(2,7,0,255388779739165050),(2,8,0,760893157172902),(2,9,0,180988833281507744),(2,10,0,1876363489660000),(2,11,0,21399907090068282),(2,12,0,227330032344042662),(2,13,0,36402115125970566),(2,14,0,12991967748886496),(2,15,0,169367016248284922),(2,16,0,9677604392402432),(1,0,0,5278756607212876800),(1,1,0,943863133618792000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num373: Check ctx373 sq373 p373 ts373:=by decide +kernel
lemma node373(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx373):False:=close w nn cap bad ctx373 sq373 g p373 ts373 num373
lemma node369(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx369):False:=by
 rcases guardSplit w ctx369 g 625 with h|h
 · exact node370 w nn cap bad h
 · exact node373 w nn cap bad h
lemma node367(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx367):False:=by
 rcases guardSplit w ctx367 g 151 with h|h
 · exact node368 w nn cap bad h
 · exact node369 w nn cap bad h
lemma node357(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx357):False:=by
 rcases guardSplit w ctx357 g 327 with h|h
 · exact node358 w nn cap bad h
 · exact node367 w nn cap bad h
lemma node355(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx355):False:=by
 rcases guardSplit w ctx355 g 157 with h|h
 · exact node356 w nn cap bad h
 · exact node357 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq375:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p375:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(48,1),(49,1),(51,1)]⟩]
private def ts375:List QTerm:=[(0,0,20,226530572988750373008000),(0,1,21,404204497820026088480),(0,10,21,49836665023429175280000),(0,17,22,2437018434029522142720),(0,21,23,450213398953929628160),(0,22,25,94027862713838925920),(0,21,27,360241455403597931680),(0,22,35,951894679346170030240),(0,20,38,456142275353697460160),(0,21,41,64796465621344429280),(0,22,41,351375278470689903360),(0,20,45,64796465621344429280),(0,22,45,1587486151043756337440),(0,3,47,875777992597793824745),(0,5,47,356063337164217066625),(0,7,47,378787902480851254885),(0,9,47,378787902480851254885),(0,11,47,3215231073214525214110),(0,13,47,375195907941776110110),(0,20,47,96071947392936125831200),(0,21,47,26087450557990692758400),(0,1,48,2136406615155109527480),(0,3,48,1532176375401416058945),(0,9,48,627865300231022519815),(0,2,49,76326071992872503297600),(0,6,49,100458448036963603170400),(0,10,49,27387585526666272996000),(0,15,49,410608802400885106640),(0,47,49,71782118353988981435600),(0,49,49,182212794251989313600),(0,1,50,15221404419917987895),(0,9,50,334141088209002499880),(0,17,50,153567799255714949105),(0,24,50,464333993101017260480),(0,26,50,478442680044086763520),(0,50,50,3077832117013860390800),(0,1,51,443067050830995691670),(0,10,51,77241191507799231120000),(0,17,51,1574666346488042494145),(0,19,51,117266676735542917865),(0,24,51,59077779230782731440),(0,5,52,895469574481391787415),(0,11,52,1418414963271970848140),(0,13,52,563521615410013801885),(0,16,52,24684958400427632256000),(0,29,52,32398232810672214640),(0,52,52,17259306919472754011600),(2,0,0,7971205879828592464800),(2,1,0,10092441641063631107616),(2,2,0,9669241439054315994144),(2,3,0,695217691515057590208),(2,4,0,4467329043632492885760),(2,5,0,3772111352117435295552),(1,0,0,86667032317202517430400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num375: Check ctx375 sq375 p375 ts375:=by decide +kernel
lemma node375(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx375):False:=close w nn cap bad ctx375 sq375 g p375 ts375 num375
private def sq377:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p377:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(20,2),(48,1),(49,2),(50,1),(51,1),(52,1),(53,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(20,2),(49,1),(51,1),(53,1)]⟩]
private def ts377:List QTerm:=[(0,0,20,13380430043481328656000),(0,9,22,2430720624184505360),(0,17,22,31285177862631646270),(0,19,22,31003583296985702290),(0,21,23,24015283038749084800),(0,21,25,11970707484234664960),(0,22,25,24033433288323728640),(0,20,37,21409317824286594080),(0,20,44,37039325411942889760),(0,22,45,21610149590944417120),(0,0,47,3630437926818059894400),(0,3,47,41927073474376478950),(0,5,47,35225588336679087825),(0,7,47,67980897843303477305),(0,9,47,29183201906923906370),(0,11,47,90335592495412823985),(0,13,47,50155449264513334525),(0,1,48,146899987467245551530),(0,3,48,32962376084764497455),(0,9,48,99876502527020924315),(0,17,48,1716944548553988140),(0,2,49,2071079145815195519200),(0,6,49,8363042531628937122400),(0,12,49,1735885667688705436000),(0,15,49,26448633861931027970),(0,17,49,3777183359626080270),(0,47,49,2212619069287668120800),(0,4,50,6722344786200785280000),(0,26,50,17405209111154988160),(0,28,50,18101507014856999280),(0,30,50,18479797788839333920),(0,32,50,6369155752940578880),(0,8,51,3468227758317429873600),(0,17,51,74815316677469503360),(0,47,51,1900091531406588372400),(0,51,51,125517473430678673200),(0,1,52,34291653971355307680),(0,8,52,920929127686512488800),(0,47,52,2226341833705716326400),(0,52,52,216458360506086524400),(0,14,53,2717836861180756832800),(0,16,53,4196257155444300779200),(0,18,53,5991343266504950667200),(0,23,53,3648380711845769200),(2,0,0,304507916243290617024),(2,1,0,395250024401103984192),(2,2,0,328677997027465460096),(2,3,0,21029842985199817952),(2,4,0,470608807400357538656),(2,5,0,152518569173283338400),(2,6,0,276960221497748584800),(2,7,0,119183614525210517760),(1,0,0,549422255537276204800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num377: Check ctx377 sq377 p377 ts377:=by decide +kernel
lemma node377(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx377):False:=close w nn cap bad ctx377 sq377 g p377 ts377 num377
private def sq379:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)]]
private def p379:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩]
private def ts379:List QTerm:=[(0,18,20,770518135535948154336000),(0,19,21,1954318367842684797760),(0,21,22,810220972578710113270400),(0,21,27,5704147728229775679840),(0,20,33,1687849509174350540960),(0,22,35,10155883652554230588480),(0,20,37,13861609983919743337920),(0,22,45,29253374145651987959200),(0,0,47,912029598429364546948000),(0,3,47,392068862424278559990),(0,5,47,47382090952163358868970),(0,7,47,37758410675786681186305),(0,9,47,31345389537290620127660),(0,11,47,10240514166621093620660),(0,13,47,32483848173188907285615),(0,14,48,734990341364065849536000),(0,32,48,243214982699877372640),(0,41,48,1702660203912306694000),(0,48,48,23105423356488350400800),(0,4,49,236062710770338288639200),(0,9,49,985855741796207778750),(0,12,49,197785909001688153104800),(0,15,49,14395638498231744026290),(0,30,49,2528834794841223109600),(0,47,49,1729593851453533433964800),(0,34,50,5988338248996157935920),(0,40,50,4866722504274897916960),(0,49,50,1195682545926310775284000),(0,50,50,241022436727647273123200),(0,8,51,165768520055945027260000),(0,17,51,5710727279194982003520),(0,19,51,1954318367842684797760),(0,47,51,2326631720392173973957200),(0,51,51,591214425793392276602000),(0,17,52,5077319516580160606010),(0,19,52,26886650326072286975030),(0,47,52,213687582698636407752000),(0,17,53,2768990033685672119440),(0,22,53,4030412770712930849448000),(0,53,53,513041691079684884691600),(0,5,54,20488764841147449309915),(0,7,54,6413021138496061058645),(0,14,54,174985351353418892395200),(0,16,54,1367715681201938143332800),(0,22,54,3470102374574741969776000),(2,0,0,191522133730646760478080),(2,1,0,69520544155389208770848),(2,2,0,49927308582222755043296),(2,3,0,130460809823899539333984),(2,4,0,99773069683009704943296),(2,5,0,75455929770511780460256),(2,6,0,84844216759272501892032),(2,7,0,192856874165059092899968),(2,8,0,154454374601966831015840),(1,0,0,259355277940491410192000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num379: Check ctx379 sq379 p379 ts379:=by decide +kernel
lemma node379(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx379):False:=close w nn cap bad ctx379 sq379 g p379 ts379 num379
private def sq382:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p382:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(54,1),(55,1),(56,1)]⟩]
private def ts382:List QTerm:=[(0,14,20,811801588769649480000),(0,3,22,10421178177701494420),(0,9,22,5255519554343621580),(0,21,23,1570381612533630880),(0,22,35,4372894021447024320),(0,22,41,13217552450620055040),(0,22,45,29007462201879775040),(0,0,47,8287477743932857429650),(0,11,47,19964466476531465805),(0,47,47,408677675497567083575),(0,1,48,17722998661717519975),(0,6,48,193740964920485476800),(0,9,48,19093893512533741745),(0,17,48,6864207198178450680),(0,9,49,11585956910492411520),(0,49,49,1042521695707705340400),(0,7,50,11959644866960527120),(0,49,50,970166827238765098800),(0,50,50,1523407442047870246400),(0,51,51,5705063567187420000),(0,8,52,1214393117408441696800),(0,19,52,22389342516085440800),(0,17,53,22588179791614129760),(0,22,53,6734482065569445152000),(0,49,53,185216524692159286000),(0,53,53,407819603242314999600),(0,1,54,41487683219007837760),(0,3,54,81815561241839331775),(0,15,54,50274025547043495115),(0,17,54,53154612853769177110),(0,50,54,2048890270163881140800),(0,1,56,13493159127318779945),(0,12,56,10121607371704729129600),(0,17,56,21517631872059413430),(0,19,56,3834318332513139745),(2,0,0,27812680511358190984),(2,1,0,200022093511005761310),(2,2,0,151446368814668093438),(2,3,0,296247804081375855102),(2,4,0,82367214021671308958),(2,5,0,77164920631339469184),(2,6,0,83858140741991420832),(2,7,0,6244794562890212928),(2,8,0,85810888038376751424),(2,9,0,149661905331569284096),(2,10,0,3862721012782408256),(2,11,0,179924393587447579136),(2,12,0,109864804658461792832),(2,13,0,11700608938350543104),(2,14,0,448425547761738720),(2,15,0,80603284990772814880),(2,16,0,121872595363829619712),(2,17,0,121872595363829619712),(2,18,0,44379351616103823072),(1,0,0,7364941266403118958400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num382: Check ctx382 sq382 p382 ts382:=by decide +kernel
lemma node382(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx382):False:=close w nn cap bad ctx382 sq382 g p382 ts382 num382
private def sq384:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p384:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(56,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(20,2),(21,2),(49,1),(51,1),(57,1)]⟩]
private def ts384:List QTerm:=[(0,10,20,84213027115479440953600),(0,14,20,3474340017005165359644800),(0,18,20,1966561686397323027129600),(0,9,22,79808324718160234240000),(0,21,23,11618035572149329060960),(0,20,26,3865086977608043602880),(0,22,29,6359636176232009714400),(0,22,35,16942414958454118173760),(0,22,41,23104408974582551187200),(0,22,45,31703347298640320688320),(0,3,48,18833215996425596251230),(0,9,48,18362142659839760389655),(0,17,48,9925863403615443095355),(0,49,49,304881924915186936610800),(0,28,50,8383691699187771545600),(0,50,50,739293141749227074210000),(0,48,51,647641131308735069818800),(0,51,51,754843675511535461123200),(0,17,53,13421327342214008642800),(0,47,53,65496745766006794247600),(0,49,53,1851741559462324663916400),(0,53,53,519721696296862944486400),(0,3,54,37079767913188684726580),(0,15,54,43455848205703670002060),(0,17,54,31925135644827901780720),(0,36,54,583570410136357052720),(0,50,54,2518689302676805270655600),(0,52,54,65496745766006794247600),(0,0,56,358862513216767553556000),(0,3,56,13572781627792608405185),(0,5,56,24797402278676504712975),(0,52,56,3182870827948752233370400),(0,1,57,67378322815926080465260),(0,17,57,186590699789888114260),(0,47,57,1833693869637747104610800),(0,50,57,739293141749227074210000),(0,56,57,1414673704077011923007200),(2,0,0,114763670743635825150400),(2,1,0,73486419271571275555520),(2,2,0,17355572629378779728800),(2,3,0,136589338538836597404224),(2,4,0,82235400902304794965056),(2,5,0,7332160835239360351296),(2,6,0,111730081140194749096128),(2,7,0,116879844184269273129056),(2,8,0,88774957133434701550976),(2,9,0,113777083141509577737344),(2,10,0,2765287448671871980640),(2,11,0,468386834250759015830720),(2,12,0,37695393167812549958720),(2,13,0,115694207869568628210080),(2,14,0,118776982743530636761408),(2,15,0,53662794960874249976192),(2,16,0,106326147374758147376960),(1,0,0,3609967371888027108921600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num384: Check ctx384 sq384 p384 ts384:=by decide +kernel
lemma node384(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx384):False:=close w nn cap bad ctx384 sq384 g p384 ts384 num384
private def sq385:List LRow:=[]
private def p385:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(56,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(56,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(49,1),(50,1),(51,1)]⟩]
private def ts385:List QTerm:=[(0,20,20,3594575274294657926400),(0,15,21,25231477544539342480),(0,21,28,7509931061125802240),(0,22,41,147254587532200292320),(0,14,48,1517084012313205814400),(0,41,48,59852841053063588480),(0,29,49,3523505510105524640),(0,49,49,2316359626874809068000),(0,7,50,31758114022027084640),(0,40,50,25890920434564801920),(0,8,51,7745533881758816067200),(0,51,51,4663643956994282985600),(0,17,53,42973481038820573480),(0,22,53,18907450413724588052800),(0,47,53,4938936895383287936800),(0,49,53,933048023011546278800),(0,53,53,1565999748527641479200),(0,17,54,37639385273758375320),(0,50,54,2234418307366052201200),(0,53,54,760429263994417641200),(0,33,55,23720667979934617840),(0,34,55,11963479886730638880),(0,3,56,229395708929929180630),(0,5,56,64491422807787917705),(0,7,56,127541955013234071305),(0,11,56,146418720810835070495),(0,13,56,103553368262410046865),(0,5,57,175033920457882675400),(0,49,57,141186687909796198800),(0,51,57,631373799963889793200),(0,52,57,598223910355513935200),(0,53,57,3456917572195757959600),(0,54,57,4508018550829848442400),(2,0,0,27163898237475242432),(2,1,0,43060356675267063712),(2,2,0,253778819538650285216),(2,3,0,271503612716446449824),(2,4,0,502257293016168147744),(2,5,0,16928024729031728992),(2,6,0,220485650276007641216),(2,7,0,713627831609109117824),(2,8,0,133998675052930885408),(2,9,0,231762005551312027712),(2,10,0,64445638762657907040),(2,11,0,87048918523773896192),(2,12,0,316889859894695840736),(2,13,0,485746339948541010016),(2,14,0,379392896607972138816),(2,15,0,317883636128406116544),(2,16,0,859199415336744510816),(2,17,0,359584947927738508608),(2,18,0,32428338720044069920),(2,19,0,149980242459748985824),(2,20,0,95121373855225892608)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num385: Check ctx385 sq385 p385 ts385:=by decide +kernel
lemma node385(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx385):False:=close w nn cap bad ctx385 sq385 g p385 ts385 num385
lemma node383(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx383):False:=by
 rcases guardSplit w ctx383 g 121 with h|h
 · exact node384 w nn cap bad h
 · exact node385 w nn cap bad h
lemma node381(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx381):False:=by
 rcases guardSplit w ctx381 g 158 with h|h
 · exact node382 w nn cap bad h
 · exact node383 w nn cap bad h
private def sq386:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p386:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(54,1)]⟩,⟨⟨1,2,113,9,0,625⟩,1,[(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts386:List QTerm:=[(0,9,22,546855057459078230),(0,17,22,15048246285322410),(0,21,23,380557518972292960),(0,21,25,768403439736960),(0,22,25,337492906269858720),(0,21,41,145937564381642560),(0,3,47,343641053844748440),(0,5,47,1321545195148671870),(0,7,47,611059633051995615),(0,11,47,977976802322883915),(0,1,48,1200579985827415140),(0,3,48,614979916845314940),(0,9,48,677370003083158645),(0,15,48,163078354490158395),(0,1,49,286554034016629945),(0,6,49,40769546382759552000),(0,15,49,626246293687622810),(0,17,49,166885536262641565),(0,47,49,32820362097746151200),(0,3,50,209028887963277340),(0,4,50,22361894012886799200),(0,9,50,253884122495855620),(0,24,50,224543520710601200),(0,30,50,266768198151871280),(0,43,50,16498506853062560),(0,50,50,2682338078543539200),(0,17,51,309925969939838080),(0,22,51,13054631830388115200),(0,47,51,8183234093329195600),(0,49,51,2682338078543539200),(0,22,53,59402013474335979200),(0,47,53,46202432565616110000),(0,49,53,4681898997538982000),(0,53,53,11744625563363671600),(0,1,54,7574410474736340),(0,17,54,302351559465101740),(0,47,54,4286195392971988000),(0,51,54,412504083821310800),(0,4,55,23079308582565726400),(0,6,55,57762385630704576800),(0,32,55,28235137668879360),(0,51,55,20487329756864382000),(2,0,0,4648889549097571200),(2,1,0,2894420854449966848),(2,2,0,3859357715438066304),(2,3,0,1050336853884106176),(2,4,0,1716441676459008832),(2,5,0,134023015445088032),(2,6,0,2828720036729022208),(2,7,0,2902128731246887680),(2,8,0,114222186640866048),(2,9,0,1236351306458244192),(1,0,0,68546269007954467200),(1,1,0,10729352314174156800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num386: Check ctx386 sq386 p386 ts386:=by decide +kernel
lemma node386(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx386):False:=close w nn cap bad ctx386 sq386 g p386 ts386 num386
lemma node380(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx380):False:=by
 rcases guardSplit w ctx380 g 625 with h|h
 · exact node381 w nn cap bad h
 · exact node386 w nn cap bad h
lemma node378(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx378):False:=by
 rcases guardSplit w ctx378 g 151 with h|h
 · exact node379 w nn cap bad h
 · exact node380 w nn cap bad h
lemma node376(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx376):False:=by
 rcases guardSplit w ctx376 g 143 with h|h
 · exact node377 w nn cap bad h
 · exact node378 w nn cap bad h
lemma node374(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx374):False:=by
 rcases guardSplit w ctx374 g 157 with h|h
 · exact node375 w nn cap bad h
 · exact node376 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq390:List LRow:=[]
private def p390:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(20,2),(21,2),(47,1),(52,1),(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(20,2),(21,2),(47,1),(52,1),(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,2),(53,1)]⟩]
private def ts390:List QTerm:=[(0,0,20,939098842080052366400),(0,6,20,54682796297417600),(0,8,20,54682796297417600),(0,10,20,177323002977311899200),(0,14,20,20528784954273600),(0,1,21,9295405570920115890),(0,10,21,510406476470384040000),(0,19,21,2163843166937562190),(0,9,22,28083684983106108660),(0,19,22,8775245504295151140),(0,21,22,401437555910952844800),(0,20,23,1533267418603524800),(0,21,23,4752263345842308160),(0,0,47,807592068591560654400),(0,46,47,226077561482704880),(0,1,48,9309999883908511635),(0,9,48,1798343354605546515),(0,15,48,2456386042354156350),(0,30,49,2331137676372147920),(0,47,49,113440654936068955600),(0,49,49,42038510138583924400),(0,5,50,1795392006468745050),(0,11,50,1251674138728287750),(0,20,50,539917052298067085600),(0,21,50,678081930071234295200),(0,22,50,959825835737065332000),(0,50,50,252487238358114660000),(0,43,51,540858941563500880),(0,51,51,76305162106070577200),(0,1,52,6644499000925554100),(0,10,52,717250319667856121600),(0,15,52,6467878130372903660),(0,18,52,4351680484978081600),(0,7,53,1564815195452477580),(0,30,53,209370558628204320),(0,40,53,196655291918373840),(2,0,0,24122989805991037632),(2,1,0,8816554820867879360),(2,2,0,8816554820867879360),(2,3,0,20260935641726433664),(2,4,0,4203433405288319872),(2,5,0,9467493779572360128),(2,6,0,21655758360360491328),(2,7,0,26532899306135757024),(2,8,0,10549271257281996480),(2,9,0,35156720920673495520),(2,10,0,30187156661930361600),(2,11,0,4969564258743133920),(2,12,0,5508230979156117312)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num390: Check ctx390 sq390 p390 ts390:=by decide +kernel
lemma node390(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx390):False:=close w nn cap bad ctx390 sq390 g p390 ts390 num390
private def sq391:List LRow:=[]
private def p391:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(47,1),(48,1),(52,1)]⟩]
private def ts391:List QTerm:=[(0,0,20,336921245920340380259200),(0,5,20,1603034834227697647320),(0,6,20,16176315155231226062400),(0,8,20,16176315155231226062400),(0,10,20,325917432676903461784000),(0,12,20,51033963132350849979200),(0,19,20,754747585286650294120),(0,1,21,6829439696934762689440),(0,10,21,67237733399470258235200),(0,9,22,4859736253843521246960),(0,21,23,2164843781548738632320),(0,0,47,21721204837266081202400),(0,46,47,388226664369820508240),(0,47,47,1228207653412148612800),(0,1,48,6162748285501396530325),(0,3,48,25236723420087366010),(0,9,48,5490745749671568960980),(0,19,48,2117590489665617031365),(0,9,49,2035453910092699623600),(0,49,49,55727163448861166186400),(0,5,50,710983233780757055360),(0,20,50,131089682568481990534400),(0,21,50,394105465731577736636800),(0,22,50,56583850568962743556800),(0,46,50,417184067642022925280),(0,48,50,223444596696065544409600),(0,50,50,106470453188181750065600),(0,9,51,1361703781223487932015),(0,11,51,763885064508504045345),(0,32,51,810003371055665575520),(0,41,51,567368529574073003440),(0,1,52,4995435831045956279370),(0,10,52,297615504646838472818400),(0,12,52,116298824978373191036800),(0,15,52,3583080855596943754360),(0,17,52,1275491867542128054590),(0,0,53,46767631908182319678400),(0,5,53,737178862198503801000),(0,45,53,2909719443855889968320),(0,46,53,262970641899910393360),(0,53,53,36544922154790936352400),(2,0,0,31567465262636816246208),(2,1,0,3048779261483607751648),(2,2,0,3048779261483607751648),(2,3,0,9790853163318865120640),(2,4,0,6242920122848903862144),(2,5,0,16723271833134278596352),(2,6,0,13026905024593277591040),(2,7,0,2673342050813625905632),(2,8,0,7480023460565140092128),(2,9,0,9686141157710497655360),(2,10,0,3340763866882779935680)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num391: Check ctx391 sq391 p391 ts391:=by decide +kernel
lemma node391(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx391):False:=close w nn cap bad ctx391 sq391 g p391 ts391 num391
lemma node389(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx389):False:=by
 rcases guardSplit w ctx389 g 355 with h|h
 · exact node390 w nn cap bad h
 · exact node391 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq393:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p393:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(53,1)]⟩]
private def ts393:List QTerm:=[(0,0,20,810704584960080000),(0,9,20,11276399645544640),(0,10,21,449051343941520000),(0,1,22,6648192697937390),(0,9,22,12350201271051180),(0,17,22,21445774903915860),(0,19,22,13377786640273970),(0,21,23,2247287876031840),(0,21,25,8618242479114560),(0,21,29,1530934655923680),(0,21,33,979280794494880),(0,20,38,1056730321763360),(0,22,41,1195665613994400),(0,20,45,3443373336072320),(0,21,45,2790111692019040),(0,0,47,905466728930328000),(0,3,47,5267062139663030),(0,5,47,5807111350001630),(0,7,47,1938417084883620),(0,11,47,6133825851260760),(0,20,47,557554496188856000),(0,44,47,70113294020880),(0,1,48,10975684720522305),(0,3,48,9075028946421655),(0,17,48,194403849538920),(0,24,48,1702464523396560),(0,47,49,562777254705344400),(0,49,49,114821903142340800),(0,21,50,396554607235555200),(0,22,50,1968180850676884800),(0,50,50,244793141356284400),(0,22,51,556036376060164800),(0,51,51,195718236460816800),(0,5,52,3779031217009115),(0,11,52,23065465683497865),(0,13,52,1262146470076620),(0,50,52,359952383367940800),(0,5,53,9993079822121840),(0,9,53,17387082103663935),(0,11,53,17028804831932705),(0,13,53,5059900553809920),(0,51,53,128195894929132800),(0,53,53,22543061419785200),(2,0,0,26082083939930688),(2,1,0,49686422336505216),(2,2,0,79430134462730016),(2,3,0,62108027920631520),(2,4,0,12938730377813856),(2,5,0,18186712644914784),(2,6,0,62108027920631520),(1,0,0,262987992987492800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num393: Check ctx393 sq393 p393 ts393:=by decide +kernel
lemma node393(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx393):False:=close w nn cap bad ctx393 sq393 g p393 ts393 num393
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq395:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p395:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts395:List QTerm:=[(0,6,20,3467300377608751444800),(0,14,20,4610188670342440339200),(0,6,21,2275755271606976664000),(0,10,21,3168641990114983536000),(0,19,21,6320571107916908160),(0,1,22,39051803364246237070),(0,9,22,132665374216506005960),(0,15,22,81887414621402447520),(0,17,22,23904808775836842750),(0,19,22,78373274021463635340),(0,21,23,12562763432823858720),(0,21,25,32385239006641652640),(0,21,27,1099161306537115200),(0,22,27,22587859672137073440),(0,20,34,2354140872509786400),(0,20,46,2968445323630767840),(0,7,47,45987746620882652160),(0,9,47,27990587212603271805),(0,11,47,35984142128965140915),(0,43,47,8700135421764955680),(0,1,48,89305587707330833830),(0,3,48,17297108189694909975),(0,9,48,25667980696317666195),(0,41,48,3838363534325170320),(0,47,49,1125073154112759576000),(0,22,50,7268411562389262176000),(0,48,50,332776203265749291200),(0,50,50,2487796237300792098000),(0,51,51,734138021096340400800),(0,3,52,28617022019108131330),(0,5,52,38503867693701433930),(0,7,52,36287478198237836805),(0,11,52,97120829260817255695),(0,17,53,118016418632221740),(0,19,53,16594041629258453220),(0,47,53,3048964337794949569200),(0,50,53,101426202048416779600),(0,53,53,385892392017864558000),(0,9,54,12473453289471603000),(0,11,54,37254316467960990840),(0,16,54,1237443869633742372000),(0,32,54,26549453054323822480),(2,0,0,38505214142373125952),(2,1,0,142329709035341008896),(2,2,0,448317564771684734592),(2,3,0,275043185651528711680),(2,4,0,115425031636429591008),(2,5,0,24867625659926544768),(2,6,0,80908862259042329920),(2,7,0,342764646968803089440),(2,8,0,231203596862190604032),(2,9,0,325390464303158922720),(2,10,0,18103703712671787392),(1,0,0,3991505052630912960000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num395: Check ctx395 sq395 p395 ts395:=by decide +kernel
lemma node395(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx395):False:=close w nn cap bad ctx395 sq395 g p395 ts395 num395
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq398:List LRow:=[]
private def p398:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts398:List QTerm:=[(0,12,21,28997239456224000),(0,10,22,106471781152964800),(0,20,23,43293126273920),(0,20,25,439994197996480),(0,22,25,241643662135200),(0,22,35,1259796244077600),(0,22,43,1219461883840),(0,22,45,1575204813601440),(0,3,47,152793240543320),(0,5,47,246233128511870),(0,7,47,942458784058580),(0,9,47,34876732018710),(0,24,48,241643662135200),(0,49,49,23380964380832600),(0,50,50,36792187629336200),(0,51,51,38604515095350200),(0,5,52,1818887197484250),(0,7,52,483429808655745),(0,11,52,2724002242006050),(0,13,52,1091249048247235),(0,51,52,10273951480367600),(0,19,53,1365383694526480),(0,35,53,358055365160240),(0,10,54,113914932780206400),(0,17,54,766716485899340),(0,19,54,168423811737140),(0,22,54,91613980869929600),(0,49,54,5028013086079600),(0,55,55,21568636914818600),(0,0,56,22795694353562400),(0,10,56,75197021331443200),(0,13,56,132885314411600),(0,16,56,86833999244320800),(0,21,56,18810123516157600),(0,22,56,189158333112713600),(0,33,56,144801512184560),(2,0,0,1928138636637440),(2,1,0,4378893568970144),(2,2,0,4958838358094624),(2,3,0,5248810752656864),(2,4,0,4668865963532384),(2,5,0,1715851663154624),(2,6,0,5834700982765984),(2,7,0,690681046715488),(2,8,0,2252093878917888),(2,9,0,716600291738688),(2,10,0,3453799421323136),(2,11,0,3836512785649728),(2,12,0,3446347951212384),(2,13,0,6115691605799904)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num398: Check ctx398 sq398 p398 ts398:=by decide +kernel
lemma node398(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx398):False:=close w nn cap bad ctx398 sq398 g p398 ts398 num398
private def sq402:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p402:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(57,1)]⟩]
private def ts402:List QTerm:=[(0,4,20,33032500939585616501432000),(0,10,20,8378296938775496053912000),(0,8,21,3265785668341590221697600),(0,10,21,20903487177922863436070400),(0,9,22,544662372062950966309260),(0,15,22,66517083134153555034780),(0,17,22,31167323861261682794320),(0,19,22,100861312277773500884570),(0,11,47,11046370472664547792000),(0,3,48,37167307120753892906425),(0,9,48,20870128287889154758510),(0,49,49,1912895501897765710874800),(0,22,50,4710385719660257964931200),(0,50,50,3192169660961097415630800),(0,0,52,405000256558521647028000),(0,3,52,12457497811251239692610),(0,11,52,93311429407658707964110),(0,44,52,10625631673302268535760),(0,40,53,5602807776181699558720),(0,52,53,1510529809064216581017200),(0,17,54,65153376218685761496560),(0,49,54,6520035532232729818901200),(0,51,54,3028623753706551912742000),(0,22,55,5111590625051875906323200),(0,25,55,13927143576120971821200),(0,29,55,12240152214748443455360),(0,35,55,16018700641215145365040),(0,55,55,631877975531600097506000),(0,1,56,9731143425259752460870),(0,15,56,4861904945256530411255),(0,17,56,13818745472205496305155),(0,36,56,42378874982912480809360),(0,11,57,45000736668890647004025),(0,3,58,54822118593000247597540),(0,9,58,14738426029914840777500),(0,36,58,1193578374662240786960),(0,1,59,125415130780497836195325),(0,15,59,62314335411940727849365),(0,17,59,27681582970266180965950),(0,51,59,3736303198536733286954800),(0,52,59,2157337152720142385138800),(2,0,0,240689887262712539042400),(2,1,0,265702569377623331663392),(2,2,0,458955451071237057920928),(2,3,0,388064806044593042610240),(2,4,0,305923810919415801050944),(2,5,0,192479060644042275733856),(2,6,0,397755982419929950990272),(2,7,0,1747128761425476090251424),(2,8,0,46868376350196047196576),(2,9,0,244603531898048784892608),(2,10,0,143544838981369933625120),(2,11,0,362220656046588917940000),(2,12,0,101246391437002945539840),(1,0,0,11893538278641245730056000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num402: Check ctx402 sq402 p402 ts402:=by decide +kernel
lemma node402(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx402):False:=close w nn cap bad ctx402 sq402 g p402 ts402 num402
private def sq403:List LRow:=[]
private def p403:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(59,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(59,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(59,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts403:List QTerm:=[(0,21,33,4341655615851856554080),(0,21,41,11731532748289531564320),(0,22,41,52039956345699856727200),(0,21,47,201784813658666568055200),(0,9,48,816144952088200759440),(0,25,48,1702396685183500233120),(0,32,48,1702396685183500233120),(0,47,49,136921886876858386102800),(0,49,49,557769433017142029014000),(0,6,50,1178548699483136836692000),(0,50,50,223839332884987230397600),(0,45,51,3144381993568410139760),(0,51,51,209955433816361635244400),(0,5,52,35913908640575072799735),(0,7,52,18636736957511059436020),(0,9,52,14038753093690441911655),(0,11,52,24336741559424650275390),(0,17,53,3453294769250876109120),(0,52,53,1226080294592815571250000),(0,17,54,3100953196353639431680),(0,22,54,241702346451383910853600),(0,51,54,214872344011487586231200),(0,54,54,8933080814408627264000),(0,9,55,3004856465023781299520),(0,41,55,6503953494707637841280),(0,55,55,43637810365783142773600),(0,17,56,6757790480467769176800),(0,47,56,587572359305224311633600),(0,54,56,8933080814408627264000),(0,55,57,210134931646973802685600),(0,32,58,12244155540639778357040),(0,5,59,46850263432557765112000),(0,49,59,568784543307118391274400),(0,53,59,673064015863895745882400),(0,54,59,129704919175228507809600),(0,56,59,127960226994017687798400),(2,0,0,628340933165763016416),(2,1,0,98927003269363725604928),(2,2,0,55771123404631849688992),(2,3,0,20954733648888388704480),(2,4,0,24597255220256018666464),(2,5,0,100372387113008037961280),(2,6,0,19685879761354986207808),(2,7,0,36374654865777623307776),(2,8,0,100189527710694432327424),(2,9,0,75877124952540588846080),(2,10,0,51818860853983758508160),(2,11,0,100962800248153948229600),(2,12,0,21147118373424694389280),(2,13,0,24602922411494022764480),(2,14,0,73903780909216526181600),(2,15,0,1963641547604288145888),(2,16,0,14081366455915907405920),(2,17,0,46443045177926256560576),(2,18,0,50229085921586828997248)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num403: Check ctx403 sq403 p403 ts403:=by decide +kernel
lemma node403(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx403):False:=close w nn cap bad ctx403 sq403 g p403 ts403 num403
lemma node401(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx401):False:=by
 rcases guardSplit w ctx401 g 121 with h|h
 · exact node402 w nn cap bad h
 · exact node403 w nn cap bad h
private def sq404:List LRow:=[getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p404:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts404:List QTerm:=[(0,6,21,249369905706784329600),(0,10,21,2843282496717596726400),(0,6,22,10143417527439458907200),(0,21,23,29231858171530207040),(0,21,27,11562324738613036320),(0,21,33,9319662404660490080),(0,22,41,6542022367967344800),(0,22,45,100078003941879616320),(0,13,47,23009876130692327360),(0,1,48,20377141722783581760),(0,32,48,3630577211867931360),(0,34,48,6092609534390260480),(0,41,48,3534188517596625680),(0,49,49,793393439543730266000),(0,4,51,353462189028802945600),(0,26,51,8520741521063877360),(0,41,51,5908615577357315120),(0,3,52,51684772960098527510),(0,5,52,114282165108446495880),(0,7,52,34267581883025254310),(0,9,52,71555935455780720090),(0,11,52,40165050334596113345),(0,13,52,11130513892119341425),(0,19,53,32961513882357979040),(0,47,53,154037685503597135200),(0,50,53,880104872151067515200),(0,53,53,344904835127453479200),(0,51,54,457893111340547192000),(0,23,55,27383079885691767120),(0,47,56,1395131562367878686800),(0,52,56,4176417319971008870800),(0,53,56,58258299212917292000),(0,56,56,633415854039686868000),(0,0,58,8611280110924485412000),(0,22,58,6738603261524716922400),(0,37,58,21742447827074467200),(0,56,58,76562118416097445600),(2,0,0,293040140214003424416),(2,1,0,98315835709291046976),(2,2,0,225874472198343056736),(2,3,0,43936834006729538016),(2,4,0,108376953551414016192),(2,5,0,201382568021366261184),(2,6,0,180225474780834074240),(2,7,0,152482448804583903712),(2,8,0,42731850509688239520),(2,9,0,161003458090749579360),(2,10,0,2066847029682478016),(2,11,0,200421230318751679296),(2,12,0,92649294882582852512),(2,13,0,45475834979832831520),(2,14,0,1816448340198914272),(2,15,0,277770768244094916896),(2,16,0,146773998200553740896),(1,0,0,309394297466953275200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num404: Check ctx404 sq404 p404 ts404:=by decide +kernel
lemma node404(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx404):False:=close w nn cap bad ctx404 sq404 g p404 ts404 num404
lemma node400(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx400):False:=by
 rcases guardSplit w ctx400 g 617 with h|h
 · exact node401 w nn cap bad h
 · exact node404 w nn cap bad h
private def sq406:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p406:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩]
private def ts406:List QTerm:=[(0,12,20,163989000000),(0,17,20,48082039350),(0,9,22,159149939400),(0,17,22,5530490360),(0,5,47,15645787815),(0,9,47,24801219825),(0,11,47,74022658695),(0,13,47,136657500),(0,1,48,271786031715),(0,3,48,96057910880),(0,9,48,96862655025),(0,15,48,90303556060),(0,17,48,19546437720),(0,19,48,688557720),(0,29,50,52846305120),(0,50,50,4732133593200),(0,22,51,618472100800),(0,48,51,1459855317600),(0,3,52,173229879520),(0,5,52,240873287170),(0,7,52,37335337805),(0,11,52,157451497670),(0,50,53,2998091479600),(0,17,54,2993450000),(0,20,54,5193185108000),(0,49,54,3492804353200),(0,51,54,1318475624800),(0,5,55,29122763760),(0,21,55,53551728000),(0,22,55,10056507431200),(0,53,55,1364189527200),(0,54,55,5037955723600),(0,9,56,39000134825),(0,17,56,136657500),(0,47,56,12739359604000),(0,52,56,1347888372000),(0,54,56,900557896000),(0,6,57,20001087732000),(0,29,57,21678799360),(0,54,57,3761193282800),(0,57,57,1604578249200),(0,1,58,26774169675),(2,0,0,82699332608),(2,1,0,232215679072),(2,2,0,157142305920),(2,3,0,7171065120),(2,4,0,1042621616480),(2,5,0,500388108864),(2,6,0,371399622336),(2,7,0,718651168320),(2,8,0,947288745600),(2,9,0,533048334880),(2,10,0,2886926880),(2,11,0,158891521920),(1,0,0,16082274728000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num406: Check ctx406 sq406 p406 ts406:=by decide +kernel
lemma node406(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx406):False:=close w nn cap bad ctx406 sq406 g p406 ts406 num406
private def sq407:List LRow:=[]
private def p407:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(56,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(57,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,585,5,0,617⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts407:List QTerm:=[(0,6,22,21423523022451206400),(0,21,23,76229239424046560),(0,21,27,60680150416228640),(0,21,33,111547611551784960),(0,22,45,195915056188075200),(0,11,47,7913088681442245),(0,13,47,66764250614172395),(0,6,48,3022942975589188800),(0,41,48,87034543671511840),(0,49,49,3904124941332781600),(0,9,51,13309730478356960),(0,26,51,57946386544713920),(0,41,51,9890493495326720),(0,3,52,190384478106690580),(0,5,52,209289831672285175),(0,7,52,63104099583623805),(0,9,52,393321519950860920),(0,11,52,159201966463797255),(0,13,52,100993999860807305),(0,17,53,1474095585776630),(0,19,53,111951926788859530),(0,47,53,1763474942312950000),(0,6,55,7481571939020088000),(0,23,55,64850945624442080),(0,53,55,4743372635960049600),(0,47,56,3985495879146300000),(0,52,56,17786928821277753200),(0,19,57,11744961025700480),(0,54,57,10489831595996776000),(0,0,58,29962889125468171200),(0,14,58,450863460447608000),(0,22,58,26053696457056171200),(2,0,0,1043588997544150304),(2,1,0,13486481010386688),(2,2,0,6128293128150720),(2,3,0,804378482529462656),(2,4,0,387497745871105600),(2,5,0,60019767502830784),(2,6,0,299262877560803520),(2,7,0,657801338075392096),(2,8,0,453704089498544640),(2,9,0,114929867061459136),(2,10,0,600742563365793408),(2,11,0,265621779562510592),(2,12,0,103518328990217472),(2,13,0,485949897003734400),(2,14,0,82106575182151360),(2,15,0,805250376639737728),(2,16,0,78243450443816256),(2,17,0,805197182052382336),(2,18,0,758967450827265344)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num407: Check ctx407 sq407 p407 ts407:=by decide +kernel
lemma node407(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx407):False:=close w nn cap bad ctx407 sq407 g p407 ts407 num407
lemma node405(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx405):False:=by
 rcases guardSplit w ctx405 g 617 with h|h
 · exact node406 w nn cap bad h
 · exact node407 w nn cap bad h
lemma node399(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx399):False:=by
 rcases guardSplit w ctx399 g 355 with h|h
 · exact node400 w nn cap bad h
 · exact node405 w nn cap bad h
lemma node397(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx397):False:=by
 rcases guardSplit w ctx397 g 151 with h|h
 · exact node398 w nn cap bad h
 · exact node399 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq409:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p409:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(55,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(20,2),(50,1),(55,1),(56,1)]⟩,⟨⟨1,2,585,5,0,617⟩,1,[(20,2),(50,1),(55,1),(56,1)]⟩]
private def ts409:List QTerm:=[(0,19,21,44367131705371184000),(0,20,25,173687031041681064800),(0,20,33,10006651814652540800),(0,22,35,340261170581881888800),(0,20,45,298100629050370682400),(0,22,45,974381178363408743200),(0,9,47,254403897449346140615),(0,13,47,130020503461033687545),(0,29,49,38483419203144524400),(0,30,49,139406435647103445920),(0,50,50,17378009295702500227000),(0,9,51,13048722765920530000),(0,26,51,13347895982050941680),(0,41,51,240082693419690260000),(0,3,52,370169011006981862005),(0,5,52,774229151072966604955),(0,7,52,343932194485034195090),(0,9,52,497414901184344813335),(0,11,52,1079424671446659949400),(0,13,52,1129273934666354891055),(0,19,53,689648445348349184000),(0,10,54,51370667280180332088000),(0,17,54,371890017489288517075),(0,19,54,13182426706519340925),(0,22,54,69939209664935454720000),(0,49,55,22386368123669548452000),(0,55,55,2622976221842341403000),(0,5,56,171717720610518222225),(0,13,56,320799513888091665775),(0,16,56,69512037182810000908000),(0,22,56,81473219086689334372000),(0,33,56,11601472490739710000),(2,0,0,1762102308757110032224),(2,1,0,1156000017229886176928),(2,2,0,2330135551929007442688),(2,3,0,75667628414512582240),(2,4,0,2450199990220944884480),(2,5,0,758153272640912589440),(2,6,0,1482587525185743079040),(2,7,0,1964646898990313316800),(2,8,0,892574079588316423040),(2,9,0,1293002500330742268160),(2,10,0,2942276689534312316608),(2,11,0,515015972469430900832),(2,12,0,1600078841403587330400),(2,13,0,875644588858756840800),(2,14,0,1938026619967090606400),(2,15,0,4165682440031592936480),(2,16,0,360263011614725261760),(2,17,0,578153174288045145600),(2,18,0,2949494628480001098080),(1,0,0,17288044777320097167200),(1,1,0,13520877781866142864800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num409: Check ctx409 sq409 p409 ts409:=by decide +kernel
lemma node409(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx409):False:=close w nn cap bad ctx409 sq409 g p409 ts409 num409
private def sq413:List LRow:=[]
private def p413:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(55,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(56,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(20,2),(21,2),(50,1),(55,1),(59,1)]⟩]
private def ts413:List QTerm:=[(0,0,20,967861843857693136000),(0,4,20,596543870483357153600),(0,10,20,308295848464322267200),(0,14,20,116289295553520027200),(0,9,22,14133695283467309600),(0,22,41,2973390577382439200),(0,20,43,4166722916946574720),(0,22,45,11732527060511312480),(0,9,48,2475924226671447600),(0,49,49,292323354449599342400),(0,6,50,73793823332458284000),(0,22,50,52670984870935152800),(0,48,50,325593852969168882000),(0,50,50,17393549433428109200),(0,49,51,167778400189759553200),(0,51,51,279379029877503798000),(0,5,52,5524510188779658010),(0,11,52,2206416490160015030),(0,21,52,129208513219051096000),(0,1,53,6101623237215509440),(0,52,53,342930658704208985200),(0,49,54,502050428483582078400),(0,54,54,193076397858368256000),(0,7,55,2459794111081942800),(0,1,56,2127265177724786960),(0,3,56,6530557232020411045),(0,15,56,4866077893512239255),(0,17,56,10825041618786404500),(0,55,56,1167443848131727339200),(0,3,57,11068265006616374240),(0,55,57,146032849399826219200),(0,40,58,183089994036085360),(0,56,58,825632574558463390000),(0,1,59,19551475296836640425),(0,15,59,2142186524244052685),(0,17,59,4554643728564383770),(0,52,59,407534915313734533200),(0,55,59,123871137335815806400),(2,0,0,13780776857371204864),(2,1,0,25711654267038347936),(2,2,0,30008742898536959360),(2,3,0,60549946716023264224),(2,4,0,17529301205342494784),(2,5,0,2054511763905132128),(2,6,0,37267904460826560416),(2,7,0,135836331665260322400),(2,8,0,25242328810644259744),(2,9,0,6369352953022899936),(2,10,0,15446111828669460480),(2,11,0,52858955415314860704),(2,12,0,12050817108171426816),(2,13,0,425771987830934048),(2,14,0,34908491717266434240)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num413: Check ctx413 sq413 p413 ts413:=by decide +kernel
lemma node413(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx413):False:=close w nn cap bad ctx413 sq413 g p413 ts413 num413
private def sq414:List LRow:=[]
private def p414:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(58,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(59,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(59,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(59,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts414:List QTerm:=[(0,15,21,2696400224106598080),(0,21,29,2537076021000762240),(0,22,41,15348895491306877280),(0,13,47,1903730861288607760),(0,25,48,1144740311063435120),(0,32,48,726327792990976560),(0,41,48,175876324711642960),(0,47,49,3319165148750564800),(0,49,49,96825529066251933600),(0,6,50,117373559121374727200),(0,15,50,322639156170918000),(0,50,50,79417446908226181600),(0,51,51,351541598552743298800),(0,3,52,9975953499380829695),(0,5,52,12247990370419803235),(0,9,52,1442379169369116175),(0,11,52,6864415972125070220),(0,13,52,3867030586187486995),(0,17,53,1130638959620088800),(0,20,54,169017872096740884000),(0,22,54,169365778494807817600),(0,51,54,107276600857734389600),(0,8,55,182434749060264388000),(0,17,56,3439951072093820640),(0,47,56,422689509221329146800),(0,55,56,15213050572462522400),(0,32,57,3902209370585536880),(0,7,58,1538138329652249440),(0,14,58,139122773103230788800),(0,48,58,81336679583184458000),(0,56,58,29577869710338722400),(0,57,58,4189240074771739600),(0,58,58,41587490366300894800),(0,5,59,11689694874225135040),(0,53,59,121044185167570393200),(0,54,59,243327351193429820800),(0,56,59,76827449949936406000),(2,0,0,18345380793094209344),(2,1,0,42222765962177713120),(2,2,0,5790604940707669536),(2,3,0,8581902270135058400),(2,4,0,32418269093385434496),(2,5,0,30772775983341635648),(2,6,0,16352877798368836224),(2,7,0,16903485690633503008),(2,8,0,11521645242986002400),(2,9,0,48676645353102606912),(2,10,0,33376179559060592832),(2,11,0,6366621659984573568),(2,12,0,17523989416425409248),(2,13,0,2634007410047581984),(2,14,0,1275199867525178496),(2,15,0,16711601901282306784),(2,16,0,5896759246001439360)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num414: Check ctx414 sq414 p414 ts414:=by decide +kernel
lemma node414(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx414):False:=close w nn cap bad ctx414 sq414 g p414 ts414 num414
lemma node412(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx412):False:=by
 rcases guardSplit w ctx412 g 121 with h|h
 · exact node413 w nn cap bad h
 · exact node414 w nn cap bad h
private def sq415:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p415:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(57,1)]⟩]
private def ts415:List QTerm:=[(0,17,20,1873982782440),(0,19,22,414433451100),(0,11,47,69346550550),(0,13,47,843107626590),(0,1,48,9915803771190),(0,3,48,3696914071200),(0,9,48,7044155416575),(0,15,48,4771665710355),(0,17,48,884936313930),(0,0,50,74638164542400),(0,5,50,3193784273280),(0,6,50,213178737609600),(0,22,50,105344219719200),(0,50,50,184329768424800),(0,48,51,70794905114400),(0,51,51,67448610127200),(0,3,52,5579687567205),(0,5,52,9686991284070),(0,7,52,986186273490),(0,11,52,11908811235015),(0,13,52,76712745480),(0,17,54,146119515200),(0,20,54,215380165404800),(0,22,54,8429885967200),(0,47,54,78894901879200),(0,49,54,53960568814400),(0,50,54,120412116853600),(0,51,54,134796937099200),(0,28,55,3259183514880),(0,30,55,431445959760),(0,17,56,1693159882380),(0,47,56,389491204094400),(0,1,57,936991391220),(0,6,58,755612920824000),(0,19,58,961649059410),(0,25,58,2031846808560),(0,29,58,753728654160),(0,54,58,314756731766800),(2,0,0,18647297503680),(2,1,0,11392633713984),(2,2,0,5886850381248),(2,3,0,42021659953536),(2,4,0,20900935454208),(2,5,0,14255419902912),(2,6,0,4949372865984),(2,7,0,12511998823872),(2,8,0,10484765504448),(2,9,0,9007327065792),(2,10,0,24180493535424),(2,11,0,2489876539008),(2,12,0,8346346708224),(2,13,0,6487706474880),(1,0,0,124493826950400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num415: Check ctx415 sq415 p415 ts415:=by decide +kernel
lemma node415(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx415):False:=close w nn cap bad ctx415 sq415 g p415 ts415 num415
lemma node411(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx411):False:=by
 rcases guardSplit w ctx411 g 355 with h|h
 · exact node412 w nn cap bad h
 · exact node415 w nn cap bad h
private def sq416:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p416:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(52,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(54,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(54,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(55,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(57,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(57,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(53,1)]⟩]
private def ts416:List QTerm:=[(0,6,22,146249123463715027200),(0,21,23,13043161462006580160),(0,22,41,5533659407168177920),(0,22,45,24895949847595091520),(0,11,47,6282696515392044910),(0,13,47,1373242953148433090),(0,1,48,8453248199844485760),(0,6,48,9694972991279097600),(0,25,48,1383722406875105760),(0,29,48,45299824199668480),(0,32,48,2865739778508579040),(0,41,48,121846075585169920),(0,4,49,810852329862945058400),(0,49,49,463750968112421527200),(0,50,50,141056122172013506000),(0,4,51,577412618780116010400),(0,9,51,1728732926583919200),(0,3,52,14728336131026788895),(0,5,52,27698752950564418420),(0,7,52,23637442992527248365),(0,11,52,754896588551133710),(0,13,52,12142582660926545410),(0,17,53,792848132639318860),(0,19,53,7098186685138672980),(0,52,53,411040046993862211200),(0,22,54,687930303140891723200),(0,52,54,1188250146223758914400),(0,2,55,302781468817089260800),(0,49,55,48015722913550120000),(0,55,55,179204879699851622800),(0,17,56,358293829092161760),(0,47,56,112445501007935746400),(0,0,57,1984907189998986020800),(0,20,57,56878395749677777600),(0,22,57,1068779428193889939200),(0,37,57,4059527897062326080),(0,56,57,124301073684548589600),(2,0,0,13713863139109664),(2,1,0,67388984410749432032),(2,2,0,6631496343222464128),(2,3,0,9250786997655517312),(2,4,0,58879699765658922880),(2,5,0,2627674048407557184),(2,6,0,19915413980974037568),(2,7,0,56337231429163762304),(2,8,0,32997314587480614400),(2,9,0,7356059940826378048),(2,10,0,22348380503898163360),(2,11,0,56185228214305698912),(2,12,0,58748427997409999616),(2,13,0,21025921301103694208),(2,14,0,39375213278980833280),(2,15,0,974967465733029312),(2,16,0,109147162505331384192),(1,0,0,545952668024845824000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num416: Check ctx416 sq416 p416 ts416:=by decide +kernel
lemma node416(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx416):False:=close w nn cap bad ctx416 sq416 g p416 ts416 num416
lemma node410(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx410):False:=by
 rcases guardSplit w ctx410 g 617 with h|h
 · exact node411 w nn cap bad h
 · exact node416 w nn cap bad h
lemma node408(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx408):False:=by
 rcases guardSplit w ctx408 g 151 with h|h
 · exact node409 w nn cap bad h
 · exact node410 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq418:List LRow:=[]
private def p418:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(20,2),(21,2),(48,1),(49,1),(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(20,2),(21,2),(49,1),(51,1),(52,1)]⟩]
private def ts418:List QTerm:=[(0,0,20,3327242378829600000),(0,8,21,718487334997248000),(0,10,21,1223733823923144000),(0,9,22,48354045308539950),(0,17,22,53253737253070790),(0,19,22,37505938054441740),(0,22,25,3615326468257760),(0,21,27,4995972758960640),(0,21,33,25386386440479520),(0,20,38,1171847769679680),(0,20,44,9457956927540480),(0,20,45,5676444638081280),(0,22,45,9292924473804640),(0,20,46,2444642706321120),(0,3,47,36952837926205315),(0,7,47,7301541239590240),(0,11,47,75833246660737435),(0,13,47,12502560480521010),(0,20,47,3122308224971932000),(0,1,48,30567465660412430),(0,3,48,9349468498779930),(0,9,48,22835777688921000),(0,6,49,457877587279036800),(0,9,49,8322294131979500),(0,12,49,485084976306403200),(0,19,49,27454191191612500),(0,25,49,674610229880960),(0,29,49,9137388621864320),(0,47,49,2956982112535051200),(0,22,50,3945606877120177600),(0,47,50,646341737835340000),(0,48,50,334546417333565200),(0,50,50,871306938589212000),(0,8,51,359243667498624000),(0,10,51,900777338531100000),(0,17,51,20112171655295395),(0,19,51,13267476782975165),(0,50,51,178375781170460400),(0,7,52,2245272921866400),(0,11,52,37478579633644885),(0,13,52,10573948541710075),(0,16,52,338384814012396000),(0,49,52,567936213272715600),(0,52,52,404501465417907200),(2,0,0,46729863933377536),(2,1,0,120277442836211008),(2,2,0,22407245097631456),(2,3,0,174922636106727456),(2,4,0,172189638988382784),(2,5,0,79238555152497824),(2,6,0,81280168756541536),(2,7,0,160518723909039360),(2,8,0,13742663808803040)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num418: Check ctx418 sq418 p418 ts418:=by decide +kernel
lemma node418(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx418):False:=close w nn cap bad ctx418 sq418 g p418 ts418 num418
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq420:List LRow:=[]
private def p420:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts420:List QTerm:=[(0,0,20,401867034130484356800),(0,4,20,567049568365194571200),(0,10,21,833239283202337728000),(0,1,22,90598993144593812400),(0,9,22,152916190108135335100),(0,19,22,98415668929247638740),(0,22,23,8962056880208351040),(0,21,27,31914768768015073920),(0,21,33,1206456694280380160),(0,20,44,19893598553680009920),(0,3,47,29211304288759165440),(0,5,47,56888376815336658160),(0,7,47,7871737972366017720),(0,9,47,41571584219517088530),(0,11,47,71659458713766912230),(0,1,48,16634971699391756160),(0,9,48,19407236895882902560),(0,4,49,166983895905724350400),(0,6,49,155467238789475296800),(0,10,49,300689467491726452800),(0,15,49,14883005010134904620),(0,19,49,9155079735634444900),(0,47,49,2993002486744680076400),(0,5,50,1038282478827006430),(0,19,50,9928055774899417730),(0,22,50,8246820808582215944000),(0,50,50,1153255752100384903200),(0,1,51,3365578205884799030),(0,6,51,118220666775722088000),(0,17,51,45482452794188138170),(0,19,51,2987056513129636880),(0,22,51,993415331378770480000),(0,47,51,868870499614734049600),(0,50,51,1303600485846248129600),(0,1,52,10946239527347486380),(0,6,52,607147450727723220800),(0,17,52,10972977428275199435),(0,19,52,23808573686456556825),(0,47,52,1421040842644842536400),(0,50,52,2304009094486771847600),(0,1,53,4245845110072817920),(0,16,53,222945609919689551200),(0,18,53,1400965078647599809600),(0,32,53,11949239194421780240),(2,0,0,296003517156779774400),(2,1,0,295672233321069528896),(2,2,0,100245129324528227552),(2,3,0,24136367770409074176),(2,4,0,68167712987746584000),(2,5,0,316044744442353745952),(2,6,0,261346473918300027264)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num420: Check ctx420 sq420 p420 ts420:=by decide +kernel
lemma node420(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx420):False:=close w nn cap bad ctx420 sq420 g p420 ts420 num420
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq423:List LRow:=[]
private def p423:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts423:List QTerm:=[(0,21,23,40566087142586240),(0,21,27,39787951720684800),(0,22,35,43231814924116960),(0,22,45,47315659860602240),(0,0,47,638992416362229600),(0,5,47,152308579770356330),(0,7,47,127931568525768255),(0,9,47,75430164614316410),(0,11,47,60437720319448285),(0,4,49,22099470371442400),(0,47,49,8574584361765796800),(0,49,49,770554273035199800),(0,19,50,17592940273628960),(0,50,50,1629604080133693800),(0,8,51,2049098815974966400),(0,17,51,4274415019991310),(0,19,51,8512978989828930),(0,47,51,5384590989082328800),(0,50,51,2279326678584386800),(0,51,51,941003734261051000),(0,19,52,30380334283449200),(0,47,52,1983033893938561200),(0,52,52,1044318801820613200),(0,17,53,6620173786658485),(0,19,53,10555716147966395),(0,22,53,14637580606212232000),(0,47,53,3932288751789038400),(0,49,53,81698225655398000),(0,16,54,1135537342576272000),(0,32,54,12454926918549840),(0,48,54,1030519688109936400),(0,52,54,1523897305962876800),(0,54,54,121382648416677000),(0,0,55,6211349333648096000),(0,5,55,19995939541035485),(0,13,55,5673574467496675),(0,18,55,1153267461420404800),(0,22,55,14879588741162355200),(0,37,55,8889024124603280),(2,0,0,568880350816781216),(2,1,0,164280896711644448),(2,2,0,109925695581599232),(2,3,0,82441575048794912),(2,4,0,165632476817561312),(2,5,0,67365203649252800),(2,6,0,307259366872335136),(2,7,0,103389837529167392),(2,8,0,254989831398355680),(2,9,0,30153242702430432),(2,10,0,311649784593550048),(2,11,0,16180300496396256),(2,12,0,552275656149974976)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num423: Check ctx423 sq423 p423 ts423:=by decide +kernel
lemma node423(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx423):False:=close w nn cap bad ctx423 sq423 g p423 ts423 num423
private def sq426:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p426:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(55,1),(56,1),(57,1)]⟩]
private def ts426:List QTerm:=[(0,10,21,100908169243211545600),(0,9,22,14235601872290932480),(0,21,23,3705788696158608480),(0,21,27,1637205237540663840),(0,21,33,224322487138017280),(0,22,45,1053250657910690560),(0,0,47,798548160540760127200),(0,11,47,1063909547185942005),(0,13,47,1542323815581551195),(0,1,48,4061895122408399600),(0,3,48,1935120287289219200),(0,17,48,1383926633007142800),(0,49,49,53928600290671792000),(0,6,50,13928302075324620800),(0,50,50,54440156038173040000),(0,8,51,237991252161547700800),(0,50,51,68260770210008985600),(0,51,51,11450516853993812000),(0,8,52,211681119110629448000),(0,10,53,261085297143103660800),(0,17,53,112553449613310400),(0,22,53,360041266533105555200),(0,5,54,2068311764027416960),(0,6,54,50168819936311776000),(0,23,54,1522118371904425920),(0,1,55,4548726715256645050),(0,3,55,2372070807873073160),(0,4,55,5129064367002805600),(0,9,55,1224643702217404340),(0,17,55,578870384176454640),(0,19,55,4485648522965221210),(0,54,56,29213113727370153600),(0,1,57,3721927952363689200),(0,10,57,590843692698842367200),(0,12,57,362051641105041122400),(2,0,0,20251765534635975040),(2,1,0,7107871249987217728),(2,2,0,28308056625558705376),(2,3,0,15882387649727380352),(2,4,0,6082754822697713984),(2,5,0,820706996592929600),(2,6,0,4124680237826372672),(2,7,0,10213758232779700544),(2,8,0,3502787031929377536),(2,9,0,3123812518611106560),(2,10,0,21105006057966452736),(2,11,0,523135497809210688),(2,12,0,9815758526779400896),(2,13,0,7844419305233826368),(2,14,0,9085910082575230848),(2,15,0,17735156090710762144),(2,16,0,4538859938115615744),(2,17,0,3312270832003864064),(2,18,0,8857130451245713920),(1,0,0,846181488838330931200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num426: Check ctx426 sq426 p426 ts426:=by decide +kernel
lemma node426(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx426):False:=close w nn cap bad ctx426 sq426 g p426 ts426 num426
private def sq430:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p430:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(57,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(57,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(57,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(60,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts430:List QTerm:=[(0,8,21,34548612065905694400),(0,10,21,48665908686690585600),(0,9,22,176720031461360480),(0,21,23,37183453216897600),(0,22,45,419964183346349120),(0,46,47,13616923235513680),(0,9,48,407122069672083280),(0,49,49,7865399497064700400),(0,22,50,3561406953314377600),(0,50,50,3293356948422051600),(0,50,51,3274114123171553600),(0,51,51,2355568926070723600),(0,52,52,8304830048441907200),(0,22,53,61423979654736000),(0,49,53,12166477171672646400),(0,22,54,23144805879499404800),(0,54,54,8803187519416028400),(0,9,55,40830427729935025),(0,17,55,107964412705955295),(0,22,56,5059194976789292800),(0,33,56,7968991727220480),(0,49,56,3631007645026596000),(0,11,57,128636264087124880),(0,16,57,1024071266988580000),(0,58,58,1847854417212649200),(0,1,59,56051663171046265),(0,3,59,37951820840242775),(0,56,59,69932703834566400),(0,58,59,19666196943170498800),(0,1,60,208828811259431785),(0,15,60,241246973036668735),(0,17,60,341953176138668735),(0,19,60,224941102319983065),(0,54,60,4050889300547916000),(0,57,60,3545433461473942000),(2,0,0,71498486061164960),(2,1,0,713843199813146304),(2,2,0,583273988237800128),(2,3,0,134481311543057568),(2,4,0,349154862537553472),(2,5,0,1297389317777644992),(2,6,0,150046083576212480),(2,7,0,1174317038886602560),(2,8,0,459458946429867584),(2,9,0,168610928708711264),(2,10,0,347341020057914912),(2,11,0,61980381076171936),(2,12,0,483689324498639968),(2,13,0,282899457297094624),(2,14,0,1448131714182505568),(2,15,0,1840840319871078720),(2,16,0,1233778136419051712),(2,17,0,793763472048971008),(1,0,0,16444486742726070400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num430: Check ctx430 sq430 p430 ts430:=by decide +kernel
lemma node430(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx430):False:=close w nn cap bad ctx430 sq430 g p430 ts430 num430
private def sq431:List LRow:=[]
private def p431:List PItem:=[⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(57,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(57,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(58,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(20,2),(49,1),(51,1),(60,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(20,2),(49,1),(51,1),(60,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(51,1),(54,1),(60,1)]⟩]
private def ts431:List QTerm:=[(0,22,45,777220079312118442880),(0,0,47,41175847431362716654400),(0,11,47,263511783815625151600),(0,18,48,91030098227640032540800),(0,47,49,31853521800845482928400),(0,29,50,259286042167372150480),(0,8,51,34225722003138356327200),(0,19,52,33843006768498240640),(0,47,52,17260948003325608447200),(0,17,53,49564390921067549920),(0,53,53,12671908564322201461200),(0,25,54,302694165792879041520),(0,12,55,11077786220309566016800),(0,17,55,108372636209284288400),(0,55,55,16128313495289881199600),(0,33,56,196903284978544302720),(0,3,57,96381332970354110835),(0,5,57,255099309228812813820),(0,7,57,378278930269158703285),(0,11,57,197033952824629855260),(0,18,58,13202454818110935455200),(0,40,58,255669882216748429360),(0,32,59,308708172177733204080),(0,5,60,397436734396749557370),(0,7,60,1429384368167287290360),(0,9,60,1351205437898721002265),(0,11,60,739188622306070575290),(0,13,60,240472110816756093035),(2,0,0,1496464965836936700672),(2,1,0,1861287163316226384064),(2,2,0,2367076198377696881568),(2,3,0,2630280612602799724416),(2,4,0,794258130911243889536),(2,5,0,2177937020695894979104),(2,6,0,879624434826670391328),(2,7,0,42556543390302294752),(2,8,0,1705725780365758147296),(2,9,0,3260839000095218839616),(2,10,0,1167405903801589958496),(2,11,0,190238615007597831744),(2,12,0,1343446753001714330656),(2,13,0,204844544575415390880),(2,14,0,2352231301727478350496),(2,15,0,2304017764768966612864),(2,16,0,2697974207392952068768),(2,17,0,299144353385695329600),(2,18,0,583718398438661298976),(2,19,0,1203992019839819190848),(2,20,0,929543132840780734016),(2,21,0,409486367687392072352),(2,22,0,1859062979765045854592),(2,23,0,446099324189276328064),(2,24,0,1936695740863380278656)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num431: Check ctx431 sq431 p431 ts431:=by decide +kernel
lemma node431(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx431):False:=close w nn cap bad ctx431 sq431 g p431 ts431 num431
lemma node429(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx429):False:=by
 rcases guardSplit w ctx429 g 358 with h|h
 · exact node430 w nn cap bad h
 · exact node431 w nn cap bad h
private def sq432:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)]]
private def p432:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(57,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(58,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts432:List QTerm:=[(0,8,21,72595074057177600000),(0,21,27,6553378422948314240),(0,22,45,8606746603405158400),(0,5,47,3353046377151992280),(0,11,47,5744138366093154680),(0,13,47,581747618656488640),(0,1,48,1597091629257907200),(0,9,49,2117215332343230400),(0,49,49,279737859331766102400),(0,27,50,2917104929519014400),(0,50,50,136553264748789967600),(0,50,51,260616588314536353600),(0,51,51,4667979158241220800),(0,19,52,3050515834817824960),(0,21,52,194051662634621435200),(0,52,52,26355056927025652400),(0,17,53,1761824529342047040),(0,47,53,338922635627605918000),(0,49,53,53120266430087083200),(0,54,54,51752151557468649200),(0,1,56,5757505640592069120),(0,22,56,1188842993570999628800),(0,33,56,257578692585872320),(0,54,56,148273874567333260800),(0,3,57,16130793352665061100),(0,5,57,5776425338510974650),(0,7,57,5013555123507508625),(0,9,57,12735673206907482955),(0,13,57,1194194440185993070),(0,55,57,608184652118325124400),(0,40,58,165997417802669120),(0,58,58,53933366493590706000),(0,0,59,484595240460249552000),(0,22,59,1757692193879699734400),(2,0,0,26428692933358747200),(2,1,0,502544567572572960),(2,2,0,24710065142853215488),(2,3,0,13765049979424338432),(2,4,0,21386965095205285440),(2,5,0,3202523339114028480),(2,6,0,7029819036123617792),(2,7,0,6980010098758939392),(2,8,0,32942274744788088800),(2,9,0,6423073873649308672),(2,10,0,853075807147369504),(2,11,0,27203213191861439360),(2,12,0,4557159489793456576),(2,13,0,20908321009952226208),(2,14,0,8710020557610787520),(2,15,0,12989138258008450016),(2,16,0,45253867961466759840),(2,17,0,9541710229657511040),(2,18,0,58663959810685025280),(1,0,0,100393123560866980800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num432: Check ctx432 sq432 p432 ts432:=by decide +kernel
lemma node432(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx432):False:=close w nn cap bad ctx432 sq432 g p432 ts432 num432
lemma node428(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx428):False:=by
 rcases guardSplit w ctx428 g 617 with h|h
 · exact node429 w nn cap bad h
 · exact node432 w nn cap bad h
private def sq433:List LRow:=[]
private def p433:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(57,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts433:List QTerm:=[(0,21,23,26904000),(0,5,47,38424895),(0,9,47,10103250),(0,11,47,52032450),(0,13,47,16099405),(0,1,48,250827090),(0,3,48,64455140),(0,9,48,181658510),(0,15,48,68545350),(0,17,48,2466200),(0,19,48,28419710),(0,49,49,1626647600),(0,22,50,4244752000),(0,48,50,2248080000),(0,50,50,3633484000),(0,50,51,2067124000),(0,20,53,6968136000),(0,22,53,3087502400),(0,49,53,2704896400),(0,50,53,5135776000),(0,5,54,125552000),(0,53,54,796556000),(0,1,55,4315850),(0,17,55,58460150),(0,10,56,2609688000),(0,54,56,1833956000),(0,3,57,165239200),(0,5,57,127651255),(0,11,57,197203850),(0,13,57,52393695),(0,55,57,9887220000),(0,2,58,2761388800),(0,6,58,9321365600),(0,14,58,8183037600),(0,45,58,3917600),(0,53,58,8271913600),(0,58,58,3775716800),(2,0,0,215323200),(2,1,0,130131808),(2,2,0,215865888),(2,3,0,992745344),(2,4,0,590696320),(2,5,0,39574720),(2,6,0,48323840),(2,7,0,64210880),(2,8,0,136672320),(2,9,0,456048640),(2,10,0,110928032),(2,11,0,130733728),(2,12,0,210927360),(2,13,0,726316800),(2,14,0,13990080),(2,15,0,249055040)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num433: Check ctx433 sq433 p433 ts433:=by decide +kernel
lemma node433(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx433):False:=close w nn cap bad ctx433 sq433 g p433 ts433 num433
lemma node427(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx427):False:=by
 rcases guardSplit w ctx427 g 355 with h|h
 · exact node428 w nn cap bad h
 · exact node433 w nn cap bad h
lemma node425(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx425):False:=by
 rcases guardSplit w ctx425 g 158 with h|h
 · exact node426 w nn cap bad h
 · exact node427 w nn cap bad h
private def sq434:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p434:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,3,[(20,2),(21,4),(22,2),(48,1),(50,1),(51,1),(53,1),(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,3,[(20,2),(21,4),(22,2),(48,1),(50,1),(51,1),(53,1),(55,1)]⟩]
private def ts434:List QTerm:=[(0,6,21,51571517356800),(0,10,21,8700592723200),(0,9,22,1182542578140),(0,19,22,363776814660),(0,21,23,92772515360),(0,21,27,3536877120),(0,21,33,134228019520),(0,3,47,159940334365),(0,5,47,352607345650),(0,9,47,567729271620),(0,11,47,594428022790),(0,13,47,158898408375),(0,1,48,479893717520),(0,3,48,143031527660),(0,9,48,262889547620),(0,4,49,1904778120000),(0,6,49,2315869416000),(0,19,49,33940642400),(0,47,49,28445026540000),(0,22,50,23180558083200),(0,50,50,6375830927200),(0,8,51,8967445192400),(0,10,51,5123548139600),(0,12,51,773251778000),(0,17,51,17368263850),(0,19,51,11043579950),(0,22,51,18787238349600),(0,47,52,21333048592800),(0,52,52,9209705498000),(0,50,53,1549117659600),(0,53,53,4787465180400),(0,5,54,296749252870),(0,11,54,52508534330),(0,1,55,174628893600),(0,47,55,14875587638800),(0,54,55,1943460212400),(0,6,56,26574443784000),(0,47,56,30071836947600),(0,51,56,2496627166200),(0,52,56,13363796482400),(2,0,0,2619433404000),(2,1,0,851883607232),(2,2,0,1322586065024),(2,3,0,115611128560),(2,4,0,503904224848),(2,5,0,282116535680),(2,6,0,501355199744),(2,7,0,2488978738848),(2,8,0,99841874272),(2,9,0,195011639424),(2,10,0,449237836768),(2,11,0,54848587136),(2,12,0,2564584816864),(1,0,0,33999026846400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num434: Check ctx434 sq434 p434 ts434:=by decide +kernel
lemma node434(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx434):False:=close w nn cap bad ctx434 sq434 g p434 ts434 num434
lemma node424(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx424):False:=by
 rcases guardSplit w ctx424 g 625 with h|h
 · exact node425 w nn cap bad h
 · exact node434 w nn cap bad h
lemma node422(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx422):False:=by
 rcases guardSplit w ctx422 g 151 with h|h
 · exact node423 w nn cap bad h
 · exact node424 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq436:List LRow:=[]
private def p436:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩]
private def ts436:List QTerm:=[(0,19,21,213466166313455680),(0,21,27,364878900612741120),(0,22,35,224858298346077280),(0,22,45,742423349825916960),(0,20,46,180718922954531200),(0,3,47,36785824837565885),(0,5,47,1428210058602288380),(0,7,47,1006467610165443535),(0,9,47,543033263636973120),(0,13,47,1219786024753667080),(0,14,48,5421567688635936000),(0,48,48,8584148840340232000),(0,4,49,3484762126544760000),(0,15,49,90072546462982240),(0,49,49,5207106258086154400),(0,17,50,313070256321265910),(0,19,50,64682409475547050),(0,20,50,18956147442196391200),(0,47,50,14393770555174020800),(0,50,50,5145352721753668800),(0,17,51,71649950810772100),(0,19,51,425474394018639900),(0,20,51,4105292187064786400),(0,47,51,28139934389532434800),(0,50,51,32549463490630810400),(0,51,51,17703319015109313600),(0,8,52,10790787080319504800),(0,17,52,6918922829450905),(0,19,52,368857761228248375),(0,10,53,15518340755374385600),(0,17,53,285193019574327400),(0,19,53,172850882182285560),(0,22,53,98625747527733021600),(0,47,53,22758359143520364000),(0,53,53,5883711544334176800),(0,4,54,2605788149456256000),(0,47,54,72329232223279284400),(0,54,54,4493685495681673600),(0,5,55,567749201633913680),(0,7,55,73546394304177210),(0,13,55,247791747739569750),(0,16,55,17974741982726694400),(0,22,55,97068892530977546400),(2,0,0,6048975402851340000),(2,1,0,1768873487299951776),(2,2,0,1726979276181603008),(2,3,0,479621539566618816),(2,4,0,4264121191711628320),(2,5,0,2086704933394049824),(2,6,0,697187903582211360),(2,7,0,941393847093468288),(2,8,0,2846286688311566304),(2,9,0,992098323981910656),(2,10,0,686731907227218560),(2,11,0,5286312351914597088)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num436: Check ctx436 sq436 p436 ts436:=by decide +kernel
lemma node436(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx436):False:=close w nn cap bad ctx436 sq436 g p436 ts436 num436
private def sq438:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p438:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,3,[(20,2),(21,4),(22,2),(48,1),(50,1),(51,1),(53,1),(55,1)]⟩]
private def ts438:List QTerm:=[(0,19,21,1943422564141682565760),(0,9,22,3308646863213761805440),(0,21,23,1735116335123268608000),(0,21,27,14846595043943466736000),(0,20,45,5327945052216237908480),(0,22,45,9469800786196357742080),(0,0,47,2943351332465315423983200),(0,13,47,1816516334399879255440),(0,46,47,5175016406810629825280),(0,1,48,5327945052216237908480),(0,49,49,156790148958208422032400),(0,5,50,1008365128495699866960),(0,6,50,772403748543882119096800),(0,50,50,461440719449980006787600),(0,8,51,366764328267640161552000),(0,50,51,418294600052734766272800),(0,51,51,454623135256380545310000),(0,8,52,1414830073461980033312800),(0,19,52,7942701191192729450880),(0,17,53,968920436453689918080),(0,22,53,4253131363433244604089600),(0,49,53,2872645044376136836800),(0,53,53,105095141288560074553600),(0,4,54,367091538227159280140800),(0,30,54,1146647265065894556880),(0,49,54,207515675933301078789600),(0,1,55,29761387930892840174395),(0,3,55,52859566412585174686240),(0,9,55,2694492067803029490045),(0,17,55,27749242062445955074600),(0,54,55,1689401275005365069933200),(0,1,56,5853275141005331610030),(0,10,56,209224717381745656390400),(0,12,56,4079567138641342980625600),(0,17,56,4225042232805172374210),(2,0,0,135730818225187451964416),(2,1,0,113627113754587028104480),(2,2,0,80187958246719373369408),(2,3,0,37858985205821558698048),(2,4,0,21137198351458850354176),(2,5,0,14900384734255697409024),(2,6,0,55132014942420501597824),(2,7,0,7529673187286562980992),(2,8,0,103386563812477425779712),(2,9,0,5506182974305310962432),(2,10,0,14342233787752289983808),(2,11,0,18808173580956860693728),(2,12,0,36312892152108424966976),(2,13,0,36915257555998400543008),(2,14,0,28233825026996087344416),(2,15,0,6821403392097830952384),(2,16,0,51663024079707325594752),(2,17,0,22139128537506132503296),(1,0,0,1382265575590572173286400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num438: Check ctx438 sq438 p438 ts438:=by decide +kernel
lemma node438(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx438):False:=close w nn cap bad ctx438 sq438 g p438 ts438 num438
private def sq440:List LRow:=[]
private def p440:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(56,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(52,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(20,2),(21,2),(50,1),(51,1),(57,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(20,2),(21,2),(49,1),(51,1),(57,1)]⟩]
private def ts440:List QTerm:=[(0,2,20,298773120653972800),(0,12,20,2506104398931558400),(0,14,20,2607847036591304000),(0,9,22,272299693957713920),(0,21,23,23500476393277440),(0,20,25,61987188131248800),(0,21,33,69048728136949760),(0,22,45,59183737459107840),(0,49,49,529441941513382400),(0,6,50,5344861667431040000),(0,22,50,1722048125884646400),(0,48,50,4550626314815040000),(0,50,50,690608596031744000),(0,8,51,3331836819238758400),(0,47,52,169905046015692800),(0,47,53,28408805529395200),(0,49,53,6321989444998476800),(0,53,53,544039869758041600),(0,28,54,4754822051161600),(0,49,54,379837948832192000),(0,54,54,1694422331640844800),(0,1,55,16637973276905920),(0,3,55,127795404689541120),(0,9,55,6800498371975520),(0,15,55,32985467243473585),(0,17,55,112908330828988975),(0,36,55,3162207921251840),(0,52,55,1116488545045478400),(0,54,55,7745359082048640000),(0,0,56,5872761652574336000),(0,52,56,6002214419282150400),(0,1,57,207501948683257920),(0,17,57,35143043070905280),(0,47,57,953585113830400000),(0,54,57,1650649677142118400),(0,56,57,5790983026754880000),(2,0,0,532141080978313216),(2,1,0,45795894022994944),(2,2,0,129947134566317056),(2,3,0,42355355321070592),(2,4,0,522668056836461568),(2,5,0,314373865774709760),(2,6,0,69109421004903424),(2,7,0,33806295646944256),(2,8,0,698520151529646080),(2,9,0,126820226339811328),(2,10,0,100453598999479296),(2,11,0,97938972731382784),(2,12,0,160415438307231744),(2,13,0,195089358373409792),(2,14,0,859071614695829504),(2,15,0,122919494102717440),(2,16,0,17211024885779456),(2,17,0,382497838443176960)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num440: Check ctx440 sq440 p440 ts440:=by decide +kernel
lemma node440(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx440):False:=close w nn cap bad ctx440 sq440 g p440 ts440 num440
private def sq441:List LRow:=[]
private def p441:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(52,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(56,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(56,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(57,1)]⟩,⟨⟨1,0,154,0,0,155⟩,3,[(20,2),(21,4),(22,2),(48,1),(50,1),(51,1),(53,1),(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,3,[(20,2),(21,4),(22,2),(48,1),(50,1),(51,1),(53,1),(55,1)]⟩]
private def ts441:List QTerm:=[(0,20,20,12053056933089334400),(0,15,21,307072141357853840),(0,21,27,101337396623740960),(0,21,28,35333342836565120),(0,22,41,680853901141700800),(0,6,48,30523828011549060000),(0,41,48,258370014927472000),(0,29,49,23659465409290400),(0,49,49,5912243151114905600),(0,6,50,12869558037575326400),(0,47,50,10694919925107079200),(0,50,50,2559914004157259200),(0,8,51,3596425421860498400),(0,50,51,2559914004157259200),(0,51,51,19924179973476536800),(0,47,52,471479669234896400),(0,17,53,96685742022334600),(0,22,53,59874478475633154400),(0,47,53,8341400736354839200),(0,49,53,15052448523496460800),(0,53,53,6804036074214873200),(0,4,54,2432054613290588800),(0,17,55,235740985611707000),(0,53,55,6804036074214873200),(0,54,55,7277342961429396800),(0,3,56,1099824683637017040),(0,5,56,253888152582224530),(0,7,56,206447198680827190),(0,11,56,833209988528016465),(0,13,56,330010134942728575),(0,5,57,767100481786623000),(0,50,57,13325857596576012400),(0,52,57,518598045835110400),(0,53,57,26269451349411840800),(0,55,57,16756279801524865200),(2,0,0,527487191459863968),(2,1,0,1205638362573815136),(2,2,0,659346705868990976),(2,3,0,2066913849967315392),(2,4,0,186003652978911424),(2,5,0,981601555689116448),(2,6,0,1208273913271460160),(2,7,0,3340523916320742272),(2,8,0,420161342171534752),(2,9,0,856134154322794464),(2,10,0,202894710274980672),(2,11,0,877281801618533664),(2,12,0,1511922866720448416),(2,13,0,989772542948257504),(2,14,0,1419708601327589760),(2,15,0,1936868495667883328),(2,16,0,1102336626055286944),(2,17,0,97831930843827296),(2,18,0,3346741986667517824)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num441: Check ctx441 sq441 p441 ts441:=by decide +kernel
lemma node441(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx441):False:=close w nn cap bad ctx441 sq441 g p441 ts441 num441
lemma node439(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx439):False:=by
 rcases guardSplit w ctx439 g 121 with h|h
 · exact node440 w nn cap bad h
 · exact node441 w nn cap bad h
lemma node437(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx437):False:=by
 rcases guardSplit w ctx437 g 158 with h|h
 · exact node438 w nn cap bad h
 · exact node439 w nn cap bad h
lemma node435(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx435):False:=by
 rcases guardSplit w ctx435 g 151 with h|h
 · exact node436 w nn cap bad h
 · exact node437 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
lemma node269(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx269):False:=by
 rcases guardSplit w ctx269 g 569 with h|h
 · exact node270 w nn cap bad h
 · exact node289 w nn cap bad h
lemma node301(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx301):False:=by
 rcases guardSplit w ctx301 g 158 with h|h
 · exact node302 w nn cap bad h
 · exact node305 w nn cap bad h
lemma node324(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx324):False:=by
 rcases guardSplit w ctx324 g 158 with h|h
 · exact node325 w nn cap bad h
 · exact node328 w nn cap bad h
lemma node300(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx300):False:=by
 rcases guardSplit w ctx300 g 569 with h|h
 · exact node301 w nn cap bad h
 · exact node324 w nn cap bad h
lemma node268(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx268):False:=by
 rcases guardSplit w ctx268 g 601 with h|h
 · exact node269 w nn cap bad h
 · exact node300 w nn cap bad h
lemma node351(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx351):False:=by
 rcases guardSplit w ctx351 g 143 with h|h
 · exact node352 w nn cap bad h
 · exact node355 w nn cap bad h
lemma node349(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx349):False:=by
 rcases guardSplit w ctx349 g 158 with h|h
 · exact node350 w nn cap bad h
 · exact node351 w nn cap bad h
lemma node348(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx348):False:=by
 rcases guardSplit w ctx348 g 601 with h|h
 · exact node349 w nn cap bad h
 · exact node374 w nn cap bad h
lemma node396(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx396):False:=by
 rcases guardSplit w ctx396 g 327 with h|h
 · exact node397 w nn cap bad h
 · exact node408 w nn cap bad h
lemma node394(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx394):False:=by
 rcases guardSplit w ctx394 g 143 with h|h
 · exact node395 w nn cap bad h
 · exact node396 w nn cap bad h
lemma node392(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx392):False:=by
 rcases guardSplit w ctx392 g 157 with h|h
 · exact node393 w nn cap bad h
 · exact node394 w nn cap bad h
lemma node388(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx388):False:=by
 rcases guardSplit w ctx388 g 158 with h|h
 · exact node389 w nn cap bad h
 · exact node392 w nn cap bad h
lemma node421(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx421):False:=by
 rcases guardSplit w ctx421 g 327 with h|h
 · exact node422 w nn cap bad h
 · exact node435 w nn cap bad h
lemma node419(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx419):False:=by
 rcases guardSplit w ctx419 g 143 with h|h
 · exact node420 w nn cap bad h
 · exact node421 w nn cap bad h
lemma node417(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx417):False:=by
 rcases guardSplit w ctx417 g 157 with h|h
 · exact node418 w nn cap bad h
 · exact node419 w nn cap bad h
lemma node387(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx387):False:=by
 rcases guardSplit w ctx387 g 601 with h|h
 · exact node388 w nn cap bad h
 · exact node417 w nn cap bad h
lemma node347(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx347):False:=by
 rcases guardSplit w ctx347 g 569 with h|h
 · exact node348 w nn cap bad h
 · exact node387 w nn cap bad h
lemma node267(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx267):False:=by
 rcases guardSplit w ctx267 g 295 with h|h
 · exact node268 w nn cap bad h
 · exact node347 w nn cap bad h
end ThreeMatchLedger37

end OMA.R_Erdos128_erdos_128_R36_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R36_H1_R1.H3 :=by
 intro w nn cap bad g
 exact OMA.R_Erdos128_erdos_128_R36_H1_R1_H3.ThreeMatchLedger37.node267 w nn cap bad g
