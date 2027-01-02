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
Exact 71-leaf numerical chamber of the 19/160 matching cap, independent kernel-checked original data.
-/
namespace OMA.R_Erdos128_erdos_128_R36_H1_R1_H1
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
private def ctx1 : List LRow := ctx0 ++ [guard 31 false]
private def ctx2 : List LRow := ctx1 ++ [guard 158 false]
private def ctx3 : List LRow := ctx2 ++ [guard 295 false]
private def ctx4 : List LRow := ctx3 ++ [guard 357 false]
private def ctx5 : List LRow := ctx4 ++ [guard 355 false]
private def ctx6 : List LRow := ctx5 ++ [guard 569 false]
private def ctx7 : List LRow := ctx6 ++ [guard 617 false]
private def ctx8 : List LRow := ctx6 ++ [guard 617 true]
private def ctx9 : List LRow := ctx5 ++ [guard 569 true]
private def ctx10 : List LRow := ctx9 ++ [guard 601 false]
private def ctx11 : List LRow := ctx9 ++ [guard 601 true]
private def ctx12 : List LRow := ctx11 ++ [guard 157 false]
private def ctx13 : List LRow := ctx12 ++ [guard 358 false]
private def ctx14 : List LRow := ctx13 ++ [guard 155 false]
private def ctx15 : List LRow := ctx14 ++ [guard 625 false]
private def ctx16 : List LRow := ctx14 ++ [guard 625 true]
private def ctx17 : List LRow := ctx16 ++ [guard 121 false]
private def ctx18 : List LRow := ctx16 ++ [guard 121 true]
private def ctx19 : List LRow := ctx13 ++ [guard 155 true]
private def ctx20 : List LRow := ctx19 ++ [guard 625 false]
private def ctx21 : List LRow := ctx19 ++ [guard 625 true]
private def ctx22 : List LRow := ctx21 ++ [guard 617 false]
private def ctx23 : List LRow := ctx21 ++ [guard 617 true]
private def ctx24 : List LRow := ctx23 ++ [guard 121 false]
private def ctx25 : List LRow := ctx23 ++ [guard 121 true]
private def ctx26 : List LRow := ctx12 ++ [guard 358 true]
private def ctx27 : List LRow := ctx11 ++ [guard 157 true]
private def ctx28 : List LRow := ctx27 ++ [guard 617 false]
private def ctx29 : List LRow := ctx27 ++ [guard 617 true]
private def ctx30 : List LRow := ctx29 ++ [guard 632 false]
private def ctx31 : List LRow := ctx29 ++ [guard 632 true]
private def ctx32 : List LRow := ctx4 ++ [guard 355 true]
private def ctx33 : List LRow := ctx32 ++ [guard 121 false]
private def ctx34 : List LRow := ctx33 ++ [guard 632 false]
private def ctx35 : List LRow := ctx34 ++ [guard 358 false]
private def ctx36 : List LRow := ctx35 ++ [guard 143 false]
private def ctx37 : List LRow := ctx36 ++ [guard 103 false]
private def ctx38 : List LRow := ctx37 ++ [guard 625 false]
private def ctx39 : List LRow := ctx37 ++ [guard 625 true]
private def ctx40 : List LRow := ctx39 ++ [guard 601 false]
private def ctx41 : List LRow := ctx39 ++ [guard 601 true]
private def ctx42 : List LRow := ctx41 ++ [guard 157 false]
private def ctx43 : List LRow := ctx41 ++ [guard 157 true]
private def ctx44 : List LRow := ctx36 ++ [guard 103 true]
private def ctx45 : List LRow := ctx35 ++ [guard 143 true]
private def ctx46 : List LRow := ctx34 ++ [guard 358 true]
private def ctx47 : List LRow := ctx33 ++ [guard 632 true]
private def ctx48 : List LRow := ctx47 ++ [guard 103 false]
private def ctx49 : List LRow := ctx48 ++ [guard 358 false]
private def ctx50 : List LRow := ctx49 ++ [guard 143 false]
private def ctx51 : List LRow := ctx50 ++ [guard 617 false]
private def ctx52 : List LRow := ctx50 ++ [guard 617 true]
private def ctx53 : List LRow := ctx49 ++ [guard 143 true]
private def ctx54 : List LRow := ctx48 ++ [guard 358 true]
private def ctx55 : List LRow := ctx47 ++ [guard 103 true]
private def ctx56 : List LRow := ctx32 ++ [guard 121 true]
private def ctx57 : List LRow := ctx56 ++ [guard 632 false]
private def ctx58 : List LRow := ctx57 ++ [guard 103 false]
private def ctx59 : List LRow := ctx58 ++ [guard 358 false]
private def ctx60 : List LRow := ctx59 ++ [guard 143 false]
private def ctx61 : List LRow := ctx60 ++ [guard 327 false]
private def ctx62 : List LRow := ctx61 ++ [guard 157 false]
private def ctx63 : List LRow := ctx62 ++ [guard 601 false]
private def ctx64 : List LRow := ctx62 ++ [guard 601 true]
private def ctx65 : List LRow := ctx61 ++ [guard 157 true]
private def ctx66 : List LRow := ctx60 ++ [guard 327 true]
private def ctx67 : List LRow := ctx59 ++ [guard 143 true]
private def ctx68 : List LRow := ctx58 ++ [guard 358 true]
private def ctx69 : List LRow := ctx57 ++ [guard 103 true]
private def ctx70 : List LRow := ctx56 ++ [guard 632 true]
private def ctx71 : List LRow := ctx70 ++ [guard 601 false]
private def ctx72 : List LRow := ctx71 ++ [guard 617 false]
private def ctx73 : List LRow := ctx71 ++ [guard 617 true]
private def ctx74 : List LRow := ctx70 ++ [guard 601 true]
private def ctx75 : List LRow := ctx74 ++ [guard 155 false]
private def ctx76 : List LRow := ctx75 ++ [guard 358 false]
private def ctx77 : List LRow := ctx75 ++ [guard 358 true]
private def ctx78 : List LRow := ctx74 ++ [guard 155 true]
private def ctx79 : List LRow := ctx78 ++ [guard 358 false]
private def ctx80 : List LRow := ctx79 ++ [guard 103 false]
private def ctx81 : List LRow := ctx80 ++ [guard 143 false]
private def ctx82 : List LRow := ctx81 ++ [guard 157 false]
private def ctx83 : List LRow := ctx82 ++ [guard 625 false]
private def ctx84 : List LRow := ctx82 ++ [guard 625 true]
private def ctx85 : List LRow := ctx84 ++ [guard 569 false]
private def ctx86 : List LRow := ctx84 ++ [guard 569 true]
private def ctx87 : List LRow := ctx86 ++ [guard 617 false]
private def ctx88 : List LRow := ctx86 ++ [guard 617 true]
private def ctx89 : List LRow := ctx88 ++ [guard 151 false]
private def ctx90 : List LRow := ctx89 ++ [guard 327 false]
private def ctx91 : List LRow := ctx90 ++ [interval 2 19 320 false]
private def ctx92 : List LRow := ctx90 ++ [interval 2 19 320 true]
private def ctx93 : List LRow := ctx92 ++ [interval 8 19 320 false]
private def ctx94 : List LRow := ctx92 ++ [interval 8 19 320 true]
private def ctx95 : List LRow := ctx94 ++ [interval 2 83 831 false]
private def ctx96 : List LRow := ctx94 ++ [interval 2 83 831 true]
private def ctx97 : List LRow := ctx89 ++ [guard 327 true]
private def ctx98 : List LRow := ctx88 ++ [guard 151 true]
private def ctx99 : List LRow := ctx81 ++ [guard 157 true]
private def ctx100 : List LRow := ctx80 ++ [guard 143 true]
private def ctx101 : List LRow := ctx79 ++ [guard 103 true]
private def ctx102 : List LRow := ctx78 ++ [guard 358 true]
private def ctx103 : List LRow := ctx3 ++ [guard 357 true]
private def ctx104 : List LRow := ctx103 ++ [guard 632 false]
private def ctx105 : List LRow := ctx104 ++ [guard 121 false]
private def ctx106 : List LRow := ctx105 ++ [guard 103 false]
private def ctx107 : List LRow := ctx106 ++ [guard 569 false]
private def ctx108 : List LRow := ctx106 ++ [guard 569 true]
private def ctx109 : List LRow := ctx105 ++ [guard 103 true]
private def ctx110 : List LRow := ctx104 ++ [guard 121 true]
private def ctx111 : List LRow := ctx110 ++ [guard 103 false]
private def ctx112 : List LRow := ctx110 ++ [guard 103 true]
private def ctx113 : List LRow := ctx103 ++ [guard 632 true]
private def ctx114 : List LRow := ctx113 ++ [guard 103 false]
private def ctx115 : List LRow := ctx113 ++ [guard 103 true]
private def ctx116 : List LRow := ctx2 ++ [guard 295 true]
private def ctx117 : List LRow := ctx116 ++ [guard 632 false]
private def ctx118 : List LRow := ctx117 ++ [guard 121 false]
private def ctx119 : List LRow := ctx118 ++ [guard 355 false]
private def ctx120 : List LRow := ctx118 ++ [guard 355 true]
private def ctx121 : List LRow := ctx120 ++ [guard 358 false]
private def ctx122 : List LRow := ctx121 ++ [guard 601 false]
private def ctx123 : List LRow := ctx122 ++ [guard 327 false]
private def ctx124 : List LRow := ctx122 ++ [guard 327 true]
private def ctx125 : List LRow := ctx121 ++ [guard 601 true]
private def ctx126 : List LRow := ctx120 ++ [guard 358 true]
private def ctx127 : List LRow := ctx117 ++ [guard 121 true]
private def ctx128 : List LRow := ctx127 ++ [guard 355 false]
private def ctx129 : List LRow := ctx127 ++ [guard 355 true]
private def ctx130 : List LRow := ctx129 ++ [guard 357 false]
private def ctx131 : List LRow := ctx129 ++ [guard 357 true]
private def ctx132 : List LRow := ctx131 ++ [guard 358 false]
private def ctx133 : List LRow := ctx131 ++ [guard 358 true]
private def ctx134 : List LRow := ctx116 ++ [guard 632 true]
private def ctx135 : List LRow := ctx134 ++ [guard 357 false]
private def ctx136 : List LRow := ctx135 ++ [guard 355 false]
private def ctx137 : List LRow := ctx135 ++ [guard 355 true]
private def ctx138 : List LRow := ctx134 ++ [guard 357 true]
private def ctx139 : List LRow := ctx138 ++ [guard 155 false]
private def ctx140 : List LRow := ctx139 ++ [guard 625 false]
private def ctx141 : List LRow := ctx139 ++ [guard 625 true]
private def ctx142 : List LRow := ctx138 ++ [guard 155 true]
end ThreeMatchLedger37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq7:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p7:List PItem:=[⟨⟨2,0,156,0,1,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(53,1)]⟩]
private def ts7:List QTerm:=[(0,0,20,618419314153512000),(0,4,20,7891095046558462400),(0,6,20,2951391128369961600),(0,8,20,6403225416022313600),(0,10,20,2095400336418792000),(0,12,20,3651910992647228800),(0,14,20,1077511333107979200),(0,18,20,108193295519497600),(0,1,21,15702174338341440),(0,8,21,5709944187446464000),(0,10,21,998314008492499200),(0,12,21,4838729054151728000),(0,9,22,41320949691739730),(0,21,23,23083574732516480),(0,21,24,26692066977721600),(0,22,45,44305222209436160),(0,9,47,4945750759488000),(0,36,47,745412195808000),(0,38,47,715832346768000),(0,1,48,36810867178969380),(0,10,48,1107961823579721600),(0,15,48,130400067483323110),(0,17,48,36940212324855990),(0,27,48,562534381570560),(0,48,49,280347356271684800),(0,49,49,296704515376124800),(0,1,50,37089775993280640),(0,3,50,6254740134094340),(0,9,50,26103086277496775),(0,17,50,5290818119441830),(0,19,50,15636907241449190),(0,2,51,815108990591896800),(0,5,51,13031131850455105),(0,7,51,18067015965447960),(0,8,51,1858081415637275200),(0,12,51,503799162314513600),(0,40,51,7417574334912480),(0,47,51,254031743555520000),(0,15,52,26415325658569455),(0,17,52,1953099803899665),(0,28,52,6353324940179840),(0,30,52,10998942743806560),(0,36,52,745412195808000),(0,43,52,23010904639389600),(0,45,52,3868617620819840),(0,9,53,24380303175748800),(0,15,53,12637891902843200),(0,51,53,1822558181301574000),(2,0,0,11105458523577600),(2,1,0,647372220760495104),(2,2,0,82168527727028736),(2,3,0,151429283504540160),(2,4,0,9441887813568000),(1,0,0,2174931364293632000),(1,1,0,5071492725767104000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num7: Check ctx7 sq7 p7 ts7:=by decide +kernel
lemma node7(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx7):False:=close w nn cap bad ctx7 sq7 g p7 ts7 num7
private def sq8:List LRow:=[]
private def p8:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(53,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(53,1)]⟩]
private def ts8:List QTerm:=[(0,0,20,4442997762326234317594766400),(0,2,20,4575757407146754478785804160),(0,4,20,13561701734408256421904956160),(0,6,20,4394106088372500374297988160),(0,8,20,7401262227228098930396432960),(0,10,20,3322975714303027671927862400),(0,12,20,6210868536587038112973294400),(0,14,20,3453869052209693398724800960),(0,1,21,2203243288800623145912640),(0,2,21,10306076755849213368955388800),(0,8,21,2176948518431009729861504000),(0,10,21,4765477356280441392709350400),(0,12,21,6046875751934905045164252800),(0,21,23,104036847642894170981752480),(0,21,40,14084267891729080197311520),(0,22,41,34048949038016577884835040),(0,22,45,103382911867499631722141440),(0,13,47,6273003654152147870384800),(0,41,47,2552673691696997648879600),(0,1,48,73605193597416467060966410),(0,15,48,254552478501538686507609797),(0,17,48,80435563816599351452038643),(0,19,48,9798164612904579588304750),(0,24,48,15293219935678922909859760),(0,19,49,24939817497369638493007600),(0,27,49,15040168287576866650132000),(0,35,49,8775072524866923789752880),(0,1,50,33791656342268578304047680),(0,25,50,2321131527480957422452080),(0,41,50,26527376714516302220114080),(0,50,50,1472818785576592040635567600),(0,2,51,2347737092415673790629187200),(0,7,51,19347522782924333832247200),(0,8,51,6220002270565751161516612800),(0,33,51,5467976152415222110041280),(0,47,51,1377872856832143010492468800),(0,2,52,4311300650665477852456893600),(0,4,52,1323002402503039680139682400),(0,7,52,2469471846826435739001660),(0,17,52,13288178879540979503076180),(0,26,52,7835203084667227434466800),(0,30,52,41126337093025369352351600),(0,5,53,21459362073679586501620080),(0,22,53,10162650009597657286601383200),(0,33,53,4887776642500894156396000),(0,37,53,7943968378952636642833360),(2,0,0,19400320056897182131484960),(2,1,0,1322713791121531277816611520),(2,2,0,60573128940191888415131840),(2,3,0,481927699673505049063311200),(2,4,0,56547422539903977720094560),(2,5,0,231036902928067363564640),(2,6,0,32823304399024486569693120)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num8: Check ctx8 sq8 p8 ts8:=by decide +kernel
lemma node8(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx8):False:=close w nn cap bad ctx8 sq8 g p8 ts8 num8
lemma node6(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx6):False:=by
 rcases guardSplit w ctx6 g 617 with h|h
 · exact node7 w nn cap bad h
 · exact node8 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq10:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p10:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(53,1)]⟩]
private def ts10:List QTerm:=[(0,0,20,29828419200),(0,4,20,72627059200),(0,6,20,14914969600),(0,8,20,14914969600),(0,10,20,44741868800),(0,12,20,29828419200),(0,16,20,9943566400),(0,6,21,6677268800),(0,8,21,53788817600),(0,10,21,46699902400),(0,18,21,4310628800),(0,9,22,857631880),(0,21,23,170700960),(0,21,25,247955520),(0,21,33,10297440),(0,21,35,94351680),(0,1,48,76306375),(0,3,48,139820715),(0,15,48,1213153705),(0,17,48,419506035),(0,19,48,87097330),(0,30,48,67117120),(0,32,48,150176000),(0,22,49,4647278400),(0,49,49,3890424800),(0,1,50,161431315),(0,9,50,481716310),(0,19,50,170887235),(0,49,50,6052001600),(0,50,50,2485701600),(0,5,51,73633740),(0,7,51,141844120),(0,8,51,34170192800),(0,40,51,106365040),(0,22,52,24857016000),(0,49,52,7942532000),(0,50,52,8699955600),(0,52,52,4052107200),(0,0,53,6809995200),(0,12,53,6809995200),(0,17,53,18300800),(0,18,53,8766128800),(0,29,53,3403840),(0,30,53,230379760),(2,0,0,5827406400),(2,1,0,125342848),(2,2,0,1478486368),(2,3,0,12934592),(2,4,0,12934592),(1,0,0,13619990400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num10: Check ctx10 sq10 p10 ts10:=by decide +kernel
lemma node10(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx10):False:=close w nn cap bad ctx10 sq10 g p10 ts10 num10
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq15:List LRow:=[]
private def p15:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(51,1),(54,1),(55,1)]⟩]
private def ts15:List QTerm:=[(0,0,21,1290449840340325473600),(0,6,21,2263416008119431444800),(0,8,21,2263416008119431444800),(0,12,21,3484349830880676553600),(0,16,21,936133794616926596800),(0,18,21,183198276387687782400),(0,22,41,31446687671944901760),(0,22,45,11061644058530427840),(0,1,47,21184889558786696430),(0,17,47,3614309811143757385),(0,19,47,7523804041621066345),(0,1,48,7887660645809901960),(0,15,48,12581268913969183750),(0,35,49,6335075446207872720),(0,49,49,16899394756921752800),(0,11,51,11182418965062956910),(0,34,51,10829343855525852800),(0,38,51,242196559853000480),(0,40,51,2868653966594728800),(0,5,52,20356138087701858400),(0,22,52,553754519536921913600),(0,25,52,1857053823442395680),(0,29,52,729812374228520720),(0,52,52,250148256564486467600),(0,8,53,71864202196320624000),(0,27,53,3138871006520165360),(0,28,53,2093252085521797120),(0,52,53,285370098240676048400),(0,53,53,18322446919267828000),(0,54,54,32102663051233896000),(0,1,55,20295370749062625745),(0,15,55,7734144526833370765),(0,17,55,54470129761682453795),(0,19,55,26590406058109059025),(0,7,56,354942894831682610),(0,8,56,419986300019317522400),(0,16,56,110222672474537883200),(0,18,56,455275428607880722400),(0,40,56,5304627631817695760),(0,54,56,32102663051233896000),(0,2,57,1484656413237748934400),(0,10,57,968363410437436233600),(0,50,57,272522126826499236000),(2,0,0,183333430721926191360),(2,1,0,2568213044098711680),(2,2,0,72832358667163960160),(2,3,0,58394719519796413984),(2,4,0,6488141713845581088),(2,5,0,73709257831644441728),(2,6,0,12295142223972901984),(2,7,0,275904223536644563200),(2,8,0,59386256529509957376),(2,9,0,54975706895486787840)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num15: Check ctx15 sq15 p15 ts15:=by decide +kernel
lemma node15(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx15):False:=close w nn cap bad ctx15 sq15 g p15 ts15 num15
private def sq17:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p17:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(57,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(58,1)]⟩]
private def ts17:List QTerm:=[(0,0,21,3085551937406596542342400),(0,6,21,3970878811790971348566400),(0,8,21,4018291512280663411852800),(0,10,21,1275010511188140610243200),(0,12,21,12544933288089164257875200),(0,18,21,4890839855371592220992000),(0,21,27,28286793041490886003840),(0,22,41,60072773078453057648640),(0,20,43,5188139872259405014560),(0,22,45,51126646121344781742720),(0,1,47,64117355882889470404200),(0,17,47,25010862895702830209160),(0,1,48,10623525761566077638280),(0,19,48,2436884619593598592810),(0,11,51,60284953142184168784130),(0,34,51,8821356692661717844640),(0,38,51,6793612495399855955040),(0,50,51,11853175122423015821600),(0,22,52,1779135863147754458595200),(0,25,52,17942952748231636257760),(0,29,52,20166537713452991785760),(0,52,52,606831350371951619799200),(0,3,53,1765892440778034791040),(0,27,53,4853327826207404179200),(0,52,53,606831350371951619799200),(0,1,55,30328769947970519197955),(0,17,55,143108169862782043417155),(0,19,55,50195374456745214447640),(0,11,56,395878125668854947230),(0,12,56,3426325048978206739878400),(0,16,56,488317013690378483681600),(0,47,56,11853175122423015821600),(0,48,56,401234680217797073888000),(0,49,57,11853175122423015821600),(0,53,57,3313777845389998431452800),(0,1,58,38325061730921613239245),(0,15,58,36381928287774880048165),(0,17,58,2367471231126629785070),(0,40,58,3334247527554428175840),(2,0,0,65589072684794879333536),(2,1,0,357916974284230751619360),(2,2,0,137219017751615731818240),(2,3,0,48636430746360635368384),(2,4,0,200839200410804213272256),(2,5,0,100403119852965270650752),(2,6,0,149072511304199577989888),(2,7,0,769676290335111344847360),(2,8,0,25340281209413654136384),(2,9,0,33234763136196540891008),(2,10,0,948254009793841265728),(2,11,0,89741181107792801124224),(1,0,0,47412700489692063286400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num17: Check ctx17 sq17 p17 ts17:=by decide +kernel
lemma node17(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx17):False:=close w nn cap bad ctx17 sq17 g p17 ts17 num17
private def sq18:List LRow:=[]
private def p18:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(57,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(51,1),(54,1),(55,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(50,1),(56,1),(58,1)]⟩]
private def ts18:List QTerm:=[(0,2,21,10783776966227200),(0,6,21,238798899803062400),(0,8,21,238798899803062400),(0,12,21,491918651894598400),(0,16,21,23290272621040000),(0,18,21,243344821289340800),(0,21,27,439484314569600),(0,22,41,3953135084718400),(0,20,43,2406036733584480),(0,22,45,1384959177842880),(0,1,47,3538202894656480),(0,15,47,733062518589215),(0,17,47,1066788432305665),(0,1,48,78336545694135),(0,19,48,2053065880932505),(0,41,50,824513729853920),(0,8,51,105405055859145600),(0,11,51,3153132562396320),(0,18,51,24506850641813600),(0,34,51,49456343182240),(0,51,51,58645001487137200),(0,22,52,238955218054024000),(0,25,52,295115878181280),(0,29,52,558961199734080),(0,7,53,37133785996320),(0,1,55,4553869884976325),(0,17,55,5036251905776490),(0,19,55,838906787295425),(0,8,56,27661070109499200),(0,18,56,107172203565229600),(0,24,56,28378360437440),(0,40,56,95787338002560),(0,54,56,119985947215831200),(0,56,56,58645001487137200),(0,49,57,25626276406549600),(0,53,57,152613876834641600),(0,47,58,53621703174145600),(0,48,58,19437325389675600),(0,52,58,44001516864494400),(0,55,58,115953961698592400),(0,58,58,20054263979157600),(2,0,0,24500960432098688),(2,1,0,724422706418432),(2,2,0,8319915070132672),(2,3,0,15252295154804160),(2,4,0,9296514569813120),(2,5,0,8005882697515008),(2,6,0,28848973627864576),(2,7,0,2050102112523968),(2,8,0,5590267919912960),(2,9,0,8782316669079360),(2,10,0,6490985792156736)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num18: Check ctx18 sq18 p18 ts18:=by decide +kernel
lemma node18(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx18):False:=close w nn cap bad ctx18 sq18 g p18 ts18 num18
lemma node16(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx16):False:=by
 rcases guardSplit w ctx16 g 121 with h|h
 · exact node17 w nn cap bad h
 · exact node18 w nn cap bad h
lemma node14(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx14):False:=by
 rcases guardSplit w ctx14 g 625 with h|h
 · exact node15 w nn cap bad h
 · exact node16 w nn cap bad h
private def sq20:List LRow:=[]
private def p20:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(56,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(51,1),(54,1),(55,1)]⟩]
private def ts20:List QTerm:=[(0,0,21,21374839918433782400),(0,6,21,133332933531522001600),(0,8,21,109181430147353760000),(0,10,21,85479555938831612800),(0,12,21,90174947481178755200),(0,9,22,814861257006761560),(0,21,27,161625846437733600),(0,21,28,155183717650021920),(0,22,41,30903909521075200),(0,1,47,977123531171773670),(0,17,47,239495057085257370),(0,1,48,161929668439995200),(0,15,48,1391260509473925115),(0,19,48,324525084931305740),(0,47,49,25233250084271159600),(0,49,49,12065955024625346400),(0,9,50,619852006956157060),(0,11,51,936586702748126595),(0,40,51,549765877280634560),(0,44,51,13598358331015040),(0,5,52,403653973245429440),(0,6,52,3116212794396216000),(0,22,52,3819310748368700000),(0,25,52,1227763274523440),(0,49,52,43363302732665715600),(0,50,52,89998778926841002400),(0,52,52,27969977830446494800),(0,28,53,254991629803841760),(0,52,53,2672003597402338400),(0,53,53,5999373474996212800),(0,25,54,120867124852928880),(0,41,54,65070376044746720),(0,1,55,626219411251235240),(0,15,55,466240063861206325),(0,17,55,1616669978902015815),(0,19,55,1740258119826696965),(0,17,56,194919089171005575),(0,1,57,49143022832676840),(0,2,57,55763398208722480000),(0,10,57,10670697007584812000),(0,13,57,71789358907741440),(0,17,57,15809254274327320),(0,22,57,105748965462076534400),(2,0,0,4138861252313477536),(2,1,0,8302934155499764800),(2,2,0,4859913777850422912),(2,3,0,768654679708032576),(2,4,0,2189540996776329280),(2,5,0,3055956904003452320),(2,6,0,11380519477592471040),(2,7,0,1519793066209053024),(2,8,0,918590148882259488),(2,9,0,140094346767475904)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num20: Check ctx20 sq20 p20 ts20:=by decide +kernel
lemma node20(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx20):False:=close w nn cap bad ctx20 sq20 g p20 ts20 num20
private def sq22:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p22:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(56,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(57,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(51,1),(54,1),(55,1)]⟩]
private def ts22:List QTerm:=[(0,0,21,5812115296570753620800),(0,8,21,41210626516620946656000),(0,10,21,6348419108262710155200),(0,12,21,11214953824483782491200),(0,22,41,159346122158713363200),(0,22,45,45489151724057189600),(0,1,47,192995515409929511785),(0,15,47,8344006554711904515),(0,19,47,42699274715976357620),(0,1,48,16857597018012884590),(0,15,48,191138430903687880290),(0,3,49,11594320952604678240),(0,9,50,46375961565862511600),(0,11,51,91412956337323980880),(0,18,51,3292111016553779457600),(0,34,51,947646052739794400),(0,40,51,97577659524383583920),(0,22,52,1334292168017063466400),(0,25,52,5033303273057613920),(0,49,52,6123883843764130580000),(0,50,52,6309116735107177619200),(0,52,52,4111035055567297954000),(0,48,53,3790347775064009198000),(0,53,53,1329202897075476949200),(0,41,54,1995235229592359760),(0,1,55,127348189982107815440),(0,17,55,262930799095139302020),(0,19,55,229985372793225521980),(0,49,55,667520524376952361200),(0,3,57,35815347044355142480),(0,20,57,3220040986326038589600),(0,36,57,29063528654204385600),(0,49,57,553784724276316780000),(0,1,58,9551624161589305085),(0,4,58,6944430387390872726400),(0,9,58,42985721167193129570),(0,15,58,30976235578836711290),(0,17,58,51674384645807996375),(2,0,0,316562787063333512288),(2,1,0,1352530457942793787200),(2,2,0,74203654096669940736),(2,3,0,214762649932986393984),(2,4,0,126006061263620708800),(2,5,0,280319553611967538432),(2,6,0,220416944180327575104),(2,7,0,458678102026746880352),(2,8,0,225080115185665434432),(2,9,0,1606914255999856368480),(2,10,0,290992344425036149280),(2,11,0,1833257287787340480),(2,12,0,130119326613470662912),(1,0,0,13755430773501801462400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num22: Check ctx22 sq22 p22 ts22:=by decide +kernel
lemma node22(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx22):False:=close w nn cap bad ctx22 sq22 g p22 ts22 num22
private def sq24:List LRow:=[]
private def p24:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(56,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(56,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(56,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,105,9,0,617⟩,1,[(58,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(59,1)]⟩]
private def ts24:List QTerm:=[(0,2,21,9666323522623257600),(0,6,21,27188560484896614400),(0,8,21,48823591549538339200),(0,10,21,15579494908603836800),(0,12,21,6295034074737084800),(0,18,21,3910109691063763200),(0,22,41,173842653702491520),(0,20,43,29194332262627040),(0,22,45,195011809816988160),(0,1,47,224042984301055920),(0,19,47,82807142379397940),(0,1,48,9276551358853770),(0,15,48,282943293312838930),(0,3,49,27077661274990060),(0,41,50,24038429775676320),(0,50,50,2416580880655814400),(0,8,51,11843038375647825600),(0,11,51,90215683487546400),(0,18,51,9024064717435142400),(0,50,51,2416580880655814400),(0,22,52,6201972787000694400),(0,50,52,2192902301697631200),(0,3,53,1936278830843540),(0,53,53,551264862010838400),(0,1,55,103398703321982645),(0,15,55,27077661274990060),(0,17,55,330295646318291465),(0,19,55,180224729329180150),(0,52,56,5061816757083518400),(0,48,57,3096661335729938400),(0,49,57,9471349817022516000),(0,53,57,1613135908160678400),(0,22,58,4723969541400009600),(0,23,58,10289001953285760),(0,33,58,75564295922276640),(0,52,58,6226992821033601600),(0,1,59,156538374800906445),(0,15,59,44389144408078765),(0,17,59,29151488673533030),(2,0,0,331118593518963744),(2,1,0,1705260220240017120),(2,2,0,526823474733875328),(2,3,0,449046529527548544),(2,4,0,44101188960867072),(2,5,0,369108553029833856),(2,6,0,165979323128060928),(2,7,0,2412795463851682560),(2,8,0,20029438292528768),(2,9,0,368303925941344704),(2,10,0,319126670579911360),(2,11,0,183336211506905280),(2,12,0,148519483379904960),(2,13,0,220700360734742016)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num24: Check ctx24 sq24 p24 ts24:=by decide +kernel
lemma node24(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx24):False:=close w nn cap bad ctx24 sq24 g p24 ts24 num24
private def sq25:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p25:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(56,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(56,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(56,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(58,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(48,1),(50,1),(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(51,1),(54,1),(59,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(51,1),(54,1),(59,1)]⟩]
private def ts25:List QTerm:=[(0,2,21,7242328847475072212800),(0,8,21,3525122065619322504000),(0,12,21,848404127101888864000),(0,18,21,686407372849399875200),(0,21,27,44191933320999951520),(0,22,41,20968328897895595200),(0,20,43,31547007853428042400),(0,22,45,78623196306662017280),(0,1,47,77645638346805835695),(0,15,47,10399437262799790280),(0,17,47,40939720510543330880),(0,19,47,3518766484328053145),(0,1,48,84642294055405914800),(0,15,48,47977641728337954080),(0,41,50,12862990964035590960),(0,50,50,2713869400558632717600),(0,6,51,3842603959285045794400),(0,8,51,2255009014662750881600),(0,11,51,21655266538926517680),(0,50,51,3818598000988720048800),(0,9,52,4538690419989254800),(0,49,52,212101031775472216000),(0,21,54,688211654143971101600),(0,54,54,831954981023983222400),(0,1,55,36054795696988623335),(0,19,55,101351300513432549865),(0,52,56,86235117979795841200),(0,56,56,272773619406104108800),(0,36,57,15131540025701502960),(0,49,57,2314117763649796654800),(0,53,57,624897136425840702400),(0,7,58,3729201871940850715),(0,13,58,1467381592644121605),(0,22,58,7702102110358980354400),(0,52,58,4191040318805911588000),(0,5,59,4029294106057932080),(0,47,59,950643153194549192000),(0,55,59,601577801556811441200),(0,57,59,271607569142517643600),(0,59,59,616394961182291218400),(2,0,0,155396336728585293504),(2,1,0,512129008561146024000),(2,2,0,6898809438383667296),(2,3,0,69255133757664702400),(2,4,0,361865601504600192480),(2,5,0,428986348328710461440),(2,6,0,172375043115260288320),(2,7,0,68364154863366416992),(2,8,0,14892664425743477152),(2,9,0,215153938653165593760),(2,10,0,220600367157152699520),(2,11,0,71087070755700401856),(2,12,0,198068298715675709536),(2,13,0,184270679838908374944),(1,0,0,1193344599021072228800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num25: Check ctx25 sq25 p25 ts25:=by decide +kernel
lemma node25(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx25):False:=close w nn cap bad ctx25 sq25 g p25 ts25 num25
lemma node23(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx23):False:=by
 rcases guardSplit w ctx23 g 121 with h|h
 · exact node24 w nn cap bad h
 · exact node25 w nn cap bad h
lemma node21(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx21):False:=by
 rcases guardSplit w ctx21 g 617 with h|h
 · exact node22 w nn cap bad h
 · exact node23 w nn cap bad h
lemma node19(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx19):False:=by
 rcases guardSplit w ctx19 g 625 with h|h
 · exact node20 w nn cap bad h
 · exact node21 w nn cap bad h
lemma node13(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx13):False:=by
 rcases guardSplit w ctx13 g 155 with h|h
 · exact node14 w nn cap bad h
 · exact node19 w nn cap bad h
private def sq26:List LRow:=[]
private def p26:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(55,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(55,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(20,2),(21,2),(52,1),(53,1),(55,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(48,1),(51,1),(55,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(49,1),(52,1),(55,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(49,1),(52,1),(55,1)]⟩]
private def ts26:List QTerm:=[(0,2,21,14096348368236192572000),(0,6,21,99351231587056938238400),(0,8,21,99351231587056938238400),(0,10,21,21929059083738680361600),(0,16,21,15044378176164956420800),(0,18,21,55740278815002956020000),(0,22,41,395081756554733227040),(0,20,43,239546951237962327440),(0,22,45,172027341868801224960),(0,10,47,24764083970632123428400),(0,12,47,13177227342445409771600),(0,23,47,8788644980190955760),(0,1,48,493693968174183628080),(0,8,49,1625667191019225653600),(0,28,49,131847975315262941600),(0,35,49,247548577773163068480),(0,48,49,16190582422606411637000),(0,6,50,26072527652245966177200),(0,16,50,2143857450200663518800),(0,41,50,540614251397704856080),(0,16,51,34243146944218718708800),(0,18,51,24615608428608129183200),(0,34,51,40179366553538283360),(0,40,51,654289792361268420920),(0,6,52,43127219902872252567200),(0,22,52,29876266970655266993200),(0,29,52,145188467972751010080),(0,52,52,1721170226893430985200),(0,8,53,88442147411758968724400),(0,28,53,120996659412288251000),(0,52,53,9799475203249172615600),(0,53,53,8078304976355741630400),(0,41,54,97451980266571032800),(0,47,54,12525557654949979452000),(0,7,55,910390127973346792205),(0,9,55,699779920525478115675),(0,18,55,11007873617641999723200),(0,30,55,62302350258362685400),(0,47,55,17745201781163107963800),(0,48,55,56042657555859443061200),(2,0,0,171660815997306743264),(2,1,0,3386395839050363726576),(2,2,0,3828173730836823792400),(2,3,0,1098058555973474317568),(2,4,0,5587549627561514389552),(2,5,0,5306715599931922242064),(2,6,0,2155097695466670148016),(2,7,0,153055199882684604160),(2,8,0,4694256447700875630624),(2,9,0,459801022396347701792),(2,10,0,1874263667837078000528),(2,11,0,2828521152707797779296),(2,12,0,888104305270011828000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num26: Check ctx26 sq26 p26 ts26:=by decide +kernel
lemma node26(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx26):False:=close w nn cap bad ctx26 sq26 g p26 ts26 num26
lemma node12(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx12):False:=by
 rcases guardSplit w ctx12 g 358 with h|h
 · exact node13 w nn cap bad h
 · exact node26 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq28:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p28:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(48,1),(50,1),(54,1)]⟩]
private def ts28:List QTerm:=[(0,8,21,99146754364166924912000),(0,10,21,12953429081744260763200),(0,12,21,1127128163598814356800),(0,9,22,394611724450846534720),(0,20,32,32545697417806840320),(0,22,41,265817334195190317760),(0,22,45,693554246298163851200),(0,1,47,472573074820705508065),(0,17,47,261668318816403243475),(0,19,47,278556722489588979100),(0,24,47,28914896370230548400),(0,28,47,71289865680725230160),(0,1,48,978122598204409874775),(0,15,48,1162348815859908821920),(0,17,48,283691070901821151610),(0,19,48,333042067248133335695),(0,8,49,7924285649543949988000),(0,23,49,21864832506113259840),(0,27,49,59116643568503762720),(0,35,49,21715718401193168480),(0,49,49,7830729740515647591600),(0,1,50,613174171772897532680),(0,9,50,134916079117406808645),(0,15,50,148579448078931115795),(0,17,50,483493585458250904435),(0,19,50,37421331794594923965),(0,5,52,53804120654151269600),(0,6,52,11160103748101227772000),(0,25,52,21864832506113259840),(0,49,52,18156788074364800162400),(0,52,52,10326058333849152570800),(0,2,54,32527435718454970590400),(0,8,54,52328353371809733378400),(0,17,54,304259573644167143945),(0,19,54,251505818728155076615),(0,1,55,567588925955871623500),(0,3,55,210265541274910709225),(0,4,55,17390403143584254388000),(0,9,55,241099816074057251140),(0,15,55,51978569224648259645),(0,17,55,69272255450840780810),(0,26,55,30057287476385671280),(0,36,55,42843794859600342560),(2,0,0,3021278233717232244480),(2,1,0,5147463168628432277920),(2,2,0,609130706494500979424),(2,3,0,118108960487959681664),(2,4,0,646030437390729509216),(2,5,0,2931053393702482131680),(2,6,0,415977367534188566368),(2,7,0,222942657549035174976),(2,8,0,1007997942132076179552),(2,9,0,241941394135767583680),(2,10,0,3900871555491260292160),(1,0,0,77151941143698320364800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num28: Check ctx28 sq28 p28 ts28:=by decide +kernel
lemma node28(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx28):False:=close w nn cap bad ctx28 sq28 g p28 ts28 num28
private def sq30:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p30:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(48,1),(50,1),(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(49,1),(52,1),(56,1)]⟩]
private def ts30:List QTerm:=[(0,21,27,896069520171587040),(0,21,33,4725121102154452960),(0,22,41,2589687464157485120),(0,22,45,41034893507749909440),(0,1,47,31135422998916015565),(0,17,47,384781290925408525),(0,19,47,2049517670446999910),(0,1,48,5697112904466364435),(0,15,48,33829989588646597110),(0,17,48,3208746010382424285),(0,19,48,20177227517320859650),(0,7,49,1711635764034565880),(0,8,49,845895316468158094400),(0,24,49,967018828767979920),(0,49,49,153052093163518148000),(0,1,50,7242195654729793065),(0,6,50,318055319432170151200),(0,15,50,4974637188249929855),(0,50,50,244918881896476240400),(0,2,51,489837763792952480800),(0,10,51,212776845883191164800),(0,17,51,255945369301746560),(0,1,52,4405429741309678040),(0,6,52,331706570518560983200),(0,19,52,1035599904518547280),(0,49,52,603873008264031149600),(0,8,53,400362511890880430400),(0,52,53,73857169004711871200),(0,53,53,31960435731507538400),(0,6,54,204329073067083808000),(0,8,54,1189764369814518476800),(0,10,54,501262586060238712800),(0,19,54,14790717876427119080),(0,7,55,6158970604671466680),(0,17,55,5572401975655136520),(0,20,55,539643138695023747200),(0,22,55,2294184623035111553600),(0,52,55,902173429621079536400),(0,1,56,1951114296460745860),(0,4,56,494690214758604888000),(0,15,56,5000385590352427655),(0,17,56,20222339462762529145),(0,19,56,12625694150988814500),(0,43,56,989810384700364080),(2,0,0,71376324738601518144),(2,1,0,158226196472108410464),(2,2,0,34427622844509862144),(2,3,0,25883439027992507552),(2,4,0,47841911166992635136),(2,5,0,10106585081846196000),(2,6,0,103273823512525239104),(2,7,0,77946790790222458976),(2,8,0,97909582373223262528),(2,9,0,42792876968965504352),(1,0,0,1970870593494869337600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num30: Check ctx30 sq30 p30 ts30:=by decide +kernel
lemma node30(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx30):False:=close w nn cap bad ctx30 sq30 g p30 ts30 num30
private def sq31:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p31:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(53,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(54,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(56,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(48,1),(50,1),(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(48,1),(50,1),(54,1)]⟩]
private def ts31:List QTerm:=[(0,12,21,936033802908800),(0,6,22,3845735884200000),(0,21,23,33011405135040),(0,21,27,50622179066240),(0,21,35,39853136604480),(0,22,41,29361842006400),(0,22,45,75284945387680),(0,1,47,116678703209540),(0,17,47,15648644839890),(0,15,48,130457483368145),(0,17,48,42701758216440),(0,19,48,5145315581370),(0,7,49,12810897145025),(0,1,50,15924665294350),(0,6,50,4109681453568000),(0,19,50,7538315475995),(0,33,50,4905304303760),(0,41,50,2157104988800),(0,50,50,695436994945600),(0,8,51,2987069696685600),(0,1,52,15426611439910),(0,11,52,1462552817045),(0,19,52,15699375120140),(0,49,52,141636693861200),(0,7,53,13619525107670),(0,6,54,260773821726400),(0,8,54,1246072561630400),(0,12,54,2277891568495200),(0,17,54,23210973734355),(0,19,54,282467705270),(0,7,55,3233011490310),(0,19,55,2925105634090),(0,20,55,751290289176800),(0,22,55,10397209698672000),(0,52,55,2397707167938000),(0,5,56,99122012665),(0,47,56,3244133670478400),(0,48,56,362161685786800),(0,50,56,620506345999200),(0,53,56,3244133670478400),(0,54,56,3293108172196800),(2,0,0,24829470347136),(2,1,0,586149374159520),(2,2,0,7389740549280),(2,3,0,74600001178880),(2,4,0,92915272304224),(2,5,0,315409906814016),(2,6,0,140110983588128),(2,7,0,61065927876000),(2,8,0,334983490872480),(2,9,0,92915272304224),(2,10,0,397399648542176),(2,11,0,127679547357376),(1,0,0,1034563676899200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num31: Check ctx31 sq31 p31 ts31:=by decide +kernel
lemma node31(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx31):False:=close w nn cap bad ctx31 sq31 g p31 ts31 num31
lemma node29(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx29):False:=by
 rcases guardSplit w ctx29 g 632 with h|h
 · exact node30 w nn cap bad h
 · exact node31 w nn cap bad h
lemma node27(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx27):False:=by
 rcases guardSplit w ctx27 g 617 with h|h
 · exact node28 w nn cap bad h
 · exact node29 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq38:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p38:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(55,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(57,1)]⟩]
private def ts38:List QTerm:=[(0,3,22,506317497600600),(0,15,22,148559380618740),(0,20,32,1264213732051200),(0,21,32,969222674649600),(0,22,41,1264511481075040),(0,22,45,430552457683360),(0,1,47,747359868571120),(0,17,47,76001621601360),(0,1,48,255646066106340),(0,13,48,85224078219000),(0,15,48,1236622524830070),(0,13,49,490251884854200),(0,19,49,281229651593800),(0,3,50,53866271147500),(0,15,51,112632174554760),(0,28,51,115012095587200),(0,45,51,347876826281600),(0,4,52,60544193510153600),(0,15,52,21458967232025),(0,17,52,296400860848485),(0,28,52,137573763280800),(0,1,53,470552422758320),(0,4,53,8891564018886400),(0,15,53,231699781568275),(0,17,53,212792946691275),(0,19,53,915441083069940),(0,28,53,361873857895200),(0,1,54,3163609117760),(0,17,54,1841148663218760),(0,19,54,85224078219000),(0,50,54,4951926201656000),(0,3,55,1208323020196600),(0,15,55,327304253741850),(0,32,55,263658743288640),(0,36,55,522744430026560),(0,15,56,684380019469230),(0,7,57,253158748800300),(0,13,57,822248734595750),(0,14,57,56892752209440000),(0,33,57,68300531762400),(0,50,57,1979241425308000),(0,52,57,13069507511676000),(0,54,57,15172912439115200),(0,56,57,4323921585608800),(2,0,0,766794945244160),(2,1,0,9059210133254400),(2,2,0,251237843142176),(2,3,0,4851334347590624),(2,4,0,10751506965749760),(2,5,0,6164737254211200),(2,6,0,925777843737600),(1,0,0,73546799392640000),(1,1,0,149416602929888000),(1,2,0,7464000223456000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num38: Check ctx38 sq38 p38 ts38:=by decide +kernel
lemma node38(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx38):False:=close w nn cap bad ctx38 sq38 g p38 ts38 num38
private def sq40:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p40:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(55,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(57,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(58,1)]⟩]
private def ts40:List QTerm:=[(0,15,22,32859762129789782),(0,17,22,39863470544506016),(0,21,24,33155976657011488),(0,21,28,13272469388127200),(0,22,41,48490694630567616),(0,22,45,52573572098739136),(0,1,48,33215092254878554),(0,15,48,100118236764706525),(0,17,48,28791349936899522),(0,3,49,64574118098057248),(0,24,49,24611705428758560),(0,28,49,19361532172528928),(0,3,50,10615804315700894),(0,3,51,2059989812962604),(0,1,52,14372302373433865),(0,15,52,21703231584493662),(0,1,53,30026629035863619),(0,17,53,7372750450200886),(0,19,53,51897858151870272),(0,36,53,5897859717655776),(0,17,54,99717862785034524),(0,1,55,800228839212829),(0,15,55,5809906066298040),(0,1,56,33215092254878554),(0,15,56,14968647051606385),(0,17,56,5667262362226848),(0,1,57,7173310014139679),(0,9,57,30468667717122264),(0,19,57,13783444919650548),(0,49,57,698037287469707200),(0,51,57,2205351187144087680),(0,2,58,1205601230171279040),(0,6,58,1791039971658657280),(0,9,58,49123096506556190),(0,11,58,9819551842913634),(0,12,58,515273755122256000),(0,16,58,2326194576525876480),(0,18,58,515273755122256000),(0,25,58,16001878578880384),(0,29,58,7118402822392736),(2,0,0,544957374163840896),(2,1,0,329518137934835584),(2,2,0,266973142033381632),(2,3,0,119658779050273344),(2,4,0,251768789310836160),(2,5,0,490200161346315840),(2,6,0,15514934379051776),(2,7,0,69642669067708032),(2,8,0,69642669067708032),(1,0,0,13232107122864526080),(1,1,0,4172804099976874880)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num40: Check ctx40 sq40 p40 ts40:=by decide +kernel
lemma node40(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx40):False:=close w nn cap bad ctx40 sq40 g p40 ts40 num40
private def sq42:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0],getrow #[0,0,0,629,359,(-629),(-359),0,0,0],getrow #[353,(-46),(-1734),2186,(-1650),1821,(-1531),461,432,(-292)]]
private def p42:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(58,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(58,1)]⟩]
private def ts42:List QTerm:=[(0,21,24,2428313683670376365883121399616480),(0,21,28,48186335260140416110866789436094400),(0,21,32,733541551827884140707996837076000),(0,21,40,57942795558137360227162908555494560),(0,15,47,40438929583845174132053767224851540),(0,21,47,282143612827739598139747139900716800),(0,1,48,67534526296481749768960602013873055),(0,15,48,80977886652708742516741159180300660),(0,19,48,69314963143480601345969542412051435),(0,13,49,10249700303695489943728448751250540),(0,24,49,52877682905538409427261928154901120),(0,3,50,2669943207916699295352413835219290),(0,9,50,38344004526232324956464953997806680),(0,41,50,1736290474023476320369581646385920),(0,3,51,20738882667866706525993438448207910),(0,1,52,73625948128903769141133512063049945),(0,3,52,12387240150297764109169197259245055),(0,4,52,4423324278766868533535895142268064800),(0,6,52,76502097074221917404272908564140000),(0,10,52,2551519635216513626622863152555493600),(0,17,52,8445252708059808472813696060449310),(0,41,52,9587749565741203478781061762748080),(0,3,53,49306306906341071487126584317833090),(0,4,53,591060062596213299267937219760865600),(0,15,53,5180017195141148577614668066983355),(0,17,53,21721287276198145873585600443832355),(0,19,53,133987879640900124630176850714557210),(0,1,54,85312781625256615885307549555103290),(0,17,54,90059356201114509922180109302485095),(0,19,54,57055291204725977457469250903333275),(0,9,55,29125081542218320960422291289304190),(0,32,55,29410148383790055743867086980921440),(0,48,55,527114761754690203334006843719033600),(0,17,56,46039499535911585321202294247847410),(0,20,56,137020343544641854952312356622046400),(0,9,57,64763372410715738225708432011484130),(0,32,57,24287171369373605751818699512759200),(0,13,58,97657137296809832101886988643627380),(0,24,58,20980319799165672715679742191909120),(0,57,58,9300752025463214325514381759694931200),(0,13,59,62311109027350091521371847592976360),(0,41,59,17988454714061851910810930031327360),(2,0,0,575276943537386578090826168904565440),(2,1,0,29328659429103236215329357407029568),(2,2,0,371823121609250714909434922001320384),(2,3,0,956670286429767151646855793081287616),(2,4,0,744682884839211389096030151194629920),(2,5,0,166887456337540538298523055268534592),(2,6,0,78501325609439460393486342229046560),(2,7,0,306747411611896183597798533706198080),(2,8,0,34106825625173614503862497851355200),(2,9,0,207432886525940044109140257694424320),(1,0,0,2500903247200899089316763244569590400),(1,1,0,57556009658876879296444629033600),(1,2,0,2628964519640552303558528816000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num42: Check ctx42 sq42 p42 ts42:=by decide +kernel
lemma node42(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx42):False:=close w nn cap bad ctx42 sq42 g p42 ts42 num42
private def sq43:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p43:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(57,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(58,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(59,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(59,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(50,1),(51,1),(59,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(50,1),(51,1),(59,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(50,1),(51,1),(59,1)]⟩]
private def ts43:List QTerm:=[(0,22,27,213332498463106080),(0,21,28,518966047776342080),(0,22,41,3521041481651612480),(0,22,45,4667426782374299680),(0,1,47,2100177305588838436),(0,19,47,263418282257123810),(0,1,48,69753531000991353),(0,15,48,5870790898782038055),(0,19,48,2034585046448504490),(0,13,49,402673202791019370),(0,41,50,313709626473172560),(0,10,51,78722923299490713600),(0,1,52,736331925682224276),(0,9,52,1184829520822892060),(0,1,53,1245607698705820358),(0,9,53,211493981422154695),(0,15,53,2970462793526610840),(0,17,53,260657653606096140),(0,19,53,830569667580132415),(0,1,54,3955051162850686553),(0,15,54,929345761311895845),(0,17,54,2904505003965424770),(0,19,54,1186868974992615520),(0,32,55,1245358935267855200),(0,49,55,60076434516015117200),(0,1,56,4510240112724067996),(0,17,56,763171086445842510),(0,19,56,794324836264124630),(0,9,57,741508141897549840),(0,25,57,452510696847833360),(0,29,57,996600393287435520),(0,15,58,364323373953779430),(0,50,58,37227744046638763200),(0,55,58,46786791181432726800),(0,57,58,163812598408310184000),(0,2,59,14874215847952816800),(0,11,59,274978306122981840),(0,12,59,53652486102708304800),(0,14,59,163569537657856152000),(0,16,59,56579440424928199200),(0,44,59,2009692125945816480),(2,0,0,32206794893552403360),(2,1,0,18259224868389862656),(2,2,0,12464310002865864480),(2,3,0,36071629001729139168),(2,4,0,920395892093758560),(2,5,0,14270842669316908896),(2,6,0,6599539914660785952),(2,7,0,7365879594533529792),(2,8,0,6988536118355369472),(2,9,0,8149347786738693312),(2,10,0,5741840442172604256),(1,0,0,319192252720954776000),(1,1,0,327625196816620368000),(1,2,0,514772361542351275200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num43: Check ctx43 sq43 p43 ts43:=by decide +kernel
lemma node43(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx43):False:=close w nn cap bad ctx43 sq43 g p43 ts43 num43
lemma node41(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx41):False:=by
 rcases guardSplit w ctx41 g 157 with h|h
 · exact node42 w nn cap bad h
 · exact node43 w nn cap bad h
lemma node39(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx39):False:=by
 rcases guardSplit w ctx39 g 601 with h|h
 · exact node40 w nn cap bad h
 · exact node41 w nn cap bad h
lemma node37(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx37):False:=by
 rcases guardSplit w ctx37 g 625 with h|h
 · exact node38 w nn cap bad h
 · exact node39 w nn cap bad h
private def sq44:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p44:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(55,1)]⟩,⟨⟨1,1,102,0,0,103⟩,1,[(56,1)]⟩,⟨⟨1,1,101,1,0,103⟩,1,[(56,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(56,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(54,1),(55,1),(56,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(54,1),(55,1),(56,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(54,1),(55,1),(56,1)]⟩]
private def ts44:List QTerm:=[(0,6,20,193161652763558646907200),(0,9,20,8365478935883866722610),(0,11,20,5138063953803184677420),(0,15,22,8411466206445981556770),(0,20,32,14192458735729025321600),(0,21,32,19202114569549052046560),(0,22,37,8412354821339746289120),(0,22,41,8901949722141164532160),(0,22,45,58848716824000095374880),(0,3,47,42482341554075075125),(0,15,47,1789554651527906294860),(0,1,48,29254890485793902646255),(0,13,48,3785651398133310861300),(0,15,48,12465090560870913178105),(0,19,48,14594090151644019425700),(0,8,49,1083555131312830585058400),(0,10,49,2890506414966919561117600),(0,19,49,4482082999110109419600),(0,23,49,6594273832464632506960),(0,24,49,1031587792949837520240),(0,50,50,23082411075287709996400),(0,3,51,930516411369133134915),(0,13,51,12357771701661437617985),(0,15,51,11236552395459610064100),(0,17,51,5271195057618381236710),(0,1,52,6983226133913344053375),(0,34,52,14061138160773175391120),(0,1,53,18065665093543247256985),(0,3,53,7343224831283184275660),(0,19,53,26452022886345440773500),(0,32,53,1998547617916114734320),(0,8,54,765819141252488661262400),(0,48,55,1167527212131521554056000),(0,49,55,910658376771116027735200),(0,0,56,1538223607354350522806400),(0,7,56,16987274968058046492145),(0,16,56,352658697458114148176000),(0,52,56,88223454366350646373200),(0,53,56,1006419458454633947771600),(2,0,0,140350966266613167740544),(2,1,0,96222303975246474071904),(2,2,0,17376758570085097793376),(2,3,0,97359646948647467879040),(2,4,0,93402176970521724324480),(2,5,0,132417949433773393131456),(2,6,0,104542065608936409473440),(2,7,0,5186869097872799513888),(2,8,0,83094643156644349827968),(2,9,0,15316382825049773225248),(2,10,0,138590975109057964526528),(2,11,0,108718559795571497549728),(1,0,0,765819141252488661262400),(1,1,0,1110903981407752906011200),(1,2,0,4670108848526086216224000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num44: Check ctx44 sq44 p44 ts44:=by decide +kernel
lemma node44(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx44):False:=close w nn cap bad ctx44 sq44 g p44 ts44 num44
lemma node36(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx36):False:=by
 rcases guardSplit w ctx36 g 103 with h|h
 · exact node37 w nn cap bad h
 · exact node44 w nn cap bad h
private def sq45:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p45:List PItem:=[⟨⟨2,2,57,6,9,0⟩,1,[]⟩,⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(55,1)]⟩]
private def ts45:List QTerm:=[(0,3,20,7351550710109813760),(0,6,21,1076481886457429867200),(0,8,21,849373992008594078400),(0,12,21,475095790607451545600),(0,16,21,1707447649735797350400),(0,21,27,1563746107097162080),(0,20,32,21063646072245309440),(0,21,32,1874252372155904000),(0,20,41,3773504779781754880),(0,22,41,33934090486878842880),(0,1,47,17153257175909184300),(0,15,47,4036678907512414545),(0,17,47,4209780465101746385),(0,19,47,5229716809917065250),(0,15,48,31723908468407040515),(0,19,48,2636155634456927245),(0,22,48,493815524388320972800),(0,7,49,707059817090673920),(0,13,49,7081722564413326080),(0,3,50,12675470576889965440),(0,48,50,114741065362545817600),(0,49,50,90668984139223347200),(0,3,51,300746165636048000),(0,1,52,4040492697686294865),(0,15,52,1083373555908616495),(0,28,52,4434608641110405120),(0,41,52,3745134742924677120),(0,1,53,27335668018443221120),(0,3,53,5119407406747550080),(0,15,53,259485050044586880),(0,28,53,15416088606933299200),(0,1,54,1885778802199196625),(0,15,54,12592566013310750895),(0,17,54,21084171257185137920),(0,19,54,9263474595851375360),(0,49,54,59814070080692326400),(0,50,54,141759200043856486400),(0,13,55,14194243403052236800),(0,20,55,442226919464757145600),(0,22,55,3268589196816995225600),(0,51,55,597660607645789184000),(0,53,55,990647188670322585600),(0,55,55,561479229412741836800),(2,0,0,4258273020915671040),(2,1,0,89962715806891924448),(2,2,0,190040032415209980960),(2,3,0,9346538857804800000),(2,4,0,3329238192157683712),(2,5,0,17473836028274208768),(2,6,0,154114181955711209472),(2,7,0,97013277259540439040),(1,0,0,2245492541161057280000),(1,1,0,1906896816447267020800),(1,2,0,114700416285291110400),(1,3,0,31640336833922662400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num45: Check ctx45 sq45 p45 ts45:=by decide +kernel
lemma node45(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx45):False:=close w nn cap bad ctx45 sq45 g p45 ts45 num45
lemma node35(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx35):False:=by
 rcases guardSplit w ctx35 g 143 with h|h
 · exact node36 w nn cap bad h
 · exact node45 w nn cap bad h
private def sq46:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p46:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(54,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(54,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(54,1)]⟩]
private def ts46:List QTerm:=[(0,11,20,34813408898116437296290),(0,16,21,7390310447784664276398400),(0,19,21,6816924658913114374050),(0,3,22,78633211942464998945880),(0,13,22,65819150483104345804070),(0,17,22,9872911088107177762690),(0,21,23,39596648237430393278560),(0,21,24,74751177076975409584320),(0,20,36,21092513121341508419200),(0,21,41,30308933667804414739040),(0,22,41,124697072793723544364320),(0,21,45,44442243409170994845280),(0,22,45,181777708402199954202400),(0,15,47,24328344302181571892495),(0,41,47,12284182766991422369920),(0,1,48,25289254256516036242365),(0,15,48,126594434485357462580755),(0,17,48,56608591002576610721985),(0,3,49,307256696301185887077670),(0,10,49,4747849404538234447580800),(0,13,49,23813735178738545219050),(0,24,49,24568365533982844739840),(0,37,49,22688631985955850315200),(0,41,50,21296214110750346309360),(0,45,50,3272151423232498430480),(0,3,51,1797332497960083819850),(0,17,51,78014407599892775659190),(0,3,52,6606204181832689213135),(0,13,52,44383511389454149440690),(0,24,52,12284182766991422369920),(0,34,52,30266029511155153172960),(0,3,53,94078233055041514427210),(0,4,53,8689305145249510854576000),(0,17,53,112318592918811426546005),(0,20,53,1558540362620681252514400),(0,36,53,12171054547031082247280),(0,38,53,32182783797041844226480),(0,16,54,8873462241817238234480800),(0,47,54,6435412363178325584278800),(0,48,54,846684329194843696654400),(0,51,54,1475594407692975278959200),(0,53,54,4165214352557129669237600),(2,0,0,288083067528292157549888),(2,1,0,969880890045351947015040),(2,2,0,1075467968485610482325760),(2,3,0,700615288005291564791392),(2,4,0,93359789029134810011392),(2,5,0,838737218184213096566048),(2,6,0,16654694923756885241920),(2,7,0,342229969585723929375680),(1,0,0,25737774220936026485033600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num46: Check ctx46 sq46 p46 ts46:=by decide +kernel
lemma node46(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx46):False:=close w nn cap bad ctx46 sq46 g p46 ts46 num46
lemma node34(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx34):False:=by
 rcases guardSplit w ctx34 g 358 with h|h
 · exact node35 w nn cap bad h
 · exact node46 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq51:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p51:List PItem:=[⟨⟨2,2,600,0,5,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,120,9,0,632⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(51,1),(52,1),(53,1)]⟩]
private def ts51:List QTerm:=[(0,2,20,32999772009160370585600),(0,6,20,3023163835622797706035200),(0,13,21,20150126414001567006720),(0,20,25,7187417330903512596480),(0,21,41,12494292295763366625280),(0,22,41,23657537461808815647520),(0,20,43,7853616973036778864640),(0,20,45,35820086402632744960),(0,21,45,13257974909935534981120),(0,22,45,14191206908026190386400),(0,1,48,12424458291768772463515),(0,15,48,31368423187750288965120),(0,17,48,2178556113127595097600),(0,19,48,13430324507836223699045),(0,3,49,18237700136125338275840),(0,13,49,9568603817161310760960),(0,28,49,2846668031279461990400),(0,13,50,6880791416955117240320),(0,45,50,4704100176399735685120),(0,21,51,699304532440413881958400),(0,4,52,1333715608188532076184000),(0,15,52,3493766578327830305280),(0,30,52,5755950011594126002800),(0,41,52,2488154272599842201600),(0,45,52,7385230084436519280640),(0,22,53,913750450683305410330400),(0,27,53,117816143135949660160),(0,48,53,850865005970860020211600),(0,53,54,1349766826911005845504000),(0,9,55,5202169786385259351040),(0,11,55,2113503754216242114560),(0,15,55,887110753079599490560),(0,17,55,19607070434132291182080),(0,9,56,10860192716980661043200),(0,11,56,7336531695950012497920),(0,21,56,332069092095835030323200),(0,49,56,77212607062654341120000),(0,53,56,136289528578088588492800),(0,11,57,3923228626696206909440),(0,32,57,13729643516212799651840),(0,36,57,6146457831527275806720),(0,44,57,1087653810374189711360),(0,49,57,600562880094560568934400),(0,51,57,307621373257735720140800),(2,0,0,17420997760295139704832),(2,1,0,217752174480948942340096),(2,2,0,110383776611309520814080),(2,3,0,40199568019014687621120),(2,4,0,17080170851259434369024),(2,5,0,47159774500331515445248),(2,6,0,11252997634332983132160),(2,7,0,102313976134087223312384),(2,8,0,7172964985845934129152),(1,0,0,2190903333476862458265600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num51: Check ctx51 sq51 p51 ts51:=by decide +kernel
lemma node51(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx51):False:=close w nn cap bad ctx51 sq51 g p51 ts51 num51
private def sq52:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p52:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(56,1)]⟩]
private def ts52:List QTerm:=[(0,4,20,8244470629237148800),(0,6,20,5335247027254585600),(0,12,20,11848569670200518400),(0,13,21,427023772121862720),(0,20,25,162937272721598400),(0,20,32,122922792289324160),(0,21,33,272320797205383360),(0,22,41,337788833605518080),(0,1,48,218816785089436950),(0,15,48,438622447622736285),(0,17,48,13468839454748095),(0,19,48,84224728184259310),(0,3,49,80944307516373610),(0,13,49,165107348177755990),(0,13,50,173226211172894400),(0,41,50,4280754095523200),(0,45,50,111862836302957920),(0,0,52,2109832250793505600),(0,2,52,17576467461623168000),(0,4,52,34230134278623630400),(0,7,52,39279312590275360),(0,10,52,4048532369620616000),(0,13,52,176353579775609760),(0,45,52,30262908968010720),(0,22,53,12327667760193731200),(0,49,53,13690672577621958000),(0,53,53,724942481040967200),(0,21,54,2273401853785217600),(0,1,55,45766356367885250),(0,11,55,124061683221302410),(0,15,55,70980034962082960),(0,17,55,420460988986209700),(0,9,56,47699269114601955),(0,11,56,5718291978318240),(0,15,56,26893030732961245),(0,32,56,161684529609025040),(0,36,56,77010829903177200),(0,13,57,557701310850285920),(0,20,57,10433063681733352800),(0,22,57,2929582467715904000),(0,51,57,21240194955382786400),(0,56,57,9392646325052322800),(2,0,0,2832345358315333696),(2,1,0,530877955046891968),(2,2,0,295261986832955520),(2,3,0,124281303224633280),(2,4,0,1550108688587899136),(2,5,0,476244374799023328),(2,6,0,1313033477718991808),(2,7,0,303004279204992608),(2,8,0,1712148929141007104),(2,9,0,766431315970179392),(1,0,0,25882438397918937600),(1,1,0,26951913018962979200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num52: Check ctx52 sq52 p52 ts52:=by decide +kernel
lemma node52(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx52):False:=close w nn cap bad ctx52 sq52 g p52 ts52 num52
lemma node50(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx50):False:=by
 rcases guardSplit w ctx50 g 617 with h|h
 · exact node51 w nn cap bad h
 · exact node52 w nn cap bad h
private def sq53:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p53:List PItem:=[⟨⟨2,0,27,2,7,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(56,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(56,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(48,1),(53,1),(56,1)]⟩]
private def ts53:List QTerm:=[(0,4,20,183425295865277363240000),(0,6,20,100627196231129586537600),(0,6,21,227013302618746607904000),(0,8,21,175022126724925067094400),(0,21,25,805156961811983961280),(0,21,26,245090184021305128800),(0,20,32,562308762905233976000),(0,21,32,305013708193368670240),(0,21,34,407477090407921835680),(0,20,41,64786276771081660960),(0,21,41,86277191459785566400),(0,22,41,3368207419302748158880),(0,20,45,233731646295472343840),(0,22,45,1743866481262923533440),(0,1,47,1370593371164276182160),(0,13,47,8273019622561786250),(0,19,47,496318755773983510310),(0,15,48,3049329651187738683900),(0,17,48,95222444064327110580),(0,22,48,106830145332429462563200),(0,7,49,1472704696476967398770),(0,13,49,309725946804075794995),(0,19,49,201144523356839515035),(0,3,51,11376548477489072755),(0,4,51,1072134626207903643200),(0,6,51,1118345481346265360800),(0,15,51,160322820625055807005),(0,0,52,29940865084566740140000),(0,4,52,269977399207049163020000),(0,13,52,140079771909092660400),(0,52,52,25156799057782396634400),(0,5,53,893571834426028180320),(0,22,53,132671858670464750444000),(0,49,53,46041037767217769933600),(0,1,54,161493506494564431965),(0,13,54,350626960381274319955),(0,53,54,53630265406835289523200),(0,1,55,976697228204511002870),(0,17,55,1044967635933844467370),(0,22,55,80143118402214060484000),(0,53,55,99418867450230522133200),(0,13,56,385650984347487371200),(0,50,56,73254383290174502151600),(0,55,56,50905929933868332998400),(2,0,0,115695295304246211360),(2,1,0,20519585318828568694912),(2,2,0,3276800740183652277120),(2,3,0,2409070363791643632992),(2,4,0,275060487266868470560),(2,5,0,5244853387125828248320),(2,6,0,16149080081965900153696),(2,7,0,2097941354850331299328),(2,8,0,10464694453732501378112),(2,9,0,896510540218193026560),(1,0,0,99112302977304254398400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num53: Check ctx53 sq53 p53 ts53:=by decide +kernel
lemma node53(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx53):False:=close w nn cap bad ctx53 sq53 g p53 ts53 num53
lemma node49(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx49):False:=by
 rcases guardSplit w ctx49 g 143 with h|h
 · exact node50 w nn cap bad h
 · exact node53 w nn cap bad h
private def sq54:List LRow:=[]
private def p54:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(55,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(55,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(55,1)]⟩,⟨⟨1,1,102,8,0,358⟩,1,[(55,1)]⟩,⟨⟨0,0,157,1,0,0⟩,2,[(22,2),(48,1),(52,1),(53,1),(55,1)]⟩]
private def ts54:List QTerm:=[(0,6,20,11579710568621052834368800),(0,12,20,2056189413512664086464800),(0,14,20,1728009955580768594386800),(0,1,21,8573664210463716749240),(0,13,22,63871516730104120402480),(0,20,23,100584802903683129658920),(0,21,23,41336626981186650896920),(0,21,24,52765747238806180689860),(0,21,32,109177278034398122684420),(0,21,41,52765747238806180689860),(0,22,41,33059795721202221704480),(0,22,45,293895298284115436145480),(0,33,47,2267157151206799619480),(0,15,48,79538192634927721441175),(0,17,48,31567988635305328447085),(0,22,48,5756089848097676355723600),(0,7,49,6320607433151783878520),(0,24,49,14328256218387246895560),(0,28,49,41294972093806265808680),(0,13,50,74259522395936969787200),(0,10,51,1038685120115940347638800),(0,4,52,5989802058432062269218200),(0,15,52,664829367093840445880),(0,30,52,11320209660155917990590),(0,52,52,2721571018389642941690375),(0,22,53,6252249172970733938209000),(0,45,53,3839090961804273607720),(0,47,53,635665496515785168700500),(0,48,53,3937550937889938604603500),(0,51,53,6498596692430469638905600),(0,41,54,30472922549002770616760),(0,53,54,9723588337999358121773700),(0,54,54,1816096612975804352573375),(0,16,55,7986433535882034798988000),(0,47,55,1008224083064078198408700),(0,48,55,2725985913557486359225800),(0,51,55,2870093565860858232145000),(0,52,55,881913541705855541758400),(2,0,0,34416478460297641814082),(2,1,0,829431615696635398060864),(2,2,0,854330963527458733716744),(2,3,0,493720936751464779841384),(2,4,0,352640459882418208696984),(2,5,0,29177091309712479418672),(2,6,0,202417120062708577268704),(2,7,0,182051731006707186937648),(2,8,0,148741560715560746476784),(2,9,0,219217337435091055700968),(2,10,0,18528122975910240992184),(2,11,0,137665913841190567256328)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num54: Check ctx54 sq54 p54 ts54:=by decide +kernel
lemma node54(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx54):False:=close w nn cap bad ctx54 sq54 g p54 ts54 num54
lemma node48(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx48):False:=by
 rcases guardSplit w ctx48 g 358 with h|h
 · exact node49 w nn cap bad h
 · exact node54 w nn cap bad h
private def sq55:List LRow:=[]
private def p55:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(51,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(51,1),(52,1),(53,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(21,2),(52,1),(53,1),(54,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(21,2),(49,1),(52,1),(54,1)]⟩]
private def ts55:List QTerm:=[(0,0,20,345901482374421523200),(0,10,21,87240750195592863200),(0,12,21,354418991163848820000),(0,21,23,1789998894986214800),(0,21,24,3500290529038877920),(0,21,25,654170738116815360),(0,20,35,1109850332100859360),(0,20,36,475260837134967360),(0,20,37,475260837134967360),(0,21,41,1406201268253978720),(0,22,41,1431930223054339840),(0,22,45,7765893944594336800),(0,1,47,1872129173911747760),(0,22,47,102429092826785092000),(0,41,47,719959261334041920),(0,1,48,1387009257600018275),(0,15,48,1150293063456308205),(0,22,48,123767492454736244000),(0,3,49,2968374405937286410),(0,7,49,303110817250642070),(0,24,49,464708046807185440),(0,28,49,719959261334041920),(0,13,50,4815917996449019920),(0,10,51,12321833314542494400),(0,1,52,598672376862363800),(0,15,52,711675138641241720),(0,24,52,719959261334041920),(0,30,52,513745162746083280),(0,52,52,54965978278908205000),(0,5,53,3935655931606916560),(0,22,53,126605595958931188800),(0,45,53,719959261334041920),(0,48,53,195735340605225437600),(0,51,53,29471540475878736400),(0,0,54,441837324992737186400),(0,22,54,49117672298602438800),(0,44,54,719959261334041920),(0,47,54,35520393788450246000),(0,48,54,143899688688019761400),(0,51,54,49760354163685456000),(0,52,54,40052441441977776000),(2,0,0,157442624991290608),(2,1,0,10041717482631076416),(2,2,0,17549012468399688928),(2,3,0,27716982430712185184),(2,4,0,27235847871021334656),(2,5,0,15976443976352239488),(2,6,0,4490420087304635328),(2,7,0,6101460886103881024),(2,8,0,7411599616542827840),(2,9,0,5471690386138718592)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num55: Check ctx55 sq55 p55 ts55:=by decide +kernel
lemma node55(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx55):False:=close w nn cap bad ctx55 sq55 g p55 ts55 num55
lemma node47(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx47):False:=by
 rcases guardSplit w ctx47 g 103 with h|h
 · exact node48 w nn cap bad h
 · exact node55 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq63:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p63:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(50,1),(52,1),(53,1)]⟩]
private def ts63:List QTerm:=[(0,21,23,125887157471725488432800),(0,21,32,217647482036175496236800),(0,22,41,2533960254543848648999520),(0,20,44,156700384554596830818400),(0,22,45,1091052241903894241647680),(0,19,47,159136617746450232216850),(0,1,48,1009495657832333463578740),(0,15,48,1795129024418405492249335),(0,17,48,195937642648494177201875),(0,22,48,26044510443764728114217600),(0,3,49,1417090994805229322017230),(0,24,49,205653813833070437762640),(0,28,49,271049027099272863444800),(0,44,49,115388322821728897998320),(0,13,50,539011419940370376996000),(0,5,52,1816316208386540279855200),(0,47,52,12144614080096572180080800),(0,52,52,7781900085502478044002000),(0,1,53,168705076326524530433550),(0,4,53,68624329152813171606264800),(0,12,53,11056879469753798415766400),(0,40,53,57351257515116652025920),(0,1,54,1575393799805131935756260),(0,15,54,167128578966179007072540),(0,52,54,6471187660888652893072000),(0,17,55,2143948555088412414110210),(0,50,55,36421384502997368184389200),(0,52,55,24618241017551709685613200),(0,9,56,61701287384915649969735),(0,19,56,198093606867360770955465),(0,21,56,24758742514273202922905600),(0,9,57,511601063888928412336590),(0,22,57,5397118777455748817340000),(0,48,58,40384400230042323853738000),(0,2,59,22413003574167036624134400),(0,4,59,20790143443119427477272800),(0,6,59,86667172681688153086615200),(0,10,59,13756937011167492244616800),(0,12,59,45552924328882486859455200),(0,14,59,59737119228730974550942400),(0,16,59,44116172967822130978204000),(0,25,59,69662501058297013814480),(2,0,0,13775047486501422984459360),(2,1,0,9346843695403027389948480),(2,2,0,4487252422167097271736608),(2,3,0,4893669799686589264557184),(2,4,0,1661351349639069095744320),(2,5,0,772325521513991496061312),(2,6,0,42153048309302059105376),(2,7,0,1671327734114427962351840),(2,8,0,10768635560484381328199040),(2,9,0,2132861370052006537229760),(2,10,0,1821107496949274832119520),(1,0,0,19744411963173007990315200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num63: Check ctx63 sq63 p63 ts63:=by decide +kernel
lemma node63(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx63):False:=close w nn cap bad ctx63 sq63 g p63 ts63 num63
private def sq64:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p64:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(59,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(59,1)]⟩]
private def ts64:List QTerm:=[(0,3,20,871615474849882400),(0,21,24,1033485243994240800),(0,20,36,486418836438636800),(0,22,41,23019546816007600),(0,22,45,1902468713397638800),(0,1,48,218962369499828140),(0,7,48,172417179757699050),(0,15,48,2306066713199028520),(0,17,48,442539310652738020),(0,19,48,370263945472863470),(0,28,49,846796846735878000),(0,3,50,544116752083659200),(0,48,51,2186856947520722000),(0,21,52,36888177667449563600),(0,47,52,5992240763080056800),(0,52,52,25604713264195788000),(0,4,53,165106859186645620000),(0,6,53,94493597795215090400),(0,9,53,1312694313973097110),(0,12,53,59682400615902688000),(0,20,53,9447925068551494800),(0,1,54,435916544922183715),(0,15,54,285247687880575485),(0,21,54,2282066291965543200),(0,52,54,24624836616792865600),(0,1,55,185776987880822200),(0,17,55,1029140871117596415),(0,19,55,582380790096197675),(0,52,55,5681006852495878200),(0,3,56,138322769782810350),(0,9,56,1511456680702847650),(0,21,56,17940720055760600000),(0,9,57,1618849392473919500),(0,11,57,145458667206289010),(0,22,57,104616476118503804000),(0,49,57,38250895511910137200),(0,50,57,11401679125263606000),(0,7,59,118620703468140010),(0,17,59,285234938146884500),(0,57,59,6184982544149059200),(2,0,0,11241835465452268320),(2,1,0,5274111927013142400),(2,2,0,399769530487886400),(2,3,0,3726757133924248336),(2,4,0,1473926750517135200),(2,5,0,6876265887100074480),(2,6,0,814077845789323600),(2,7,0,1225095336164040944),(2,8,0,9501528158657860320),(2,9,0,1705169828557820704),(2,10,0,274565512024968896),(1,0,0,174117360666770944000),(1,1,0,178813437353668480000),(1,2,0,130735339804471824000),(1,3,0,5218811095715214400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num64: Check ctx64 sq64 p64 ts64:=by decide +kernel
lemma node64(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx64):False:=close w nn cap bad ctx64 sq64 g p64 ts64 num64
lemma node62(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx62):False:=by
 rcases guardSplit w ctx62 g 601 with h|h
 · exact node63 w nn cap bad h
 · exact node64 w nn cap bad h
private def sq65:List LRow:=[]
private def p65:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(58,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(58,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(58,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(58,1)]⟩]
private def ts65:List QTerm:=[(0,21,23,577871229605600),(0,22,29,114543485517120),(0,22,41,17517719711846400),(0,22,45,5632980211968480),(0,1,47,11704972502148970),(0,19,47,51726148268275),(0,20,47,69358620961473600),(0,15,48,13401736934610675),(0,7,49,171606002318435),(0,24,49,171809757230400),(0,50,50,17296222309802400),(0,5,52,11780407767483120),(0,14,52,77634804684397600),(0,52,52,4138091861462000),(0,1,53,1631141675975075),(0,4,53,507352111313391200),(0,1,54,11066707714005605),(0,19,54,2516253429000475),(0,20,54,8276183722924000),(0,22,54,11855406747739200),(0,1,55,488645388834965),(0,15,55,751260178059070),(0,17,55,1252399868039370),(0,50,55,179865960148773600),(0,49,56,61082437238549600),(0,6,57,122164874477099200),(0,9,57,171606002318435),(0,25,57,171809757230400),(0,50,57,21434314171264400),(0,8,58,744933359184770400),(0,10,58,212058676195327200),(0,12,58,334223550672426400),(0,14,58,102025436636224800),(2,0,0,67439786584580608),(2,1,0,1390919368539072),(2,2,0,1714745133701152),(2,3,0,1283976093692224),(2,4,0,2254228274714304),(2,5,0,3063135744378592),(2,6,0,2443297489541984),(2,7,0,4847330059331008),(2,8,0,65517000536699168),(2,9,0,20655748826508192),(2,10,0,50765472738271808),(2,11,0,17565017203045696),(2,12,0,29797334367390816),(2,13,0,3403121167835296)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num65: Check ctx65 sq65 p65 ts65:=by decide +kernel
lemma node65(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx65):False:=close w nn cap bad ctx65 sq65 g p65 ts65 num65
lemma node61(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx61):False:=by
 rcases guardSplit w ctx61 g 157 with h|h
 · exact node62 w nn cap bad h
 · exact node65 w nn cap bad h
private def sq66:List LRow:=[]
private def p66:List PItem:=[⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(52,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(56,1)]⟩]
private def ts66:List QTerm:=[(0,4,20,11593841017365685475556800),(0,12,20,4185655118038098982321600),(0,20,24,81470167670555462164480),(0,21,28,63929506063146374062080),(0,20,32,95400855778161633648640),(0,21,32,256667109334872082268160),(0,20,36,1139621522643365843680),(0,21,36,42389991151061232517120),(0,20,43,144960625436191911936000),(0,22,45,277957239504132443340800),(0,24,47,30510183564412071280640),(0,28,47,5778897648047217397760),(0,1,48,21435168357260815057920),(0,13,48,34517874015406439115520),(0,15,48,148700671321988901125120),(0,17,48,163293187067519903458560),(0,7,49,89939116287125045090560),(0,13,49,53994260906919919161600),(0,28,49,95099952535805149429760),(0,9,51,60148446275081052876800),(0,41,51,226321455540203417743360),(0,45,51,70242689027783677194240),(0,5,52,121390110656537667522560),(0,47,52,2302049859582451745280000),(0,48,52,3584282725107868327526400),(0,51,52,11789329423796311283814400),(0,52,52,9439606382479890009600000),(0,1,53,66706484015249563261440),(0,2,53,6230798752649939604070400),(0,6,53,9406028781406632275353600),(0,17,53,115333460277144151429120),(0,50,53,1736797750489201612083200),(0,13,54,68911514972424252024320),(0,1,55,141363445487586164156160),(0,13,55,107988521813839838323200),(0,15,55,75744972696683234080565),(0,17,55,390709696455132341964235),(0,19,55,18802018925351505461760),(0,3,56,43851654018522720256000),(0,47,56,9263142346484657687859200),(0,48,56,2861244921925361886924800),(0,7,57,352447174856488210327040),(0,28,57,195174198289916367831040),(0,44,57,45468851290037826662400),(2,0,0,13155496205556816076800),(2,1,0,1488502143832330962075648),(2,2,0,423550020721928797913088),(2,3,0,1348817882716234970603520),(2,4,0,988564894350012635086848),(2,5,0,297417400028722411020288),(2,6,0,1300233275676258349522944),(2,7,0,1513855129173632242532352),(2,8,0,1027479436581255357407232)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num66: Check ctx66 sq66 p66 ts66:=by decide +kernel
lemma node66(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx66):False:=close w nn cap bad ctx66 sq66 g p66 ts66 num66
lemma node60(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx60):False:=by
 rcases guardSplit w ctx60 g 327 with h|h
 · exact node61 w nn cap bad h
 · exact node66 w nn cap bad h
private def sq67:List LRow:=[]
private def p67:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(56,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(56,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(50,1),(52,1),(53,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(50,1),(52,1),(53,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(50,1),(52,1),(53,1)]⟩]
private def ts67:List QTerm:=[(0,20,23,602535839278383807609600),(0,21,23,3146406281571589226827520),(0,21,24,320796148201398916367360),(0,20,25,307627465702937421224480),(0,21,32,728616998410878739446080),(0,20,41,3143802867167779006400),(0,22,41,18717046529959377675877760),(0,22,45,4119625329606788775094400),(0,1,47,10234424745570825805000585),(0,13,47,269050182106008633497415),(0,20,47,129709033219477202530324000),(0,41,47,136168023366795578327280),(0,15,48,16677216583121028445479875),(0,17,48,5017183724709638098365),(0,22,48,897105276600133473951277600),(0,7,49,1821542496027196848615200),(0,45,50,634212921291305494064640),(0,48,50,36641432313745585238511600),(0,5,52,12805420099702720247198400),(0,8,52,25076610692726509870301600),(0,23,52,368338453645459127787120),(0,49,52,64194335031973608720033600),(0,50,52,52464623846567345842476000),(0,52,52,15237817039566448527449600),(0,1,53,1090527201514296947075680),(0,4,53,105519419513428080710234400),(0,15,53,1504102955907423520997760),(0,32,53,485346938903604089809520),(0,40,53,423535819192514019865360),(0,1,54,13179375864719526161328880),(0,20,54,149080523604427494126563200),(0,33,54,599033316293313908690240),(0,50,54,68450137721719371949850000),(0,52,54,61650724681000662006970400),(0,1,55,1908474940158507875783600),(0,15,55,1794195712294319341619760),(0,22,55,48959147588260063720637600),(0,50,55,189481263745446558152010000),(0,2,56,1045518781944900734952647200),(0,10,56,151133138942489193948264800),(0,33,56,476181782486451516482800),(2,0,0,66835045716232644104186880),(2,1,0,9731406898697485793386560),(2,2,0,7545555903464849575048320),(2,3,0,10661089539585329557168576),(2,4,0,69119472370739104700483744),(2,5,0,10338482897821802897269536),(2,6,0,22198209690871750686990624),(2,7,0,34131913783186181981097696),(2,8,0,30272881497934427412498656),(2,9,0,3256966768462022672295360),(2,10,0,37677274537938381397791808)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num67: Check ctx67 sq67 p67 ts67:=by decide +kernel
lemma node67(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx67):False:=close w nn cap bad ctx67 sq67 g p67 ts67 num67
lemma node59(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx59):False:=by
 rcases guardSplit w ctx59 g 143 with h|h
 · exact node60 w nn cap bad h
 · exact node67 w nn cap bad h
private def sq68:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p68:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(55,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(50,1),(52,1),(53,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(48,1),(50,1),(55,1)]⟩]
private def ts68:List QTerm:=[(0,1,21,758093791560868560797610),(0,19,21,347356560636286400061360),(0,20,22,26659425476477480759190400),(0,21,24,359340698521665151736480),(0,21,41,66963548710165357991040),(0,22,41,2416654605343194730486880),(0,22,45,976816584551979375314400),(0,25,47,3038818103097441566400),(0,33,47,7869016570665932642400),(0,41,47,205408503879069738010560),(0,15,48,909542271292460809813590),(0,17,48,239378099323660891982250),(0,37,48,28651575887514187919520),(0,3,49,2095836543549727758641010),(0,13,49,324992145067184420771950),(0,24,49,416894643964334359153920),(0,45,50,143217048118284320609120),(0,48,50,12061466277825106714536800),(0,5,52,1343468443319714634960595),(0,14,52,7266579217493290714496800),(0,52,52,2208008710029034524652400),(0,1,53,283393739620385181683420),(0,4,53,142552151565996108187728000),(0,8,53,23305176269819013613255200),(0,17,53,440448521714231697546055),(0,40,53,4830198467568491076000),(0,50,53,9394588713377065537664400),(0,1,54,9167356197800375412415),(0,3,54,50616281621717485545620),(0,10,54,18227555710489941563072000),(0,13,54,122605224911680554837600),(0,21,54,5287784821615998590648000),(0,24,54,173334031970631622102160),(0,41,54,319522606876381518974880),(0,54,54,13039518011752712451268000),(0,9,55,173598932700578002536355),(0,16,55,88030745523633563482752800),(0,47,55,47706402324552961033033600),(0,48,55,21245959364827998855123200),(0,51,55,2369702371665058282360400),(2,0,0,3077627327322752580225152),(2,1,0,7241863384483419000723648),(2,2,0,8488051771232300223384960),(2,3,0,5301579995598446328258112),(2,4,0,1352313760554459552784512),(2,5,0,43724663189289698208640),(2,6,0,968916559146281076707808),(2,7,0,615283087918189488077088),(2,8,0,2649118826502531085451264),(2,9,0,6695334145694214292249536),(2,10,0,2079949728429980292940480),(2,11,0,2079949728429980292940480),(1,0,0,103997486421499014647024000),(1,1,0,3865648177194416721504000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num68: Check ctx68 sq68 p68 ts68:=by decide +kernel
lemma node68(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx68):False:=close w nn cap bad ctx68 sq68 g p68 ts68 num68
lemma node58(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx58):False:=by
 rcases guardSplit w ctx58 g 358 with h|h
 · exact node59 w nn cap bad h
 · exact node68 w nn cap bad h
private def sq69:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p69:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(54,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(54,1)]⟩]
private def ts69:List QTerm:=[(0,0,20,99265589513817441305600),(0,14,20,400591344003069878400),(0,1,21,732147400839704545600),(0,21,23,147101285574411674880),(0,21,24,6312399571535047360),(0,21,32,96047614556585408320),(0,20,37,54770891357474695040),(0,21,41,6312399571535047360),(0,22,41,822294337668509654080),(0,20,45,34943217685366256640),(0,22,45,508431136211744099200),(0,1,47,366289182381630008480),(0,41,47,27901971654938112800),(0,47,47,2124427320258355354000),(0,1,48,348914579731751122060),(0,15,48,523876058302290837620),(0,22,48,27324863261500114347200),(0,3,49,273204022331621674225),(0,13,49,16560529843526086095),(0,24,49,73264999181454649280),(0,28,49,17482161813787832960),(0,3,50,16560529843526086095),(0,9,50,46232941843513123530),(0,13,50,512791859915701577255),(0,45,50,16870939652180963680),(0,5,52,571522297940137588960),(0,10,52,1554253182189541512000),(0,20,52,4119579311407158819200),(0,22,52,2255939766247794889600),(0,35,52,23108703441688372800),(0,37,52,1744109900898179040),(0,47,52,5259615521824008616000),(0,52,52,2774102413681527286000),(0,1,53,198208483741573552640),(0,4,53,40636701227934185992000),(0,40,53,17471608842683128320),(0,0,54,44276759353775571344000),(0,7,54,20747535500686214880),(0,22,54,2591441141543176164800),(0,48,54,2883902948148123591200),(0,51,54,16063955176683476060800),(0,53,54,2684609808401535592800),(2,0,0,1563713032493126353984),(2,1,0,3705098752829367565760),(2,2,0,3924933790401132264960),(2,3,0,2618635280133980887040),(2,4,0,2053124631135221617280),(2,5,0,132784227204391775232),(2,6,0,212054984577529657280),(2,7,0,1234876030246312261696),(2,8,0,308434696613749299008),(1,0,0,5299369549928347550400),(1,1,0,2643699070128162902400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num69: Check ctx69 sq69 p69 ts69:=by decide +kernel
lemma node69(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx69):False:=close w nn cap bad ctx69 sq69 g p69 ts69 num69
lemma node57(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx57):False:=by
 rcases guardSplit w ctx57 g 103 with h|h
 · exact node58 w nn cap bad h
 · exact node69 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq72:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p72:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(54,1)]⟩]
private def ts72:List QTerm:=[(0,0,20,5494259277720169178554656000),(0,4,20,3287192986421962993900968000),(0,7,20,136496742853484364783200),(0,9,22,11693269446328048448333760),(0,20,24,3203696831141955534286400),(0,21,33,1206316959158464763867680),(0,20,36,12145592903595424837896640),(0,20,44,9259322233797057603053760),(0,22,45,8921024504358142581748000),(0,1,48,52959785600962878872482965),(0,9,48,15164192741803629448925975),(0,11,48,4745585868193447332889810),(0,15,48,62546704344003191413615490),(0,17,48,12355796329870159533984270),(0,19,48,7288357004149444860207730),(0,3,49,29733753611072002162244495),(0,13,49,2824640331490948217661905),(0,28,49,4691805242385424621329440),(0,9,50,4449880687035773397128525),(0,15,50,5702351519608814398905315),(0,41,50,9421789119408247951721360),(0,45,50,16870558385913108052489840),(0,50,50,1140639305868855650597345600),(0,5,52,8544716042717408435035395),(0,9,52,671792112687121465213055),(0,13,52,6500795040725365430383310),(0,14,52,761168235747707600024795200),(0,16,52,594567949407612847228545600),(0,3,53,10474964141806967027692950),(0,5,53,7116956280535510478674490),(0,6,53,196803561923751652674552000),(0,16,53,172938541029008609647584000),(0,46,53,10232416528463582892323040),(0,49,53,1965324732597175027660164800),(0,2,54,1130398349929580134340793600),(0,6,54,1840042947446216324982976800),(0,19,54,2951156428420171962202960),(0,25,54,16603237818458412394174640),(0,45,54,2150413173840924301873120),(0,54,54,21681975004388048735006000),(0,4,55,978019154200043992487394400),(0,9,55,6742983210696265493058080),(0,32,55,25500638095595875692260160),(0,41,55,388261401491198004587040),(0,45,55,71000740364110936170560),(2,0,0,348577186737367979117790240),(2,1,0,110726694806797960099543200),(2,2,0,110788193606034541989180000),(2,3,0,84049505522291466452553920),(2,4,0,5879455465532089634539616),(2,5,0,137896629296064899153117120),(2,6,0,61381914869908703638121888),(2,7,0,50152799804311748112872640),(2,8,0,109516106590720121410408096),(1,0,0,2332274241327822355266473600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num72: Check ctx72 sq72 p72 ts72:=by decide +kernel
lemma node72(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx72):False:=close w nn cap bad ctx72 sq72 g p72 ts72 num72
private def sq73:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p73:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(55,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(55,1)]⟩]
private def ts73:List QTerm:=[(0,0,20,4427681969929061523200),(0,4,20,6810762913437291136000),(0,10,20,1694368522761534436800),(0,21,22,928927702152253932800),(0,21,33,21373310642056380800),(0,20,36,16219330762767757920),(0,22,45,6072945517933304480),(0,1,48,66982845112492258510),(0,9,48,11933190873342646010),(0,15,48,76337478133581337205),(0,17,48,26887264364294309545),(0,19,48,9685494064166988330),(0,36,48,6246846078515992320),(0,3,49,27147090408376446240),(0,24,49,6354966394243400720),(0,28,49,5147158071456691440),(0,19,50,10968964730663070800),(0,41,50,27140549874667226320),(0,45,50,6443239115634560400),(0,50,50,2122647467960659933600),(0,5,52,3733237840756789040),(0,6,52,1411632495892621058400),(0,14,52,2001447522816500035200),(0,35,52,6221397407934771680),(0,37,52,2973435459751036320),(0,50,52,633022573522331031600),(0,3,53,19095719224463070145),(0,13,53,3994774757554106975),(0,16,53,92349312739210832800),(0,32,53,9166454184397339520),(0,46,53,7470550875170311040),(0,2,54,4051960569725059782400),(0,6,54,1011037086894360890400),(0,14,54,1600852113818239867200),(0,16,54,2943361317501407114400),(0,22,54,538195160518263065600),(0,25,54,4727755014949802480),(0,22,55,5935272260390093623200),(0,51,55,1143102859969749302400),(0,55,55,69023277187048537200),(2,0,0,439352458120650946560),(2,1,0,108338920496559903840),(2,2,0,151420106392371456000),(2,3,0,104458438234557253824),(2,4,0,175333659611816677664),(2,5,0,4303528935361933696),(2,6,0,19907121753688092128),(2,7,0,56465299835704842336),(2,8,0,191734203606418100320),(2,9,0,11043724349927765952),(1,0,0,1042262426883793252800),(1,1,0,276093108748194148800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num73: Check ctx73 sq73 p73 ts73:=by decide +kernel
lemma node73(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx73):False:=close w nn cap bad ctx73 sq73 g p73 ts73 num73
lemma node71(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx71):False:=by
 rcases guardSplit w ctx71 g 617 with h|h
 · exact node72 w nn cap bad h
 · exact node73 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq76:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p76:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩]
private def ts76:List QTerm:=[(0,0,20,71463648666464598819200),(0,8,20,28965472864402994784000),(0,14,20,40289185149010491881600),(0,4,21,5055198698397332745600),(0,6,21,95560566983259913958400),(0,8,21,48426462415851142732800),(0,10,21,30147030903458073158400),(0,12,21,58020607745125100691200),(0,18,21,14601474752112549174400),(0,13,22,48872394372664975200),(0,21,24,573699446625121646400),(0,22,41,246428881646015482400),(0,20,44,173175354878743930560),(0,22,45,1006957333208654951840),(0,1,47,260035554847418288960),(0,41,47,15561183595228412640),(0,15,48,375953461609123188720),(0,17,48,134654071307642148160),(0,13,49,40791497624815738240),(0,13,50,747668190330444867440),(0,51,51,10889128880498684912000),(0,5,52,38884980461510002560),(0,29,52,15561183595228412640),(0,48,52,1654725437288132238800),(0,52,52,7350927211837427820400),(0,22,53,50052179092825589538400),(0,47,53,26512649583605205309600),(0,48,53,10889128880498684912000),(0,52,53,7264663372055407043600),(0,28,54,31122367190456825280),(0,52,54,2514870292647159636800),(0,54,54,2116323311273238932000),(0,2,55,43556515521994739648000),(0,4,55,19484264763573329569600),(0,7,55,172816519651310355280),(0,8,55,12275410027794462225600),(0,12,55,2937041652954407323200),(0,16,55,10599719501830926945600),(0,44,55,84365722911439082720),(0,1,56,353735537679063655545),(0,15,56,262017814596891348530),(0,17,56,1037127476329981753140),(0,19,56,285936183093882414385),(0,53,56,7400749167848563420400),(2,0,0,667423229133620637120),(2,1,0,4213709382637862949056),(2,2,0,2703157735984007507520),(2,3,0,2579514257577132240960),(2,4,0,118264995323735936064),(2,5,0,1000845815179814959680),(2,6,0,1000845815179814959680),(2,7,0,5197995046856945846080),(1,0,0,4587985994848080508800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num76: Check ctx76 sq76 p76 ts76:=by decide +kernel
lemma node76(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx76):False:=close w nn cap bad ctx76 sq76 g p76 ts76 num76
private def sq77:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p77:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(56,1)]⟩]
private def ts77:List QTerm:=[(0,0,20,148380676217730254778238400),(0,12,20,592550308645726407681363200),(0,1,21,63203933972560474182104960),(0,4,21,198020006128327074329072000),(0,8,21,436705250741088048869115200),(0,21,24,15166237721310897363941600),(0,21,32,10116571859049408156850880),(0,22,41,15386942871855187074477760),(0,20,43,19390886830645568709388800),(0,20,44,17464686409421887094831680),(0,22,45,25749155601733345966308000),(0,22,47,159973220411883554627354400),(0,33,47,7319396704780542490570480),(0,37,47,2128763826938637389233120),(0,47,47,52186104363567822983854000),(0,17,48,8055081396242667619386160),(0,22,48,78306579686264351808879200),(0,13,49,3591757301537805255941760),(0,24,49,13808789335772703027575920),(0,28,49,13864089991640590624781200),(0,13,50,29600345788316168938588405),(0,41,50,17424777255230855707992160),(0,0,52,1471682251767600959407845600),(0,5,52,21374167574214587475794755),(0,9,52,4261150889934998047153650),(0,20,52,124861773047689393313650400),(0,21,52,255453688650192408479120000),(0,35,52,610558447101340947210320),(0,52,52,68987762346292446676501600),(0,5,53,10161240115384427141877835),(0,45,53,3035089094470447765991600),(0,47,53,660415485675658046999484000),(0,48,53,338265290041075182905041200),(0,52,54,995067149086109408786948800),(0,2,55,574681168246048840950681600),(0,7,55,19674963886253299279899205),(0,40,55,10963503603439139936703600),(0,44,55,180894237109775182577920),(0,43,56,10437359174700454998378560),(0,44,56,13836439663706646826178560),(0,46,56,2032211215658363897737840),(0,48,56,4204979425607750227544862800),(2,0,0,13646246004103773275673120),(2,1,0,142670928195532652279312768),(2,2,0,102722758484482626663191136),(2,3,0,263002734733477890062312064),(2,4,0,36807820980665804411867712),(2,5,0,155469894605174814577657152),(2,6,0,50338042813559390523319520),(2,7,0,54818898630611125355637536),(2,8,0,171522749799973686839317440),(2,9,0,171522749799973686839317440),(2,10,0,103615930551930345887656032),(1,0,0,1149362336492097681901363200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num77: Check ctx77 sq77 p77 ts77:=by decide +kernel
lemma node77(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx77):False:=close w nn cap bad ctx77 sq77 g p77 ts77 num77
lemma node75(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx75):False:=by
 rcases guardSplit w ctx75 g 358 with h|h
 · exact node76 w nn cap bad h
 · exact node77 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq83:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p83:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(60,1)]⟩]
private def ts83:List QTerm:=[(0,21,32,1386867697183573179594560),(0,22,41,7851575297229207055098720),(0,22,45,1705065637886180093995520),(0,1,47,4759917613875893074193035),(0,17,47,556700672940743137548920),(0,13,48,530412779505601554427565),(0,15,48,6408947702310810534990825),(0,17,48,899031858296650509488695),(0,1,49,378613966519220417609315),(0,7,49,1013622168407004078622380),(0,19,49,517218998869091094697870),(0,24,49,460819009352324185359040),(0,48,51,14810344453003591314499200),(0,5,52,6435478648707953371294000),(0,21,52,45204851550054157005412000),(0,52,52,14890273352434969665648400),(0,7,54,815742110830986511125080),(0,15,54,822396078851223583744075),(0,53,55,41320030767988917597936800),(0,1,56,2144863538546093694580980),(0,15,56,405542619767579480659130),(0,17,56,4319137452617371453721005),(0,50,56,176592542798069140184943200),(0,53,56,158215856087722652145694800),(0,19,57,1718446135336946246937445),(0,3,58,4456308886919500772377515),(0,36,58,791370929078220800128240),(0,9,59,188627908059934874907200),(0,41,59,367027522785127056616640),(0,45,59,557241600664609530645920),(0,48,59,176828496308418876460692800),(0,2,60,129661072665025869368049600),(0,8,60,61288368854343050016538400),(0,10,60,239254700453804554984546400),(0,13,60,1806384932128228773327675),(0,14,60,77678984859301381950896000),(0,16,60,61638205212206270580640000),(0,18,60,322766486745486038435369600),(0,33,60,394440749707928445964960),(2,0,0,31550810544839973838058880),(2,1,0,906751704565155132510272),(2,2,0,6128764087886039087864160),(2,3,0,266580024399560795890560),(2,4,0,2463792825403432498545952),(2,5,0,9561716167214683787249792),(2,6,0,118524761938728064010016),(2,7,0,2451534754173722000661536),(2,8,0,1115282501585586774003424),(2,9,0,11531930657333022538577024),(2,10,0,23593858173794744800677856),(2,11,0,40671818753521146970009920),(2,12,0,24473785925663063684634688),(2,13,0,11491841698504647955684320),(1,0,0,122576737708686100033076800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num83: Check ctx83 sq83 p83 ts83:=by decide +kernel
lemma node83(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx83):False:=close w nn cap bad ctx83 sq83 g p83 ts83 num83
private def sq85:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p85:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,113,9,0,625⟩,1,[(60,1)]⟩]
private def ts85:List QTerm:=[(0,22,45,5938383766075022368369920),(0,41,47,228283343509835975856000),(0,1,48,3581387045337764894242620),(0,15,48,3766162334354607973010840),(0,19,48,9759929019756994797101420),(0,21,48,20878052951506892858201600),(0,17,49,1821747513571641052398560),(0,38,50,60775975123848285177120),(0,5,52,1610636953560333066781440),(0,35,52,1148249706366892014489280),(0,52,52,86540995661015866695054400),(0,47,53,203046788997955238398641600),(0,49,53,9037105789522727673494000),(0,7,54,9332745048286204473674675),(0,13,54,1794879066273458026191375),(0,15,54,2162368834796360264013620),(0,19,54,1164409650334953641824650),(0,28,54,767655763080387020084800),(0,1,56,5955507967726495934791900),(0,17,56,6123903950593698311499620),(0,1,57,2664002756158671868037760),(0,53,57,116178632522017822383688800),(0,9,58,1238705132347754523722560),(0,36,58,1179760838891544344102880),(0,48,58,313786024488411333306528800),(0,54,58,162713470470238341164376800),(0,41,59,5000799212165474907368160),(0,28,60,2117345392801091805104640),(0,60,60,198176875752487382870232000),(0,4,61,220731742638621246824572800),(0,7,61,8494765006405287387197760),(0,8,61,136467868626794696138602400),(0,24,61,2782702554006754828539120),(0,28,61,2585025944522964496073200),(0,44,61,559521890860309629805360),(2,0,0,27697997509671477668596800),(2,1,0,11637543434360869489471200),(2,2,0,16971821701557445363668480),(2,3,0,1386027607713910576950368),(2,4,0,30272578360867994242628608),(2,5,0,673468812936421932763328),(2,6,0,26225882595513584740750656),(2,7,0,23883061775756954550602656),(2,8,0,23104763405577403066251840),(2,9,0,13705262290697770879686720),(2,10,0,47719508211797432254967040),(2,11,0,1455027867267694267872736),(2,12,0,26399901488074429346196480),(2,13,0,303365353053168935143712),(2,14,0,54357885257650840643945344),(2,15,0,10753885016639688166801952),(1,0,0,1516981152959459062367795200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num85: Check ctx85 sq85 p85 ts85:=by decide +kernel
lemma node85(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx85):False:=close w nn cap bad ctx85 sq85 g p85 ts85 num85
private def sq87:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p87:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩]
private def ts87:List QTerm:=[(0,14,20,16728407279082439908800),(0,22,45,4452432907830399829280),(0,1,47,3530776587217189020800),(0,1,48,4559800661563150877315),(0,15,48,2974461647140318082645),(0,19,48,787750726418309494540),(0,3,49,1481958315302403939060),(0,36,49,458579612204175304400),(0,41,50,1091028098948252804720),(0,50,50,90710042415077155646200),(0,51,51,13690667315933832102600),(0,27,52,1135173611892701501760),(0,52,52,28308949299593995756400),(0,28,54,772465030339125159600),(0,54,54,72572061321722076459600),(0,55,55,18993700548090609755400),(0,1,56,988775681885350487250),(0,17,56,1712277865471371521770),(0,52,56,248846783511723713882800),(0,53,57,72656232672702811632000),(0,15,58,782670210224794501020),(0,59,59,15717408265780154051400),(0,32,60,327235052508567960320),(0,36,60,427327995469483198480),(0,49,60,60332340612919391501600),(0,52,60,713969779651349066000),(0,1,61,3413997763297868845720),(0,9,61,3559851566148268855655),(0,11,61,1189332310617695173765),(0,15,61,750986449849996919790),(0,19,61,1366611329955748790530),(0,55,61,23857945269485139725200),(0,4,62,148187897352327625909600),(0,6,62,101183901951208465574400),(0,11,62,2694799108829484621460),(0,32,62,1976074847593034429520),(0,36,62,687713537216287170240),(2,0,0,3891684873611523939936),(2,1,0,18653092281595534017856),(2,2,0,4528006979215345089472),(2,3,0,2352646046537118892320),(2,4,0,4294460019599438793312),(2,5,0,11128945483590540124448),(2,6,0,13803410848827160437824),(2,7,0,6968718832234492902080),(2,8,0,18675504863720800286400),(2,9,0,15719172108335257485152),(2,10,0,18027843735634955381728),(2,11,0,9110867582635070030304),(2,12,0,2284269667638869609696),(2,13,0,20170903142891345368544),(2,14,0,8776299437053421232128),(2,15,0,179400506599739803936),(2,16,0,9992572859750669544064),(1,0,0,701996446889950408352000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num87: Check ctx87 sq87 p87 ts87:=by decide +kernel
lemma node87(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx87):False:=close w nn cap bad ctx87 sq87 g p87 ts87 num87
private def sq91:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,0,1,0,0,(-1),0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p91:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(61,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(62,1)]⟩]
private def ts91:List QTerm:=[(0,7,9,253823),(0,9,13,833347),(0,11,13,108132),(0,3,15,247691),(0,3,17,36277),(0,3,19,698980),(0,7,21,39275602),(0,9,21,405092),(0,11,21,72764148),(0,13,21,37034291),(0,21,30,56748303),(0,20,38,11089689),(0,3,40,271432),(0,3,44,12057),(0,20,44,14655990),(0,1,48,36552559),(0,15,48,19308862),(0,19,48,1734746),(0,3,52,35172544),(0,48,53,1258035222),(0,20,54,73750426),(0,28,54,18049411),(0,1,56,43017396),(0,17,56,21013791),(0,19,56,16191631),(0,20,56,824283888),(0,20,57,2341162252),(0,36,60,13253724),(0,7,63,13707531),(0,11,64,20972735),(0,3,65,195),(0,15,65,123846),(0,17,65,18139),(0,41,65,181516),(0,45,65,134664),(0,52,65,37676066),(0,61,65,2847439),(2,0,0,328782602),(2,1,0,130291679),(2,2,0,20355660),(2,3,0,128785152),(2,4,0,146996055),(2,5,0,17170071),(2,6,0,92127718),(2,7,0,132370498),(2,8,0,96212969),(2,9,0,365229819),(2,10,0,92556980),(2,11,0,128949283),(2,12,0,104713995),(2,13,0,80038706),(1,0,0,3493977105),(1,1,0,7059536116),(1,2,0,10551856361),(1,3,0,10771832416)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num91: Check ctx91 sq91 p91 ts91:=by decide +kernel
lemma node91(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx91):False:=close w nn cap bad ctx91 sq91 g p91 ts91 num91
private def sq93:List LRow:=[]
private def p93:List PItem:=[⟨⟨3,0,154,0,0,5⟩,1,[]⟩,⟨⟨3,1,353,0,0,6⟩,1,[]⟩,⟨⟨3,1,99,0,0,260⟩,1,[]⟩,⟨⟨3,2,609,0,0,24⟩,1,[]⟩,⟨⟨3,2,113,0,0,520⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(62,1)]⟩,⟨⟨1,2,105,9,0,617⟩,1,[(62,1)]⟩]
private def ts93:List QTerm:=[(0,0,21,523826931),(0,6,21,43704),(0,12,21,228326616),(0,12,24,124861),(0,12,28,35613),(0,8,32,45733),(0,21,35,86692),(0,24,36,214),(0,30,37,179),(0,14,40,6648),(0,35,40,198),(0,37,41,725),(0,8,48,840936),(0,10,48,171879540),(0,12,48,125856640),(0,21,52,5876749),(0,48,52,7517907),(0,48,53,1617883),(0,21,55,5000000),(0,6,57,13924255),(0,8,57,11333473),(0,0,58,4194148),(0,12,58,7073475),(0,14,58,4975647),(0,0,59,13080818),(0,6,59,862788),(0,10,59,9028233),(0,0,63,6660257),(0,10,63,13760925),(0,0,66,2999848),(0,10,66,1021663),(0,12,66,542488),(0,14,66,82677),(0,35,66,542),(0,51,66,15625),(0,52,66,119022),(2,0,0,9242),(2,1,0,68350),(2,2,0,17872),(2,3,0,29064),(2,4,0,11432),(2,5,0,259537),(2,6,0,5524835),(2,7,0,354157),(2,8,0,435070),(2,9,0,723233),(2,10,0,26238),(2,11,0,70868),(2,12,0,361129),(2,13,0,7778374),(2,14,0,974),(2,15,0,199026),(2,16,0,135162)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num93: Check ctx93 sq93 p93 ts93:=by decide +kernel
lemma node93(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx93):False:=close w nn cap bad ctx93 sq93 g p93 ts93 num93
private def sq95:List LRow:=[getrow #[2286,1508,(-752),1114,(-1503),1114,(-1503),(-756),(-756),(-756)],getrow #[183,(-2100),160,(-595),2309,(-595),2309,(-559),(-559),(-559)],getrow #[1010,(-1712),479,(-1390),2041,(-1384),2047,(-360),(-351),(-376)],getrow #[(-658),1592,(-938),1676,(-1903),1676,(-1903),150,151,150]]
private def p95:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(61,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(62,1)]⟩]
private def ts95:List QTerm:=[(0,20,25,211380165692),(0,21,29,24986000491),(0,20,32,8655948421),(0,21,37,298419413839),(0,1,47,170931980882),(0,17,47,113770260727),(0,1,48,599004087215),(0,15,48,553736330395),(0,19,48,376058820061),(0,13,49,17815476405),(0,20,49,1012913576498),(0,21,52,19444445079697),(0,20,54,7936820313433),(0,1,56,360687090131),(0,17,56,422928290160),(0,19,56,370572865023),(0,1,57,672076962969),(0,15,57,160493964825),(0,9,58,191107095329),(0,21,59,7813788119313),(0,21,61,10236994132333),(0,49,61,27461608141975),(0,54,61,32150313202163),(0,20,62,27661684355598),(0,58,62,31639970294726),(0,60,62,1944623603817),(0,7,63,173291618924),(0,21,63,27339219501161),(0,58,63,2213035809798),(0,49,64,4084152447090),(0,63,64,115562794),(0,47,65,19255735821),(0,57,65,19934674731),(0,65,67,12493325),(2,0,0,1810504438427),(2,1,0,3238548960408),(2,2,0,12429027765),(2,3,0,2273539455337),(2,4,0,344613464096),(2,5,0,1065136973871),(2,6,0,78799820964),(2,7,0,2178005701240),(2,8,0,1536282012429),(2,9,0,2770871570651),(2,10,0,9245024),(2,11,0,2294228439089),(2,12,0,3963997568314),(2,13,0,1082971294632),(2,14,0,2767403103487),(2,15,0,435283050606),(2,16,0,452494322170),(1,0,0,18401135),(1,1,0,4497603),(1,2,0,12562533),(1,3,0,8506119)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num95: Check ctx95 sq95 p95 ts95:=by decide +kernel
lemma node95(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx95):False:=close w nn cap bad ctx95 sq95 g p95 ts95 num95
private def sq96:List LRow:=[]
private def p96:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(59,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(62,1)]⟩]
private def ts96:List QTerm:=[(0,21,27,511225840708930088940080),(0,22,41,129710158850226185505930),(0,22,45,6105235810791703940477670),(0,1,47,2928561847819381323000245),(0,20,47,127434182857446926052534000),(0,24,49,486475178606265379047735),(0,50,50,72694584655334783457243600),(0,48,51,224752678032798553633514175),(0,0,52,124824729324584750650000),(0,3,52,1131623302182424798891480),(0,52,52,51320999443273745543992000),(0,48,53,279971601743705364920371175),(0,55,55,18410029667450733050977875),(0,1,56,1389540549193285956169320),(0,52,56,69075307926748454064884600),(0,53,56,235106696673528067847443225),(0,55,56,183750440688583319950997225),(0,1,57,21142534469559928308195),(0,21,57,144645552551063500652812000),(0,50,57,48027725568283956247014400),(0,32,58,971104831376218099641345),(0,49,58,67141800901185537482841600),(0,54,58,39448783275082412519919400),(0,59,59,42381386775292242090827725),(0,49,60,120915973696486852348757600),(0,22,61,191796316641489452487122300),(0,22,62,250328771258167285036032500),(0,13,63,1478997712158982119377280),(0,33,63,525057902312398095384705),(0,9,64,1478997712158982119377280),(0,25,64,40428249542445374791095),(0,48,67,666149047508844864662450),(0,56,67,900902542364793756459550),(2,0,0,10575006837989097992124160),(2,1,0,15764430665191264902877942),(2,2,0,12185089613728873290130364),(2,3,0,1229763612290525585562116),(2,4,0,5849483885466083203474696),(2,5,0,1221854424878456882994636),(2,6,0,7012909099986002407872272),(2,7,0,1171334401931987906965056),(2,8,0,12358949931766369687214272),(2,9,0,2451618037168982468556752),(2,10,0,9203047269759776685620720),(2,11,0,1289243948986940842296888),(2,12,0,4679909582907272905928628),(2,13,0,10678880087846220687923936),(2,14,0,17027285208511572965380298),(2,15,0,2778780713411759012230276),(2,16,0,4289083687974064748935180),(2,17,0,8968993270881337654863808),(2,18,0,8720167655572451762666784),(2,19,0,12551870853237385449660176)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num96: Check ctx96 sq96 p96 ts96:=by decide +kernel
lemma node96(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx96):False:=close w nn cap bad ctx96 sq96 g p96 ts96 num96
lemma node94(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx94):False:=by
 rcases intervalSplit w ctx94 g 2 83 831 with h|h
 · exact node95 w nn cap bad h
 · exact node96 w nn cap bad h
lemma node92(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx92):False:=by
 rcases intervalSplit w ctx92 g 8 19 320 with h|h
 · exact node93 w nn cap bad h
 · exact node94 w nn cap bad h
lemma node90(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx90):False:=by
 rcases intervalSplit w ctx90 g 2 19 320 with h|h
 · exact node91 w nn cap bad h
 · exact node92 w nn cap bad h
private def sq97:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p97:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(60,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩]
private def ts97:List QTerm:=[(0,22,41,53955398271627192960),(0,22,45,64747964538105887840),(0,1,47,63502426338964534680),(0,7,47,6349972945896317350),(0,19,47,19338164486389766130),(0,19,48,32423726402355320480),(0,24,49,26484782726785970320),(0,48,52,3471020524498345952400),(0,52,52,2042412058932124843200),(0,48,53,841759921403492548800),(0,55,55,1984377577455715404800),(0,1,56,128129927169894062030),(0,17,56,69409306298693605680),(0,19,56,25530150736651560540),(0,53,56,650051921517277530800),(0,15,57,29513486977635235110),(0,3,58,36451012111820885360),(0,47,58,957935320852317147200),(0,49,58,82583580711804960800),(0,41,59,10430513516866518400),(0,49,60,2521016327105173650000),(0,60,60,2119249002686090098000),(0,22,61,2103758556365289427200),(0,54,61,115811663652997868800),(0,7,62,13756291638405451020),(0,13,62,66744250133718738620),(0,17,62,13756683818265543305),(0,19,62,6224006689041361925),(0,51,62,2028525486085897747200),(0,13,63,9226429457301994685),(0,15,63,26729189920598969005),(0,59,63,1086132746058185268800),(0,4,64,660784837090173223200),(0,7,64,77035232726613413840),(0,8,64,3879653381815397361600),(0,10,64,717923002898856179200),(0,24,64,1631320008777351280),(0,28,64,21109379593937915280),(2,0,0,5497379163751253472),(2,1,0,258781228670286316640),(2,2,0,163525445352840193280),(2,3,0,233475619887164713952),(2,4,0,72989926753331348320),(2,5,0,122790683778903131584),(2,6,0,111073411871087983392),(2,7,0,296324273666584763104),(2,8,0,195493766678970637280),(2,9,0,156726567937126812736),(2,10,0,158750206196457232384),(2,11,0,435718558181314968480),(2,12,0,257650321031863153536),(2,13,0,309921303183839038080),(2,14,0,269468057471499293696),(2,15,0,314975273616257035264),(1,0,0,11673780994358235697600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num97: Check ctx97 sq97 p97 ts97:=by decide +kernel
lemma node97(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx97):False:=close w nn cap bad ctx97 sq97 g p97 ts97 num97
lemma node89(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx89):False:=by
 rcases guardSplit w ctx89 g 327 with h|h
 · exact node90 w nn cap bad h
 · exact node97 w nn cap bad h
private def sq98:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p98:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(52,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(60,1)]⟩]
private def ts98:List QTerm:=[(0,22,41,8745528420881240480),(0,22,45,208363113114878763360),(0,1,47,57282297391105185000),(0,17,47,85295002043819559240),(0,1,48,165729338321251035690),(0,15,48,150325416398222270260),(0,19,48,77857577867769379410),(0,3,49,50348001501811952400),(0,41,50,52912676271022473760),(0,5,52,6640465111416000720),(0,52,52,2914216296422083864800),(0,54,54,3668641643535190906800),(0,17,56,13247312095445603145),(0,19,56,68235916265992171335),(0,49,56,1900770671197872624000),(0,52,56,2806438209163857534400),(0,53,56,6185168063634425394000),(0,1,57,79028209048240731080),(0,11,57,896793997426164605),(0,19,57,30776117042083185435),(0,32,57,12700550317563537600),(0,49,57,965476462692109440000),(0,32,58,59126819824600301760),(0,54,58,4859962381062565699200),(0,59,59,3314389932999466488000),(0,9,61,124103597731148096310),(0,11,61,30347514577787158435),(0,15,61,34263331537863393075),(0,17,61,36581267886346790655),(0,19,61,13413298867390573125),(0,55,61,5691340626123261585600),(0,22,62,2949341543693777697600),(0,58,62,250835267824812373600),(0,4,63,4999930963244468459200),(0,11,63,138999667012696381920),(0,12,63,7167754068025513908800),(0,36,63,50272305030761290880),(2,0,0,664986384854560766880),(2,1,0,880133692918627894560),(2,2,0,648051162736277946240),(2,3,0,301329938323076688960),(2,4,0,265151194639957319040),(2,5,0,51751204187997082528),(2,6,0,360514743470550126848),(2,7,0,298372075808238685440),(2,8,0,375296988885558694624),(2,9,0,333354073889343623936),(2,10,0,459781981655527585408),(2,11,0,412559883149564073472),(2,12,0,273022807225009681600),(2,13,0,229299770711198565120),(2,14,0,435384426976144180800),(2,15,0,48172081322562994944),(2,16,0,340447922044565136960),(1,0,0,18025737173527506342400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num98: Check ctx98 sq98 p98 ts98:=by decide +kernel
lemma node98(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx98):False:=close w nn cap bad ctx98 sq98 g p98 ts98 num98
lemma node88(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx88):False:=by
 rcases guardSplit w ctx88 g 151 with h|h
 · exact node89 w nn cap bad h
 · exact node98 w nn cap bad h
lemma node86(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx86):False:=by
 rcases guardSplit w ctx86 g 617 with h|h
 · exact node87 w nn cap bad h
 · exact node88 w nn cap bad h
lemma node84(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx84):False:=by
 rcases guardSplit w ctx84 g 569 with h|h
 · exact node85 w nn cap bad h
 · exact node86 w nn cap bad h
lemma node82(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx82):False:=by
 rcases guardSplit w ctx82 g 625 with h|h
 · exact node83 w nn cap bad h
 · exact node84 w nn cap bad h
private def sq99:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p99:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(59,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(59,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(59,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(59,1)]⟩]
private def ts99:List QTerm:=[(0,8,21,390786231106986176000),(0,21,23,2073460232031721600),(0,20,24,2865209362182366080),(0,21,24,2087546462089081280),(0,20,33,80740956840286400),(0,22,41,28051296684379417760),(0,22,45,11632569107453532640),(0,1,47,23700874645851535730),(0,15,48,31038013099352235410),(0,17,48,216969837253052300),(0,13,49,153912448976795950),(0,4,51,112421952235165068000),(0,6,51,23011172699481624000),(0,10,51,90833576445322200000),(0,5,52,7046604566932840160),(0,22,52,718188206970976586400),(0,47,52,241529458352377570800),(0,48,52,117562040770812493200),(0,51,52,106462028438315594800),(0,52,52,396004711711170612000),(0,47,53,117536265604362013200),(0,48,53,11111246313685638000),(0,15,54,47939943123920050),(0,6,55,582942140796102380000),(0,10,55,15941196507401200000),(0,33,55,1278835419770321600),(0,53,55,472486234726387870000),(0,1,56,5117184699931374480),(0,22,56,510342189719401260000),(0,53,56,362469035023768784000),(0,1,57,15954578723241568425),(0,19,57,6848544104651841335),(0,41,57,339961923538048000),(0,53,57,396004711711170612000),(0,9,58,201852392100716000),(0,49,58,77713170958775660000),(0,8,59,1822993662584037596000),(0,14,59,238147300312076482400),(0,40,59,1921548865835468000),(2,0,0,141126339996290692800),(2,1,0,242222870520859200),(2,2,0,2276894982896076480),(2,3,0,1970079346902988160),(2,4,0,306815635993088320),(2,5,0,15441585542085144064),(2,6,0,30439652415023582880),(2,7,0,83688528132539671200),(2,8,0,3535422902946525120),(2,9,0,28997522801901502720),(2,10,0,135855900080899318080),(2,11,0,5026150012039055776),(2,12,0,1686848197901316320),(2,13,0,44259128661337065344),(2,14,0,51185298271674968576),(1,0,0,64592765472229120000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num99: Check ctx99 sq99 p99 ts99:=by decide +kernel
lemma node99(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx99):False:=close w nn cap bad ctx99 sq99 g p99 ts99 num99
lemma node81(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx81):False:=by
 rcases guardSplit w ctx81 g 157 with h|h
 · exact node82 w nn cap bad h
 · exact node99 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq100:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p100:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(57,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(58,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(48,1),(53,1),(58,1)]⟩]
private def ts100:List QTerm:=[(0,10,21,15454591877883192000),(0,21,23,7505603851593028160),(0,21,24,4755037439411704000),(0,22,41,43864225111184184480),(0,22,45,22461331213744565120),(0,1,47,36071283484503738155),(0,13,47,1093641373521498040),(0,20,47,255528834296842000800),(0,15,48,44707699759096185645),(0,22,48,2788921082898721259200),(0,7,49,6705966445423725125),(0,13,49,62895482157610805),(0,19,49,1849357677626595235),(0,5,52,28381848269210418480),(0,21,52,227032268975194006400),(0,49,52,337300734170716273200),(0,52,52,112348143884458936800),(0,0,53,211393311257039226400),(0,5,53,12202966176156125920),(0,14,53,418560029009911620000),(0,45,53,263967564706195680),(0,48,53,2688245108807884800),(0,7,54,1412637702343199750),(0,15,54,1525109865844818285),(0,1,56,5108545508866769440),(0,22,56,255528834296842000800),(0,50,56,264990237358584514400),(0,53,56,367434190522653390400),(0,1,57,35316087562620798830),(0,13,57,3701356300621766760),(0,19,57,181255673648452810),(0,55,57,600197822787821712400),(0,2,58,802117553147155211200),(0,8,58,10063277145217728800),(0,10,58,361802094579214982400),(0,22,58,2108469569199029658400),(0,33,58,4038273471983036000),(0,37,58,892092198839854000),(2,0,0,2519693825273097568),(2,1,0,187699135000703645760),(2,2,0,48264881054280649600),(2,3,0,14827323425096417408),(2,4,0,13532124216799796032),(2,5,0,42132342427500470368),(2,6,0,10221153371873680032),(2,7,0,3186425568644288800),(2,8,0,89657351555459858208),(2,9,0,18471673355573184352),(2,10,0,113030930442278698176),(2,11,0,21924588176825318304),(2,12,0,174433983091075071872),(2,13,0,159181335179828999040),(2,14,0,6038272804309297120),(1,0,0,20126554290435457600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num100: Check ctx100 sq100 p100 ts100:=by decide +kernel
lemma node100(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx100):False:=close w nn cap bad ctx100 sq100 g p100 ts100 num100
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq101:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p101:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(54,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(57,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(57,1)]⟩,⟨⟨1,1,39,6,0,103⟩,1,[(57,1)]⟩]
private def ts101:List QTerm:=[(0,18,21,35477655737910311327693300),(0,21,23,2100217610853235588171110),(0,21,24,2141153672541629807569500),(0,22,41,2458706335689812787429530),(0,20,43,333197951415291698010980),(0,20,44,48145393721363803757140),(0,22,45,1835966183675739418146740),(0,1,47,581039251995778142241860),(0,21,47,40803665519700990326382900),(0,22,47,4975318537983424284177000),(0,1,48,2057413353062201695075940),(0,21,48,2668326225716003589505750),(0,7,49,121743288213827707903810),(0,24,49,2246103099175764855119290),(0,28,49,1270536392850815914582880),(0,13,50,2915925508587959653582645),(0,45,50,1156101152310580985872150),(0,51,51,23818641015299048092180350),(0,12,52,46426029135324797524163650),(0,52,52,738849288144053580556375),(0,5,53,1560452308282288800445595),(0,45,53,230206634167149806752830),(0,48,53,157138810960916143722575000),(0,51,53,24186721183852144102017200),(0,28,54,753915816877447696394500),(0,52,54,46384957502435620521514175),(0,17,55,1076438194151060034412690),(0,52,55,131571359964769437068862525),(0,6,56,70309637684401851467965000),(0,49,56,88318480715342940503419200),(0,50,56,70941292094227177056375525),(0,53,56,73634923853379237378721175),(0,0,57,278743171384799433655472650),(0,20,57,109448984696225295737521950),(0,44,57,1046504139410133001906180),(0,48,57,216205142611018925551353225),(2,0,0,4333621561670341716040262),(2,1,0,11986134011918756665149564),(2,2,0,18247806474478334334334470),(2,3,0,22997254693887398017297516),(2,4,0,12405490663060962552860040),(2,5,0,196339343600173896320896),(2,6,0,1749570419670338531321508),(2,7,0,9016246547222746341884060),(2,8,0,5197979201285243330517888),(2,9,0,6505764257167700595990052),(2,10,0,5219009254765664834884500),(2,11,0,8136383955658193268764100),(2,12,0,375113219168791049263860),(2,13,0,8411255538391624443364480),(2,14,0,2806447632410043443171340),(2,15,0,5411522849937434191809944),(2,16,0,3216574688340488851352140),(1,0,0,325288212858385029799502600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num101: Check ctx101 sq101 p101 ts101:=by decide +kernel
lemma node101(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx101):False:=close w nn cap bad ctx101 sq101 g p101 ts101 num101
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq102:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p102:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(51,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(53,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(54,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(56,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(56,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(56,1)]⟩]
private def ts102:List QTerm:=[(0,1,21,1312396317904589875520),(0,21,24,5539134489318369523040),(0,21,32,2734083939463108699360),(0,21,33,915944480091233199680),(0,21,34,1113541829952845866080),(0,21,41,444531651094258124320),(0,22,41,54564135326646768320),(0,20,43,3292168454511213605920),(0,20,44,5094602838224111398720),(0,22,45,8596656373557287831840),(0,41,47,92469800571198890720),(0,17,48,2628436331679249788400),(0,3,49,1218866304169658087925),(0,13,49,2619510611543405604075),(0,24,49,3445449261401606234880),(0,28,49,2513121797517618036080),(0,13,50,3982454358082673968480),(0,33,50,416996419523955645440),(0,41,50,2609600009760828917360),(0,47,50,12441416692809581260800),(0,50,50,20930369896793193113600),(0,51,51,4037584747386825745600),(0,0,52,68235751555711287344000),(0,21,52,41406092772457216802400),(0,52,52,47115924043738322089600),(0,5,53,3838866910614669487200),(0,16,53,22345347048931641920000),(0,45,53,470254015818236838320),(0,46,53,1693891941751986415280),(0,47,53,252288528086280250073600),(0,48,53,112898861444047952465200),(0,28,54,739371039397566436240),(0,52,54,244121247722596838644000),(0,54,54,43800724603677295589600),(0,52,55,195289917812655621853600),(0,16,56,151997747672165891516000),(0,43,56,1726664942484385431440),(0,44,56,3256501248587196462880),(0,48,56,770802419381677092403200),(2,0,0,33577408418100063050080),(2,1,0,32805705881304134753280),(2,2,0,47862463599954529095520),(2,3,0,3374478569533014876992),(2,4,0,23806871695605540090848),(2,5,0,3573930520218599971232),(2,6,0,21878249453385204716128),(2,7,0,38489680375092811517600),(2,8,0,20062261269592734884608),(2,9,0,18427419105500076632992),(2,10,0,12714254264483503911712),(2,11,0,3159797741102506652832),(2,12,0,1503459631824830454176),(1,0,0,156603267127948454270400),(1,1,0,663040497279180610945600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num102: Check ctx102 sq102 p102 ts102:=by decide +kernel
lemma node102(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx102):False:=close w nn cap bad ctx102 sq102 g p102 ts102 num102
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq107:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p107:List PItem:=[⟨⟨2,1,356,0,1,0⟩,1,[]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(50,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(50,1)]⟩]
private def ts107:List QTerm:=[(0,0,20,185466899503596845184614400),(0,9,21,809256452869297586780320),(0,20,29,1014241184092836064261280),(0,20,37,167919290732020681298560),(0,20,38,2915289238944945859803840),(0,22,41,2875027107223117922261760),(0,20,45,318852085134020871197920),(0,21,45,651614151021132651854720),(0,22,45,2796554655998017993346400),(0,20,46,2345864926206370180500160),(0,41,47,340739559102862141802240),(0,45,47,325807075510566325927360),(0,1,48,1195671191439420712955485),(0,15,48,4301629744212216116069850),(0,17,48,2668772211014048272001945),(0,1,49,1545034478879500177378730),(0,10,49,22377318397606073539728000),(0,17,49,1727091396035582544433875),(0,19,49,1285167957811900577464915),(0,22,49,176365422540616199403609600),(0,24,49,1999639903840285403188800),(0,33,49,907124315268961340363040),(0,35,49,457057127761976814456480),(0,5,50,652981971132075994702080),(0,8,50,172603008532401036126907200),(0,12,50,122623055194051644775780800),(0,44,50,424656382214219903212320),(0,47,50,67049371721467951057791600),(0,1,51,3477599633951426487094070),(0,15,51,662132076271648103724690),(0,17,51,2061645427541316379820220),(0,19,51,602184033008086270157500),(0,28,51,195822561268602655668720),(0,38,51,270821836754998017256560),(0,44,51,470724073344825812060880),(0,1,53,2399311180908133308910990),(0,15,53,1598336208962795960222720),(0,19,53,638183183648886462638130),(0,13,54,975317274906307345085040),(0,24,54,504088433844321772682320),(0,28,54,162458200769106695047280),(0,34,54,4193646189575762401200),(0,50,54,199557884954848557253989600),(0,52,54,8539834163172540799782000),(0,53,54,39336183227537269512858000),(2,0,0,3302861823975740215691808),(2,1,0,26617765123302372834055968),(2,2,0,9016509350489815866765888),(2,3,0,10131508846124112709489920),(2,4,0,13825028488049406253546560),(2,5,0,4175108549296824419141760),(2,6,0,835674125613613904033280),(1,0,0,536420313368648796060033600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num107: Check ctx107 sq107 p107 ts107:=by decide +kernel
lemma node107(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx107):False:=close w nn cap bad ctx107 sq107 g p107 ts107 num107
private def sq108:List LRow:=[]
private def p108:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(49,1),(51,1),(54,1)]⟩]
private def ts108:List QTerm:=[(0,0,20,27729826746181428803200),(0,6,20,5082333773721423513600),(0,14,20,6977656631507452228800),(0,16,21,18470448540164988326400),(0,21,25,25405145185662445440),(0,22,25,63488939545456369920),(0,21,41,3392015897879854080),(0,22,41,141758144290508239680),(0,20,45,2048035958692702080),(0,22,45,272128039279300833600),(0,1,47,111777923203200379445),(0,19,47,36334716502356620635),(0,22,47,1885577372268989488800),(0,25,47,14398580541771149760),(0,1,48,59644667443734002040),(0,15,48,203287524597817709705),(0,17,48,4479220572891646975),(0,7,49,37963621256338227840),(0,8,49,2133011507795438908800),(0,35,49,17117121165107328320),(0,49,49,2799371805178987082400),(0,8,50,5471460605873036908800),(0,12,50,5826353540867106205600),(0,16,50,14476387306274642601600),(0,47,50,237717895328071144800),(0,1,51,99298939897376356685),(0,4,51,5046505537967713160000),(0,8,51,280872374580335592000),(0,17,51,15266618333306708755),(0,38,51,47133545773867683520),(0,40,51,12920304886085172960),(0,15,52,74698776878517343600),(0,52,52,2906777320188529650800),(0,1,53,367005397357248620645),(0,15,53,65339047345081894820),(0,17,53,134904966894260162810),(0,19,53,71326864067093959165),(0,0,54,2454857928356182862400),(0,18,54,94631579789454096800),(0,22,54,23167790207400429543200),(0,29,54,14398580541771149760),(0,35,54,34335877882078753280),(0,48,54,415164362825105793200),(0,49,54,2799371805178987082400),(2,0,0,547509653156128878592),(2,1,0,1375945026799340543744),(2,2,0,482515940545468411392),(2,3,0,114732237356045635040),(2,4,0,96403762319887396640),(2,5,0,218858424234921476352),(2,6,0,475537938008366117056),(2,7,0,740636324148785671008),(2,8,0,1478038712543904479296)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num108: Check ctx108 sq108 p108 ts108:=by decide +kernel
lemma node108(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx108):False:=close w nn cap bad ctx108 sq108 g p108 ts108 num108
lemma node106(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx106):False:=by
 rcases guardSplit w ctx106 g 569 with h|h
 · exact node107 w nn cap bad h
 · exact node108 w nn cap bad h
private def sq109:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p109:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(53,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,2,[(21,2),(22,2),(48,1),(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,2,[(21,2),(22,2),(48,1),(53,1)]⟩]
private def ts109:List QTerm:=[(0,0,20,102639476805356824882417600),(0,6,20,179834487556675321512499200),(0,9,20,353740846647683552929440),(0,16,21,44150572899410943802094400),(0,21,23,700101239297874227726400),(0,21,24,215765208296944902940800),(0,21,32,205034519212485812789280),(0,22,35,319316414468941228581280),(0,20,36,1016239071633259077043200),(0,21,41,215765208296944902940800),(0,22,41,2703861224472148408850240),(0,22,45,1164472348972862540511680),(0,1,47,297139819679219920764845),(0,3,47,44483857919853461705990),(0,15,47,381959373471088927803325),(0,41,47,107882604148472451470400),(0,1,48,563751104326263230697750),(0,3,48,283123365142996420173395),(0,15,48,2212429666432272208491600),(0,17,48,1131112712415346391438215),(0,8,49,277428412596724221539961600),(0,10,49,157631691045134086436076000),(0,23,49,152806648347513620651280),(0,35,49,69525476438232207597520),(0,47,49,26786413152590132768499600),(0,7,50,182381889233775605861600),(0,44,50,62180459468502287478400),(0,1,51,671595284199166840920140),(0,13,51,597020602138349992216935),(0,17,51,1010581854574760407397230),(0,19,51,1002489416870841155908015),(0,20,51,12316537235349778434800800),(0,24,51,622192165842907078897920),(0,1,52,158121756260003863845600),(0,24,52,107882604148472451470400),(0,32,52,550629785886147354989280),(0,34,52,45702144679970163992000),(0,0,53,142501861632888433063304800),(0,7,53,738853196938452156191280),(0,51,53,41261301715178927868944000),(2,0,0,15519575370619432238750336),(2,1,0,987023820168039847439488),(2,2,0,1514748050098297463566368),(2,3,0,2971191463698023547579328),(2,4,0,8695244781020509162642112),(2,5,0,8624568286871077672617216),(2,6,0,5548568251934484430799232),(2,7,0,2238243449196749592092096),(2,8,0,5935575763453226356702144),(2,9,0,535675158420445629702688),(2,10,0,3334076178107339909863712),(1,0,0,315263382090268172872152000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num109: Check ctx109 sq109 p109 ts109:=by decide +kernel
lemma node109(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx109):False:=close w nn cap bad ctx109 sq109 g p109 ts109 num109
lemma node105(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx105):False:=by
 rcases guardSplit w ctx105 g 103 with h|h
 · exact node106 w nn cap bad h
 · exact node109 w nn cap bad h
private def sq111:List LRow:=[]
private def p111:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(50,1)]⟩]
private def ts111:List QTerm:=[(0,0,20,194651310077723387200),(0,2,20,73923512879328161600),(0,6,20,84842667438853688000),(0,8,20,84842667438853688000),(0,10,20,6188768927760755200),(0,14,20,92072425439862078400),(0,16,20,13418526928769145600),(0,18,20,76782412591897872000),(0,21,23,76569323794204320),(0,22,29,230799127012130080),(0,22,41,2718966726935090400),(0,22,45,1003980335415558560),(0,1,47,827793222658354080),(0,9,47,38679805798504720),(0,41,47,14867370598268640),(0,15,48,2054124498015236960),(0,17,48,90076623014746240),(0,22,48,42749402869242660800),(0,1,49,9950933342254815),(0,7,49,104965547524708265),(0,19,49,19339902899252360),(0,24,49,6487637257422480),(0,2,50,11618809706975128000),(0,8,50,1725821546430684000),(0,10,50,18027138682863593600),(0,12,50,74836226492640959200),(0,14,50,46036212719931039200),(0,16,50,31253893522848268800),(0,40,50,85796405981225840),(0,1,51,487147596706875680),(0,4,51,52331167577899131200),(0,5,52,1587794455391001840),(0,10,52,3614879000504195200),(0,12,52,6709263464384572800),(0,14,52,3614879000504195200),(0,23,52,258039536996225840),(0,25,52,47439838639114720),(0,1,53,3360607649358026325),(0,19,53,14039475519090635),(2,0,0,2293124022636303424),(2,1,0,13091654270599528800),(2,2,0,1943155373248140768),(2,3,0,7144749600190043712),(2,4,0,360542773657271872),(2,5,0,8220477456444749344),(2,6,0,2033115301964018304),(2,7,0,3171966954958841216),(2,8,0,1289320977013183488),(2,9,0,2416823749564868992)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num111: Check ctx111 sq111 p111 ts111:=by decide +kernel
lemma node111(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx111):False:=close w nn cap bad ctx111 sq111 g p111 ts111 num111
private def sq112:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p112:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(49,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(52,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(53,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(53,1)]⟩,⟨⟨1,1,39,6,0,103⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,2,[(21,2),(22,2),(48,1),(53,1)]⟩,⟨⟨1,1,353,1,0,355⟩,2,[(21,2),(22,2),(48,1),(53,1)]⟩,⟨⟨1,1,99,8,0,355⟩,2,[(21,2),(22,2),(48,1),(53,1)]⟩]
private def ts112:List QTerm:=[(0,0,20,854418610825136000),(0,21,23,1538201817149840),(0,21,33,627621438361280),(0,22,41,6429626855866240),(0,22,45,1675158294270480),(0,1,47,1443028150515880),(0,6,47,79593702359656400),(0,23,47,1207521260376120),(0,25,47,470125604878720),(0,29,47,69338891809880),(0,10,48,59624036644321600),(0,15,48,4132697690575440),(0,4,49,76651936422206000),(0,8,49,364183913460980800),(0,8,50,265200232602444000),(0,12,50,88984928105246800),(0,44,50,520966741360720),(0,1,51,1839090763920065),(0,4,51,278920431697176000),(0,17,51,618648005365855),(0,0,52,148992338739829600),(0,10,52,182091956730490400),(0,20,52,48290610662332800),(0,22,52,338320343904300000),(0,43,52,254161108749120),(0,48,52,54877805384271400),(0,52,52,94674656564099600),(0,0,53,292217606417468000),(0,20,53,89901991321022000),(0,48,53,237691758890841800),(0,51,53,179648135845161800),(0,52,53,17840985772663200),(2,0,0,11632596620056336),(2,1,0,26449265219682816),(2,2,0,4033757752754768),(2,3,0,13317837279207200),(2,4,0,30240939971488912),(2,5,0,7283678269219616),(2,6,0,4898716803446752),(2,7,0,6087959066207664),(2,8,0,1020348595507776),(2,9,0,1417281169906336),(2,10,0,16066658706212816),(2,11,0,8441403379249488),(1,0,0,70864058495316800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num112: Check ctx112 sq112 p112 ts112:=by decide +kernel
lemma node112(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx112):False:=close w nn cap bad ctx112 sq112 g p112 ts112 num112
lemma node110(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx110):False:=by
 rcases guardSplit w ctx110 g 103 with h|h
 · exact node111 w nn cap bad h
 · exact node112 w nn cap bad h
lemma node104(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx104):False:=by
 rcases guardSplit w ctx104 g 121 with h|h
 · exact node105 w nn cap bad h
 · exact node110 w nn cap bad h
private def sq114:List LRow:=[getrow #[(-1719),1138,1215,(-1670),(-1670),(-121),(-859),884,1325,1477]]
private def p114:List PItem:=[⟨⟨2,1,354,0,2,0⟩,1,[]⟩,⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(50,1)]⟩]
private def ts114:List QTerm:=[(0,0,20,19804082708828628814650),(0,6,20,69918037484689715992000),(0,8,20,69918037484689715992000),(0,10,20,12552807154493478038400),(0,14,20,48009956249685097408250),(0,18,20,36042496088279357302400),(0,10,21,12714240408622408608000),(0,21,23,542616990398195734560),(0,21,24,73808541591610113920),(0,22,29,122481131600984600320),(0,21,32,23431424288142912000),(0,20,35,17378818074650436925),(0,20,36,72537607341769656000),(0,21,41,73808541591610113920),(0,22,41,596448421705915340800),(0,22,45,817000464201432985280),(0,11,47,39798730240485310400),(0,15,48,696251486218274847010),(0,19,48,189519288221172193790),(0,1,49,60953544423506355860),(0,13,49,32480829829816324140),(0,2,50,31214965880753129908800),(0,4,50,9995365101190028979200),(0,6,50,1905941436796519534400),(0,8,50,1905941436796519534400),(0,10,50,8659566929804931760000),(0,12,50,19696517729221453436800),(0,13,51,38529750868454910400),(0,20,51,25768429549010728952925),(0,21,51,9454885517172939081600),(0,22,51,57555082106595734863200),(0,37,51,5599514273096721600),(0,48,51,32613437532085928590800),(0,51,51,6066101021750541096800),(0,1,52,861258997299505319430),(0,15,52,245050474108192577675),(0,17,52,205293693168059888995),(0,19,52,81163699264604106700),(0,51,52,10458093645045044765200),(2,0,0,125748753734311860864),(2,1,0,615642071627636789696),(2,2,0,5220891994904028330624),(2,3,0,751100101437495697216),(2,4,0,2374495109589987876224),(2,5,0,2290398878709699170944),(2,6,0,1490960731730473504576),(2,7,0,810802840246385677184),(2,8,0,208715375009389732224),(1,0,0,7539655001846400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num114: Check ctx114 sq114 p114 ts114:=by decide +kernel
lemma node114(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx114):False:=close w nn cap bad ctx114 sq114 g p114 ts114 num114
private def sq115:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p115:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(50,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(50,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(51,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(51,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,2,[(21,2),(22,2),(48,1),(52,1)]⟩,⟨⟨1,1,353,1,0,355⟩,2,[(21,2),(22,2),(48,1),(52,1)]⟩,⟨⟨1,1,323,5,0,355⟩,2,[(21,2),(22,2),(48,1),(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,2,[(21,2),(22,2),(48,1),(52,1)]⟩]
private def ts115:List QTerm:=[(0,0,20,87102400052439339600),(0,6,20,9773741690338073600),(0,10,21,14507897821595578000),(0,21,23,600782081583148200),(0,21,24,51440745738621440),(0,21,25,51440745738621440),(0,20,35,353547827408494200),(0,22,37,60009098990348960),(0,22,41,120889481162122960),(0,20,45,102077729825076920),(0,22,45,511445415531567080),(0,20,46,50740489931192920),(0,1,47,87272805399554240),(0,2,47,2734013874584957200),(0,16,47,23629689807499962800),(0,22,47,13436428876679446900),(0,25,47,25720372869310720),(0,34,47,57669898542907630),(0,40,47,25720372869310720),(0,2,48,2609071291984303600),(0,10,48,4810513488213270600),(0,8,49,21914561446304899400),(0,24,49,38178678477883100),(0,12,50,36561637672553482000),(0,50,50,7820074949445991200),(0,0,51,12086880058471412800),(0,3,51,21472809094429465),(0,5,51,612507544463263475),(0,35,51,35003395419369870),(0,45,51,31949525673596910),(0,46,51,66038294510235960),(0,48,51,32085885071991582150),(0,0,52,25251471648113244400),(0,21,52,24643687737672609000),(0,35,52,93832575198021830),(0,44,52,76759237781849180),(0,48,52,22649176397103683050),(2,0,0,2402872607436022152),(2,1,0,959758177489322376),(2,2,0,1901511461894495216),(2,3,0,807980729253683944),(2,4,0,480509901097377352),(2,5,0,1211968624945115600),(2,6,0,242816395119336516),(2,7,0,340553812022717252),(2,8,0,1408946004386572800),(2,9,0,181284151587631888),(2,10,0,3657189219506776704),(2,11,0,281349818357823032),(2,12,0,273694419028647448),(1,0,0,11567272612637060000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num115: Check ctx115 sq115 p115 ts115:=by decide +kernel
lemma node115(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx115):False:=close w nn cap bad ctx115 sq115 g p115 ts115 num115
lemma node113(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx113):False:=by
 rcases guardSplit w ctx113 g 103 with h|h
 · exact node114 w nn cap bad h
 · exact node115 w nn cap bad h
lemma node103(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx103):False:=by
 rcases guardSplit w ctx103 g 632 with h|h
 · exact node104 w nn cap bad h
 · exact node113 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq119:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p119:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(50,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(22,2),(48,1),(52,2)]⟩]
private def ts119:List QTerm:=[(0,0,20,54433420545252823040),(0,2,20,1073608040241192960),(0,4,20,44957762816647116800),(0,6,20,22643140467503452160),(0,8,20,5215797336764764160),(0,12,20,21771601208042260480),(0,0,21,13295431373648144320),(0,6,21,17427343130738688000),(0,14,21,19512001890961827840),(0,16,21,27103064975715170240),(0,9,22,756104482037735040),(0,17,22,54241373790445184),(0,19,22,276995874507551488),(0,22,25,81182317164016640),(0,21,27,35654007887228896),(0,22,29,260222400184284160),(0,21,33,12450845302135808),(0,22,45,279444381684264960),(0,1,47,50238666802128896),(0,32,47,42209235090901504),(0,1,48,72249956603493984),(0,9,48,54460447283558400),(0,15,48,864904165294499104),(0,17,48,204941846985121024),(0,19,48,132968850354475904),(0,30,48,45861429291417600),(0,32,48,15558756262355456),(0,9,49,108920894567116800),(0,1,50,16298009234085357),(0,9,50,37830560702328960),(0,15,50,262761800251486592),(0,17,50,176988086034997267),(0,24,50,77718743567063040),(0,26,50,28581606373089296),(0,43,50,154309046628332528),(0,49,50,3373403305235345920),(0,26,51,20250910136723456),(0,49,51,1722538547726190080),(0,2,52,32204078664657684480),(0,5,52,187512723615767232),(0,11,52,34561710179768640),(0,16,52,3241000044884920320),(0,25,52,91722858582835200),(0,50,52,7700935866905044480),(0,51,52,591415151851450880),(2,0,0,4430214056229728256),(2,1,0,299758133436205056),(2,2,0,590662451109679104),(2,3,0,348546862614773760),(2,4,0,130705073480540160),(2,5,0,1187233208331663360),(1,0,0,29533122555483955200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num119: Check ctx119 sq119 p119 ts119:=by decide +kernel
lemma node119(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx119):False:=close w nn cap bad ctx119 sq119 g p119 ts119 num119
private def sq123:List LRow:=[getrow #[0,1,0,0,0,(-1),0,0,0,0],getrow #[0,1,0,0,0,0,(-1),0,0,0]]
private def p123:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(52,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(53,1)]⟩]
private def ts123:List QTerm:=[(0,10,21,30090024137176000),(0,16,21,35853742737542400),(0,9,22,878457276740160),(0,21,33,217168544618240),(0,22,41,61503334190240),(0,22,45,463148081434080),(0,1,47,208388353120240),(0,15,47,55686339643085),(0,19,47,51907366885705),(0,30,47,48955505418080),(0,32,47,78959258477040),(0,36,47,47853062608640),(0,1,48,269452843489870),(0,15,48,397862036459615),(0,17,48,335328160042925),(0,9,49,445950297591510),(0,22,49,25020168546720800),(0,49,49,7161410508206800),(0,17,50,538690756115585),(0,19,50,13089739447465),(0,32,50,244768803115760),(0,36,50,199665106443200),(0,1,51,342428987932470),(0,15,51,275723879946995),(0,19,51,6655570758295),(0,26,51,360652597920),(0,32,51,60956225268640),(0,48,52,12093352197502800),(0,49,52,15840886807802800),(0,15,53,279317368655345),(0,17,53,825923025156145),(0,19,53,101049338313380),(0,50,54,26478555570404000),(0,9,55,419758471766970),(0,22,55,50812879791700000),(0,29,55,22056274378560),(0,55,55,11393303547895600),(2,0,0,1378008798890848),(2,1,0,3426729866050080),(2,2,0,2313312129586560),(2,3,0,1321645945387552),(2,4,0,1532435959198112),(2,5,0,128475433742656),(2,6,0,828935005098368),(2,7,0,134375142897696),(2,8,0,4740326559008288),(1,0,0,4868598378966400),(1,1,0,36578151875952000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num123: Check ctx123 sq123 p123 ts123:=by decide +kernel
lemma node123(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx123):False:=close w nn cap bad ctx123 sq123 g p123 ts123 num123
private def sq124:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p124:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(52,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(53,1)]⟩]
private def ts124:List QTerm:=[(0,4,21,3720194227288732800),(0,16,21,2398648942576195200),(0,3,22,36832042399838100),(0,15,22,80435731132902730),(0,17,22,8903058829936910),(0,21,23,33158230028320640),(0,21,32,9743086291469120),(0,22,41,51660229467637280),(0,22,45,87532424818359520),(0,1,47,54402553163729150),(0,15,47,3210742500412850),(0,15,48,37006768017929525),(0,17,48,19003942725475185),(0,2,49,446183820164972800),(0,9,49,16701665268612880),(0,29,49,4169986195430560),(0,41,49,1919116761760960),(0,45,49,7575326303976960),(0,49,49,993330385878009600),(0,17,50,64624931647279900),(0,19,50,19232210638265690),(0,1,51,28558160325116250),(0,34,51,12220761108489600),(0,17,52,9273539744688660),(0,48,52,311084123492340000),(0,1,53,32939500150071080),(0,15,53,7561180263109945),(0,17,53,132185641337762145),(0,19,53,7248418988199000),(0,46,53,2842259607981600),(0,4,54,353585175905259200),(0,16,54,1993945264839219200),(0,34,54,2739215592169280),(0,51,54,256859400033028000),(0,13,55,7263734828132400),(0,24,55,26262786450180640),(0,28,55,1466203037188160),(2,0,0,195092606645662784),(2,1,0,333839479641125056),(2,2,0,54823233743591872),(2,3,0,340861366628765440),(2,4,0,100911016442874688),(2,5,0,26089983758524320),(2,6,0,184650336345478560),(2,7,0,150716493586872000),(2,8,0,564069182924531520),(1,0,0,11786253567948192000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num124: Check ctx124 sq124 p124 ts124:=by decide +kernel
lemma node124(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx124):False:=close w nn cap bad ctx124 sq124 g p124 ts124 num124
lemma node122(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx122):False:=by
 rcases guardSplit w ctx122 g 327 with h|h
 · exact node123 w nn cap bad h
 · exact node124 w nn cap bad h
private def sq125:List LRow:=[getrow #[0,1,0,0,0,0,(-1),0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p125:List PItem:=[⟨⟨2,1,39,6,8,0⟩,1,[]⟩,⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨0,2,121,9,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(53,1)]⟩]
private def ts125:List QTerm:=[(0,7,20,1722248043509708),(0,1,21,1156397992782604),(0,2,21,43687945511541760),(0,4,21,896056819438168960),(0,8,21,703182625614268800),(0,10,21,45490189218897280),(0,3,22,120846867012300),(0,21,41,2250647045540608),(0,22,41,2299481263009216),(0,22,45,4580358979923584),(0,1,47,7317950309418034),(0,15,47,844297683493720),(0,1,48,1273485597875062),(0,15,48,1532277404593766),(0,17,48,1869130128497632),(0,2,49,301560193185954560),(0,9,49,2650193054590626),(0,11,49,304536483142606),(0,12,49,207120417913048640),(0,22,49,239391517981817600),(0,29,49,778852294659680),(0,20,50,208225524986885120),(0,24,50,2939161235630432),(0,28,50,71432578684512),(0,1,51,7051120441920327),(0,15,51,3256955770994439),(0,17,51,986982845555564),(0,19,51,861124021754854),(0,24,51,725157070951456),(0,36,51,2262750346153440),(0,49,51,127068563776995920),(0,3,52,4375780742747700),(0,47,52,94339872420752880),(0,48,52,84760805275987920),(0,49,52,41860102775126000),(0,1,53,2709636301519862),(0,9,53,4436204176253850),(0,17,53,10067081388852202),(0,22,53,6610042586347200),(0,8,54,550121845631744800),(0,20,54,120589543878218400),(0,24,54,1397030263799456),(0,28,54,168499557514480),(2,0,0,840750805230336),(2,1,0,12093669250290112),(2,2,0,14049723672854528),(2,3,0,18544566493829376),(2,4,0,28391706728024640),(2,5,0,65113440671547840),(1,0,0,661145085352752000),(1,1,0,735738209508931200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num125: Check ctx125 sq125 p125 ts125:=by decide +kernel
lemma node125(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx125):False:=close w nn cap bad ctx125 sq125 g p125 ts125 num125
lemma node121(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx121):False:=by
 rcases guardSplit w ctx121 g 601 with h|h
 · exact node122 w nn cap bad h
 · exact node125 w nn cap bad h
private def sq126:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p126:List PItem:=[⟨⟨2,1,101,1,8,0⟩,1,[]⟩,⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(53,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(53,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(53,1)]⟩]
private def ts126:List QTerm:=[(0,1,21,357976267727967580),(0,4,21,5018272527914657600),(0,6,21,54825510756140673600),(0,19,21,146092600139613220),(0,3,22,341552345595341330),(0,10,22,6634077569595888000),(0,13,22,1074178261994296580),(0,15,22,136342309837764530),(0,17,22,124810548185618680),(0,21,24,411580667255151520),(0,21,32,34493751538386880),(0,22,35,236449727292568640),(0,21,41,123025347485990080),(0,22,41,410265860790203360),(0,22,45,395323564412674240),(0,20,46,116308716378982880),(0,1,47,60681454255696960),(0,15,47,150870109801409760),(0,15,48,87531485969465980),(0,17,48,261617057641580900),(0,2,49,8686282366426786400),(0,22,49,3889337667455479200),(0,49,49,23118936840116154400),(0,17,50,355144022687304720),(0,20,50,24139217568225561600),(0,36,50,44265797973801600),(0,1,51,309720891534108725),(0,3,51,222692077080197910),(0,4,51,10674991872377077600),(0,13,51,10781212082759045),(0,34,51,179401618751559600),(0,49,51,3342753840890428400),(0,21,53,1387961414032275200),(0,48,53,18599631455035023200),(0,50,53,12061946742434356800),(2,0,0,168210032300446080),(2,1,0,626000160150432896),(2,2,0,2435239655620501984),(2,3,0,4035449959019476864),(2,4,0,743067268489054976),(2,5,0,11826638151793824),(2,6,0,406647203888162816),(2,7,0,601817581818899136),(2,8,0,576693215613300800),(2,9,0,1319760484102355776),(2,10,0,3208311289522703488),(1,0,0,100886248975486921600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num126: Check ctx126 sq126 p126 ts126:=by decide +kernel
lemma node126(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx126):False:=close w nn cap bad ctx126 sq126 g p126 ts126 num126
lemma node120(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx120):False:=by
 rcases guardSplit w ctx120 g 358 with h|h
 · exact node121 w nn cap bad h
 · exact node126 w nn cap bad h
lemma node118(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx118):False:=by
 rcases guardSplit w ctx118 g 355 with h|h
 · exact node119 w nn cap bad h
 · exact node120 w nn cap bad h
private def sq128:List LRow:=[]
private def p128:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(21,2),(22,2),(48,1),(52,2)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(50,1),(51,1),(52,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(50,1),(51,1),(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(50,1),(51,1),(52,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(50,1),(51,1),(52,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(50,1),(51,1),(52,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(22,2),(52,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(22,2),(48,1),(50,1),(51,1),(52,2)]⟩]
private def ts128:List QTerm:=[(0,16,21,12169509820264000),(0,6,22,53932058642985600),(0,9,22,544357447978720),(0,21,23,425958412038240),(0,21,24,34852030520160),(0,22,29,374013580986560),(0,21,32,34852030520160),(0,22,38,22308037159200),(0,21,41,34852030520160),(0,22,41,325267386150080),(0,22,45,921930198146880),(0,1,47,1074627667273995),(0,15,47,38029718188325),(0,1,48,269709766123115),(0,15,48,1026118793707930),(0,17,48,345574708641995),(0,12,49,27915017837910800),(0,49,49,13957508918955400),(0,4,50,64603109935952400),(0,7,50,93839937361920),(0,28,50,11154018579600),(0,30,50,264883208920800),(0,0,51,71395835565748000),(0,5,51,99221787364240),(0,6,51,3310942899415200),(0,8,51,20444596407446400),(0,14,51,12240577967190400),(0,16,51,9395697809547200),(0,2,52,71062580387446400),(0,6,52,1460449298754000),(0,8,52,18594102806785200),(0,14,52,13701027265944400),(0,16,52,24670877334644800),(0,18,52,4771392198169200),(0,34,52,24174462791480),(2,0,0,2378238267574288),(2,1,0,3596066833616560),(2,2,0,1358744602681840),(2,3,0,2331060627613232),(2,4,0,873210517111152),(2,5,0,685346140321248),(2,6,0,2133671816166992),(2,7,0,1326521486787104),(2,8,0,2365706986812288),(2,9,0,242143889165408),(2,10,0,807401700867968)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num128: Check ctx128 sq128 p128 ts128:=by decide +kernel
lemma node128(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx128):False:=close w nn cap bad ctx128 sq128 g p128 ts128 num128
private def sq130:List LRow:=[]
private def p130:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,120,0,0,121⟩,1,[(51,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(52,1)]⟩]
private def ts130:List QTerm:=[(0,0,20,34023127352662002827200),(0,12,20,2007716706838052940800),(0,17,20,8503767623839772640),(0,1,21,40604672120053263200),(0,21,23,50591426998243960800),(0,21,32,11771817289201488160),(0,21,33,8500756375245209920),(0,20,36,20427236994284633120),(0,22,45,46437117542767086240),(0,1,47,115770390087519526165),(0,9,47,115561264777243514400),(0,15,47,15493284139303156235),(0,1,48,46782956356481526060),(0,15,48,152701778730916061020),(0,17,48,41280060107590621640),(0,22,48,890178486347136681600),(0,2,49,1985560946149896534400),(0,6,49,6690859611740706032800),(0,9,49,160354314307666358880),(0,45,49,24379235935529479760),(0,49,49,794373487970684158000),(0,1,50,70659401465933132970),(0,12,50,1376858173048688104800),(0,15,50,22186956300553401640),(0,17,50,27018469216749694430),(0,26,50,27362111775736910080),(0,6,51,953720426519228266400),(0,14,51,123683193532191921600),(0,18,51,953720426519228266400),(0,25,51,26185991432135471280),(0,33,51,26070040470499334880),(0,37,51,13285952748940146960),(0,48,52,1383616124245242432800),(0,52,52,651765629950397350000),(0,6,53,6361972444752890940000),(0,9,53,68351594001625945440),(0,29,53,11293639410066649040),(0,41,53,91652205676513986000),(0,45,53,640350932918746000),(0,53,53,445089243173568340800),(2,0,0,80758277682552399840),(2,1,0,835294863554321020032),(2,2,0,253966945768096260160),(2,3,0,248832072147678778816),(2,4,0,193757745225731254624),(2,5,0,237162351944998712384),(2,6,0,502429742629359779776),(2,7,0,263631148894784398432),(2,8,0,414747913236982558528),(2,9,0,173580049366423787968)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num130: Check ctx130 sq130 p130 ts130:=by decide +kernel
lemma node130(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx130):False:=close w nn cap bad ctx130 sq130 g p130 ts130 num130
private def sq132:List LRow:=[]
private def p132:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(53,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(53,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(54,1)]⟩]
private def ts132:List QTerm:=[(0,21,23,1694113955097460320),(0,22,27,152629923831006720),(0,21,33,361457677248064480),(0,21,34,616856654343788480),(0,20,36,361457677248064480),(0,22,41,5649143779294732480),(0,22,45,1979980303413115360),(0,1,47,4675751667037484880),(0,6,47,7354257836403392000),(0,23,47,153332343794516560),(0,25,47,93333523702447520),(0,29,47,269721706980297440),(0,1,48,210117675917666370),(0,15,48,1048595218118424750),(0,22,48,54393854248651062400),(0,2,49,156673040995505164800),(0,6,49,8086432433024076800),(0,9,49,903644193120161200),(0,4,50,145469002122072485600),(0,17,50,676605500203112960),(0,20,50,26419375391337429600),(0,50,50,12413874467459542000),(0,5,51,3409625354734407760),(0,10,51,33909839894534732000),(0,47,51,4991513297659194800),(0,51,51,8668642215860890800),(0,51,52,3677128918201696000),(0,7,53,96504314183921680),(0,8,53,90931464897966967200),(0,12,53,45581353235391144000),(0,14,53,46642513336370598400),(0,44,53,243670253499239120),(0,1,54,1485845938669836465),(0,17,54,6880864875012683695),(0,22,54,168897541328772923200),(2,0,0,23283167211926640224),(2,1,0,8760894369008178944),(2,2,0,1390684751303900768),(2,3,0,2493836107508301888),(2,4,0,6764861712673020000),(2,5,0,3053390066644997376),(2,6,0,15865004822986694848),(2,7,0,945215286685828768),(2,8,0,4847210961704807040),(2,9,0,1794421071574051584),(2,10,0,20766127504665978560)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num132: Check ctx132 sq132 p132 ts132:=by decide +kernel
lemma node132(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx132):False:=close w nn cap bad ctx132 sq132 g p132 ts132 num132
private def sq133:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p133:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(53,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(54,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(54,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(54,1)]⟩]
private def ts133:List QTerm:=[(0,21,23,8387840317110720),(0,21,24,7380968327212000),(0,21,33,16108437066114080),(0,21,41,7380968327212000),(0,22,41,92310045895031360),(0,22,45,35550827381400640),(0,1,47,39987312269902240),(0,6,47,56283551253590400),(0,22,47,449137246165044800),(0,23,47,10287214934033040),(0,25,47,891364974571920),(0,29,47,4282068494287120),(0,33,47,5469662685983200),(0,1,48,9839969687055050),(0,10,48,153021691692361600),(0,15,48,25679178886990205),(0,17,48,26390539732006345),(0,22,48,352052611644159200),(0,29,49,10939325371966400),(0,49,49,169559543265479200),(0,4,50,5199566728980664000),(0,17,50,22260930970131600),(0,20,50,926160116421733600),(0,0,51,386090758691449600),(0,5,51,55177769273085520),(0,14,51,667230976263110400),(0,20,51,146528117329210400),(0,35,51,10593878188008240),(0,51,51,378737771169365200),(0,49,52,582131462945341200),(0,40,53,2096721264635680),(0,44,53,8842604107330720),(0,21,54,3301757536766904000),(0,48,54,1782058949193042000),(0,49,54,77069381586144000),(2,0,0,326047605330307264),(2,1,0,201393149533606656),(2,2,0,102824503955877440),(2,3,0,13564763461238336),(2,4,0,164222447553601664),(2,5,0,41569436413472320),(2,6,0,178147100609365248),(2,7,0,55243018198356832),(2,8,0,79929729949444608),(2,9,0,127206007965558112),(2,10,0,85070355686942912),(2,11,0,119240579166068416),(2,12,0,177113326946168992),(1,0,0,3142137112506566400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num133: Check ctx133 sq133 p133 ts133:=by decide +kernel
lemma node133(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx133):False:=close w nn cap bad ctx133 sq133 g p133 ts133 num133
lemma node131(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx131):False:=by
 rcases guardSplit w ctx131 g 358 with h|h
 · exact node132 w nn cap bad h
 · exact node133 w nn cap bad h
lemma node129(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx129):False:=by
 rcases guardSplit w ctx129 g 357 with h|h
 · exact node130 w nn cap bad h
 · exact node131 w nn cap bad h
lemma node127(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx127):False:=by
 rcases guardSplit w ctx127 g 355 with h|h
 · exact node128 w nn cap bad h
 · exact node129 w nn cap bad h
lemma node117(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx117):False:=by
 rcases guardSplit w ctx117 g 121 with h|h
 · exact node118 w nn cap bad h
 · exact node127 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq136:List LRow:=[]
private def p136:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(50,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(52,1)]⟩]
private def ts136:List QTerm:=[(0,0,20,5179857467905470312000),(0,6,20,1774172309691612672000),(0,10,20,176490714915110280000),(0,12,20,137328230526559152000),(0,4,21,545563605936676617600),(0,6,21,932792707655237587200),(0,10,21,1352245067140934400),(0,16,21,546399439546951468800),(0,21,23,10288418527798080000),(0,22,38,1978498237647656720),(0,21,41,4428313694928289920),(0,22,41,9750509676621132400),(0,20,43,4604165475339161280),(0,22,45,20620038586322065200),(0,1,47,18365208050925792870),(0,9,47,2810565216803662590),(0,11,47,100186228784139450),(0,19,47,60439320339016370),(0,30,47,1477955064121072480),(0,44,47,2366791761518873760),(0,1,48,4184354175308460575),(0,9,48,5544288467786289600),(0,15,48,27304623580516436595),(0,17,48,7385969132882292730),(0,19,48,4609609529727374660),(0,22,48,391894716891739199600),(0,2,49,574388032744045036000),(0,4,49,170491562068933210400),(0,9,49,11088576935572579200),(0,14,49,24773065548014752800),(0,16,49,63935549936565880800),(0,3,50,1277160276769689390),(0,5,50,16539214776409265970),(0,35,50,3501197453714929440),(0,45,50,1225579556036969280),(0,46,50,5399981425806826320),(0,48,50,345493980180742464400),(0,6,51,911052145176034428000),(0,9,51,10118565487678376480),(0,29,51,2206880919510754880),(0,51,51,67546482831042656800),(0,1,52,179641763853854065),(0,2,52,268803505013026512000),(0,11,52,11644165662199283615),(0,40,52,6185040464315818000),(0,51,52,142798417678051114400),(2,0,0,57868663438031261280),(2,1,0,140029173683785359840),(2,2,0,91733783974356502080),(2,3,0,9314404625880966528),(2,4,0,26169041567951286912),(2,5,0,138383604708945952320)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num136: Check ctx136 sq136 p136 ts136:=by decide +kernel
lemma node136(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx136):False:=close w nn cap bad ctx136 sq136 g p136 ts136 num136
private def sq137:List LRow:=[getrow #[1,0,0,0,0,0,0,(-1),0,0],getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p137:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(50,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(52,1)]⟩]
private def ts137:List QTerm:=[(0,2,20,20490347272099910400),(0,6,20,63010764620683214400),(0,12,20,19353235978682611200),(0,9,21,445999241870863200),(0,9,22,215451900341496000),(0,20,25,56900108573418240),(0,21,25,12957402896287200),(0,20,26,12456612339107040),(0,20,43,58330817465656320),(0,22,45,31923584241213600),(0,1,47,117694553705258400),(0,1,48,459237123097719525),(0,9,48,230693078905102125),(0,11,48,54812477199134520),(0,15,48,124183713477840840),(0,17,48,479699164940541390),(0,2,49,20907457795160987200),(0,6,49,28140896272954816800),(0,9,49,262879507523543680),(0,25,49,4771692828840960),(0,41,49,14281821765426800),(0,3,50,41406260865416595),(0,5,50,367357862449870245),(0,6,50,15837092872502191200),(0,16,50,12611594884565278800),(0,21,50,6450601493336936400),(0,27,50,11518714821902400),(0,45,50,80906165971892280),(0,2,51,8600446399181728400),(0,6,51,11861447301908671600),(0,9,51,39322235070986400),(0,29,51,46404029211340760),(0,38,51,79473795724748440),(0,41,51,80612317571974840),(0,45,51,165977233934401160),(0,49,51,5626908233610195600),(0,21,52,14203411524404388000),(0,48,52,3858591199887918000),(0,52,52,8099802169040556000),(2,0,0,1785930110438760000),(2,1,0,501261295763292480),(2,2,0,531871430490087200),(2,3,0,1454329740272093120),(2,4,0,108541845417243680),(2,5,0,298609424700448176),(2,6,0,949761151586020800),(2,7,0,228065128706184624),(2,8,0,2432775095554516928),(2,9,0,1344672651496703392),(1,0,0,13509855580450881600),(1,1,0,85612450335105470400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num137: Check ctx137 sq137 p137 ts137:=by decide +kernel
lemma node137(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx137):False:=close w nn cap bad ctx137 sq137 g p137 ts137 num137
lemma node135(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx135):False:=by
 rcases guardSplit w ctx135 g 355 with h|h
 · exact node136 w nn cap bad h
 · exact node137 w nn cap bad h
private def sq140:List LRow:=[getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p140:List PItem:=[⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(49,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(50,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(51,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(51,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(51,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(52,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(51,1)]⟩]
private def ts140:List QTerm:=[(0,0,20,2264826757833770129684715200),(0,9,20,2179187257716799128880800),(0,12,20,155024734658191918512812800),(0,21,23,2292376928088190854411360),(0,21,24,1206589121631411502056000),(0,20,25,2096573156770081575524800),(0,22,25,3940222585525483182005920),(0,22,29,3473611227067561548040320),(0,21,40,825413660169536563593920),(0,21,44,819914642012819977126080),(0,22,45,8551943016922532111213920),(0,1,47,9005575491554234788048880),(0,19,47,221336117236724293386080),(0,1,48,2723771287440519009596520),(0,15,48,4404457623116867600210115),(0,17,48,5110871867583258518575845),(0,22,48,540151849152095802186097600),(0,30,48,470470712739354330829520),(0,0,49,69102802191454569726299200),(0,9,49,5408748166508804976079520),(0,29,49,3791344211769105039530240),(0,0,50,781712449975404924154916800),(0,3,50,6564677917547176903591100),(0,5,50,13326764328405494186317060),(0,44,51,959189309352291436263520),(0,51,51,148868341733515353486570000),(0,7,52,2487312051326186086191050),(0,11,52,1496413286173441996317430),(0,16,52,132352452679690729333068000),(0,28,52,492719538973585210336800),(0,40,52,354959026091164248995520),(0,44,52,1592715642113133061064480),(0,48,52,250891862345176157511816800),(0,8,53,114625966554984092695320000),(0,23,53,1241973064400344885983520),(0,33,53,4782372588994843500876480),(0,50,53,19584328911648615224268000),(2,0,0,45024414135237401186201728),(2,1,0,6050794223710823000241984),(2,2,0,839837035749659029403584),(2,3,0,4585038662199363707812800),(2,4,0,8608625517317938313248352),(2,5,0,31828985832881936758734080),(2,6,0,9270539897560429344607360),(2,7,0,13373630907488177981471360),(2,8,0,8772895430036989337268704),(2,9,0,29985334138285683642853664),(2,10,0,24190134634335721228347712),(2,11,0,36869918906254234230657440),(2,12,0,17826450675906418394380640),(2,13,0,17813116832413362802503136),(2,14,0,22314981729407359107607456),(2,15,0,42013938672301932182983040),(1,0,0,229251933109968185390640000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num140: Check ctx140 sq140 p140 ts140:=by decide +kernel
lemma node140(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx140):False:=close w nn cap bad ctx140 sq140 g p140 ts140 num140
private def sq141:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p141:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(50,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(50,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(51,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(53,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(51,1)]⟩]
private def ts141:List QTerm:=[(0,0,20,82045359484067860152000),(0,9,20,6443465337664130020),(0,17,20,156517872794457467420),(0,9,22,166377022449912001920),(0,21,25,33765059019944554400),(0,20,35,21845354878628281280),(0,20,43,50513655225334642560),(0,21,44,106777120354520756800),(0,20,45,189655343449053384000),(0,22,45,90518573075424587680),(0,1,47,342921252819615454070),(0,9,47,199815848339176543930),(0,11,47,142677769719576658835),(0,15,47,27373886775696065055),(0,19,47,118176320618193680990),(0,22,47,7992045405038566551200),(0,1,48,280558077091559671215),(0,17,48,285145261648210801825),(0,22,48,27554901714393586804000),(0,0,49,7346026270522649696800),(0,2,49,12673279103959153102400),(0,9,49,401281620400965969200),(0,22,49,17351811207626058322400),(0,29,49,163086188246320514000),(0,0,50,32022642182379039612800),(0,3,50,71188976428191431670),(0,5,50,366145838995975478170),(0,16,50,1911451165197383466400),(0,47,50,4859278162452719494400),(0,48,50,1711627434304604360000),(0,21,51,3960890767810510688800),(0,51,51,9228224322209556011200),(0,3,52,139132543595579591435),(0,13,52,31550871803245283125),(0,21,52,7180791217882978154400),(0,24,52,88365376600968151360),(0,11,53,224724552465450552690),(0,17,53,202531415676516752110),(0,51,53,26993872702312011088000),(2,0,0,983102667097628627040),(2,1,0,1168093798338902599392),(2,2,0,1082922250096460380256),(2,3,0,77869052611033587840),(2,4,0,1276164346548856488064),(2,5,0,896693576489184908448),(2,6,0,643670025351998196736),(2,7,0,693259424160124990240),(2,8,0,371983238504400734176),(2,9,0,512707161770360765760),(2,10,0,598095865951190939168),(2,11,0,1302446633836363784288),(2,12,0,2028596300108234353856),(2,13,0,350184475861520260896),(1,0,0,18599161925220036708800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num141: Check ctx141 sq141 p141 ts141:=by decide +kernel
lemma node141(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx141):False:=close w nn cap bad ctx141 sq141 g p141 ts141 num141
lemma node139(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx139):False:=by
 rcases guardSplit w ctx139 g 625 with h|h
 · exact node140 w nn cap bad h
 · exact node141 w nn cap bad h
private def sq142:List LRow:=[]
private def p142:List PItem:=[⟨⟨0,0,31,7,0,0⟩,1,[(47,1)]⟩,⟨⟨0,0,158,0,0,0⟩,1,[(48,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(49,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(50,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(51,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(51,1)]⟩,⟨⟨1,2,89,5,0,121⟩,1,[(50,1),(51,1),(52,1)]⟩,⟨⟨1,2,57,6,0,121⟩,1,[(50,1),(51,1),(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(51,1)]⟩]
private def ts142:List QTerm:=[(0,0,20,145979087148162168000),(0,17,20,62163756456396960),(0,21,23,288653880761300160),(0,22,29,19669533407581760),(0,21,33,13111517503956320),(0,20,36,120116512546316000),(0,20,43,37103785185502240),(0,22,45,182027993853067200),(0,1,47,641551216706759330),(0,9,47,440520533043860440),(0,11,47,106224501364180870),(0,1,48,107151811357219760),(0,11,48,51743532538265550),(0,15,48,406660252319740420),(0,17,48,363972188906787710),(0,22,48,29505360305889787200),(0,6,49,29419633522072840800),(0,9,49,669056118671960800),(0,22,49,29667718708834460000),(0,25,49,23673463497098800),(0,0,50,13846552117609375200),(0,3,50,288901046751974005),(0,5,50,340311579992589115),(0,16,50,4973100516511756800),(0,27,50,14755114919816960),(0,45,50,66614015025136160),(0,48,50,6142083766972626000),(0,7,51,131969033159081520),(0,24,51,7752608924441200),(0,28,51,245524474331815520),(0,44,51,200221332978474480),(0,2,52,3571509258087152800),(0,10,52,14543172177677552000),(0,17,52,117080237360256525),(0,19,52,39552071421174595),(0,25,52,177299085178859840),(0,50,52,2820245375966663600),(2,0,0,717409328944357184),(2,1,0,2868372686126815680),(2,2,0,575378859068873952),(2,3,0,841206533168299968),(2,4,0,603252068491056992),(2,5,0,1846831981349803456),(2,6,0,1724991621216889440),(2,7,0,253133257095517408),(2,8,0,727611911925406528),(2,9,0,1471858364121372032),(2,10,0,1717895722978189888),(2,11,0,569187046498195712)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num142: Check ctx142 sq142 p142 ts142:=by decide +kernel
lemma node142(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx142):False:=close w nn cap bad ctx142 sq142 g p142 ts142 num142
lemma node138(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx138):False:=by
 rcases guardSplit w ctx138 g 155 with h|h
 · exact node139 w nn cap bad h
 · exact node142 w nn cap bad h
lemma node134(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx134):False:=by
 rcases guardSplit w ctx134 g 357 with h|h
 · exact node135 w nn cap bad h
 · exact node138 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
lemma node11(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx11):False:=by
 rcases guardSplit w ctx11 g 157 with h|h
 · exact node12 w nn cap bad h
 · exact node27 w nn cap bad h
lemma node9(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx9):False:=by
 rcases guardSplit w ctx9 g 601 with h|h
 · exact node10 w nn cap bad h
 · exact node11 w nn cap bad h
lemma node5(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx5):False:=by
 rcases guardSplit w ctx5 g 569 with h|h
 · exact node6 w nn cap bad h
 · exact node9 w nn cap bad h
lemma node33(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx33):False:=by
 rcases guardSplit w ctx33 g 632 with h|h
 · exact node34 w nn cap bad h
 · exact node47 w nn cap bad h
lemma node80(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx80):False:=by
 rcases guardSplit w ctx80 g 143 with h|h
 · exact node81 w nn cap bad h
 · exact node100 w nn cap bad h
lemma node79(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx79):False:=by
 rcases guardSplit w ctx79 g 103 with h|h
 · exact node80 w nn cap bad h
 · exact node101 w nn cap bad h
lemma node78(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx78):False:=by
 rcases guardSplit w ctx78 g 358 with h|h
 · exact node79 w nn cap bad h
 · exact node102 w nn cap bad h
lemma node74(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx74):False:=by
 rcases guardSplit w ctx74 g 155 with h|h
 · exact node75 w nn cap bad h
 · exact node78 w nn cap bad h
lemma node70(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx70):False:=by
 rcases guardSplit w ctx70 g 601 with h|h
 · exact node71 w nn cap bad h
 · exact node74 w nn cap bad h
lemma node56(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx56):False:=by
 rcases guardSplit w ctx56 g 632 with h|h
 · exact node57 w nn cap bad h
 · exact node70 w nn cap bad h
lemma node32(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx32):False:=by
 rcases guardSplit w ctx32 g 121 with h|h
 · exact node33 w nn cap bad h
 · exact node56 w nn cap bad h
lemma node4(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx4):False:=by
 rcases guardSplit w ctx4 g 355 with h|h
 · exact node5 w nn cap bad h
 · exact node32 w nn cap bad h
lemma node3(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx3):False:=by
 rcases guardSplit w ctx3 g 357 with h|h
 · exact node4 w nn cap bad h
 · exact node103 w nn cap bad h
lemma node116(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx116):False:=by
 rcases guardSplit w ctx116 g 632 with h|h
 · exact node117 w nn cap bad h
 · exact node134 w nn cap bad h
lemma node2(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx2):False:=by
 rcases guardSplit w ctx2 g 295 with h|h
 · exact node3 w nn cap bad h
 · exact node116 w nn cap bad h
end ThreeMatchLedger37

end OMA.R_Erdos128_erdos_128_R36_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R36_H1_R1.H1 :=by
 intro w nn cap bad g
 exact OMA.R_Erdos128_erdos_128_R36_H1_R1_H1.ThreeMatchLedger37.node2 w nn cap bad g
