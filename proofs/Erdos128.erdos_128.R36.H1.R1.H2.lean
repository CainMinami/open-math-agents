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
Exact 62-leaf numerical chamber of the 19/160 matching cap, independent kernel-checked original data.
-/
namespace OMA.R_Erdos128_erdos_128_R36_H1_R1_H2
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
private def ctx143 : List LRow := ctx1 ++ [guard 158 true]
private def ctx144 : List LRow := ctx143 ++ [guard 143 false]
private def ctx145 : List LRow := ctx144 ++ [guard 157 false]
private def ctx146 : List LRow := ctx145 ++ [guard 625 false]
private def ctx147 : List LRow := ctx146 ++ [guard 569 false]
private def ctx148 : List LRow := ctx147 ++ [guard 295 false]
private def ctx149 : List LRow := ctx148 ++ [guard 357 false]
private def ctx150 : List LRow := ctx149 ++ [guard 155 false]
private def ctx151 : List LRow := ctx150 ++ [guard 355 false]
private def ctx152 : List LRow := ctx151 ++ [guard 151 false]
private def ctx153 : List LRow := ctx152 ++ [guard 617 false]
private def ctx154 : List LRow := ctx153 ++ [guard 601 false]
private def ctx155 : List LRow := ctx154 ++ [guard 327 false]
private def ctx156 : List LRow := ctx155 ++ [guard 358 false]
private def ctx157 : List LRow := ctx155 ++ [guard 358 true]
private def ctx158 : List LRow := ctx157 ++ [guard 632 false]
private def ctx159 : List LRow := ctx157 ++ [guard 632 true]
private def ctx160 : List LRow := ctx159 ++ [guard 121 false]
private def ctx161 : List LRow := ctx160 ++ [guard 103 false]
private def ctx162 : List LRow := ctx161 ++ [interval 0 449 7183 false]
private def ctx163 : List LRow := ctx162 ++ [interval 5 19 320 false]
private def ctx164 : List LRow := ctx162 ++ [interval 5 19 320 true]
private def ctx165 : List LRow := ctx164 ++ [interval 1 19 320 false]
private def ctx166 : List LRow := ctx164 ++ [interval 1 19 320 true]
private def ctx167 : List LRow := ctx166 ++ [interval 4 19 320 false]
private def ctx168 : List LRow := ctx166 ++ [interval 4 19 320 true]
private def ctx169 : List LRow := ctx168 ++ [interval 9 7 80 false]
private def ctx170 : List LRow := ctx168 ++ [interval 9 7 80 true]
private def ctx171 : List LRow := ctx170 ++ [interval 2 19 320 false]
private def ctx172 : List LRow := ctx170 ++ [interval 2 19 320 true]
private def ctx173 : List LRow := ctx172 ++ [interval 7 7 80 false]
private def ctx174 : List LRow := ctx172 ++ [interval 7 7 80 true]
private def ctx175 : List LRow := ctx174 ++ [interval 6 19 320 false]
private def ctx176 : List LRow := ctx174 ++ [interval 6 19 320 true]
private def ctx177 : List LRow := ctx176 ++ [interval 4 57 640 false]
private def ctx178 : List LRow := ctx176 ++ [interval 4 57 640 true]
private def ctx179 : List LRow := ctx178 ++ [interval 5 57 640 false]
private def ctx180 : List LRow := ctx178 ++ [interval 5 57 640 true]
private def ctx181 : List LRow := ctx180 ++ [interval 5 133 1280 false]
private def ctx182 : List LRow := ctx180 ++ [interval 5 133 1280 true]
private def ctx183 : List LRow := ctx182 ++ [interval 4 133 1280 false]
private def ctx184 : List LRow := ctx182 ++ [interval 4 133 1280 true]
private def ctx185 : List LRow := ctx184 ++ [interval 9 33 320 false]
private def ctx186 : List LRow := ctx184 ++ [interval 9 33 320 true]
private def ctx187 : List LRow := ctx161 ++ [interval 0 449 7183 true]
private def ctx188 : List LRow := ctx160 ++ [guard 103 true]
private def ctx189 : List LRow := ctx159 ++ [guard 121 true]
private def ctx190 : List LRow := ctx154 ++ [guard 327 true]
private def ctx191 : List LRow := ctx153 ++ [guard 601 true]
private def ctx192 : List LRow := ctx152 ++ [guard 617 true]
private def ctx193 : List LRow := ctx151 ++ [guard 151 true]
private def ctx194 : List LRow := ctx150 ++ [guard 355 true]
private def ctx195 : List LRow := ctx149 ++ [guard 155 true]
private def ctx196 : List LRow := ctx148 ++ [guard 357 true]
private def ctx197 : List LRow := ctx147 ++ [guard 295 true]
private def ctx198 : List LRow := ctx146 ++ [guard 569 true]
private def ctx199 : List LRow := ctx198 ++ [guard 357 false]
private def ctx200 : List LRow := ctx199 ++ [guard 295 false]
private def ctx201 : List LRow := ctx200 ++ [guard 355 false]
private def ctx202 : List LRow := ctx201 ++ [guard 617 false]
private def ctx203 : List LRow := ctx201 ++ [guard 617 true]
private def ctx204 : List LRow := ctx200 ++ [guard 355 true]
private def ctx205 : List LRow := ctx199 ++ [guard 295 true]
private def ctx206 : List LRow := ctx198 ++ [guard 357 true]
private def ctx207 : List LRow := ctx145 ++ [guard 625 true]
private def ctx208 : List LRow := ctx207 ++ [guard 569 false]
private def ctx209 : List LRow := ctx208 ++ [guard 357 false]
private def ctx210 : List LRow := ctx209 ++ [guard 295 false]
private def ctx211 : List LRow := ctx210 ++ [guard 632 false]
private def ctx212 : List LRow := ctx210 ++ [guard 632 true]
private def ctx213 : List LRow := ctx209 ++ [guard 295 true]
private def ctx214 : List LRow := ctx208 ++ [guard 357 true]
private def ctx215 : List LRow := ctx207 ++ [guard 569 true]
private def ctx216 : List LRow := ctx215 ++ [guard 295 false]
private def ctx217 : List LRow := ctx216 ++ [guard 355 false]
private def ctx218 : List LRow := ctx216 ++ [guard 355 true]
private def ctx219 : List LRow := ctx218 ++ [guard 617 false]
private def ctx220 : List LRow := ctx218 ++ [guard 617 true]
private def ctx221 : List LRow := ctx215 ++ [guard 295 true]
private def ctx222 : List LRow := ctx144 ++ [guard 157 true]
private def ctx223 : List LRow := ctx222 ++ [guard 569 false]
private def ctx224 : List LRow := ctx223 ++ [guard 357 false]
private def ctx225 : List LRow := ctx224 ++ [guard 151 false]
private def ctx226 : List LRow := ctx224 ++ [guard 151 true]
private def ctx227 : List LRow := ctx223 ++ [guard 357 true]
private def ctx228 : List LRow := ctx222 ++ [guard 569 true]
private def ctx229 : List LRow := ctx228 ++ [guard 103 false]
private def ctx230 : List LRow := ctx228 ++ [guard 103 true]
private def ctx231 : List LRow := ctx143 ++ [guard 143 true]
private def ctx232 : List LRow := ctx231 ++ [guard 569 false]
private def ctx233 : List LRow := ctx232 ++ [guard 295 false]
private def ctx234 : List LRow := ctx233 ++ [guard 625 false]
private def ctx235 : List LRow := ctx234 ++ [guard 617 false]
private def ctx236 : List LRow := ctx234 ++ [guard 617 true]
private def ctx237 : List LRow := ctx233 ++ [guard 625 true]
private def ctx238 : List LRow := ctx237 ++ [guard 157 false]
private def ctx239 : List LRow := ctx237 ++ [guard 157 true]
private def ctx240 : List LRow := ctx232 ++ [guard 295 true]
private def ctx241 : List LRow := ctx240 ++ [guard 625 false]
private def ctx242 : List LRow := ctx241 ++ [guard 355 false]
private def ctx243 : List LRow := ctx241 ++ [guard 355 true]
private def ctx244 : List LRow := ctx243 ++ [guard 617 false]
private def ctx245 : List LRow := ctx243 ++ [guard 617 true]
private def ctx246 : List LRow := ctx240 ++ [guard 625 true]
private def ctx247 : List LRow := ctx246 ++ [guard 355 false]
private def ctx248 : List LRow := ctx246 ++ [guard 355 true]
private def ctx249 : List LRow := ctx248 ++ [guard 617 false]
private def ctx250 : List LRow := ctx248 ++ [guard 617 true]
private def ctx251 : List LRow := ctx231 ++ [guard 569 true]
private def ctx252 : List LRow := ctx251 ++ [guard 355 false]
private def ctx253 : List LRow := ctx252 ++ [guard 295 false]
private def ctx254 : List LRow := ctx252 ++ [guard 295 true]
private def ctx255 : List LRow := ctx251 ++ [guard 355 true]
private def ctx256 : List LRow := ctx255 ++ [guard 295 false]
private def ctx257 : List LRow := ctx256 ++ [guard 625 false]
private def ctx258 : List LRow := ctx257 ++ [guard 157 false]
private def ctx259 : List LRow := ctx257 ++ [guard 157 true]
private def ctx260 : List LRow := ctx256 ++ [guard 625 true]
private def ctx261 : List LRow := ctx260 ++ [guard 157 false]
private def ctx262 : List LRow := ctx260 ++ [guard 157 true]
private def ctx263 : List LRow := ctx255 ++ [guard 295 true]
private def ctx264 : List LRow := ctx263 ++ [guard 617 false]
private def ctx265 : List LRow := ctx263 ++ [guard 617 true]
end ThreeMatchLedger37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq156:List LRow:=[]
private def p156:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(60,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(61,1)]⟩]
private def ts156:List QTerm:=[(0,12,20,25118372225611455633251200),(0,14,20,24426299924100581369755200),(0,10,21,8358413717658564185515200),(0,12,21,57698511917741991863164800),(0,20,23,127997236683321327081920),(0,21,23,693828877789509606613600),(0,20,24,159071073920037318808000),(0,22,41,447903112978460635537280),(0,22,45,554625535526073625350560),(0,17,47,31931507409288189863360),(0,20,47,73968864353608544039200),(0,16,48,10846564032328997650372800),(0,46,48,93468119740004556906000),(0,3,49,601298067777212798743440),(0,9,50,415864190478648037857280),(0,13,51,118687796550656243636640),(0,15,51,81704199170714807355200),(0,34,51,973640600940008950800),(0,4,52,76472533027697130487164000),(0,3,53,113953592618090103327040),(0,49,53,12976197552517184268820000),(0,40,55,291607914284174234078080),(0,52,55,6372856506174335407496800),(0,22,57,66978323420114304775498400),(0,4,58,18772135439987355476095200),(0,48,58,1298706109926623764761600),(0,55,58,3375560026420682017357600),(0,56,58,25796849034654409648474800),(0,2,59,60956347852229351293311200),(0,9,59,368283269095775761469920),(0,5,60,6470081584239903595840),(0,35,60,21022184971845686274240),(0,57,60,36489727375207684293161600),(0,1,61,430001549322413040584785),(0,6,61,47862814336049278998618400),(0,10,61,4179206858829282092757600),(0,12,61,25303363939790057333903200),(0,15,61,23318023332872126864570),(0,17,61,1049486499453943793719525),(0,48,61,18744649813814437202981200),(2,0,0,3205740215767857414564512),(2,1,0,2926577858583758811479008),(2,2,0,3027310559921582901574336),(2,3,0,2073681888990214708786080),(2,4,0,115398772648733302702304),(2,5,0,1095954833952297780627072),(2,6,0,2322180582560341088582400),(2,7,0,141835680763237543907168),(2,8,0,1160799649799756088764000),(2,9,0,2325590800576546075490880),(2,10,0,1029816031047557998832320),(2,11,0,4812734279518914723611200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num156: Check ctx156 sq156 p156 ts156:=by decide +kernel
lemma node156(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx156):False:=close w nn cap bad ctx156 sq156 g p156 ts156 num156
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq158:List LRow:=[]
private def p158:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(60,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,102,8,0,358⟩,1,[(61,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(62,1)]⟩]
private def ts158:List QTerm:=[(0,21,23,6173496946287134517169790),(0,22,41,9608988051347164987320020),(0,22,45,12497744709654516161221330),(0,10,47,490821094047215700156477800),(0,12,47,154492730455107066415666100),(0,47,47,12883337118480469942278225),(0,3,49,2976354943181800283401305),(0,47,49,12883337118480469942278225),(0,9,50,443890703505642143817690),(0,41,50,626852131113582413028890),(0,13,51,1758845030321182328831535),(0,24,52,162688114696369384040435),(0,3,53,9613559335502088097063625),(0,24,53,181282566519277132095465),(0,49,53,42107884617862308071931025),(0,13,54,900659973254499926779205),(0,38,54,443240890714340084967695),(0,40,55,1549844184126494658985875),(0,52,55,117832844965486109536643025),(0,11,56,2547907805702773690776915),(0,34,56,2009357580103195302301765),(0,40,56,408901274677865493195585),(0,10,57,294470394984033985207316250),(0,22,57,69894441613101139090095800),(0,33,57,1056734496079558824956100),(0,4,58,189833593697192434195054150),(0,32,58,877423884015516017328770),(0,36,58,369878743259907633009495),(0,5,60,676907245773521400566660),(0,6,60,222117373300142654833718000),(0,25,60,369878743259907633009495),(0,59,61,1855265127148623276774525),(0,4,62,1596958200995828124687897450),(0,48,62,264474042768146262154043625),(0,61,62,137816528667340446404597075),(2,0,0,8635643668377773654835038),(2,1,0,13840149738318234599057166),(2,2,0,11371044282367448192737418),(2,3,0,38615573552979045142105440),(2,4,0,16157909357722079037879912),(2,5,0,6526573523137402109823280),(2,6,0,8445529745280268893649662),(2,7,0,2267096641170844914089564),(2,8,0,63935194222238307620514992),(2,9,0,24976537887209230796542492),(2,10,0,6668421518517921731698652),(2,11,0,828323827484721217080500),(2,12,0,24403972207042068474634808),(2,13,0,38202429232434688174648560),(2,14,0,7345627963719551352800544),(2,15,0,10506159444947009389391774),(2,16,0,11731295824212812209392048)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num158: Check ctx158 sq158 p158 ts158:=by decide +kernel
lemma node158(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx158):False:=close w nn cap bad ctx158 sq158 g p158 ts158 num158
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq163:List LRow:=[]
private def p163:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨3,2,593,0,0,40⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts163:List QTerm:=[(0,20,24,700500),(0,15,29,2970),(0,22,41,1851604),(0,37,41,3178),(0,20,44,37046),(0,22,45,1213017),(0,33,45,4109),(0,12,47,33286161),(0,19,47,371288),(0,20,47,17062549),(0,24,47,258397),(0,3,49,3552990),(0,9,49,31250),(0,36,49,496221),(0,13,51,231363),(0,28,52,197978),(0,2,55,5000000),(0,7,55,1621249),(0,40,55,162870),(0,44,55,89056),(0,13,57,243515),(0,22,57,132709561),(0,4,59,143004832),(0,12,59,75573146),(0,32,59,67706),(0,40,59,158501),(0,52,59,439003),(0,6,60,229779124),(0,11,60,106910),(0,51,60,23250762),(0,54,60,22071452),(0,47,61,19698641),(0,47,62,60816324),(0,55,63,23839087),(0,59,63,67901983),(0,60,64,30178947),(0,4,66,2049645),(0,8,66,2315183),(0,24,66,2856),(0,34,66,4029),(0,56,66,160309),(2,0,0,2379462),(2,1,0,131834),(2,2,0,1433523),(2,3,0,6170119),(2,4,0,3434064),(2,5,0,8911788),(2,6,0,4115661),(2,7,0,4660642),(2,8,0,6674812),(2,9,0,5866104),(2,10,0,5871025),(2,11,0,2940963),(2,12,0,2159303),(2,13,0,11640601)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num163: Check ctx163 sq163 p163 ts163:=by decide +kernel
lemma node163(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx163):False:=close w nn cap bad ctx163 sq163 g p163 ts163 num163
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq165:List LRow:=[]
private def p165:List PItem:=[⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,102,8,0,358⟩,1,[(61,1)]⟩]
private def ts165:List QTerm:=[(0,4,22,5000000),(0,6,22,305150068),(0,10,22,317186833),(0,18,22,8622927),(0,22,23,1148269),(0,14,30,12101),(0,23,30,5030),(0,23,38,1073),(0,30,47,5117),(0,1,48,30615),(0,23,48,366205),(0,48,49,962613),(0,8,51,1439143),(0,10,51,2121715),(0,8,52,7500000),(0,48,57,962613),(0,6,58,3560857),(0,53,58,1250000),(0,6,59,5378285),(0,12,59,5000000),(0,51,60,1250000),(0,1,61,53938),(0,47,61,2865952),(0,4,63,8819416),(0,6,63,5233893),(0,8,63,5233893),(0,10,63,4646381),(0,12,63,4646381),(0,14,63,9173036),(0,16,63,10707238),(0,18,63,5000000),(0,48,64,3443911),(0,6,67,977052),(0,8,67,977052),(0,10,67,1014667),(0,12,67,1014667),(0,18,67,2482),(0,23,67,6991),(0,62,67,15832),(2,0,0,476254),(2,1,0,349866),(2,2,0,4971838),(2,3,0,152522),(2,4,0,142434),(2,5,0,214145),(2,6,0,152522),(2,7,0,214145),(2,8,0,257566),(2,9,0,517660),(2,10,0,391271),(2,11,0,5006516)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num165: Check ctx165 sq165 p165 ts165:=by decide +kernel
lemma node165(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx165):False:=close w nn cap bad ctx165 sq165 g p165 ts165 num165
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq167:List LRow:=[]
private def p167:List PItem:=[⟨⟨3,0,139,0,0,20⟩,1,[]⟩,⟨⟨2,1,325,1,5,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts167:List QTerm:=[(0,21,23,725147),(0,20,24,497385),(0,21,27,135775),(0,12,28,475195),(0,25,28,277),(0,20,32,338619),(0,28,40,2230),(0,22,41,1285324),(0,24,44,4656),(0,22,45,2785426),(0,12,49,92322985),(0,16,49,77590577),(0,47,49,49145783),(0,22,51,14781014),(0,20,52,108921445),(0,28,52,1141487),(0,13,54,1231410),(0,11,56,325546),(0,49,57,5969139),(0,4,58,252862370),(0,9,58,339440),(0,12,58,3747970),(0,51,58,29029191),(0,52,58,22931531),(0,5,60,1403043),(0,6,60,77455840),(0,11,60,31250),(0,29,60,29500),(0,57,60,50911221),(0,54,63,585397),(0,56,63,26706088),(0,58,63,59264705),(0,6,64,99841969),(0,62,64,46664145),(0,2,68,1757834),(0,10,68,2494209),(0,26,68,6785),(0,61,68,306538),(2,0,0,4614),(2,1,0,1392336),(2,2,0,86756),(2,3,0,1536513),(2,4,0,5742023),(2,5,0,12463414),(2,6,0,1329089),(2,7,0,7957510),(2,8,0,1252438),(2,9,0,7228622),(2,10,0,6174090),(2,11,0,5598877),(2,12,0,4889224),(2,13,0,4284679),(2,14,0,3607116),(2,15,0,1000384),(2,16,0,9155919)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num167: Check ctx167 sq167 p167 ts167:=by decide +kernel
lemma node167(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx167):False:=close w nn cap bad ctx167 sq167 g p167 ts167 num167
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq169:List LRow:=[]
private def p169:List PItem:=[⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩]
private def ts169:List QTerm:=[(0,11,24,957933285217740897331848),(0,13,25,576547764686124178498360),(0,11,28,965614550657139596002704),(0,22,30,185775569955412248756253440),(0,3,32,284065058689117248692256),(0,7,32,220864025044598979043776),(0,9,33,602249545576215697877264),(0,7,36,345298247491987099172856),(0,22,45,690678756710743493758916160),(0,47,47,5284166073903281318669200200),(0,3,48,71383338959560498578168030),(0,5,48,44397158384094359952403710),(0,11,48,215476043249713435474174165),(0,13,48,152439046429320432037743795),(0,13,51,74696315841894207310915020),(0,13,54,2441669184558694340995880),(0,5,55,1681499813896265556658800),(0,7,55,187256671974774784065304420),(0,5,56,25304680761569873069105520),(0,11,56,31318862882170676003337700),(0,9,60,15766267041204720112079460),(0,7,61,99775048902428816834298895),(0,9,61,210883797400403335912910585),(0,3,62,178918673230604655989565730),(0,5,62,497094994509603620310150010),(0,7,62,195117530359198615800831125),(0,9,62,143119638867490307399570305),(0,11,62,87927640956592260755230725),(0,13,62,124159265407095849044412085),(0,47,63,4614569238067768059143847400),(0,63,63,5710667116764839886253442400),(0,63,64,2809763113490292934980519000),(0,64,64,3674693484090501741785542200),(0,47,65,2514363962210477617004400),(0,64,65,3790415017397839276907600),(0,4,69,282326605525923121187076000),(0,23,69,3850332944329480510666696),(0,24,69,2697806630915969966062180),(0,32,69,604134431411268593343716),(2,0,0,432566950981298741140995648),(2,1,0,1248752194298871141125319200),(2,2,0,659047019930360257947179072),(2,3,0,1595367486153052477315034112),(2,4,0,991236579928826408823933920),(2,5,0,1627061679138974889460364768),(2,6,0,992393752444517439086431904),(2,7,0,270616994107251553498720320),(2,8,0,412872995025460296208083648),(2,9,0,332786505546933173768069248)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num169: Check ctx169 sq169 p169 ts169:=by decide +kernel
lemma node169(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx169):False:=close w nn cap bad ctx169 sq169 g p169 ts169 num169
private def sq171:List LRow:=[]
private def p171:List PItem:=[⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts171:List QTerm:=[(0,21,23,168354),(0,21,24,393552),(0,21,32,214545),(0,28,32,3346),(0,24,36,5195),(0,19,44,6039),(0,36,44,823),(0,22,45,2571715),(0,21,49,89146759),(0,36,49,148555),(0,13,51,2297964),(0,37,51,611486),(0,24,52,390227),(0,12,55,72885021),(0,14,55,125934326),(0,47,55,56638378),(0,49,55,6018804),(0,50,55,14020045),(0,8,56,161480848),(0,23,56,406019),(0,33,56,469485),(0,49,56,10987567),(0,54,56,20955203),(0,36,58,740758),(0,51,58,2500000),(0,52,58,54114384),(0,9,59,2042377),(0,22,59,41177000),(0,25,59,86014),(0,29,59,288755),(0,52,59,9925404),(0,15,63,398601),(0,17,63,403428),(0,30,63,139939),(0,56,64,19319766),(0,63,67,444046),(0,6,70,2404655),(0,10,70,1899443),(0,23,70,4493),(0,57,70,26450),(0,60,70,305093),(0,62,70,329615),(2,0,0,1780514),(2,1,0,12368213),(2,2,0,4116862),(2,3,0,3350910),(2,4,0,10793687),(2,5,0,4054703),(2,6,0,12442086),(2,7,0,4387240),(2,8,0,4527090),(2,9,0,1553733),(2,10,0,95705),(2,11,0,6826367),(2,12,0,5323841)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num171: Check ctx171 sq171 p171 ts171:=by decide +kernel
lemma node171(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx171):False:=close w nn cap bad ctx171 sq171 g p171 ts171 num171
private def sq173:List LRow:=[]
private def p173:List PItem:=[⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(60,1)]⟩]
private def ts173:List QTerm:=[(0,2,20,58369617399539514324440897536000),(0,4,21,43379857920305277969001472000),(0,10,21,29141428841849451884251447296000),(0,3,23,979735267775341663042424720),(0,11,24,5479340089167922531153041960),(0,13,25,6073932775460231010604023560),(0,11,28,1848179124323940993784402440),(0,13,29,752673214286453018219172840),(0,7,36,2412631763130836449995616240),(0,9,37,2412631763130836449995616240),(0,22,41,315587016782057021168279404800),(0,22,45,780009802338638660309693152000),(0,47,47,40067418184041804877218267104000),(0,3,48,647614991528013529097358249805),(0,5,48,272855409099320816460026456605),(0,7,48,426918026566663694773799117795),(0,9,48,426918026566663694773799117795),(0,11,48,853110751074550467312074349200),(0,13,48,779039056035125234506236276400),(0,7,52,521867227678542011608785248400),(0,3,53,282690564084617487757394131200),(0,9,59,603444524117042672404534208400),(0,7,61,317049294885662862791603655600),(0,9,61,252467268538516506328302395600),(0,3,62,155864756052377245947767741200),(0,5,62,741386654890141088381053298000),(0,11,62,56486305197769305547843252000),(0,63,63,6151149522011091813870058848000),(0,64,64,8860923704096769330607713616000),(0,47,65,1696915191272713574654688000),(0,63,65,8538957678708696090331429600),(0,64,65,7042327278640213351328474400),(0,2,71,611241496509710877487913817600),(0,14,71,953975687907493617808742046400),(0,16,71,953975687907493617808742046400),(0,18,71,953975687907493617808742046400),(0,25,71,1359621607308344346595816000),(0,33,71,631607713981813155218078720),(0,63,71,502777793921108808288796900000),(2,0,0,1532602796069997368021597839328),(2,1,0,965210046457584088734751722272),(2,2,0,1200965858088628891558221797120),(2,3,0,3902185632427362634565154311680),(2,4,0,4603398949772802918401052010240),(2,5,0,1200965858088628891558221797120),(2,6,0,965210046457584088734751722272),(2,7,0,1783794434925617929243250743040),(2,8,0,2167125135657026605722529105888),(2,9,0,256624927985916298366996038400),(2,10,0,4010955361012030182292819591680),(2,11,0,1782572536726888267580667188480)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num173: Check ctx173 sq173 p173 ts173:=by decide +kernel
lemma node173(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx173):False:=close w nn cap bad ctx173 sq173 g p173 ts173 num173
private def sq175:List LRow:=[]
private def p175:List PItem:=[⟨⟨2,0,149,1,3,0⟩,1,[]⟩,⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts175:List QTerm:=[(0,21,23,707408),(0,20,25,575458),(0,33,36,277),(0,11,40,536),(0,36,40,5433),(0,22,41,900148),(0,20,43,85579),(0,32,44,6980),(0,22,45,2834894),(0,6,47,34525741),(0,19,47,191943),(0,3,49,631295),(0,9,50,1788825),(0,2,52,53080217),(0,4,52,212623869),(0,13,52,715615),(0,8,53,67126945),(0,13,53,139158),(0,14,53,64543451),(0,16,53,16311323),(0,44,56,40945),(0,5,57,2074002),(0,7,57,31250),(0,37,57,280169),(0,47,57,39310946),(0,36,58,526251),(0,52,58,25775522),(0,55,58,70169267),(0,52,59,37828761),(0,47,62,75848553),(0,52,63,45057223),(0,55,63,9410889),(0,53,64,47184086),(0,47,66,310422),(0,36,68,255),(0,2,72,1995952),(0,6,72,1986525),(0,12,72,123645),(0,34,72,8313),(2,0,0,1787694),(2,1,0,43700),(2,2,0,3384871),(2,3,0,11600519),(2,4,0,6815651),(2,5,0,2784972),(2,6,0,7057876),(2,7,0,1596006),(2,8,0,4673373),(2,9,0,1021600),(2,10,0,6627684),(2,11,0,10574600),(2,12,0,1329983),(2,13,0,6558475),(2,14,0,5106328),(2,15,0,255724)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num175: Check ctx175 sq175 p175 ts175:=by decide +kernel
lemma node175(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx175):False:=close w nn cap bad ctx175 sq175 g p175 ts175 num175
private def sq177:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p177:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨2,1,325,1,5,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,553,4,6,0⟩,1,[]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts177:List QTerm:=[(0,11,20,1687485),(0,10,21,117572723),(0,13,22,4606870),(0,21,24,2855511),(0,20,36,539891),(0,21,41,465455),(0,22,41,943017),(0,28,44,9298),(0,22,45,12442546),(0,21,48,223381992),(0,46,48,2470582),(0,21,49,70005624),(0,7,52,1004996),(0,20,52,105778791),(0,28,52,1299137),(0,28,53,993525),(0,13,54,1384749),(0,7,55,1350247),(0,21,55,109773610),(0,44,56,183410),(0,21,57,124793252),(0,11,60,75929),(0,22,60,140850779),(0,5,62,3038984),(0,20,62,84336978),(0,22,62,209001041),(0,56,64,122870051),(0,64,64,10258335),(0,0,65,114318),(0,7,65,1026),(0,44,65,375),(0,47,65,58717),(0,63,65,41437),(0,64,65,144238),(0,22,70,15625),(0,10,73,1587700),(0,26,73,398),(0,33,73,4608),(0,48,73,952835),(0,49,73,270839),(0,58,73,10371),(0,59,73,306698),(0,61,73,196613),(2,0,0,6431606),(2,1,0,3750747),(2,2,0,5816726),(2,3,0,497706),(2,4,0,7998402),(2,5,0,5391884),(2,6,0,18565583),(2,7,0,5675504),(2,8,0,899556),(2,9,0,10998602),(2,10,0,7038578),(1,0,0,14297205)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num177: Check ctx177 sq177 p177 ts177:=by decide +kernel
lemma node177(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx177):False:=close w nn cap bad ctx177 sq177 g p177 ts177 num177
private def sq179:List LRow:=[]
private def p179:List PItem:=[⟨⟨2,0,149,1,3,0⟩,1,[]⟩,⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨2,1,325,1,5,0⟩,1,[]⟩,⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts179:List QTerm:=[(0,3,21,1409016),(0,20,24,1731236),(0,21,24,1158435),(0,22,30,1460578),(0,30,30,4428),(0,21,32,86457),(0,21,36,1246739),(0,22,38,2281033),(0,22,41,1352922),(0,22,45,11331161),(0,3,47,432220),(0,3,49,2773899),(0,13,51,5241926),(0,7,55,3385181),(0,21,55,34790153),(0,47,55,53671910),(0,22,56,2500000),(0,7,57,31250),(0,13,57,921997),(0,22,57,319898490),(0,37,57,6710),(0,20,58,12370155),(0,9,59,126929),(0,7,61,795610),(0,43,61,1943476),(0,5,62,3091143),(0,21,62,62504941),(0,47,62,19460343),(0,20,64,184356963),(0,0,65,107952),(0,45,65,767),(0,47,65,138679),(0,63,65,34784),(0,64,65,80031),(0,8,74,1120119),(0,10,74,15625),(0,24,74,6840),(0,28,74,9300),(0,34,74,936),(0,48,74,793442),(0,49,74,61387),(0,58,74,98210),(0,61,74,673080),(2,0,0,667890),(2,1,0,7016850),(2,2,0,2870689),(2,3,0,2380087),(2,4,0,5559674),(2,5,0,13692412),(2,6,0,14371868),(2,7,0,393137),(2,8,0,25739601),(2,9,0,8738435),(2,10,0,10382205),(2,11,0,15188366)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num179: Check ctx179 sq179 p179 ts179:=by decide +kernel
lemma node179(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx179):False:=close w nn cap bad ctx179 sq179 g p179 ts179 num179
private def sq181:List LRow:=[getrow #[0,1,0,0,0,0,(-1),0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p181:List PItem:=[⟨⟨2,0,149,1,3,0⟩,1,[]⟩,⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨2,1,325,1,5,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts181:List QTerm:=[(0,13,20,84409),(0,15,22,6951803),(0,30,30,6253),(0,21,32,4520983),(0,21,36,112573),(0,22,38,4168712),(0,22,45,20302565),(0,21,48,431542339),(0,3,49,2442005),(0,47,49,49938902),(0,13,51,6518691),(0,3,53,105681),(0,7,55,564770),(0,21,55,324375925),(0,22,56,143005416),(0,7,57,418918),(0,22,57,966634073),(0,47,57,115298808),(0,20,58,155178876),(0,7,61,1091487),(0,43,61,4905158),(0,21,62,380206126),(0,20,64,334133855),(0,64,64,6146968),(0,3,65,557),(0,7,65,667),(0,13,65,3593),(0,28,65,152),(0,35,65,475),(0,45,65,645),(0,47,65,349221),(0,21,72,320043),(0,28,75,7299),(0,34,75,95),(0,48,75,230185),(0,49,75,57129),(0,56,75,1577927),(0,58,75,434103),(0,60,75,271904),(0,61,75,2051837),(2,0,0,4608316),(2,1,0,8989195),(2,2,0,3699762),(2,3,0,1175999),(2,4,0,3267466),(2,5,0,4470309),(2,6,0,12186399),(2,7,0,13679333),(2,8,0,11466140),(2,9,0,60783165),(2,10,0,11661254),(2,11,0,35423666),(2,12,0,2382087),(1,0,0,562021662),(1,1,0,124053747)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num181: Check ctx181 sq181 p181 ts181:=by decide +kernel
lemma node181(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx181):False:=close w nn cap bad ctx181 sq181 g p181 ts181 num181
private def sq183:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p183:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨2,1,325,1,5,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,553,4,6,0⟩,1,[]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(62,1)]⟩]
private def ts183:List QTerm:=[(0,6,20,44038021),(0,15,20,72017),(0,13,22,4947356),(0,15,22,10049207),(0,21,24,183185),(0,15,37,11139),(0,22,41,89321),(0,22,45,19476315),(0,13,48,2608399),(0,21,48,849580770),(0,46,48,3181690),(0,21,49,360381447),(0,7,52,378255),(0,28,52,1770851),(0,3,53,1165106),(0,7,55,1816008),(0,21,55,652837006),(0,11,60,284674),(0,22,60,709538927),(0,7,61,1016361),(0,21,61,12200236),(0,5,62,1524192),(0,20,62,59306698),(0,21,62,44353585),(0,64,64,96098548),(0,3,65,595),(0,5,65,391),(0,7,65,4761),(0,27,65,94),(0,44,65,398),(0,46,65,264),(0,64,65,337287),(0,22,70,15625),(0,21,75,683135),(0,22,75,491055),(0,29,75,3973),(0,44,75,125),(0,33,76,9538),(0,48,76,989619),(0,49,76,47491),(0,50,76,100264),(0,59,76,97820),(0,60,76,363082),(0,61,76,1023743),(2,0,0,11069405),(2,1,0,6539261),(2,2,0,11539461),(2,3,0,2214972),(2,4,0,17368038),(2,5,0,20222933),(2,6,0,5793397),(2,7,0,1880297),(2,8,0,4744101),(2,9,0,10788328),(1,0,0,111577942)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num183: Check ctx183 sq183 p183 ts183:=by decide +kernel
lemma node183(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx183):False:=close w nn cap bad ctx183 sq183 g p183 ts183 num183
private def sq185:List LRow:=[getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p185:List PItem:=[⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(60,1)]⟩]
private def ts185:List QTerm:=[(0,5,15,256695178576858896),(0,7,15,317125940380336584),(0,9,15,76974454211661160),(0,13,15,211064012120487288),(0,5,17,127188226118553600),(0,7,17,261671960747148560),(0,11,17,81557059662181992),(0,8,20,949167486482298265600),(0,22,45,65932315790785597440),(0,47,47,776897404073070873600),(0,13,48,6524564772974559360),(0,7,61,3102944420573558400),(0,5,62,28972254411294660480),(0,7,62,13012587106018619840),(0,9,62,2227412778861760),(0,11,62,3206037704293506880),(0,13,62,16216397397533264960),(0,47,63,209781882359055283200),(0,63,63,1939092747036602572800),(0,20,64,828844495733153894400),(0,63,64,99842633708264832000),(0,64,64,520592580751899264000),(0,3,65,6748895820119040),(0,5,65,6748895820119040),(0,7,75,7973147703096716),(0,9,75,19988484979870127),(0,11,75,10164343510343561),(0,3,76,32376738114576324),(0,9,76,10164343510343561),(0,11,76,117623104119218943),(0,13,76,11443407794457100),(0,20,76,2247089680536496640),(0,3,77,143304298065417636),(0,5,77,26981184223978656),(0,7,77,222112921710939924),(0,11,77,53773741890317008),(0,13,77,240620496033309140),(2,0,0,70645418956671455232),(2,1,0,192428611659131072512),(2,2,0,109456664764569507840),(2,3,0,30045874742614026240),(2,4,0,136952978615323766784),(2,5,0,48251281863863042048),(2,6,0,108064774205689491456),(2,7,0,5525047183972012032),(2,8,0,67699450217532327936),(2,9,0,76494590109595564032),(2,10,0,5525047183972012032),(1,0,0,2081657550918361292800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num185: Check ctx185 sq185 p185 ts185:=by decide +kernel
lemma node185(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx185):False:=close w nn cap bad ctx185 sq185 g p185 ts185 num185
private def sq186:List LRow:=[getrow #[0,1,0,0,0,0,(-1),0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p186:List PItem:=[⟨⟨2,0,149,1,3,0⟩,1,[]⟩,⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,593,3,5,0⟩,1,[]⟩,⟨⟨2,2,553,4,6,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts186:List QTerm:=[(0,1,21,9186217),(0,12,21,403899035),(0,13,22,4133326),(0,15,22,8198617),(0,21,24,1209758),(0,22,27,1875934),(0,22,28,1500342),(0,20,41,3499336),(0,22,45,9977970),(0,21,48,1230972085),(0,21,49,515511911),(0,21,55,223966692),(0,21,57,381151795),(0,20,60,52670843),(0,22,60,352622213),(0,7,61,3314966),(0,20,62,99687589),(0,63,63,10679374),(0,35,65,444),(0,37,65,424),(0,44,65,896),(0,45,65,671),(0,47,65,64823),(0,64,65,72527),(0,65,71,278),(0,11,75,1265),(0,29,75,14262),(0,52,75,59654),(0,53,75,353958),(0,27,76,154),(0,29,76,3116),(0,36,76,17307),(0,25,77,15646),(0,32,77,32631),(0,34,77,22676),(0,48,77,1223784),(0,51,77,906878),(0,53,77,2360884),(0,61,77,4027494),(0,62,77,2081743),(2,0,0,2370342),(2,1,0,2863493),(2,2,0,10291319),(2,3,0,5887182),(2,4,0,1314718),(2,5,0,4780995),(2,6,0,2827347),(2,7,0,17249228),(2,8,0,4459932),(2,9,0,28804763),(2,10,0,3768185),(2,11,0,6688475),(2,12,0,19198406),(1,0,0,560130144),(1,1,0,747734865)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num186: Check ctx186 sq186 p186 ts186:=by decide +kernel
lemma node186(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx186):False:=close w nn cap bad ctx186 sq186 g p186 ts186 num186
lemma node184(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx184):False:=by
 rcases intervalSplit w ctx184 g 9 33 320 with h|h
 · exact node185 w nn cap bad h
 · exact node186 w nn cap bad h
lemma node182(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx182):False:=by
 rcases intervalSplit w ctx182 g 4 133 1280 with h|h
 · exact node183 w nn cap bad h
 · exact node184 w nn cap bad h
lemma node180(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx180):False:=by
 rcases intervalSplit w ctx180 g 5 133 1280 with h|h
 · exact node181 w nn cap bad h
 · exact node182 w nn cap bad h
lemma node178(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx178):False:=by
 rcases intervalSplit w ctx178 g 5 57 640 with h|h
 · exact node179 w nn cap bad h
 · exact node180 w nn cap bad h
lemma node176(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx176):False:=by
 rcases intervalSplit w ctx176 g 4 57 640 with h|h
 · exact node177 w nn cap bad h
 · exact node178 w nn cap bad h
lemma node174(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx174):False:=by
 rcases intervalSplit w ctx174 g 6 19 320 with h|h
 · exact node175 w nn cap bad h
 · exact node176 w nn cap bad h
lemma node172(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx172):False:=by
 rcases intervalSplit w ctx172 g 7 7 80 with h|h
 · exact node173 w nn cap bad h
 · exact node174 w nn cap bad h
lemma node170(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx170):False:=by
 rcases intervalSplit w ctx170 g 2 19 320 with h|h
 · exact node171 w nn cap bad h
 · exact node172 w nn cap bad h
lemma node168(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx168):False:=by
 rcases intervalSplit w ctx168 g 9 7 80 with h|h
 · exact node169 w nn cap bad h
 · exact node170 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq187:List LRow:=[]
private def p187:List PItem:=[⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(61,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(61,1)]⟩,⟨⟨1,2,600,5,0,632⟩,1,[(62,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(62,1)]⟩]
private def ts187:List QTerm:=[(0,21,23,1366133065785282554847066920),(0,21,24,65311558947617321728961760),(0,22,41,1788192526202485817659315830),(0,22,45,3409948727076711890439431530),(0,3,47,786465156029025210285892120),(0,10,47,13009176290846411150851517800),(0,47,47,11668459739540641935249397700),(0,13,51,696421431864527013617265540),(0,7,52,846415493141576781007016660),(0,24,52,239131002276939982198059920),(0,28,52,79319730710273814360786700),(0,38,54,51303387184960829097136820),(0,47,55,21073541712932403293791180600),(0,11,56,10526477381681349920825860),(0,11,58,606416069291089330497736020),(0,36,58,43506161284890837589206960),(0,56,58,8276110877982661557528073200),(0,9,59,1116937534944097423517641420),(0,51,59,7535374417476012364274736500),(0,22,60,38602477584993531520873062200),(0,25,60,14008171762656492631824940),(0,57,60,4873821782571278764227997900),(0,47,61,13888485771462104801964856100),(0,5,62,270014320545366190343576405),(0,22,62,95190212701354984167975340650),(0,47,62,98163798312131093952927674450),(0,4,63,19344358513428470770449400500),(0,48,63,12643527537774521615963293175),(0,61,63,18891477372025584890206816775),(0,63,63,27316101503970693321173642375),(0,48,64,7137199548720159340935612700),(0,56,64,69422580815621403949549463700),(0,60,64,2661552634904733600046738600),(0,62,64,33158296490247319805348916900),(0,61,65,6157057270676578338958500),(0,62,65,26563155384029542973375650),(2,0,0,7195404275080724501572526692),(2,1,0,5715752192395989547432728940),(2,2,0,3793166033493537354740074200),(2,3,0,4261904692663753391880483518),(2,4,0,645503405699241873729515096),(2,5,0,6870283171859973321932402060),(2,6,0,2830839388963521371623225942),(2,7,0,3544982109492591532170019512),(2,8,0,3485945351082899096643857662),(2,9,0,3200763033768462908447749478),(2,10,0,393727833693908841630121688),(2,11,0,3999766960239880607960056122),(2,12,0,3199106242570884834428970818),(2,13,0,2208123316814420737692844532),(2,14,0,2020333424458733973162412650),(2,15,0,1854612402222012693700276170)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num187: Check ctx187 sq187 p187 ts187:=by decide +kernel
lemma node187(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx187):False:=close w nn cap bad ctx187 sq187 g p187 ts187 num187
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq188:List LRow:=[]
private def p188:List PItem:=[⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(60,1)]⟩]
private def ts188:List QTerm:=[(0,21,23,2683936960),(0,22,41,7948550880),(0,22,45,11705605440),(0,23,47,1087929360),(0,3,48,2506335790),(0,7,48,2733703585),(0,11,48,4182393240),(0,13,48,995218100),(0,3,49,11058578550),(0,13,51,11919825370),(0,3,52,2471111975),(0,7,52,6447010935),(0,3,53,7221286450),(0,13,54,2540402545),(0,7,56,1306984520),(0,11,56,3847387065),(0,5,57,3377243750),(0,11,58,4238490570),(0,9,59,14128345735),(0,5,60,2011063625),(0,3,61,3505032410),(0,7,61,5607071455),(0,9,61,1112911795),(0,5,62,11429294485),(0,7,62,9908367570),(0,9,62,13949055675),(0,11,62,1291916115),(0,13,62,1291916115),(0,15,63,301671455),(0,40,63,2683936960),(0,55,63,9415495600),(0,56,63,67098424000),(0,63,63,46068236000),(0,0,64,2231848908000),(2,0,0,73201577248),(2,1,0,4438698528),(2,2,0,71704078112),(2,3,0,32052288992),(2,4,0,25311909088),(2,5,0,7340916480),(2,6,0,54074530912),(2,7,0,40081583584),(2,8,0,42941456288),(2,9,0,2902217952),(2,10,0,21139070336)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num188: Check ctx188 sq188 p188 ts188:=by decide +kernel
lemma node188(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx188):False:=close w nn cap bad ctx188 sq188 g p188 ts188 num188
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq189:List LRow:=[]
private def p189:List PItem:=[⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(58,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩]
private def ts189:List QTerm:=[(0,21,23,1921501920),(0,22,41,13267932160),(0,22,45,4738547200),(0,1,47,9126676220),(0,21,47,369356823200),(0,47,47,236125821200),(0,3,48,24495204890),(0,5,48,8975978290),(0,11,48,11721132870),(0,13,48,13165377970),(0,21,48,72808152000),(0,3,49,15519226600),(0,11,49,16407082160),(0,21,49,72808152000),(0,47,49,206002689200),(0,9,50,10294933400),(0,13,51,21749723700),(0,22,51,664675267200),(0,47,51,54059005200),(0,3,53,15013863460),(0,47,53,118151203600),(0,13,54,12867179240),(0,7,55,28405538460),(0,11,56,30769532900),(0,13,57,17851327260),(0,3,58,771174660),(0,11,58,4987563540),(0,9,59,21094895460),(0,22,59,579212355200),(0,47,59,2611595600),(0,3,61,18463235370),(0,5,61,3449371910),(0,7,61,2842623345),(0,9,61,1853429195),(0,47,61,78327272000),(0,5,62,20404445420),(0,47,62,59365097200),(0,0,63,4492397209600),(0,16,63,749751886400),(2,0,0,72915692608),(2,1,0,109208156224),(2,2,0,14349785568),(2,3,0,82349947136),(2,4,0,198066733632),(2,5,0,196925010560),(2,6,0,1930331200),(2,7,0,137201621792)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num189: Check ctx189 sq189 p189 ts189:=by decide +kernel
lemma node189(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx189):False:=close w nn cap bad ctx189 sq189 g p189 ts189 num189
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq190:List LRow:=[]
private def p190:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(59,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(60,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(60,1)]⟩]
private def ts190:List QTerm:=[(0,0,20,81021087871618270480545390400),(0,8,20,34173575194509166451036012800),(0,10,20,80712988050194680688440278400),(0,12,20,36245100293630377846874371200),(0,14,20,81795088458228627249421651200),(0,19,21,75003670453233498995212800),(0,21,23,193811282186865298248905760),(0,21,27,359878581713133469552791040),(0,22,45,383692931974509623198835520),(0,1,47,495360846968984150049145045),(0,15,47,395095509527409019366797735),(0,0,48,19966167284255699022726420000),(0,11,48,1094506708020200914308368970),(0,13,48,1190631532717014700372263890),(0,46,48,116363119087440337895625920),(0,3,49,867137922451318701900080480),(0,11,49,182399727683846001636574160),(0,9,50,233332999029711138190769385),(0,13,50,633399419297095455707657895),(0,13,51,225454586669329667325436320),(0,33,51,93770880989058548980679520),(0,28,52,80665965061837051256505520),(0,3,53,911148464151147519853709620),(0,49,53,8597763319345952970687330000),(0,41,54,128192195686599108945643120),(0,7,55,279299617643479700816581065),(0,11,55,366271458844981415250939895),(0,47,55,2445322466902951481993698000),(0,49,56,14806963824369766242327010400),(0,22,57,80750832875938711517667065600),(0,33,57,19152681030363261737640240),(0,52,58,11158868647635564736988406000),(0,55,58,35166605520716014597148223200),(0,56,58,83867563045490408543983200),(0,9,59,376331368522440889791791860),(0,18,59,6000293636258679919617024000),(0,51,59,17261967757464820620845540800),(0,4,60,27208382229077032437964208000),(0,7,60,186145158114443967338064000),(0,8,60,20511154016090321607679059200),(0,58,60,3249934056588199306355584000),(2,0,0,2225162079127972419500670688),(2,1,0,4295058067738723268173035456),(2,2,0,2548878269302839478408269056),(2,3,0,2070418399520283189251507072),(2,4,0,4261427476670348049741087488),(2,5,0,4938640678756498948104669088),(2,6,0,1214272432668500424771568672),(2,7,0,882352721657427549076381920),(2,8,0,1600235848969817246805876480),(2,9,0,2766963977341794737236324768),(2,10,0,2748177184342311869576015072)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num190: Check ctx190 sq190 p190 ts190:=by decide +kernel
lemma node190(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx190):False:=close w nn cap bad ctx190 sq190 g p190 ts190 num190
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq191:List LRow:=[]
private def p191:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(57,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(59,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(59,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(59,1)]⟩]
private def ts191:List QTerm:=[(0,2,20,690455459273321719494400),(0,6,20,146244458951336629040000),(0,8,20,869743943086970187897600),(0,10,20,844493418436875183406400),(0,12,20,1107855949768793212108800),(0,6,21,473070293362463073934400),(0,8,21,359873717402129202814400),(0,10,21,957548387294918765561600),(0,14,21,429175721835894234974400),(0,16,21,113054968858043582155200),(0,21,23,4489089357736947579200),(0,22,41,7529591689847854766080),(0,22,45,5888574437575320290560),(0,1,47,5931881431083752947760),(0,0,48,126597460786393984446400),(0,11,48,3309310618513515807110),(0,13,48,10184704726483758894970),(0,46,48,9322753303548711248480),(0,47,48,475599508489075409088000),(0,3,49,12196360314557479850475),(0,11,49,2626092382168604562485),(0,30,50,1730773410270105398560),(0,7,52,597211097882868301680),(0,28,52,1368360467862959469520),(0,30,52,1043753397535603183840),(0,7,55,8309961549380718820840),(0,11,55,1251256168570211390760),(0,52,55,190776088067994816146800),(0,47,56,33212634508999069232000),(0,49,56,46828110505560384388800),(0,54,56,213305482663953567054000),(0,56,56,213305482663953567054000),(0,13,57,6454397931743779511200),(0,22,57,550237835626095640732800),(0,37,57,1568155452791502011280),(0,54,57,316201372538351408306000),(0,55,58,254313613233973946810800),(0,8,59,694860460437447393157600),(2,0,0,32811227635221642101888),(2,1,0,54361088597844924015264),(2,2,0,5846257430188582147072),(2,3,0,13913888786742191570432),(2,4,0,24418218372536735885280),(2,5,0,897261847423624549952),(2,6,0,19066218106422577542048),(2,7,0,34128877226232570728640),(2,8,0,54242913531337911707264),(2,9,0,14628768991576632025024),(2,10,0,8096113264242012273920),(2,11,0,38651075980554314014848),(2,12,0,9618181595278786532512),(2,13,0,13149010434207596764896)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num191: Check ctx191 sq191 p191 ts191:=by decide +kernel
lemma node191(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx191):False:=close w nn cap bad ctx191 sq191 g p191 ts191 num191
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq192:List LRow:=[]
private def p192:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(54,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(56,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(58,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(48,1),(49,1),(58,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(48,1),(49,1),(58,1)]⟩]
private def ts192:List QTerm:=[(0,2,20,1822968339931412256736536000),(0,12,20,1289641023451192551535960000),(0,21,23,15817594855934543000785280),(0,20,25,1651192213742100521990560),(0,22,41,2229179542262632629512800),(0,22,45,20119431366113112914717920),(0,1,47,30306032614125592767078835),(0,10,47,468271242319863920288696000),(0,17,47,8464092070990961891684285),(0,11,48,11705618295192611521416425),(0,13,48,26161438617521792647329895),(0,46,48,5957920701592151117519920),(0,47,48,258798949279480305169893600),(0,3,49,12215162864468929618506685),(0,11,49,5461219165611365378413875),(0,21,49,114168469379872005766692800),(0,47,49,78431630152749774794551600),(0,9,50,2594769609604593774873665),(0,50,50,425943698056403174951586400),(0,13,51,22466589006148397689573165),(0,7,52,9563580000432998335111950),(0,17,52,219320800375714811168965),(0,30,52,7354533654960321624774400),(0,3,53,372479836580623615406845),(0,28,53,1433805932954165131841520),(0,13,54,28744550150142968380138575),(0,7,55,15652655239722454386497455),(0,11,55,8182002782321524586786925),(0,30,55,608209826083114870846240),(0,50,55,227727178304209334908372000),(0,52,55,305098387448721446266998400),(0,8,56,1502123131222620458529120000),(0,11,56,158501252950868821011060),(0,38,56,378095804291980211590880),(0,54,56,198216519752193840043214400),(0,13,57,23238609401352240208500675),(0,22,57,1124450404809868525336239200),(0,37,57,9120622126923481032558960),(0,47,57,44803884781478213385989600),(0,10,58,4512881583026993045652960000),(0,22,58,1274002929161255138511144000),(0,58,58,105171738266749344402127600),(2,0,0,84355985890420273096792160),(2,1,0,4960396489723852201461600),(2,2,0,75310844963089864801827200),(2,3,0,57622601220252932273837312),(2,4,0,202695970653709554444434720),(2,5,0,178416734858347555511806528),(2,6,0,19745257711680117266018624),(2,7,0,25740935631729929572236672),(2,8,0,115517566473097587724105696),(2,9,0,8413739061339947552170208),(2,10,0,62475162696615956072051968),(2,11,0,187525349260015094586807232)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num192: Check ctx192 sq192 p192 ts192:=by decide +kernel
lemma node192(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx192):False:=close w nn cap bad ctx192 sq192 g p192 ts192 num192
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq193:List LRow:=[]
private def p193:List PItem:=[⟨⟨2,2,600,0,5,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(57,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(57,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(57,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(49,1),(51,1),(57,1)]⟩]
private def ts193:List QTerm:=[(0,2,20,610451808241874768664000),(0,8,20,671682592711151004720000),(0,10,20,802988248492172717568000),(0,14,20,246856940877992802240000),(0,8,21,571491824730136077792000),(0,18,21,203616279754087268232000),(0,21,23,1256947761958343012400),(0,21,24,1202041866437104602000),(0,21,32,599250694326882312000),(0,22,45,3699921740891255419200),(0,1,47,5717952958510433330400),(0,11,48,8868672299568429066000),(0,13,48,4502937316680528495600),(0,14,48,467641721935636706076000),(0,47,48,697834092854125613754000),(0,3,49,15779764493881050120000),(0,9,50,22751230325445486219600),(0,1,51,4028884084176461285175),(0,10,51,274829016363889472892000),(0,13,51,728329120507833304425),(0,41,51,1254577063658238180000),(0,13,52,54076700371846152000),(0,3,53,8539787540124731908800),(0,35,53,731998628779421913600),(0,7,55,11892846091491289967060),(0,11,55,5712033953419668320885),(0,13,55,96621123263302479335),(0,34,55,283448808807403821160),(0,47,55,131254104953543282352000),(0,34,56,59551491645054613200),(0,40,56,299625347163441156000),(0,47,56,71739006274668040044000),(0,49,56,175355044931390822820000),(0,54,56,22623339116120814402000),(0,56,56,22623339116120814402000),(0,4,57,1600890363750014078388000),(0,36,57,1373063954267016235800),(0,48,57,232362367833089593869200),(0,52,57,301487406638151956283000),(0,55,57,402300750773143053369200),(0,56,57,106018114700626432008000),(0,57,57,122827505637981259215000),(2,0,0,346090882379815372800),(2,1,0,20377881828035163975840),(2,2,0,22493822148334741797584),(2,3,0,42359556756082279804816),(2,4,0,35665734704911777765920),(2,5,0,25775756270423666934240),(2,6,0,65169520450422896699040),(2,7,0,19759281633776349859680),(2,8,0,60494920119507359786880),(2,9,0,38882331799650513284640),(2,10,0,19707077017220926278000),(2,11,0,14284081960473262626480),(2,12,0,7689847836109843594080)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num193: Check ctx193 sq193 p193 ts193:=by decide +kernel
lemma node193(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx193):False:=close w nn cap bad ctx193 sq193 g p193 ts193 num193
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq194:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p194:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(55,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(56,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(56,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(48,1),(55,1),(56,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(48,1),(55,1),(56,1)]⟩]
private def ts194:List QTerm:=[(0,12,21,1987725890432881826784000),(0,19,21,9284737827784076509820),(0,21,23,1508476124016959388800),(0,20,25,22027575256373671538240),(0,22,41,13726429463459242988160),(0,22,45,13341922867718788116960),(0,1,47,25107607078897266908000),(0,15,47,5672961007911206419690),(0,17,47,206871757298407115170),(0,19,47,12227109336274115340340),(0,29,47,371026240190190526720),(0,11,48,35767259342975719035530),(0,13,48,8246611601653341890070),(0,46,48,4809227496182232442640),(0,47,48,250261227173471159568400),(0,11,49,2286687913565636285410),(0,27,49,11093952437178193639520),(0,29,49,5148256562641732774880),(0,9,50,6808634293125523421735),(0,13,50,16613069892244464158340),(0,45,50,3315104282319614511920),(0,13,51,33156112506887472159330),(0,20,51,33099481167745138427200),(0,33,51,8276681239289416231040),(0,50,51,409942647834423492933600),(0,28,52,17504717538533198415360),(0,3,53,31016835737480934343710),(0,13,53,206871757298407115170),(0,49,53,532828611485656372156800),(0,13,54,10559165728049800234355),(0,7,55,980658584599905209680),(0,11,55,17922762820080055250755),(0,47,55,1077750304490719136022000),(0,54,55,20356753588970931296400),(0,6,56,1956337493803858454454400),(0,9,56,11288070977623030985110),(0,10,56,1376493618501186183845600),(0,19,56,1240396425766492316975),(0,25,56,1551591627544789153280),(0,45,56,1730142002190450199840),(0,56,56,146371285479476859110400),(2,0,0,100601975354568309235776),(2,1,0,23693634011540145430720),(2,2,0,14822767913646258188864),(2,3,0,138470086531724817224416),(2,4,0,232699421160602137565760),(2,5,0,108766713638791113023264),(2,6,0,17926042886712978608640),(2,7,0,90895662031019405202016),(2,8,0,62323988043367846416224),(2,9,0,156692579480349102424448),(2,10,0,118892204215577418798592),(1,0,0,1956337493803858454454400),(1,1,0,66198962335490276854400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num194: Check ctx194 sq194 p194 ts194:=by decide +kernel
lemma node194(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx194):False:=close w nn cap bad ctx194 sq194 g p194 ts194 num194
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq195:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p195:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(55,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(55,1)]⟩]
private def ts195:List QTerm:=[(0,4,20,4043850612919461504000),(0,6,20,15125472195400025417600),(0,9,20,71144886090842689120),(0,12,20,17108034361061424760000),(0,14,20,5346250926789479702400),(0,9,22,597205211887219270880),(0,21,23,34895312740846586560),(0,20,41,64150046181982083040),(0,21,41,12462611693159495200),(0,20,45,33315573322221311040),(0,22,45,71194044981797434560),(0,1,47,43151616542390400690),(0,6,47,755381534016791532000),(0,19,47,14435547177956333230),(0,11,48,202695514952430460000),(0,47,48,13296512018228735976400),(0,3,49,266469532175276372585),(0,9,49,50704400499221121655),(0,29,49,13198747135389506400),(0,30,50,26882621033407743120),(0,45,50,66101293272908395840),(0,50,50,3574945721502832510000),(0,21,51,1981031354760872504800),(0,33,51,86074415051259352320),(0,47,51,1522409586510589749600),(0,48,51,9025710773767024385600),(0,49,51,488962292644129280400),(0,9,52,152472539974505197725),(0,17,52,12381445967255453155),(0,28,52,195566816937842118800),(0,30,52,19403939052667712480),(0,43,52,6231305846579747600),(0,3,53,19871945483449905760),(0,47,53,3329307562467094954800),(0,49,53,11393134375393199389600),(0,3,54,27485978950556176000),(0,1,55,87838438061175807065),(0,3,55,58586160085750426480),(0,15,55,223711525353905229560),(0,17,55,37420064081519100100),(0,19,55,204749616163131340075),(0,48,55,7797831039316781941200),(0,53,55,8442819076933996739600),(2,0,0,486632108607480523936),(2,1,0,1840158041126438798144),(2,2,0,887669843590019360832),(2,3,0,712349839598055658560),(2,4,0,752556066119267657280),(2,5,0,285493862536629275840),(2,6,0,990753652201362035808),(2,7,0,22079268126746905248),(2,8,0,199069592723370114592),(1,0,0,23196781241775288483200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num195: Check ctx195 sq195 p195 ts195:=by decide +kernel
lemma node195(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx195):False:=close w nn cap bad ctx195 sq195 g p195 ts195 num195
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq196:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,0,0,0,(-1)]]
private def p196:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(48,1),(50,1),(54,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(48,1),(50,1),(54,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(48,1),(50,1),(54,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(48,1),(50,1),(54,1)]⟩]
private def ts196:List QTerm:=[(0,6,21,70600318167910914217378603200),(0,10,21,184843469085462795289824438400),(0,12,21,25851697106618304725601310400),(0,6,22,75637703447347730065233289600),(0,10,22,219158833705937747338601782400),(0,21,27,529870142234393804503407200),(0,22,29,1368634530004407262346914400),(0,22,35,79913331497013280675691520),(0,22,37,59534125147638374425270720),(0,22,41,1651266861084354785709338560),(0,20,45,6905196473773546355063040),(0,22,45,3416776315675508004150487680),(0,1,47,2740040676500881372188759705),(0,6,47,58377388456261178242205245600),(0,10,47,22775480566812016108452172800),(0,12,47,115626453994937611182082073600),(0,15,47,157897051016797990556106775),(0,11,48,4115680554689398311444458785),(0,13,48,492789922595609887520485375),(0,46,48,64733718124180346126572640),(0,11,49,2129218142935529284703016960),(0,27,49,783243308392512271108934480),(0,29,49,198615368227483401194622720),(0,13,50,498817633649590052432052960),(0,4,51,19991017406181118115148888000),(0,7,51,143533031749764795292811640),(0,13,51,2210787602589862108463850760),(0,24,51,207127457443132398713229440),(0,41,51,328996350038462495477690240),(0,13,52,207876827941631802715530080),(0,24,52,242598953520407166540008960),(0,28,52,982726318969505337190592640),(0,8,53,51526271609278024056718260800),(0,10,53,68375795631595159207066461600),(0,12,53,9214353559524849996639055200),(0,27,53,552781518217544112515872640),(0,35,53,667288949725145882593980720),(0,49,53,18028585123804791511444742400),(0,12,54,456200470247714752974159485600),(0,19,54,368212697350378853623403920),(0,47,54,16136045401605987161737638400),(2,0,0,1993860875746630434105177152),(2,1,0,3083645475096680079299676416),(2,2,0,9469710926172613371036721472),(2,3,0,9483268991963294513295889216),(2,4,0,21546109388426829596717640608),(2,5,0,6595751363689076168869079136),(2,6,0,8903602152356053698298024096),(2,7,0,7955199797175726576396016544),(2,8,0,21293086934259797142832023296),(2,9,0,8517152819199989910043329248),(2,10,0,400989612544978621527225184),(2,11,0,1002795648555972122109800512),(1,0,0,184843469085462795289824438400),(1,1,0,75094230900142990177161254400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num196: Check ctx196 sq196 p196 ts196:=by decide +kernel
lemma node196(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx196):False:=close w nn cap bad ctx196 sq196 g p196 ts196 num196
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq197:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p197:List PItem:=[⟨⟨2,1,353,1,2,0⟩,1,[]⟩,⟨⟨2,2,609,3,4,0⟩,1,[]⟩,⟨⟨2,2,553,4,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩]
private def ts197:List QTerm:=[(0,0,20,131598278549504000),(0,4,20,179484566205793600),(0,6,20,8636695877632000),(0,11,20,685783063107490),(0,12,20,48805135833646400),(0,15,20,4902347785310),(0,1,22,2498758667520000),(0,3,22,1603414782771200),(0,9,22,5341758108825600),(0,15,22,367599176988160),(0,17,22,3816660545917440),(0,19,22,2280977007360000),(0,20,29,145593938944000),(0,21,33,80868599398400),(0,20,36,1483306757988000),(0,11,48,2915326348561920),(0,13,48,320997403988480),(0,46,48,236194184294400),(0,47,48,94072867132928000),(0,21,49,38211286463283200),(0,47,49,15840381449625600),(0,7,50,255423449031680),(0,11,50,2587141653854720),(0,13,50,947015617651200),(0,21,50,48310997172224000),(0,47,50,95789918211072000),(0,13,51,507679579750400),(0,47,51,41027426015232000),(0,48,51,88571395127705600),(0,49,51,39154674007040000),(0,1,52,169325898119680),(0,3,52,2041526607808000),(0,9,52,197652087019520),(0,15,52,336825592161745),(0,17,52,723915635819055),(0,30,52,134473311436800),(0,52,52,18238791159808000),(0,2,53,55359055130214400),(0,6,53,11418532672716800),(0,22,53,94091269573017600),(0,51,53,57304219545395200),(0,52,53,81864840960000000),(2,0,0,572169207808000),(2,1,0,412401134428160),(2,2,0,152303873925120),(2,3,0,564705008353280),(2,4,0,4092107130880000),(2,5,0,10177819901214720),(2,6,0,2924408253743104),(2,7,0,644591882895360),(2,8,0,13596133744328704),(2,9,0,1779351033249792),(2,10,0,5338605780582400),(1,0,0,74138469142528000),(1,1,0,324520419782656000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num197: Check ctx197 sq197 p197 ts197:=by decide +kernel
lemma node197(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx197):False:=close w nn cap bad ctx197 sq197 g p197 ts197 num197
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq202:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p202:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(54,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(56,1)]⟩]
private def ts202:List QTerm:=[(0,1,20,20406600146460970),(0,6,20,1762589905906030400),(0,10,20,336714344664048000),(0,12,20,700229029637233600),(0,15,20,48339108974550),(0,6,21,1467973738767036800),(0,14,21,57885595697267200),(0,3,22,4324304324115400),(0,9,22,22435524475922970),(0,15,22,8705639130778170),(0,19,22,6880644484518500),(0,21,23,7521999830889440),(0,21,32,386074266153280),(0,1,47,2658198449527600),(0,11,48,14714173679189590),(0,13,48,5316763277920010),(0,22,48,471105227582448000),(0,46,48,2941151764950640),(0,47,48,529584490059876800),(0,11,49,12658048134013840),(0,47,49,445948949174533200),(0,9,50,12971232322193760),(0,47,50,354039025584366000),(0,22,51,115020194210908000),(0,49,51,13625080814320400),(0,50,51,467242171546051600),(0,6,52,697001282206940000),(0,10,52,175214544723508000),(0,19,52,2808189568817600),(0,23,52,728506269140960),(0,49,52,48047755861669200),(0,50,52,532113031119199200),(0,52,52,413459838486166400),(0,51,53,417600557058439600),(0,3,54,5051584099045920),(0,52,54,505281894508797200),(0,54,54,4214783660876800),(0,47,55,233435693623021200),(0,54,55,14123743981404000),(0,1,56,1414373945286760),(0,3,56,11557413944575720),(0,9,56,1643605540815270),(0,15,56,8316547308542235),(0,17,56,4751285786498440),(0,19,56,915652199719335),(0,51,56,200830821849690000),(2,0,0,62550674450396192),(2,1,0,40372361214500608),(2,2,0,28366273564063488),(2,3,0,86666101734610080),(2,4,0,15104373838460672),(2,5,0,22053415664807488),(2,6,0,38014540120971072),(2,7,0,33944974686882240),(1,0,0,1383777383716928000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num202: Check ctx202 sq202 p202 ts202:=by decide +kernel
lemma node202(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx202):False:=close w nn cap bad ctx202 sq202 g p202 ts202 num202
private def sq203:List LRow:=[]
private def p203:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(55,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(56,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(56,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(56,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(48,1),(49,1),(56,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(48,1),(49,1),(56,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(48,1),(49,1),(56,1)]⟩]
private def ts203:List QTerm:=[(0,21,23,33090361672670183509520),(0,20,45,158977807471722006302480),(0,22,45,668960059124577275093440),(0,1,47,1106088730727312754494580),(0,6,47,15934435606034121043458400),(0,10,47,43969659295404970694909200),(0,19,47,96411167622013013107700),(0,0,48,15547862981052265050746800),(0,11,48,2183247089978241430937920),(0,13,48,1118748937165893300974140),(0,18,48,22135631580830771094459400),(0,11,49,2043788782137071771671780),(0,49,49,7121588707895367689785300),(0,26,50,455679740599210318817460),(0,41,50,496924129415542563655060),(0,13,51,1385751224682484246487620),(0,33,51,438327230081154014108680),(0,37,51,147553808891425524481320),(0,45,51,72752639917694662852300),(0,5,52,139592854450509250296015),(0,6,52,19525036807784927830784950),(0,22,52,39252676590596238855579200),(0,33,52,600740968489316262011580),(0,52,52,12343084474427643581895025),(0,10,53,14090716566809469690404400),(0,44,54,9868956683860197399700),(0,49,54,7121588707895367689785300),(0,8,55,23185335839783287343300200),(0,11,55,262413459660776797691900),(0,18,55,54938211305165926831320200),(0,40,55,109684298131717480086080),(0,44,55,23679695296655157014080),(0,10,56,231442087745621702294169400),(0,22,56,36046649207963604208223200),(0,37,56,9392555342578871796480),(2,0,0,2278553773413552570721992),(2,1,0,2445979028304628306467008),(2,2,0,695470470987776112519000),(2,3,0,695470470987776112519000),(2,4,0,2989281691298350180661464),(2,5,0,1359287111733528091842914),(2,6,0,5628082189270352578077330),(2,7,0,2714209586352863963361330),(2,8,0,3359004206979815984698746),(2,9,0,6211353774691544865942496),(2,10,0,4146946597164282639519000),(2,11,0,469497211386105027740040),(2,12,0,2838868532120151114478280),(2,13,0,1122647160006108852860304),(2,14,0,9310030649446454383996512),(2,15,0,3567022551537492439836264),(2,16,0,8423646018134905184360)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num203: Check ctx203 sq203 p203 ts203:=by decide +kernel
lemma node203(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx203):False:=close w nn cap bad ctx203 sq203 g p203 ts203 num203
lemma node201(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx201):False:=by
 rcases guardSplit w ctx201 g 617 with h|h
 · exact node202 w nn cap bad h
 · exact node203 w nn cap bad h
private def sq204:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,0,1,(-1),0,0,0]]
private def p204:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(55,1)]⟩]
private def ts204:List QTerm:=[(0,1,20,219450),(0,15,20,706040),(0,17,20,1986830),(0,9,22,7771570),(0,15,22,5429820),(0,17,22,819090),(0,21,23,1059520),(0,20,25,2024640),(0,21,25,2421280),(0,11,48,12075260),(0,13,48,4963940),(0,20,48,1249379200),(0,21,48,854711200),(0,47,48,4544800),(0,11,49,1641600),(0,21,49,6490400),(0,47,49,81259200),(0,20,50,567218400),(0,47,51,168127200),(0,48,51,335251200),(0,49,51,15595200),(0,50,51,357184800),(0,6,52,1674000),(0,19,52,1585800),(0,20,52,9659600),(0,22,52,314030000),(0,48,52,150178800),(0,51,52,151011000),(0,52,52,16639200),(0,1,53,1695275),(0,3,53,1936385),(0,9,53,4730240),(0,15,53,1864660),(0,49,53,122930000),(0,52,53,231581600),(0,20,54,332576000),(0,21,54,686872800),(0,47,54,68947200),(0,52,54,264520800),(0,54,54,47606400),(0,0,55,77565600),(0,2,55,55130400),(0,45,55,1410640),(0,46,55,571440),(0,48,55,212283200),(0,51,55,161560800),(0,55,55,111750400),(2,0,0,24861120),(2,1,0,12961344),(2,2,0,24624000),(2,3,0,22654080),(2,4,0,26199936),(2,5,0,1969920),(1,0,0,62380800),(1,1,0,200275200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num204: Check ctx204 sq204 p204 ts204:=by decide +kernel
lemma node204(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx204):False:=close w nn cap bad ctx204 sq204 g p204 ts204 num204
lemma node200(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx200):False:=by
 rcases guardSplit w ctx200 g 355 with h|h
 · exact node201 w nn cap bad h
 · exact node204 w nn cap bad h
private def sq205:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p205:List PItem:=[⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(54,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(54,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(54,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(47,1),(48,1),(54,1)]⟩]
private def ts205:List QTerm:=[(0,6,20,384085994055748096000),(0,10,20,320485276113648768000),(0,12,20,551434200757547264000),(0,14,20,416720206562247552000),(0,10,21,646584731266072320000),(0,9,22,20260585097671680800),(0,15,22,6118209279894912800),(0,19,22,11904984126146481600),(0,21,23,4313215841775381280),(0,21,25,411023125749350400),(0,21,33,47652043647799520),(0,21,41,1727753730776179200),(0,11,48,14156794809104064000),(0,46,48,1752035896553216000),(0,47,48,437418553307088832000),(0,11,49,6071619389632473600),(0,11,50,3050062322491430400),(0,47,50,695528230549447680000),(0,1,51,1476038232541049600),(0,10,51,20179994612856000000),(0,33,51,505932572454496000),(0,47,51,88901758356670848000),(0,49,51,49871887749078176000),(0,50,51,112200245837524960000),(0,21,52,48230381953003712000),(0,22,52,896722259187979072000),(0,23,52,839773607449600000),(0,47,52,139554186526274144000),(0,49,52,105483858789852192000),(0,52,52,81523745650571104000),(0,1,53,6740715488088170400),(0,3,53,623398596863477200),(0,9,53,4370943815674268000),(0,15,53,662033485509615200),(0,17,53,3102579776892146965),(0,19,53,96838551789704635),(0,52,53,271907739024217184000),(0,2,54,121739600854571606400),(0,12,54,60487132477246629600),(0,15,54,1367910052830762800),(0,48,54,140191502579896615600),(0,50,54,278936122320736372800),(0,51,54,377564571519482848000),(2,0,0,2736504513637171200),(2,1,0,2825728700057656320),(2,2,0,17876086657657484800),(2,3,0,45508215555407751680),(2,4,0,23011166238338480640),(2,5,0,21715499335234856960),(2,6,0,13055474685983242240),(2,7,0,52142498444722167872),(2,8,0,4102414352955823136),(2,9,0,1125489796999589792),(2,10,0,15253067212984296960),(1,0,0,199487550996312704000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num205: Check ctx205 sq205 p205 ts205:=by decide +kernel
lemma node205(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx205):False:=close w nn cap bad ctx205 sq205 g p205 ts205 num205
lemma node199(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx199):False:=by
 rcases guardSplit w ctx199 g 295 with h|h
 · exact node200 w nn cap bad h
 · exact node205 w nn cap bad h
private def sq206:List LRow:=[getrow #[0,1,0,0,0,0,(-1),0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,0,0,0,(-1)]]
private def p206:List PItem:=[⟨⟨2,2,616,0,4,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(48,1),(50,1),(53,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(48,1),(50,1),(53,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(48,1),(50,1),(53,1)]⟩]
private def ts206:List QTerm:=[(0,6,21,3141007256405966508817600),(0,12,21,10564047780164869959396800),(0,21,23,25792426415491101890720),(0,21,27,25298498187275265664480),(0,22,41,64079301262865520013600),(0,22,45,176943326677361225137600),(0,1,47,76085352073740862251680),(0,6,47,6281420200738365464064000),(0,10,47,2816837989578535937674400),(0,12,47,3427545761568225623679200),(0,23,47,8925761291138183118160),(0,0,48,2116363981610489197664000),(0,11,48,94229481395575037689935),(0,13,48,5970945668953338325665),(0,14,48,1310430531531564469828000),(0,38,48,18308323288901133142400),(0,11,49,62691158392746239465280),(0,27,49,4888564012177120583600),(0,32,49,4887110766913843864560),(0,2,51,5684360897988881953502400),(0,4,51,9964670086373568055730400),(0,7,51,16523750420918072874560),(0,8,51,938727275924312139874400),(0,10,51,1448006020758616106019200),(0,13,51,13070153899709339858240),(0,6,52,2708792971077820893250400),(0,12,52,2045721753889220384616800),(0,22,52,7218209542863083911357600),(0,35,52,13856231512847227577600),(0,0,53,909862698296824146976000),(0,12,53,5344039534587934840809600),(0,43,53,25144635173474580920960),(0,44,53,2878590222002665493440),(2,0,0,396004544426369159616),(2,1,0,49058809791749914073344),(2,2,0,69759126509691967409344),(2,3,0,182785974658630659521984),(2,4,0,283967819966289557473088),(2,5,0,319083835298770396718144),(2,6,0,24490089666295009326848),(2,7,0,65796900466928501624800),(2,8,0,487491468658497892200960),(2,9,0,46199105034015177870144),(2,10,0,83254862392307661081440),(2,11,0,1520403915726667734336),(2,12,0,324847857861103316635744),(2,13,0,58041358506761959261248),(2,14,0,195467756457807815793216),(2,15,0,132506426200360988907552),(2,16,0,691970154017573465215296),(2,17,0,266232144954157215037952),(2,18,0,135671571625300383396032),(1,0,0,6381598532257881204760000),(1,1,0,3467809486418842971617600),(1,2,0,3677444972902246170009600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num206: Check ctx206 sq206 p206 ts206:=by decide +kernel
lemma node206(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx206):False:=close w nn cap bad ctx206 sq206 g p206 ts206 num206
lemma node198(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx198):False:=by
 rcases guardSplit w ctx198 g 357 with h|h
 · exact node199 w nn cap bad h
 · exact node206 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq211:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p211:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(54,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(48,1),(51,1),(55,1)]⟩]
private def ts211:List QTerm:=[(0,2,20,77800473675522183657881600),(0,4,20,213303966920790542724520000),(0,6,20,20934135685380212062617600),(0,10,20,843893377328856453381744000),(0,9,22,16611075583779487719500000),(0,21,23,3617356733889860671227040),(0,22,45,10300601064080511776947840),(0,6,47,168128035519294866311370400),(0,41,47,1926617528426219394006560),(0,11,48,8630574270739321305229760),(0,14,48,3924580644077185253181600),(0,18,48,654852924828576104097624000),(0,11,49,1627258290606049310813040),(0,32,49,2975961968000323605059520),(0,9,50,8159109794677248332824720),(0,29,50,831129264683416571082240),(0,41,50,1519976812776812732823040),(0,50,50,180834437406151781699713600),(0,0,51,245498994719072146763091200),(0,4,51,41338810914435911062487200),(0,12,51,836261168259719480722704000),(0,15,51,2306899814450775383813120),(0,4,52,764389602662890017751469600),(0,24,52,7023799023992071483200),(0,1,53,2954744684135890407142645),(0,3,53,6590748243156518316060345),(0,15,53,4917487770902093367788420),(0,17,53,2629629455895957837405630),(0,3,54,4915638531798363291701200),(0,23,54,1886914436851789429177920),(0,24,54,2877567755053362201461680),(0,1,55,4726002957149448611043530),(0,3,55,5916946254722836985670635),(0,4,55,148351299174722964140154400),(0,15,55,7985952067345038135024040),(0,17,55,5226632301623246754516900),(0,19,55,1097430197035335169032575),(0,48,55,390961749787155116346160800),(0,52,55,538763656932495286998551600),(2,0,0,16214382685022429978654784),(2,1,0,2944967930692912466201408),(2,2,0,60192823683398998627939360),(2,3,0,12568115780626786558882560),(2,4,0,9017402206077768436497568),(2,5,0,56787257404998067827625536),(2,6,0,26528513370787972798610848),(2,7,0,21397451352115608746584096),(2,8,0,86897479192564342262793120),(2,9,0,33503827602971118972180480),(2,10,0,6298027413809928491879520),(1,0,0,1069872567605780437329204800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num211: Check ctx211 sq211 p211 ts211:=by decide +kernel
lemma node211(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx211):False:=close w nn cap bad ctx211 sq211 g p211 ts211 num211
private def sq212:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,0,1,0,0,0,0,0,(-1)],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p212:List PItem:=[⟨⟨2,1,354,0,2,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(51,1)]⟩,⟨⟨0,1,357,1,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(54,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(55,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(55,1)]⟩]
private def ts212:List QTerm:=[(0,10,20,167300301161801232619868979200),(0,9,22,5954002560533509886771531820),(0,15,22,199667817163180375444348180),(0,20,26,834854973654687122481780160),(0,22,45,5520120850380124829421725760),(0,1,47,1107409456412728159398676800),(0,41,47,66828463375356076300054240),(0,11,48,10615905136959784206560628800),(0,38,48,988143996395110376181912160),(0,47,48,81372360265406612266129284800),(0,11,49,6315427485450646490458531200),(0,9,50,4187507906064665450434174240),(0,47,50,122784023344779926508192169600),(0,0,51,85769655182796287484338850400),(0,4,51,53918758996391437421942443200),(0,6,51,174876244697927167486950828000),(0,12,51,78100323042108877353492586400),(0,15,51,4063848910960286362711575835),(0,17,51,2159569545453077313982271925),(0,36,51,2830289696739617377114410320),(0,0,52,98578556883506684472050476800),(0,3,52,3236972236911071589147744560),(0,4,52,211190098447478257046235715200),(0,7,52,3359444894378290815073650930),(0,9,52,869491616467731703968672410),(0,13,52,787234622326329634793007460),(0,18,52,45220674499048994426991048000),(0,30,52,445736229463650408129860640),(0,28,53,93974148912812645846817520),(0,32,53,68877352053207469482805120),(0,34,53,13390800688615724571528080),(0,3,54,5010363218734260129125704640),(0,28,54,405615344584237384346226720),(0,46,54,1582251747958803351264951040),(0,13,55,3042055443653772516738677280),(0,20,55,37846480082668335539251372800),(0,22,55,553578607122954667794163377600),(0,47,55,399337201264327031314405121600),(2,0,0,1237671407341752876505132064),(2,1,0,3198145758158004554383918336),(2,2,0,5757183823297001524351949184),(2,3,0,3383348997111452953430552256),(2,4,0,14020973177110708552731481536),(2,5,0,4198251309528314432076107968),(2,6,0,37545909679180844695526427840),(2,7,0,28179934863068055652601550848),(2,8,0,14591872762700243315705606592),(2,9,0,5593519468173693731512416640),(2,10,0,5334370640655673853056745280),(2,11,0,13288102472765034244019295296),(2,12,0,12910867952740583245413705024),(2,13,0,16038699117813982414322930496),(1,0,0,4682213978531779343188456000),(1,1,0,439396954027201182241016704000),(1,2,0,190031508777337839308505784000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num212: Check ctx212 sq212 p212 ts212:=by decide +kernel
lemma node212(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx212):False:=close w nn cap bad ctx212 sq212 g p212 ts212 num212
lemma node210(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx210):False:=by
 rcases guardSplit w ctx210 g 632 with h|h
 · exact node211 w nn cap bad h
 · exact node212 w nn cap bad h
private def sq213:List LRow:=[]
private def p213:List PItem:=[⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,609,3,4,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(54,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(54,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(54,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(47,1),(48,1),(54,1)]⟩]
private def ts213:List QTerm:=[(0,6,20,42189690680208168558796800),(0,10,20,48101470589496635073715200),(0,17,20,906021077313358129242480),(0,19,20,389334883349686432206480),(0,10,21,80589809413148695265280000),(0,15,22,137821147279173977283120),(0,17,22,1916774140738917836512080),(0,19,22,307386803697795793211520),(0,21,23,93489447104116400924160),(0,21,25,621508417311627633308160),(0,22,27,676718014565854506789120),(0,22,29,84356623315650049029120),(0,20,45,104215620631825900930560),(0,22,45,1049186941609740130659840),(0,11,48,2468594748322833739057920),(0,46,48,519695478945256624064000),(0,47,48,48740318889295193728940800),(0,11,49,476133553748373837528960),(0,11,50,239184461272657279885440),(0,47,50,54542998645353622702848000),(0,6,51,45256461898048816017504000),(0,8,51,24082445453671847923449600),(0,12,51,43090745339336160611366400),(0,36,51,551586978062655336673920),(0,48,51,31854652260157778981920000),(0,0,52,407685880723153023979350),(0,4,52,62786901958606475606136150),(0,7,52,98758382681311514099280),(0,9,52,399592121776703599775280),(0,11,52,156042382717766933565600),(0,18,52,5364885112657733380608000),(0,30,52,372185399971704433645440),(0,36,52,325008256388805006399435),(0,1,53,1383239177159361925633200),(0,3,53,100173490187334433222080),(0,9,53,1177944637587314330340840),(0,15,53,451343340293272419341520),(0,17,53,393917237012550074846040),(0,2,54,7091324070383032716364800),(0,6,54,35165572882905869051827200),(0,9,54,235403528176591032870120),(0,15,54,519807782673087587001240),(0,48,54,12140049504174554931379200),(0,52,54,31259050290057256547786325),(2,0,0,2855240062539654283776),(2,1,0,211740164443769680940544),(2,2,0,267009528177819382485760),(2,3,0,2841735326314967551125760),(2,4,0,4800265850012982550489600),(2,5,0,2263908199128209335168512),(2,6,0,2615806667054643796026624),(2,7,0,7786573682582665184678400),(2,8,0,1814970632519124623394816),(2,9,0,2061003837701092506670080),(2,10,0,4128446920362485059976448)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num213: Check ctx213 sq213 p213 ts213:=by decide +kernel
lemma node213(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx213):False:=close w nn cap bad ctx213 sq213 g p213 ts213 num213
lemma node209(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx209):False:=by
 rcases guardSplit w ctx209 g 295 with h|h
 · exact node210 w nn cap bad h
 · exact node213 w nn cap bad h
private def sq214:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,0,0,0,(-1)]]
private def p214:List PItem:=[⟨⟨2,2,600,0,5,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,113,9,0,625⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(53,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(48,1),(50,1),(53,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(48,1),(50,1),(53,1)]⟩]
private def ts214:List QTerm:=[(0,6,21,40248641504114553966529000),(0,10,21,80186575084516016733752000),(0,12,21,180619702448055922377283200),(0,16,21,21559521855601900375970600),(0,15,22,1054702982753311967188480),(0,20,23,215259518934584896090720),(0,21,23,233175785327559555306720),(0,21,27,1520026006243521628933620),(0,22,29,11754745157346991785120),(0,20,32,154412096369125441264320),(0,22,41,2070356243792740089912000),(0,22,45,2741381905344031378884000),(0,1,47,2765221794324700021362160),(0,6,47,120611742864065403643393600),(0,12,47,65465342611690968656238400),(0,0,48,12595309858841321055615200),(0,11,48,2228445725112637438861590),(0,13,48,69679588678292288688730),(0,14,48,73627134285238034386868800),(0,38,48,700596845260268454024000),(0,46,48,467363582135526348840720),(0,3,49,359992347390226278275675),(0,11,49,1794161541963380409593125),(0,36,49,425538337815461179180800),(0,13,50,171269612520168874466800),(0,45,50,284876404707214301183120),(0,23,51,127917053192885146748150),(0,27,51,726056865839501058374880),(0,35,51,418579422611721110529770),(0,13,52,276050025652700301573760),(0,34,52,55886701627228796272320),(0,52,52,322091092861560607220000),(0,12,53,97986712930798093244423200),(0,14,53,46926449500897354502880800),(0,43,53,66291104520217479240080),(0,47,53,3762653730896364227440000),(0,52,53,111153571311053652196489600),(2,0,0,186274260168860398767136),(2,1,0,2048011352528353691501120),(2,2,0,3779856103884374086613568),(2,3,0,5842476168860209017273312),(2,4,0,7775628283815035778152160),(2,5,0,5915307657251850817974656),(2,6,0,5159113175788271415366676),(2,7,0,3613355677612342217807904),(2,8,0,4984976687302551695925280),(2,9,0,1964795730508270889138220),(2,10,0,9365761308791582681635008),(2,11,0,1066622133168647917925248),(2,12,0,4824469714562616145735744),(2,13,0,15500168375662312714660800),(2,14,0,5280469904969878831343616),(1,0,0,159022751739364116272075200),(1,1,0,77733930828974834136366400),(1,2,0,80912369617320448585832000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num214: Check ctx214 sq214 p214 ts214:=by decide +kernel
lemma node214(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx214):False:=close w nn cap bad ctx214 sq214 g p214 ts214 num214
lemma node208(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx208):False:=by
 rcases guardSplit w ctx208 g 357 with h|h
 · exact node209 w nn cap bad h
 · exact node214 w nn cap bad h
private def sq217:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,0,1,(-1),0,0,0]]
private def p217:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(54,1)]⟩]
private def ts217:List QTerm:=[(0,1,20,20450679450),(0,15,20,756940430),(0,19,20,44732746520),(0,6,21,3808438162200),(0,8,21,2606598117400),(0,12,21,1026692086400),(0,1,22,56216975230),(0,9,22,213768852180),(0,15,22,93841524590),(0,21,22,11773403625600),(0,21,23,18021737760),(0,21,27,8677930540),(0,22,47,449594066400),(0,47,47,38640938400),(0,11,48,127466037295),(0,13,48,56127679505),(0,20,48,11269277005600),(0,21,48,7546731491700),(0,11,49,17325112000),(0,20,50,6536703395200),(0,22,50,510458195200),(0,47,50,786732095600),(0,20,51,861057078400),(0,36,51,20526552960),(0,38,51,19414322560),(0,45,51,620343200),(0,46,51,26980482880),(0,20,52,1415200286400),(0,22,52,6783839648000),(0,48,52,2250708779200),(0,51,52,548393747200),(0,52,52,640304218000),(0,20,53,4187218206400),(0,21,53,5463817596800),(0,47,53,792094724000),(0,52,53,3394272100000),(0,53,53,575864198000),(0,3,54,5286349100),(0,15,54,2462121460),(0,18,54,709031664000),(0,29,54,26242823680),(0,32,54,15797573920),(0,41,54,8969853920),(0,47,54,1023779758800),(0,49,54,651989970400),(2,0,0,18844435296),(2,1,0,239016195744),(2,2,0,401186629440),(2,3,0,20790134400),(2,4,0,213141209600),(2,5,0,5155201600),(2,6,0,276508787520),(2,7,0,20790134400),(1,0,0,235730416000),(1,1,0,2242543704000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num217: Check ctx217 sq217 p217 ts217:=by decide +kernel
lemma node217(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx217):False:=close w nn cap bad ctx217 sq217 g p217 ts217 num217
private def sq219:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p219:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,143,4,0,0⟩,1,[(49,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(54,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(55,1)]⟩]
private def ts219:List QTerm:=[(0,1,20,16189092049514109598920),(0,4,20,1061225089467762780312000),(0,15,20,2129380599342193325100),(0,19,20,1520016969529727419410),(0,5,21,300331050368233703910),(0,12,21,498708560327038451006400),(0,14,21,58403678816081422881600),(0,3,22,3303479908917872520930),(0,9,22,17940502127688109481550),(0,15,22,1039148707896581837070),(0,19,22,2255059429889226700860),(0,21,23,4011563173155767913600),(0,1,47,5094038466560519047485),(0,32,47,167627725207160718720),(0,11,48,7567543241926386257955),(0,13,48,148141651723697788890),(0,20,48,246629472414266649292800),(0,22,48,701158715944004012010400),(0,46,48,7053326397835888601200),(0,47,48,206789104885970712899600),(0,11,49,5094038466560519047485),(0,9,50,5386752429426973235105),(0,13,50,1066404000181877631685),(0,36,51,3715988914251875629680),(0,45,51,1383855622554017912640),(0,46,51,667393591235302228080),(0,1,52,4249784296980864069095),(0,17,52,594999762912333876405),(0,19,52,1529585116382874056935),(0,23,52,1055983562895171599280),(0,25,52,269508009626558462880),(0,52,52,242244769030842488678400),(0,3,53,3206594609493273357555),(0,47,53,127769051943061899890400),(0,52,53,242244769030842488678400),(0,0,54,202084522157368032792000),(0,52,54,143180520239665047281200),(0,1,55,2202893563426729706060),(0,3,55,7804366973765049695620),(0,9,55,1660151357134976249670),(0,15,55,5266849222132306966860),(0,17,55,418414143277289483745),(0,30,55,195030727059270006480),(2,0,0,10074697480911491383328),(2,1,0,29225652303369105445632),(2,2,0,18913226112503087918560),(2,3,0,27315174204482316887136),(2,4,0,49355468088781933611360),(2,5,0,13389277321581541956000),(2,6,0,8109966364984570367520),(2,7,0,17957822606613174113184),(2,8,0,4934248381029666205152),(2,9,0,15437538194743386273888),(1,0,0,1057113570853719206697600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num219: Check ctx219 sq219 p219 ts219:=by decide +kernel
lemma node219(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx219):False:=close w nn cap bad ctx219 sq219 g p219 ts219 num219
private def sq220:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p220:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(52,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(54,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(54,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(54,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(54,1)]⟩,⟨⟨1,2,624,3,0,632⟩,1,[(48,1),(49,1),(55,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(48,1),(49,1),(55,1)]⟩,⟨⟨1,2,568,6,0,632⟩,1,[(48,1),(49,1),(55,1)]⟩]
private def ts220:List QTerm:=[(0,4,20,1051982367474913441792294400),(0,5,21,2200682703373169412734760),(0,21,22,148850471553624435961079600),(0,20,24,1183475984387802291120200),(0,20,26,2060300655841539761045240),(0,21,29,3573850169229968868826320),(0,22,41,209440756468306050633440),(0,20,43,58911271431828009887880),(0,22,45,11893746554288048478064640),(0,1,47,17905293902156618758602900),(0,10,47,327955885198500320227842000),(0,11,48,26877329471527965585073195),(0,13,48,14032181930488565581518665),(0,14,48,289127984711640285623025400),(0,18,48,694146858480423445623848400),(0,38,48,3247728582877061001295800),(0,11,49,22477088735197197903889160),(0,13,50,4093023123681914510018580),(0,30,50,5413381431471969988667180),(0,41,50,8081583846840039312803600),(0,50,50,34660889014992184632403600),(0,28,51,136028824362730835783780),(0,36,51,2359268875342363233290900),(0,22,52,109137311562665184807185000),(0,52,52,17955646236496595129490400),(0,3,53,6868479524559347268597600),(0,49,53,307401334768042699619621300),(0,52,53,63521119702767586160653700),(0,7,55,2064168595154007991067240),(0,10,55,1287898980067430878886655800),(0,37,55,8125466656069013920438640),(0,47,55,204140321140891193018681000),(0,51,55,189827147669760703603883400),(2,0,0,24592106781443415969569704),(2,1,0,16589058002181527090119696),(2,2,0,23983777294654001142442720),(2,3,0,17208519058119526184369728),(2,4,0,55727221163907705407201040),(2,5,0,27956488481554389200530232),(2,6,0,79162325937048540061443208),(2,7,0,4057001334105034070560264),(2,8,0,2678146530609804960845328),(2,9,0,10523276087715279491861816),(2,10,0,79001657741396401787287064),(2,11,0,68557529227542174303306080),(2,12,0,69150950480348087451202264),(2,13,0,3702834772726177783137360),(2,14,0,2210335265359803698878520),(2,15,0,23812518470697643606438176),(2,16,0,39439999674094301104659904),(2,17,0,48051656833663979827181264),(2,18,0,11807792820384980341021312),(1,0,0,1051982367474913441792294400),(1,1,0,316169220395574212166919600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num220: Check ctx220 sq220 p220 ts220:=by decide +kernel
lemma node220(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx220):False:=close w nn cap bad ctx220 sq220 g p220 ts220 num220
lemma node218(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx218):False:=by
 rcases guardSplit w ctx218 g 617 with h|h
 · exact node219 w nn cap bad h
 · exact node220 w nn cap bad h
lemma node216(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx216):False:=by
 rcases guardSplit w ctx216 g 355 with h|h
 · exact node217 w nn cap bad h
 · exact node218 w nn cap bad h
private def sq221:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p221:List PItem:=[⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨2,2,553,4,6,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(50,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(51,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(53,1)]⟩]
private def ts221:List QTerm:=[(0,12,20,9766506657874176000),(0,19,21,28213776292262400),(0,1,22,598794897528801120),(0,3,22,41585222999970720),(0,9,22,620705895623409120),(0,15,22,33761040405086400),(0,17,22,359232049912286880),(0,19,22,491182059135552960),(0,20,29,34008252640588800),(0,21,47,8070629018190412800),(0,25,47,1164096209982720),(0,41,47,28815626225057280),(0,0,48,11900266557101260800),(0,11,48,325456010804557920),(0,13,48,41215668468045120),(0,14,48,3074005697853815550),(0,16,48,4496579202681681150),(0,46,48,183662558346362655),(0,47,48,14234355430741188225),(0,21,49,10384536174708057600),(0,11,50,288374430496472880),(0,13,50,144737195176474320),(0,21,50,9408583086884620800),(0,47,50,13313283630472358400),(0,11,51,222508936752137280),(0,17,51,25198616621465280),(0,20,51,16990443209593728000),(0,36,51,31343520855198720),(0,21,52,1391446866938688000),(0,22,52,38655434604000076800),(0,47,52,1469966642201030400),(0,49,52,2871243858726163200),(0,52,52,3955742728364448000),(0,2,53,8370833803755038400),(0,12,53,372517723316121600),(0,15,53,35705607112348320),(0,22,53,3715154806030563200),(0,30,53,17795465205171680),(0,44,53,58111296985916160),(0,50,53,7091623092099154400),(0,53,53,2236673232098175200),(2,0,0,124711078876629504),(2,1,0,23210242286278656),(2,2,0,441645857092962816),(2,3,0,578845193564112384),(2,4,0,1084873194587589120),(2,5,0,16928265775357440),(2,6,0,619558711341674496),(2,7,0,1604453500634932672),(2,8,0,304992138011214784),(2,9,0,685757395380999808),(1,0,0,903463170934732800),(1,1,0,6027588122595916800),(1,2,0,13307271359990630400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num221: Check ctx221 sq221 p221 ts221:=by decide +kernel
lemma node221(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx221):False:=close w nn cap bad ctx221 sq221 g p221 ts221 num221
lemma node215(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx215):False:=by
 rcases guardSplit w ctx215 g 295 with h|h
 · exact node216 w nn cap bad h
 · exact node221 w nn cap bad h
lemma node207(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx207):False:=by
 rcases guardSplit w ctx207 g 569 with h|h
 · exact node208 w nn cap bad h
 · exact node215 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq225:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p225:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,0,147,3,0,155⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(22,2),(50,1)]⟩]
private def ts225:List QTerm:=[(0,22,29,55540800),(0,1,47,230774800),(0,14,48,21923606000),(0,47,48,3081013400),(0,48,48,888652800),(0,3,49,187073945),(0,4,49,1776424000),(0,11,49,43700855),(0,8,50,21897158000),(0,27,50,28211200),(0,49,50,3036135400),(0,50,50,1732427600),(0,48,52,3496068400),(0,0,53,15761579200),(0,5,53,108751360),(0,8,53,6992136800),(0,22,53,8824983200),(0,37,53,36800720),(2,0,0,350777696),(2,1,0,561832736),(2,2,0,241263568),(2,3,0,349649248),(2,4,0,412768256),(2,5,0,462513456),(2,6,0,279685472),(2,7,0,279685472),(2,8,0,208628512),(2,9,0,810295280),(2,10,0,427621504),(1,0,0,13984273600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num225: Check ctx225 sq225 p225 ts225:=by decide +kernel
lemma node225(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx225):False:=close w nn cap bad ctx225 sq225 g p225 ts225 num225
private def sq226:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p226:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(22,2),(50,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(50,1)]⟩]
private def ts226:List QTerm:=[(0,1,22,14060950),(0,3,22,9324630),(0,9,22,76831630),(0,15,22,27143590),(0,1,47,44049600),(0,4,47,928264000),(0,8,47,1582563200),(0,14,48,4184712000),(0,48,48,836942400),(0,6,49,2419855200),(0,8,49,927914400),(0,16,49,470227200),(0,27,49,3445520),(0,35,49,2474880),(0,8,50,5112276800),(0,1,53,21833280),(0,9,53,16261245),(0,15,53,25585875),(2,0,0,104071968),(2,1,0,134497504),(2,2,0,82111616),(2,3,0,57020672),(2,4,0,133910784),(2,5,0,104071968),(2,6,0,39313888),(2,7,0,90972000),(2,8,0,39759552),(2,9,0,51212448),(1,0,0,8187480000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num226: Check ctx226 sq226 p226 ts226:=by decide +kernel
lemma node226(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx226):False:=close w nn cap bad ctx226 sq226 g p226 ts226 num226
lemma node224(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx224):False:=by
 rcases guardSplit w ctx224 g 151 with h|h
 · exact node225 w nn cap bad h
 · exact node226 w nn cap bad h
private def sq227:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p227:List PItem:=[⟨⟨2,1,294,0,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(50,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(52,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(52,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(52,1)]⟩]
private def ts227:List QTerm:=[(0,0,20,1663882190883568848896000),(0,6,20,631644447398927935488000),(0,12,20,3837502134662690404352000),(0,16,20,3837502134662690404352000),(0,18,20,3275764252147181623296000),(0,1,21,31123185458139712307200),(0,1,22,58212679684631748770670),(0,3,22,3301524675624253747200),(0,9,22,132448904898803741077650),(0,15,22,14324587504446377518080),(0,21,23,5860862096944667033600),(0,21,27,8352724652016351846400),(0,22,27,47720054069844402380800),(0,21,29,15349559379491126886400),(0,20,32,3480086329624294400000),(0,22,35,3443040566265159270400),(0,1,47,26971229220723847374080),(0,4,47,1825553366664467654246400),(0,6,47,864029430354212681932800),(0,8,47,1593782148550983699344800),(0,12,47,313464509351906658304000),(0,15,47,4056341713643834776320),(0,0,48,746424422286949546188800),(0,11,48,7040024116008451904000),(0,14,48,685268389911001930863200),(0,16,48,906945697793754603836000),(0,46,48,22044225963816193809200),(0,3,49,23175641876743201299200),(0,6,49,2377674870608621227716000),(0,9,49,41015286947849416375),(0,11,49,10567624942550101374025),(0,16,49,1142385917352193086464000),(0,32,49,8785690812656898901200),(0,6,50,2789933600847935416320000),(0,12,50,1991790907719794444288000),(0,35,50,18929980092488828416000),(0,32,51,1273191994377264537600),(0,41,51,11838732992871858790400),(0,7,52,13960608666571716915200),(0,43,52,1048291533325749350400),(0,44,52,10680215849102223360000),(2,0,0,837714639373534208000),(2,1,0,45456505740897442807808),(2,2,0,244834781981218218590208),(2,3,0,253600441887380095348384),(2,4,0,39362888558771098533888),(2,5,0,185281178968870890721632),(2,6,0,22214839531343476817920),(2,7,0,87427412602461077176320),(2,8,0,43092042113676415918080),(2,9,0,87783724002980579041280),(2,10,0,75388754538021814353920),(2,11,0,111445804211698361794560),(1,0,0,4768474633040554268672000),(1,1,0,3973019847459269105664000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num227: Check ctx227 sq227 p227 ts227:=by decide +kernel
lemma node227(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx227):False:=close w nn cap bad ctx227 sq227 g p227 ts227 num227
lemma node223(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx223):False:=by
 rcases guardSplit w ctx223 g 357 with h|h
 · exact node224 w nn cap bad h
 · exact node227 w nn cap bad h
private def sq229:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,0,(-1),0,0,0]]
private def p229:List PItem:=[⟨⟨2,1,294,0,6,0⟩,1,[]⟩,⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(50,1)]⟩]
private def ts229:List QTerm:=[(0,0,21,281225946843483408000),(0,5,21,6137548990990135680),(0,10,21,320199225971919840000),(0,1,22,65023819923793596840),(0,3,22,5820339133742170050),(0,9,22,164910245678117009460),(0,15,22,44724223776451944270),(0,19,22,78067898961383621940),(0,20,25,4699740919378152960),(0,21,27,3315822160574963520),(0,22,27,6572686266821113920),(0,20,32,2758039173907779840),(0,21,43,897596611034079840),(0,1,47,40692528211015316415),(0,15,47,13279668346085505585),(0,21,47,109888945599373044000),(0,23,47,17878870624944404400),(0,20,48,657630250256193895200),(0,47,48,76825275511038085200),(0,21,49,1014540823030842525600),(0,27,49,9083286644768331840),(0,29,49,11433157104457408320),(0,32,49,935258704119960480),(0,36,49,13029247544224260960),(0,6,50,1600195552267074855200),(0,10,50,2204087331554037130400),(0,12,50,5329438900503374026400),(0,19,50,15964271472785032240),(0,29,50,2075816546300211760),(0,35,50,9982245214746591520),(0,22,51,5755471153242070977600),(0,35,51,3404139794412895200),(0,47,51,543588131458160365200),(0,51,51,519811674221547021600),(0,1,52,6553171949395589895),(0,15,52,2662531111294148640),(0,17,52,705807246060195435),(0,19,52,576156251785107630),(0,48,52,3727462149767125801200),(0,49,52,507270411515421262800),(0,51,52,50469550762187700000),(2,0,0,6103749783782982240),(2,1,0,2042483876647737120),(2,2,0,75853551809084628384),(2,3,0,201947940724291834176),(2,4,0,74436108821474605920),(2,5,0,204472476838768855392),(2,6,0,42444050067965301440),(2,7,0,79620028468545091648),(2,8,0,55966881267771825312),(2,9,0,50163366219644257632),(2,10,0,231185075510869290720),(2,11,0,137652027893695257696),(1,0,0,4344599699693815161600),(1,1,0,123734124906875683200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num229: Check ctx229 sq229 p229 ts229:=by decide +kernel
lemma node229(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx229):False:=close w nn cap bad ctx229 sq229 g p229 ts229 num229
private def sq230:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,0,(-1),0,0,0]]
private def p230:List PItem:=[⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,141,4,0,157⟩,1,[(50,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(50,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(51,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(51,1)]⟩,⟨⟨1,1,101,1,0,103⟩,1,[(52,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(50,1)]⟩]
private def ts230:List QTerm:=[(0,5,21,241549030183609111191760),(0,8,21,1016157555045889512905600),(0,10,21,1627985598835394307054400),(0,19,21,26940179953246579808400),(0,9,22,971477172022275857988160),(0,21,22,27394185792849919989260800),(0,21,23,154971115487468552915360),(0,22,23,257448730260161203303200),(0,20,25,43645140161267483205600),(0,22,25,49150164793294881141120),(0,21,27,10188676252947648027360),(0,22,27,844583387523274040151200),(0,20,32,11057341988572176940000),(0,21,35,9651139395074848007200),(0,22,41,857915099764142752338400),(0,1,47,772226775885665494570800),(0,6,47,20537673823062927339182400),(0,12,47,422914829527984257525600),(0,32,47,31844464761131876870960),(0,36,47,6460221178535690717840),(0,11,48,116248057831050419541245),(0,13,48,108839286441476754513955),(0,22,48,31523801107632627267408000),(0,34,48,22035862116742971368400),(0,3,49,138689157257868459147645),(0,9,49,93110443772661633310115),(0,27,49,34874851881519086411600),(0,32,49,96544679935736372768640),(0,36,49,35143620310455486421680),(0,6,50,48896452591624072062560000),(0,8,50,33319438941345436222482400),(0,12,50,45803686411082578344560000),(0,5,51,432994579615186087429360),(0,12,51,1309151260174941919260000),(0,27,51,21711372793772757930960),(0,29,51,7972852571685484224640),(0,35,51,57772644851053476851920),(0,22,52,14129585525235644341132800),(0,30,52,87681614096023137281280),(0,43,52,50882487812606897182160),(0,45,52,10646951400753614521760),(2,0,0,195464008616212276825920),(2,1,0,1439309284605124294544288),(2,2,0,1816466566737869297506720),(2,3,0,1302590684738343429239232),(2,4,0,1545098311230725346587712),(2,5,0,84967171817893361739424),(2,6,0,2465398271839264988919584),(2,7,0,538140593166215689993632),(2,8,0,523284168249652119960064),(2,9,0,653523066925850180763648),(2,10,0,2799145247354196153503232),(2,11,0,2356127907128873506899104),(1,0,0,29795342007251722659236800),(1,1,0,28782510932832489836523200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num230: Check ctx230 sq230 p230 ts230:=by decide +kernel
lemma node230(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx230):False:=close w nn cap bad ctx230 sq230 g p230 ts230 num230
lemma node228(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx228):False:=by
 rcases guardSplit w ctx228 g 103 with h|h
 · exact node229 w nn cap bad h
 · exact node230 w nn cap bad h
lemma node222(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx222):False:=by
 rcases guardSplit w ctx222 g 569 with h|h
 · exact node223 w nn cap bad h
 · exact node228 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq235:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p235:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(52,1)]⟩]
private def ts235:List QTerm:=[(0,4,20,740161493749213811200),(0,6,20,971107496119616628800),(0,1,22,3298459847959878230),(0,3,22,4104264554427682740),(0,6,22,669511332482884896000),(0,9,22,15622596841743519020),(0,15,22,3679930250592004650),(0,21,27,4950208607848528000),(0,20,32,1300763396529143680),(0,21,35,634929276145236000),(0,22,45,2182017833552228480),(0,1,47,5095874883681120820),(0,10,47,432798580173832167200),(0,15,47,1711249449657817705),(0,17,47,297228417603657795),(0,18,47,77459699383877072800),(0,11,48,1865133460692069185),(0,13,48,591256984587229535),(0,2,49,320461881486118811200),(0,10,49,135443199927821764000),(0,19,49,917594852330567280),(0,21,49,55713556745453030400),(0,43,49,1499381593564979040),(0,45,49,162662098300918880),(0,7,50,5512577196408206575),(0,13,50,277779060065997745),(0,30,50,377620426689682240),(0,21,51,88889299221119278400),(0,23,51,1402366218783346400),(0,27,51,1255281366452230080),(0,35,51,134921356761305520),(0,51,51,22222324805279819600),(0,13,52,1619744493569143280),(0,22,52,162151818297013460800),(0,1,53,3799482362471939915),(0,3,53,6407803752039776140),(0,9,53,3148108271759610975),(0,15,53,2716039353988514570),(0,48,53,163428217840923206000),(0,52,53,91945401952033034800),(2,0,0,38283386827725188032),(2,1,0,53553050038454135776),(2,2,0,11619377898018482272),(2,3,0,3876997132580976160),(2,4,0,5609332543607026432),(2,5,0,46285600449821974944),(2,6,0,11593527387410647200),(2,7,0,8291667767498468224),(2,8,0,14556881992616799360),(1,0,0,88889299221119278400),(1,1,0,109873077610509264000),(1,2,0,1203491579806349212800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num235: Check ctx235 sq235 p235 ts235:=by decide +kernel
lemma node235(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx235):False:=close w nn cap bad ctx235 sq235 g p235 ts235 num235
private def sq236:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,1,0,0,(-1),0,0,0,0,0]]
private def p236:List PItem:=[⟨⟨2,1,356,0,1,0⟩,1,[]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(52,1)]⟩]
private def ts236:List QTerm:=[(0,4,20,122998170818481943714811200),(0,6,20,6388713445853562466069868800),(0,12,20,1826387987007784549186288000),(0,5,21,9114737764547484213745920),(0,4,22,179560572117764597550857600),(0,6,22,7724105715770548980146062400),(0,21,27,62957970055046770401525120),(0,21,35,1801218893884779088939520),(0,22,41,4912682240294573816355360),(0,22,45,2486871863905694688865440),(0,21,46,1692733902443070037068800),(0,1,47,28932282135448834943887725),(0,2,47,681008070892817027940339200),(0,10,47,1280946625690268566124488800),(0,15,47,5457752094163433051246915),(0,41,47,6405649335575085837101680),(0,11,48,29597347214254161942456405),(0,13,48,292868048997161017886635),(0,14,48,50658882646057429369060800),(0,34,48,17525494006133176167231280),(0,47,48,841141736415007156622266800),(0,10,49,1763716443261254994155060000),(0,19,49,40921766199266010501979840),(0,43,49,3885281836485347870313280),(0,7,50,58507622696837783933508340),(0,13,50,354768362855218690334620),(0,30,50,2355090018975444591862720),(0,3,51,10185709107896949980126720),(0,19,51,804048603660458267607680),(0,21,51,52954967692053420759131200),(0,23,51,4223054865012298124673840),(0,27,51,24737160681785129589581040),(0,35,51,1049551464248048979081120),(0,51,51,11362251987403304559449200),(0,13,52,24903655248615935652857440),(0,22,52,5271639362483563294049418400),(0,33,52,4405376927421915340411920),(0,37,52,124907157342452744246960),(0,0,53,324794221399694435884172800),(0,7,53,909513362723351351351355),(0,13,53,13303314234456159222524645),(0,22,53,6907320239211131441775569600),(2,0,0,1361537363281135253385632),(2,1,0,207395483203502366202049536),(2,2,0,196120726995823269537610368),(2,3,0,150529509981693922527049216),(2,4,0,49102349026442773297022112),(2,5,0,6140333767104104108468640),(2,6,0,5225670484001317119055392),(2,7,0,222255414889801679513315456),(2,8,0,205924017418615147676427072),(2,9,0,51181813198263313482545120),(2,10,0,156052085944426163116827232),(1,0,0,317756480605840268914923200),(1,1,0,291044276071472432432433600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num236: Check ctx236 sq236 p236 ts236:=by decide +kernel
lemma node236(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx236):False:=close w nn cap bad ctx236 sq236 g p236 ts236 num236
lemma node234(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx234):False:=by
 rcases guardSplit w ctx234 g 617 with h|h
 · exact node235 w nn cap bad h
 · exact node236 w nn cap bad h
private def sq238:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p238:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(52,1)]⟩]
private def ts238:List QTerm:=[(0,1,22,5004945090819878778760),(0,3,22,1342336493740177844260),(0,9,22,19310802772354382979660),(0,15,22,6581220446136669920560),(0,17,22,208144227384401158400),(0,19,22,10100629250366119976920),(0,21,23,910653730574613568960),(0,21,27,210778597390747811520),(0,22,27,747177222274436463360),(0,21,33,175279349376337817600),(0,20,41,407177872627407480000),(0,1,47,3153589178253122501280),(0,6,47,256828165459401115104000),(0,10,47,38681897899603710600000),(0,23,47,759084474852812500000),(0,11,48,4364024809616453233535),(0,13,48,2697980816682892857665),(0,14,48,220999357198283765016800),(0,16,48,224473234810816490615200),(0,34,48,106164501210557611600),(0,46,48,393664569182870170960),(0,2,49,18393080477417677688000),(0,10,49,705543293011882727800000),(0,45,49,38124697543947929600),(0,49,49,91326314120393327777600),(0,3,50,1263955843713995489370),(0,4,50,538110872598550988592000),(0,9,50,504601402253602316390),(0,24,50,133698885632739828160),(0,30,50,1672471968082753621120),(0,50,50,8325769095376046336000),(0,21,51,25652205975526671240000),(0,23,51,425704553585171894240),(0,33,51,222651285085677704800),(0,47,51,9328965573741334252800),(0,51,51,12826102987763335620000),(0,12,52,55333436090355803272000),(0,52,52,4500333892387289284000),(0,7,53,2583758356536610273140),(0,13,53,5258458852567461146860),(0,18,53,25652205975526671240000),(0,30,53,494038764925353611360),(2,0,0,7772633578243567595232),(2,1,0,15711423093447882996448),(2,2,0,19787887596928551607456),(2,3,0,2624695114463917995424),(2,4,0,11722803308647686328384),(2,5,0,14870970450547537575872),(2,6,0,6583662074841664542400),(2,7,0,31295925362150517076544),(2,8,0,1026088239021066849600),(2,9,0,1675862651746054257280),(2,10,0,26835616770063259119680),(1,0,0,429547677996856910163200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num238: Check ctx238 sq238 p238 ts238:=by decide +kernel
lemma node238(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx238):False:=close w nn cap bad ctx238 sq238 g p238 ts238 num238
private def sq239:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p239:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(53,1)]⟩]
private def ts239:List QTerm:=[(0,1,22,127023580505967782490),(0,3,22,24627120301480384170),(0,9,22,493571114801822564640),(0,15,22,173129194248945798780),(0,19,22,281291935963842790560),(0,21,23,18450805179330092480),(0,21,27,33707070040032025600),(0,22,27,211100790997797120),(0,20,41,22076687309214605760),(0,20,45,11630382730817419840),(0,1,47,41347423884663071280),(0,6,47,10674048768957364484000),(0,8,47,4049383931672771293600),(0,10,47,3531537866917460584800),(0,18,47,1434252572542073037600),(0,0,48,3259572032666454404150),(0,11,48,109582277686544770380),(0,13,48,61040005667702818155),(0,14,48,565772576642395062550),(0,16,48,1452352508690064650550),(0,46,48,18273107706744698955),(0,10,49,7371709538776728818400),(0,17,49,6341618110015873440),(0,43,49,29098187289027657360),(0,45,49,3527368922439531520),(0,4,50,11205053487175250304000),(0,9,50,57601302481110276000),(0,24,50,35440576424844752720),(0,28,50,31125627193668465760),(0,30,50,18977478148705592880),(0,21,51,4954998145839401217600),(0,33,51,26078937609681059040),(0,51,51,2477499072919700608800),(0,12,52,1852894356217703861600),(0,36,52,33180397070656525200),(0,12,53,9161556745481765301600),(0,19,53,74953255212751996080),(0,51,53,3518761344100459077600),(2,0,0,513971197567644556730),(2,1,0,423630540289968379930),(2,2,0,339107934325341140442),(2,3,0,101083213419546194298),(2,4,0,222469971416388111480),(2,5,0,161737731559572009408),(2,6,0,701934269250720881088),(2,7,0,9775637526307347424),(2,8,0,184421573740014898240),(2,9,0,591020777702579786656),(2,10,0,252973200742781220576),(2,11,0,111016645987472926848),(1,0,0,7880678496473722934400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num239: Check ctx239 sq239 p239 ts239:=by decide +kernel
lemma node239(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx239):False:=close w nn cap bad ctx239 sq239 g p239 ts239 num239
lemma node237(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx237):False:=by
 rcases guardSplit w ctx237 g 157 with h|h
 · exact node238 w nn cap bad h
 · exact node239 w nn cap bad h
lemma node233(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx233):False:=by
 rcases guardSplit w ctx233 g 625 with h|h
 · exact node234 w nn cap bad h
 · exact node237 w nn cap bad h
private def sq242:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p242:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(52,1)]⟩]
private def ts242:List QTerm:=[(0,4,20,1564142917083135739200),(0,6,20,10067464854703641220800),(0,12,20,438823708466773574400),(0,14,20,99307811014510761600),(0,10,21,977947039285099632000),(0,1,22,118525904610284217690),(0,9,22,300566209196967292740),(0,15,22,74551945990001897550),(0,19,22,51450336685861595700),(0,21,23,3179112688813735680),(0,21,25,37794210321192531840),(0,21,27,45930034799442048480),(0,22,27,12450677426187255360),(0,21,33,8897786916879939360),(0,22,35,27462164190307645440),(0,20,43,25547588813237242560),(0,1,47,45960788890181364480),(0,2,47,2596025492728697208000),(0,10,47,89138278632051247200),(0,12,47,1384377226708543372800),(0,26,47,782954785776946320),(0,11,48,71077803016298402160),(0,21,48,3441688571215670724000),(0,4,49,1900270674442642665600),(0,10,49,2684305270718302728000),(0,17,49,2712357220811956320),(0,48,49,1650408185514970879200),(0,20,50,1885282044881311540800),(0,28,50,36236704534039926960),(0,30,50,11738895931584200400),(0,50,50,1187127782261930678400),(0,9,51,13005659840715736320),(0,49,51,1973443789103102876400),(0,50,51,1199025150314339588000),(0,51,51,5582272087280159200),(0,7,52,20325114022043426880),(0,51,52,617574614359112514400),(0,1,53,69550404404520206780),(0,9,53,5423330858695226800),(0,15,53,5125268987962774865),(0,19,53,2096358795382240355),(0,25,53,21455279420950935040),(0,50,53,685449624322658919600),(2,0,0,275650654061729291328),(2,1,0,530374807704694723968),(2,2,0,47185364732479882944),(2,3,0,33175811605441818336),(2,4,0,40073427797597541408),(2,5,0,196292825585615465472),(2,6,0,244203814903306093920),(2,7,0,6588826262238067104),(2,8,0,323646098142278091360),(2,9,0,99534649308639022080),(1,0,0,8153006179961355315200),(1,1,0,354701696972418356800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num242: Check ctx242 sq242 p242 ts242:=by decide +kernel
lemma node242(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx242):False:=close w nn cap bad ctx242 sq242 g p242 ts242 num242
private def sq244:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,1,0,0,0,0,(-1)]]
private def p244:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(53,1)]⟩]
private def ts244:List QTerm:=[(0,4,20,607938357625211469952000),(0,6,20,571760577541033084792000),(0,12,20,96481902023232342456000),(0,1,22,1288531882623270339210),(0,3,22,1686111605816914912540),(0,6,22,413324793516654443768000),(0,9,22,9681665241808427781280),(0,15,22,1680274021749837711100),(0,19,22,1556926703647590137630),(0,21,27,1484545276216770382880),(0,21,35,68419763479216326720),(0,22,41,1676093630921877231520),(0,1,47,2868975256030000519475),(0,4,47,46843266031850208801600),(0,6,47,102825287754669344604800),(0,8,47,64124010226626111982400),(0,10,47,187518581228137144523200),(0,15,47,491303721276505125725),(0,18,47,29166912380327814212000),(0,0,48,69896264565488704996000),(0,11,48,741769368770260739530),(0,13,48,1006888803275303505350),(0,46,48,1029510920080651699760),(0,2,49,282294756576753612336000),(0,43,49,304600904024630758800),(0,49,49,11015367597741274130400),(0,7,50,1314378895904307807610),(0,11,50,40624234565784693990),(0,30,50,121986694887350299600),(0,38,50,204095747595154346800),(0,49,50,12024753313812606886800),(0,2,51,107742694733693768752000),(0,26,51,277102492572718343360),(0,38,51,134777528231520601840),(0,41,51,35108337624025581600),(0,49,51,72344508448361971975200),(0,51,51,66349503113472655563600),(0,6,53,49564668692305093968000),(0,1,54,4269041512738860487300),(0,3,54,2688153312545872438330),(0,9,54,1973517157133392679700),(0,15,54,1088315044856256323470),(0,51,54,12436698534938670861200),(2,0,0,17508457783293004852544),(2,1,0,31279315507481099139808),(2,2,0,12418734581899046158688),(2,3,0,7047605514358300602208),(2,4,0,26743414295536791036000),(2,5,0,1984616023209615378208),(2,6,0,5834778716241428906784),(2,7,0,6254746413849509963520),(2,8,0,2773980691661690078720),(2,9,0,6454643953241283345920),(1,0,0,862287911523476939308800),(1,1,0,77556384086158651784000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num244: Check ctx244 sq244 p244 ts244:=by decide +kernel
lemma node244(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx244):False:=close w nn cap bad ctx244 sq244 g p244 ts244 num244
private def sq245:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)]]
private def p245:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(50,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(53,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(53,1)]⟩]
private def ts245:List QTerm:=[(0,4,20,738403596912564840259200),(0,6,20,464222336571072424568000),(0,6,22,1307400666472989026875200),(0,10,22,540672996786773471612800),(0,22,23,1008314660474346088160),(0,21,27,6502887996271339448160),(0,22,41,1943346199704637662400),(0,20,45,1127926993575205295840),(0,22,45,555658794706312943840),(0,1,47,3330000453461790726080),(0,2,47,77292079629883225731200),(0,6,47,333343866380954702120000),(0,10,47,179791843306249879112800),(0,33,47,891634629625367246560),(0,0,48,616931867899403390335200),(0,11,48,8206602325511725835545),(0,13,48,4702493396654640473175),(0,14,48,139186104183494053672800),(0,16,48,24298367381036452178400),(0,47,48,75998655329139200742000),(0,17,49,3111872747531070396460),(0,19,49,2399092391970403614340),(0,7,50,9934289355513227347040),(0,2,51,69080646292546339198400),(0,18,51,42825046693626780507200),(0,26,51,875596764489666006400),(0,30,51,155952839220539311440),(0,41,51,1637912746879650390880),(0,49,51,220597760778804450720400),(0,51,51,37185143315248647867200),(0,22,52,303267823707254845644000),(0,33,52,3041474996678665826160),(0,49,53,244047542687370974620800),(0,53,53,72383660015611083707200),(0,0,54,263611272431126993586400),(0,5,54,8907847025869860260000),(0,22,54,155410166312916167913600),(0,37,54,301388620585577820400),(0,38,54,865610877351822758640),(0,44,54,301388620585577820400),(0,49,54,28631918955629892938000),(2,0,0,4310990169822786482016),(2,1,0,46030067552665685193728),(2,2,0,30651853953459502129600),(2,3,0,4286122575585780124192),(2,4,0,43650545762339774379680),(2,5,0,38670696972174627009856),(2,6,0,14527422918535834800448),(2,7,0,4453474104148587901696),(2,8,0,15422948341505234800064),(2,9,0,19724612822141480154240),(2,10,0,3188045515257472841088),(2,11,0,14161138744030414190976),(2,12,0,5790692801248886696576),(1,0,0,418522297139076374720000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num245: Check ctx245 sq245 p245 ts245:=by decide +kernel
lemma node245(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx245):False:=close w nn cap bad ctx245 sq245 g p245 ts245 num245
lemma node243(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx243):False:=by
 rcases guardSplit w ctx243 g 617 with h|h
 · exact node244 w nn cap bad h
 · exact node245 w nn cap bad h
lemma node241(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx241):False:=by
 rcases guardSplit w ctx241 g 355 with h|h
 · exact node242 w nn cap bad h
 · exact node243 w nn cap bad h
private def sq247:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p247:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(52,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(21,2),(22,2),(49,1),(50,1),(51,1),(52,2),(53,2)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(21,2),(22,2),(49,1),(50,1),(51,1),(52,2),(53,2)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(21,2),(49,1),(52,1),(53,1)]⟩]
private def ts247:List QTerm:=[(0,6,21,109523173648163492120000),(0,10,21,62083221734414951670400),(0,1,22,3241763441590774366750),(0,9,22,6387856565602162751320),(0,15,22,1882820713094515470550),(0,19,22,2159831735034512465140),(0,21,23,340059923017164607520),(0,22,23,503567933768111816320),(0,21,27,257370528044930442880),(0,1,47,1926237990333209886875),(0,10,47,49350059739940933964000),(0,15,47,266859548941304158725),(0,0,48,147494101724957509361600),(0,11,48,339188156281255932400),(0,14,48,34495411454182498292000),(0,16,48,32810438136831820126400),(0,10,49,28585673417058573629600),(0,17,49,429115737580752574800),(0,3,50,170987219163181189650),(0,4,50,212790765504760645656000),(0,9,50,50522996113712856470),(0,15,50,112923559135718615295),(0,17,50,71727242242349341785),(0,50,50,26340808957064793404000),(0,4,51,52681617914129586808000),(0,9,51,38774193414472289760),(0,26,51,85817892524637632800),(0,30,51,54216671635974229120),(0,50,51,10820003523461055486400),(0,51,51,14879353262355909267200),(0,0,52,121153103878077186464000),(0,6,52,52742739120522771614400),(0,12,52,62845266202275803095200),(0,16,52,2409466839229931934400),(0,1,53,953555855075101418240),(0,2,53,100149049644528871764800),(0,4,53,47406310524006100150400),(0,12,53,52681617914129586808000),(0,26,53,42545680937863458080),(2,0,0,2190463472963269842400),(2,1,0,9623679043179484637792),(2,2,0,1790600760760679963168),(2,3,0,2947353614947808178336),(2,4,0,1104321947182616887296),(2,5,0,3607780235510307587808),(2,6,0,2616934632073474725280),(2,7,0,2432012695676771774784),(2,8,0,949221259574231352128),(2,9,0,310167257956651374112),(2,10,0,3582045247498235442048),(2,11,0,1786362389693148583168),(2,12,0,3511827791489811848992),(2,13,0,8542348852375408953088),(1,0,0,105485478241045543228800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num247: Check ctx247 sq247 p247 ts247:=by decide +kernel
lemma node247(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx247):False:=close w nn cap bad ctx247 sq247 g p247 ts247 num247
private def sq249:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p249:List PItem:=[⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(52,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(53,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(49,1),(52,1),(54,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(49,1),(52,1),(54,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(47,1),(48,1),(51,1)]⟩]
private def ts249:List QTerm:=[(0,4,20,65058258473469412267200),(0,1,22,342986831376298449710),(0,3,22,105568640752945009690),(0,9,22,870318462038361104730),(0,15,22,56678520665396081790),(0,21,27,113778615139979854400),(0,22,45,179544590953230346240),(0,1,47,168751028734594829490),(0,4,47,6752061203126535053600),(0,6,47,14478355630718575200000),(0,10,47,25383311852601947969600),(0,12,47,5167223669916197280000),(0,15,47,73140861326206760910),(0,0,48,33409751557656291678400),(0,11,48,9690997576543563210),(0,13,48,860581195561915350),(0,38,48,21590542543060846240),(0,46,48,84574493810016396080),(0,2,49,34765365343785265168000),(0,10,49,8828678032461557987200),(0,7,50,134828500852781691520),(0,30,50,27195914052190512000),(0,38,50,76707070601599272640),(0,49,50,2820872384190944444000),(0,50,50,3643585853575965450400),(0,2,51,7874051398263148172000),(0,30,51,69270930491298937600),(0,49,51,7147220858115241384800),(0,51,51,5010942454763764860800),(0,0,52,9415085416539590275200),(0,3,52,7959256978591584000),(0,6,52,6576220039929721861600),(0,27,52,77391772130118124800),(0,1,54,392769200545513061875),(0,3,54,377165427192161209195),(0,9,54,145977034569094038475),(0,15,54,127801227973315671465),(0,17,54,4919272054815977790),(2,0,0,1289371817255660684480),(2,1,0,2920915510299979985760),(2,2,0,1121906163235553167232),(2,3,0,96084105257076543712),(2,4,0,2033678804993099744064),(2,5,0,369392055230278931008),(2,6,0,692362264667178424896),(2,7,0,260003527135254978176),(2,8,0,287692175225154360064),(2,9,0,617746627277619202400),(2,10,0,582611605094660750976),(2,11,0,527335660965619286624),(2,12,0,637232614722527270208),(1,0,0,14574343414303861801600),(1,1,0,64669296404823363220800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num249: Check ctx249 sq249 p249 ts249:=by decide +kernel
lemma node249(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx249):False:=close w nn cap bad ctx249 sq249 g p249 ts249 num249
private def sq250:List LRow:=[]
private def p250:List PItem:=[⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(51,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(52,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(52,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(53,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(54,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(54,1)]⟩,⟨⟨1,1,101,1,0,103⟩,1,[(48,1),(50,1),(51,1),(52,1),(54,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(48,1),(50,1),(51,1),(52,1),(54,1)]⟩,⟨⟨1,2,105,4,0,121⟩,1,[(21,2),(48,1),(52,1),(54,1)]⟩]
private def ts250:List QTerm:=[(0,21,23,64879373560703425765694880),(0,22,23,10509754811670151677015120),(0,21,27,76427458984169933416291120),(0,22,27,68750145338429854716492760),(0,22,33,9117632776145400607439080),(0,22,41,151456990234003690463512040),(0,20,43,48665452837674800443826240),(0,22,45,51314942035610149501051960),(0,1,47,112791832319221184649926155),(0,6,47,8890886470614642252664278400),(0,10,47,4914737181341914344318229800),(0,12,47,2006394141128171034356738400),(0,15,47,14812503255026365133679665),(0,0,48,8723325378813327453673544200),(0,11,48,81476726219713731618788520),(0,13,48,52916083052170263141653860),(0,14,48,346937652870746032840842000),(0,16,48,5894458577503468514905421400),(0,46,48,33853009454270641842896160),(0,4,49,2398429838491195680173921000),(0,10,49,10093968847996900550572730200),(0,12,49,4260585217075283504796932000),(0,19,49,105640642813666835856926020),(0,4,50,7963639399167064497004100400),(0,7,50,28455082602011223213034200),(0,44,50,13149288406705880376573860),(0,2,51,4595378755418767991753010600),(0,30,51,2659993157693373444029460),(0,12,52,18564315023034862609609793000),(0,0,53,4387336193865665039036625400),(0,19,53,7319250394932582230303440),(0,45,53,52513404090374253309353920),(0,53,53,3377815537846897598042814100),(0,5,54,28393076882247100617386940),(0,37,54,79582521069448899781623320),(0,47,54,206754520878079176872486700),(0,53,54,1444957363624647604478219800),(2,0,0,1003184682257512205949310360),(2,1,0,90128699950995504830989856),(2,2,0,135174279417590522085732632),(2,3,0,514698460176816133509347376),(2,4,0,268835998229762788886382248),(2,5,0,99934591890964690861961336),(2,6,0,117001623628314949432572272),(2,7,0,577747527035338937383766208),(2,8,0,88526027267576360795802968),(2,9,0,414559548840505290368155760),(2,10,0,216706218778938488709480864),(2,11,0,339519252126456852459962136),(2,12,0,273823233522703212155809752),(2,13,0,56733565245346690518680992),(2,14,0,417003037446285024979328480),(2,15,0,317909766035520016369790912),(2,16,0,298325958715679952036704688)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num250: Check ctx250 sq250 p250 ts250:=by decide +kernel
lemma node250(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx250):False:=close w nn cap bad ctx250 sq250 g p250 ts250 num250
lemma node248(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx248):False:=by
 rcases guardSplit w ctx248 g 617 with h|h
 · exact node249 w nn cap bad h
 · exact node250 w nn cap bad h
lemma node246(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx246):False:=by
 rcases guardSplit w ctx246 g 355 with h|h
 · exact node247 w nn cap bad h
 · exact node248 w nn cap bad h
lemma node240(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx240):False:=by
 rcases guardSplit w ctx240 g 625 with h|h
 · exact node241 w nn cap bad h
 · exact node246 w nn cap bad h
lemma node232(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx232):False:=by
 rcases guardSplit w ctx232 g 295 with h|h
 · exact node233 w nn cap bad h
 · exact node240 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq253:List LRow:=[]
private def p253:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(52,1)]⟩]
private def ts253:List QTerm:=[(0,6,20,208871319267811200),(0,12,20,583374211214995200),(0,12,21,470263586038646400),(0,1,22,11242148177701870),(0,9,22,33366920011304880),(0,15,22,5016254796011030),(0,19,22,8795533162716300),(0,21,22,539302382341923200),(0,21,23,4614856232546560),(0,21,27,2476621109522560),(0,21,29,793681642994240),(0,21,35,2196272787508800),(0,20,36,1933120500991680),(0,1,47,3077754381930800),(0,4,47,71630356562679200),(0,6,47,221975200182850400),(0,10,47,328813672774901600),(0,18,47,328477713088324800),(0,0,48,147311080773199200),(0,11,48,5150096906617370),(0,13,48,2852066893369830),(0,16,48,49371006959469600),(0,21,48,374399264793701600),(0,46,48,1148463768965120),(0,10,49,765496400920908800),(0,12,49,25878022288976000),(0,17,49,123319471422290),(0,19,49,1160023133236110),(0,22,50,814186807829480800),(0,33,50,1390972765422240),(0,50,50,163205429908378000),(0,1,51,3955021855006365),(0,6,51,935480114940800),(0,9,51,356124033796960),(0,10,51,162358102235700800),(0,12,51,133603166812315200),(0,15,51,787036366785955),(0,18,51,4274163440518400),(0,21,52,314846801448379200),(0,44,52,392868638242080),(0,46,52,998104127180160),(0,50,52,510253260876559200),(0,52,52,236465370121780800),(2,0,0,33827413516037856),(2,1,0,35388543804813056),(2,2,0,29068729178316256),(2,3,0,3897788225920160),(2,4,0,8534194908681728),(2,5,0,2230318918516832),(2,6,0,27859938995780320),(2,7,0,4710597800136800),(2,8,0,9158646166750080),(2,9,0,37278070113316032)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num253: Check ctx253 sq253 p253 ts253:=by decide +kernel
lemma node253(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx253):False:=close w nn cap bad ctx253 sq253 g p253 ts253 num253
private def sq254:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p254:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨0,1,355,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(52,1)]⟩]
private def ts254:List QTerm:=[(0,0,20,10023329505100800),(0,6,20,2331700396211200),(0,12,20,2061150616448000),(0,6,21,270549779763200),(0,10,21,3904409470259200),(0,12,21,5225212724121600),(0,19,21,31233528650240),(0,1,22,306482060683580),(0,3,22,2481386362560),(0,9,22,523970115224880),(0,15,22,39469398574900),(0,19,22,174065623512480),(0,21,23,36793250654720),(0,21,25,31190127413760),(0,1,47,7185141647530),(0,6,47,4602787033964000),(0,8,47,1031084755467200),(0,10,47,9439679943876000),(0,15,47,23245260427270),(0,18,47,2700475210848800),(0,0,48,7056774014388000),(0,11,48,119527941762320),(0,21,48,428903986851200),(0,46,48,13937274671040),(0,1,49,5672856281560),(0,4,49,3614723380300800),(0,7,49,8277534520115),(0,8,49,1706573476692000),(0,10,49,9681645602431200),(0,17,49,59017656747125),(0,5,50,49831837350400),(0,22,50,11082922820569600),(0,47,50,54705389706800),(0,50,50,3283155339968000),(0,1,51,145634887130880),(0,25,51,9000072755520),(0,29,51,4862859780800),(0,30,51,6094438595840),(0,41,51,2444104275200),(0,49,52,3755169141728400),(0,51,52,501863585753600),(0,52,52,1922907277222400),(2,0,0,171279872697696),(2,1,0,220608200393056),(2,2,0,779363488300192),(2,3,0,492430759835296),(2,4,0,485679165852160),(2,5,0,184564237792256),(2,6,0,17435951791104),(2,7,0,59798204820480),(2,8,0,90551340024320),(2,9,0,231920771582976),(2,10,0,704764784088064),(1,0,0,6061957999820800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num254: Check ctx254 sq254 p254 ts254:=by decide +kernel
lemma node254(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx254):False:=close w nn cap bad ctx254 sq254 g p254 ts254 num254
lemma node252(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx252):False:=by
 rcases guardSplit w ctx252 g 295 with h|h
 · exact node253 w nn cap bad h
 · exact node254 w nn cap bad h
private def sq258:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p258:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(52,1)]⟩]
private def ts258:List QTerm:=[(0,1,22,15077476938993285907910),(0,3,22,3199438615204151724450),(0,9,22,62470691497325695357880),(0,15,22,22248438291642648236760),(0,19,22,35240486096434625641160),(0,21,23,3518578917456024977760),(0,21,27,2965689918376705007200),(0,20,45,399520235698235784000),(0,1,47,9348134050230184449440),(0,6,47,993703455161003786008000),(0,10,47,211156094679692725832000),(0,23,47,1461825227334504098960),(0,33,47,1052909128855539654800),(0,11,48,14652708151390229019685),(0,13,48,10757058478940277807755),(0,14,48,500106068009222342618400),(0,16,48,627538936727248773283200),(0,46,48,1841592182857265383600),(0,10,49,2384246055902292711856000),(0,19,49,387854460601820710400),(0,45,49,82882642089747456000),(0,49,49,248275944263346958973600),(0,5,50,1172465625249263426400),(0,22,50,1227638010941583859577200),(0,33,50,2705113174032520831280),(0,47,50,241712285541261879010200),(0,50,50,482608923905431634058200),(0,11,51,98423137481575104000),(0,5,52,2033532224354129784480),(0,21,52,16882323177709833732000),(0,23,52,2274579874480087652240),(0,50,52,278852444219040499867600),(0,52,52,16315012587380925186000),(0,10,53,6459018397228366200000),(0,22,53,206789842993291771615200),(0,33,53,116877475759370436000),(0,37,53,24443904210062238000),(0,7,54,7165404504362300995020),(0,13,54,15510223440251945482900),(0,30,54,1738075653104275047120),(0,40,54,547169642563025233440),(2,0,0,27205475553307707273472),(2,1,0,39956684006116926521984),(2,2,0,58989127892493083294464),(2,3,0,20272407807231125363264),(2,4,0,10344383564186637537216),(2,5,0,39873665525652749542368),(2,6,0,2108661622069516047680),(2,7,0,40968390758256408419968),(2,8,0,11878516120681270281920),(2,9,0,59167574035081689042384),(2,10,0,38164579504548923067856),(2,11,0,1408226060083964224160),(2,12,0,103868053708977050521504),(1,0,0,1023820356865328551824000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num258: Check ctx258 sq258 p258 ts258:=by decide +kernel
lemma node258(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx258):False:=close w nn cap bad ctx258 sq258 g p258 ts258 num258
private def sq259:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p259:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts259:List QTerm:=[(0,4,20,2974639122048000),(0,1,22,436486435526245),(0,3,22,242365133474925),(0,9,22,5521762040474105),(0,15,22,1878224173022225),(0,19,22,2779120197179140),(0,21,23,337775927828160),(0,21,27,179269690251680),(0,20,34,16699728404480),(0,1,47,1731006291408160),(0,6,47,52497798907196800),(0,8,47,20392234571751600),(0,10,47,6108447530451200),(0,12,47,4897717221126400),(0,11,48,22130401801640),(0,14,48,81237126528710800),(0,16,48,48889551371543200),(0,34,48,100855645745680),(0,46,48,110208168265840),(0,17,49,59182924199080),(0,30,49,358125422391920),(0,49,49,4845080230049800),(0,5,50,517045618079840),(0,21,50,8216295175420000),(0,22,50,162076132595936800),(0,50,50,6859688775604400),(0,49,51,3148159737500800),(0,5,52,500345889675360),(0,21,52,14095121440309600),(0,22,52,17229894060021200),(0,33,52,8349864202240),(0,50,52,12717393846940000),(0,52,52,7047560720154800),(0,20,53,3123371078150400),(0,22,53,77992197088239600),(0,41,53,33138523552640),(0,48,53,15552704396346600),(0,6,54,67490144706335200),(0,10,54,22886886486718800),(0,19,54,739544757007640),(0,50,54,40273746828604000),(0,52,54,52301680566120200),(2,0,0,4754979140799216),(2,1,0,4440972718163888),(2,2,0,2134345284800176),(2,3,0,1317520321175680),(2,4,0,497479759708352),(2,5,0,2190596051643568),(2,6,0,220123295031552),(2,7,0,31729483968512),(2,8,0,5838938808128720),(2,9,0,3454553658923792),(2,10,0,3291077632967968),(2,11,0,7503831492197536),(1,0,0,77556842711976000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num259: Check ctx259 sq259 p259 ts259:=by decide +kernel
lemma node259(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx259):False:=close w nn cap bad ctx259 sq259 g p259 ts259 num259
lemma node257(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx257):False:=by
 rcases guardSplit w ctx257 g 157 with h|h
 · exact node258 w nn cap bad h
 · exact node259 w nn cap bad h
private def sq261:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p261:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,141,1,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(52,1)]⟩]
private def ts261:List QTerm:=[(0,1,22,8087187336823610),(0,3,22,1596723291418125),(0,9,22,31194561551268375),(0,15,22,10684779590827340),(0,19,22,17448994412280470),(0,21,23,1394440825763520),(0,21,27,1229351476877600),(0,21,29,208744313117600),(0,21,33,180929947816800),(0,21,35,272830873692000),(0,1,47,3471569820199280),(0,6,47,493791574893412000),(0,10,47,119430755006948000),(0,23,47,1021801178105520),(0,33,47,582632458151600),(0,0,48,213078147321402600),(0,11,48,6851800629207250),(0,13,48,7171196472131330),(0,14,48,138259662318590600),(0,16,48,272589930581011800),(0,46,48,545020358305900),(0,10,49,1195615315060244000),(0,17,49,285935267168200),(0,49,49,128668923973727800),(0,5,50,2411824923437280),(0,22,50,496402929892688000),(0,33,50,437236256915120),(0,47,50,184623284555384800),(0,50,50,299688745583260800),(0,23,52,1506733281787760),(0,50,52,63091083428604400),(0,36,53,45950462937600),(0,44,53,90464973908400),(0,7,54,3404589109223835),(0,13,54,8544283902527685),(0,30,54,1080889556941480),(0,40,54,59857645588000),(2,0,0,11563686966033208),(2,1,0,14162006963941112),(2,2,0,35411197095181720),(2,3,0,13846487575634440),(2,4,0,2585546692341520),(2,5,0,19393056211985264),(2,6,0,1126726636001200),(2,7,0,21527473833108464),(2,8,0,1657874000595888),(2,9,0,26610561397511936),(2,10,0,22250808524927424),(2,11,0,105694588143040),(2,12,0,327397048430400),(2,13,0,56186005637623264),(1,0,0,527321305675320000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num261: Check ctx261 sq261 p261 ts261:=by decide +kernel
lemma node261(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx261):False:=close w nn cap bad ctx261 sq261 g p261 ts261 num261
private def sq262:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p262:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(52,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩]
private def ts262:List QTerm:=[(0,1,22,57299453566570),(0,9,22,379986501151320),(0,15,22,82625103382110),(0,19,22,178849403986400),(0,21,23,33274307718400),(0,1,47,89758108692960),(0,6,47,3044380620194400),(0,8,47,1513642052465600),(0,10,47,548807541314400),(0,18,47,548807541314400),(0,23,47,5017768202320),(0,13,48,14557509626800),(0,14,48,3784857673588000),(0,16,48,5079269702840000),(0,34,48,2588434525680),(0,46,48,33724623767920),(0,7,49,15637111080080),(0,10,49,491802559879200),(0,30,49,33202324824560),(0,49,49,482417255575600),(0,5,50,33274307718400),(0,21,50,831857692960000),(0,22,50,10235505651356400),(0,47,50,264475715792600),(0,50,50,538879486449800),(0,23,52,16637153859200),(0,50,52,415928846480000),(0,6,54,3061477135457600),(0,17,54,19090689863205),(0,19,54,34270587601195),(0,35,54,17234604451200),(0,50,54,2578931497452000),(0,51,54,1247786539440000),(0,52,54,3989433547535600),(2,0,0,437045520837792),(2,1,0,245937394880288),(2,2,0,122180415124512),(2,3,0,38338792688736),(2,4,0,9836051197584),(2,5,0,9836051197584),(2,6,0,572318092756480),(2,7,0,206974400210592),(2,8,0,174018000295200),(2,9,0,479442513380832),(1,0,0,4991146157760000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num262: Check ctx262 sq262 p262 ts262:=by decide +kernel
lemma node262(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx262):False:=close w nn cap bad ctx262 sq262 g p262 ts262 num262
lemma node260(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx260):False:=by
 rcases guardSplit w ctx260 g 157 with h|h
 · exact node261 w nn cap bad h
 · exact node262 w nn cap bad h
lemma node256(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx256):False:=by
 rcases guardSplit w ctx256 g 625 with h|h
 · exact node257 w nn cap bad h
 · exact node260 w nn cap bad h
private def sq264:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p264:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(52,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(47,1),(48,1),(52,1)]⟩]
private def ts264:List QTerm:=[(0,4,20,31898123017104760376496000),(0,19,21,6178211249602226563200),(0,1,22,193071590349003309208860),(0,6,22,5016985376904670555294400),(0,9,22,482750197248433804266610),(0,15,22,46585446961825630634030),(0,19,22,77157474638892712390340),(0,21,27,8459951985076720977600),(0,20,32,22871280591086915234240),(0,22,45,63917598088104477649440),(0,1,47,92370689790551926724720),(0,6,47,15631434064717968316416800),(0,10,47,7802274508439900928269600),(0,12,47,2686411302183604639594400),(0,18,47,2737719402856495703311200),(0,0,48,19246763086585563112004000),(0,11,48,26189712624171497079120),(0,46,48,51042193777742327723440),(0,2,49,12426242247084836157732800),(0,10,49,4864707823398246243926400),(0,17,49,4450421761199991350320),(0,6,50,9104495985638582356484800),(0,22,50,7862125380728527814305600),(0,23,50,8352164254059624713920),(0,27,50,7101370732754514113920),(0,50,50,1752343513812388877980000),(0,0,51,4801115059154232180844800),(0,5,51,17709311366207202858650),(0,6,51,4250548518790446918880000),(0,19,51,3409781254006682429830),(0,26,52,50874165595580635636960),(0,30,52,16070968361790599370800),(0,41,52,2601352105095674342400),(0,49,52,2703452690308921836513200),(0,52,52,2625702923377961984368800),(0,1,53,214624031315167106451560),(0,3,53,100385497205312766510810),(0,9,53,19918029771442043027945),(0,15,53,60612605111069014171585),(0,17,53,8324471071697005054420),(2,0,0,508089215365947911141472),(2,1,0,137782633851687329242496),(2,2,0,1266772867100884501773440),(2,3,0,470769340452234652776128),(2,4,0,37020423370017682195552),(2,5,0,327364906662862636212384),(2,6,0,827039963140546861099424),(2,7,0,300145238208709345479040),(2,8,0,106353608028353835452320),(2,9,0,568179889943817809886592),(2,10,0,176549895010103251403456),(2,11,0,370013990973955193990144),(2,12,0,194157898673925417504192),(1,0,0,5918244053967417134374400),(1,1,0,22742014860004585579561600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num264: Check ctx264 sq264 p264 ts264:=by decide +kernel
lemma node264(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx264):False:=close w nn cap bad ctx264 sq264 g p264 ts264 num264
private def sq265:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p265:List PItem:=[⟨⟨1,0,156,1,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,30,7,0,158⟩,1,[(48,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(49,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(49,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1)]⟩,⟨⟨1,2,57,9,0,569⟩,1,[(50,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,293,1,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(52,1)]⟩,⟨⟨0,1,327,5,0,0⟩,1,[(47,1),(48,1),(50,1)]⟩]
private def ts265:List QTerm:=[(0,5,21,14160432036000771153600),(0,6,22,6431858366069163155984000),(0,21,23,20002174308724853606400),(0,22,41,55276154857656576617600),(0,20,44,7630000110688269550000),(0,22,45,20980770607677012148800),(0,1,47,51519274218380199198200),(0,2,47,322469840368963238924000),(0,4,47,2011377758887962593900000),(0,6,47,2519394480271289496102000),(0,10,47,1468462049025457657702000),(0,16,47,357756840860343708512000),(0,18,47,1053025560256039357250000),(0,0,48,1877464547583037547002000),(0,11,48,38804276915653009292800),(0,16,48,6446279164942308091164000),(0,10,49,2831748614316103958300000),(0,17,49,35223746441864381523250),(0,19,49,26171346415202403599950),(0,6,50,919606905518311154205200),(0,50,50,230797102239190976522400),(0,11,51,9425891428514570062000),(0,44,51,3795502318492770781600),(0,49,51,28839823954537295970000),(0,51,51,1597887042043589484714000),(0,26,52,7170732010536877179200),(0,30,52,8120928296750654446400),(0,41,52,7462623754293442131200),(0,49,52,1226346282500483834966000),(0,52,52,94091368046257220510000),(0,0,53,1332623666150708696620000),(0,5,53,29883016775104972503475),(0,11,53,10547696597030298496925),(0,22,53,984669649605918662336000),(0,37,53,16516286506200549355200),(0,44,53,5475570220348388219000),(0,50,53,22506214759614498150000),(2,0,0,506688735593823825600),(2,1,0,150456193931333127950000),(2,2,0,204628967128863071058560),(2,3,0,45000553023049380590080),(2,4,0,113711099893298880678960),(2,5,0,14733237209599271412080),(2,6,0,275191892386007422844560),(2,7,0,175140549163167494839072),(2,8,0,16134867449937974801872),(2,9,0,7674450490771527938592),(2,10,0,18463768179135278121792),(2,11,0,124132679554420148021872),(2,12,0,184178534247734180653600),(2,13,0,64243249976330737837920),(2,14,0,76649108829269422667200),(2,15,0,75032567664694488021120),(2,16,0,45138825027734069553920),(1,0,0,2817378544212351093824000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num265: Check ctx265 sq265 p265 ts265:=by decide +kernel
lemma node265(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx265):False:=close w nn cap bad ctx265 sq265 g p265 ts265 num265
lemma node263(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx263):False:=by
 rcases guardSplit w ctx263 g 617 with h|h
 · exact node264 w nn cap bad h
 · exact node265 w nn cap bad h
lemma node255(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx255):False:=by
 rcases guardSplit w ctx255 g 295 with h|h
 · exact node256 w nn cap bad h
 · exact node263 w nn cap bad h
lemma node251(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx251):False:=by
 rcases guardSplit w ctx251 g 355 with h|h
 · exact node252 w nn cap bad h
 · exact node255 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
lemma node166(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx166):False:=by
 rcases intervalSplit w ctx166 g 4 19 320 with h|h
 · exact node167 w nn cap bad h
 · exact node168 w nn cap bad h
lemma node164(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx164):False:=by
 rcases intervalSplit w ctx164 g 1 19 320 with h|h
 · exact node165 w nn cap bad h
 · exact node166 w nn cap bad h
lemma node162(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx162):False:=by
 rcases intervalSplit w ctx162 g 5 19 320 with h|h
 · exact node163 w nn cap bad h
 · exact node164 w nn cap bad h
lemma node161(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx161):False:=by
 rcases intervalSplit w ctx161 g 0 449 7183 with h|h
 · exact node162 w nn cap bad h
 · exact node187 w nn cap bad h
lemma node160(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx160):False:=by
 rcases guardSplit w ctx160 g 103 with h|h
 · exact node161 w nn cap bad h
 · exact node188 w nn cap bad h
lemma node159(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx159):False:=by
 rcases guardSplit w ctx159 g 121 with h|h
 · exact node160 w nn cap bad h
 · exact node189 w nn cap bad h
lemma node157(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx157):False:=by
 rcases guardSplit w ctx157 g 632 with h|h
 · exact node158 w nn cap bad h
 · exact node159 w nn cap bad h
lemma node155(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx155):False:=by
 rcases guardSplit w ctx155 g 358 with h|h
 · exact node156 w nn cap bad h
 · exact node157 w nn cap bad h
lemma node154(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx154):False:=by
 rcases guardSplit w ctx154 g 327 with h|h
 · exact node155 w nn cap bad h
 · exact node190 w nn cap bad h
lemma node153(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx153):False:=by
 rcases guardSplit w ctx153 g 601 with h|h
 · exact node154 w nn cap bad h
 · exact node191 w nn cap bad h
lemma node152(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx152):False:=by
 rcases guardSplit w ctx152 g 617 with h|h
 · exact node153 w nn cap bad h
 · exact node192 w nn cap bad h
lemma node151(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx151):False:=by
 rcases guardSplit w ctx151 g 151 with h|h
 · exact node152 w nn cap bad h
 · exact node193 w nn cap bad h
lemma node150(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx150):False:=by
 rcases guardSplit w ctx150 g 355 with h|h
 · exact node151 w nn cap bad h
 · exact node194 w nn cap bad h
lemma node149(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx149):False:=by
 rcases guardSplit w ctx149 g 155 with h|h
 · exact node150 w nn cap bad h
 · exact node195 w nn cap bad h
lemma node148(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx148):False:=by
 rcases guardSplit w ctx148 g 357 with h|h
 · exact node149 w nn cap bad h
 · exact node196 w nn cap bad h
lemma node147(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx147):False:=by
 rcases guardSplit w ctx147 g 295 with h|h
 · exact node148 w nn cap bad h
 · exact node197 w nn cap bad h
lemma node146(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx146):False:=by
 rcases guardSplit w ctx146 g 569 with h|h
 · exact node147 w nn cap bad h
 · exact node198 w nn cap bad h
lemma node145(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx145):False:=by
 rcases guardSplit w ctx145 g 625 with h|h
 · exact node146 w nn cap bad h
 · exact node207 w nn cap bad h
lemma node144(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx144):False:=by
 rcases guardSplit w ctx144 g 157 with h|h
 · exact node145 w nn cap bad h
 · exact node222 w nn cap bad h
lemma node231(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx231):False:=by
 rcases guardSplit w ctx231 g 569 with h|h
 · exact node232 w nn cap bad h
 · exact node251 w nn cap bad h
lemma node143(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx143):False:=by
 rcases guardSplit w ctx143 g 143 with h|h
 · exact node144 w nn cap bad h
 · exact node231 w nn cap bad h
end ThreeMatchLedger37

end OMA.R_Erdos128_erdos_128_R36_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R36_H1_R1.H2 :=by
 intro w nn cap bad g
 exact OMA.R_Erdos128_erdos_128_R36_H1_R1_H2.ThreeMatchLedger37.node143 w nn cap bad g
