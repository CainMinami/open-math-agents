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
Exact 38-leaf numerical chamber of the 19/160 matching cap, independent kernel-checked original data.
-/
namespace OMA.R_Erdos128_erdos_128_R36_H1_R1_H4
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
private def ctx442 : List LRow := ctx266 ++ [guard 357 true]
private def ctx443 : List LRow := ctx442 ++ [guard 158 false]
private def ctx444 : List LRow := ctx443 ++ [guard 617 false]
private def ctx445 : List LRow := ctx444 ++ [guard 601 false]
private def ctx446 : List LRow := ctx445 ++ [guard 327 false]
private def ctx447 : List LRow := ctx445 ++ [guard 327 true]
private def ctx448 : List LRow := ctx447 ++ [guard 569 false]
private def ctx449 : List LRow := ctx448 ++ [guard 157 false]
private def ctx450 : List LRow := ctx448 ++ [guard 157 true]
private def ctx451 : List LRow := ctx447 ++ [guard 569 true]
private def ctx452 : List LRow := ctx444 ++ [guard 601 true]
private def ctx453 : List LRow := ctx443 ++ [guard 617 true]
private def ctx454 : List LRow := ctx453 ++ [guard 295 false]
private def ctx455 : List LRow := ctx453 ++ [guard 295 true]
private def ctx456 : List LRow := ctx455 ++ [guard 569 false]
private def ctx457 : List LRow := ctx455 ++ [guard 569 true]
private def ctx458 : List LRow := ctx442 ++ [guard 158 true]
private def ctx459 : List LRow := ctx458 ++ [guard 601 false]
private def ctx460 : List LRow := ctx459 ++ [guard 151 false]
private def ctx461 : List LRow := ctx460 ++ [guard 617 false]
private def ctx462 : List LRow := ctx461 ++ [guard 625 false]
private def ctx463 : List LRow := ctx462 ++ [guard 155 false]
private def ctx464 : List LRow := ctx462 ++ [guard 155 true]
private def ctx465 : List LRow := ctx461 ++ [guard 625 true]
private def ctx466 : List LRow := ctx460 ++ [guard 617 true]
private def ctx467 : List LRow := ctx466 ++ [guard 632 false]
private def ctx468 : List LRow := ctx466 ++ [guard 632 true]
private def ctx469 : List LRow := ctx459 ++ [guard 151 true]
private def ctx470 : List LRow := ctx469 ++ [guard 155 false]
private def ctx471 : List LRow := ctx469 ++ [guard 155 true]
private def ctx472 : List LRow := ctx471 ++ [guard 295 false]
private def ctx473 : List LRow := ctx472 ++ [guard 625 false]
private def ctx474 : List LRow := ctx473 ++ [guard 143 false]
private def ctx475 : List LRow := ctx473 ++ [guard 143 true]
private def ctx476 : List LRow := ctx472 ++ [guard 625 true]
private def ctx477 : List LRow := ctx471 ++ [guard 295 true]
private def ctx478 : List LRow := ctx477 ++ [guard 157 false]
private def ctx479 : List LRow := ctx477 ++ [guard 157 true]
private def ctx480 : List LRow := ctx479 ++ [guard 625 false]
private def ctx481 : List LRow := ctx480 ++ [guard 569 false]
private def ctx482 : List LRow := ctx481 ++ [guard 143 false]
private def ctx483 : List LRow := ctx481 ++ [guard 143 true]
private def ctx484 : List LRow := ctx483 ++ [guard 327 false]
private def ctx485 : List LRow := ctx483 ++ [guard 327 true]
private def ctx486 : List LRow := ctx485 ++ [guard 617 false]
private def ctx487 : List LRow := ctx486 ++ [guard 103 false]
private def ctx488 : List LRow := ctx486 ++ [guard 103 true]
private def ctx489 : List LRow := ctx488 ++ [guard 632 false]
private def ctx490 : List LRow := ctx488 ++ [guard 632 true]
private def ctx491 : List LRow := ctx485 ++ [guard 617 true]
private def ctx492 : List LRow := ctx480 ++ [guard 569 true]
private def ctx493 : List LRow := ctx492 ++ [guard 617 false]
private def ctx494 : List LRow := ctx492 ++ [guard 617 true]
private def ctx495 : List LRow := ctx479 ++ [guard 625 true]
private def ctx496 : List LRow := ctx458 ++ [guard 601 true]
private def ctx497 : List LRow := ctx496 ++ [guard 155 false]
private def ctx498 : List LRow := ctx496 ++ [guard 155 true]
private def ctx499 : List LRow := ctx498 ++ [guard 295 false]
private def ctx500 : List LRow := ctx499 ++ [guard 625 false]
private def ctx501 : List LRow := ctx500 ++ [guard 327 false]
private def ctx502 : List LRow := ctx500 ++ [guard 327 true]
private def ctx503 : List LRow := ctx502 ++ [guard 143 false]
private def ctx504 : List LRow := ctx502 ++ [guard 143 true]
private def ctx505 : List LRow := ctx504 ++ [guard 358 false]
private def ctx506 : List LRow := ctx504 ++ [guard 358 true]
private def ctx507 : List LRow := ctx499 ++ [guard 625 true]
private def ctx508 : List LRow := ctx498 ++ [guard 295 true]
private def ctx509 : List LRow := ctx508 ++ [guard 625 false]
private def ctx510 : List LRow := ctx509 ++ [guard 327 false]
private def ctx511 : List LRow := ctx509 ++ [guard 327 true]
private def ctx512 : List LRow := ctx511 ++ [guard 151 false]
private def ctx513 : List LRow := ctx511 ++ [guard 151 true]
private def ctx514 : List LRow := ctx508 ++ [guard 625 true]
private def ctx515 : List LRow := ctx514 ++ [guard 569 false]
private def ctx516 : List LRow := ctx514 ++ [guard 569 true]
end ThreeMatchLedger37

namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq446:List LRow:=[]
private def p446:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(47,1),(49,1),(52,1)]⟩]
private def ts446:List QTerm:=[(0,8,20,675330854617880470825600),(0,10,20,1189294737083128611286400),(0,12,20,602369168056566648339200),(0,17,20,592801062274048892000),(0,8,21,17403582771255380329600),(0,6,22,1295414885745330837972800),(0,22,25,1052523622109381829760),(0,21,27,5195777946744601649760),(0,21,28,916935091949171868960),(0,22,29,245442758219206948640),(0,20,35,1993203435152815423200),(0,22,38,608313859015294602080),(0,20,44,8422594381558360628160),(0,22,45,15855838364052564400160),(0,22,46,1511328763460882917280),(0,0,47,424351889384975599467200),(0,14,47,289344070439908739031200),(0,21,47,22842642454677204476800),(0,43,47,964277994409892836240),(0,45,47,1713414276676123628560),(0,0,48,1114761007076011083995200),(0,3,48,3558931316048639968960),(0,44,48,3949352308116560135440),(0,46,48,3446206095659093810800),(0,1,49,14504276595739535013250),(0,8,49,29217009970035663730400),(0,10,49,1165581553983363344696000),(0,12,49,1335119863280930634326400),(0,15,49,540170820313117441515),(0,17,49,3648108356204667564755),(0,1,50,3484856663635920414480),(0,32,50,7218862819190638901760),(0,48,50,10536286303803208526400),(0,4,51,368206191459532284348000),(0,6,51,66307055582286515406400),(0,9,51,12385262381301324039040),(0,0,52,173699729219774284658400),(0,3,52,9515590100362538266960),(0,6,52,1379146640873381465943200),(2,0,0,93204819223511903490592),(2,1,0,93096954810769236448),(2,2,0,10451300851518774654080),(2,3,0,25191164446329009843104),(2,4,0,761262409056740678176),(2,5,0,56114529970447312554656),(2,6,0,33741741115310020503168),(2,7,0,10026086406608052592352),(2,8,0,21518519813988988029344),(2,9,0,19969937671529510963392),(2,10,0,17780435188796474387776),(2,11,0,32641704913208570517184),(2,12,0,12234642352889382641568)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num446: Check ctx446 sq446 p446 ts446:=by decide +kernel
lemma node446(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx446):False:=close w nn cap bad ctx446 sq446 g p446 ts446 num446
private def sq449:List LRow:=[getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p449:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(20,2),(47,1),(48,1),(54,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(20,2),(47,1),(48,1),(54,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts449:List QTerm:=[(0,0,20,549895126706628330818459200),(0,2,20,92603938823297316916804800),(0,12,20,116392867758058453988934400),(0,14,20,50370525534848661842059200),(0,17,20,34519052532057568716480),(0,21,27,720230538533798126503680),(0,21,33,798488219720950004466240),(0,21,41,470932659440321381429120),(0,22,41,1883345009021777169199840),(0,20,43,9292843245261718516160),(0,20,44,795240062460092590662880),(0,22,45,383519198326858379036960),(0,0,47,339001068180635441777252000),(0,21,47,50217869773279419926736800),(0,45,47,522395275375283905558800),(0,0,48,64195348197341844836108800),(0,44,48,858503700814015184918560),(0,1,49,1678632495341709248070825),(0,10,49,298927449080244781131281600),(0,12,49,106424440515937191350403200),(0,15,49,805675265780394605124385),(0,17,49,420422031260279162792710),(0,32,50,954654036353486724990000),(0,9,51,887015548091916366081625),(0,13,51,76885053972898219173175),(0,38,51,81840603336314778685680),(0,45,51,397817917450506653851040),(0,28,52,975555362427004240089760),(0,30,52,111140561285391197565120),(0,48,52,942438752972414784875200),(0,51,52,86834493338886466579943200),(0,34,53,11844811794382373260640),(0,38,53,99671168105390154015680),(0,41,53,122197689259632383482720),(0,9,54,571115611259752579067735),(0,11,54,1395887779779053230622400),(0,13,54,642242008491879247400345),(0,45,54,786699853129386115699520),(2,0,0,8053609428886696123296640),(2,1,0,3874310597120372053672320),(2,2,0,3287164411012541249711136),(2,3,0,558922213801033318882016),(2,4,0,9625865320172681169439136),(2,5,0,7857318535950169490255168),(2,6,0,2827226743841759457942368),(2,7,0,536057056593391317966368),(2,8,0,6202486760900549201262624),(2,9,0,6054530220136430496097152),(2,10,0,3528578495783928293755168),(2,11,0,6683478204345248520139232),(2,12,0,10777598182126983738050016),(2,13,0,5265883932738956900551232),(2,14,0,1466347147497373102266464),(1,0,0,481293266008634058471956800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num449: Check ctx449 sq449 p449 ts449:=by decide +kernel
lemma node449(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx449):False:=close w nn cap bad ctx449 sq449 g p449 ts449 num449
private def sq450:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,1,0,0,0,0,(-1)]]
private def p450:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(52,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(22,2),(54,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts450:List QTerm:=[(0,0,20,14503054859063851157572800),(0,12,20,26094622169252425721059200),(0,14,20,3745712199593619354004800),(0,16,20,2744774891907128063814400),(0,18,20,17814733157143698346836800),(0,6,22,6199824639145307823833600),(0,9,22,108694413833650372613440),(0,22,23,34716260648513191948480),(0,21,27,10531235229896573517120),(0,22,41,116202207621332189640160),(0,22,45,218876885045899624453600),(0,0,47,9594033274520264273986400),(0,16,47,16770787477513653617352000),(0,21,47,4168913912219010143179200),(0,46,47,14344260105904426462400),(0,5,48,88487833501833741739600),(0,22,48,1334070594275183938554400),(0,1,49,152343329730972131791840),(0,4,49,20226034569515560053922400),(0,6,49,20935233680388379098954400),(0,10,49,15430796866136369031407200),(0,12,49,30308128151731542663252000),(0,48,49,6588953192654134744566400),(0,1,50,78958923856342564305250),(0,9,50,85198893162952413267790),(0,32,50,132452877950199604829520),(0,41,50,60706441602450204182960),(0,48,50,19846430451019784008408800),(0,9,51,272409897480105568238960),(0,38,51,1184384878606866574960),(0,30,52,72270378767628762572080),(0,20,53,1929569260746039537164000),(0,38,53,1184384878606866574960),(0,7,54,13250965879165944533475),(0,8,54,18611911579956528864124000),(0,15,54,86613010527423461400395),(0,17,54,214199389304457863153235),(0,19,54,149935769283468869242975),(0,28,54,22375084015965239266720),(2,0,0,1685963945654912295970624),(2,1,0,1270806771690885090157664),(2,2,0,888132537869161400879488),(2,3,0,577327163125863351408384),(2,4,0,295114315229041888260960),(2,5,0,1144348130057785540821600),(2,6,0,874563604153532853941504),(2,7,0,249028194480211461291744),(2,8,0,483776382708272026104000),(2,9,0,928365901725527504935392),(2,10,0,448557283162859539974720),(1,0,0,25531660918843441985678400),(1,1,0,36801776172372371615641600),(1,2,0,450066253870609298484800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num450: Check ctx450 sq450 p450 ts450:=by decide +kernel
lemma node450(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx450):False:=close w nn cap bad ctx450 sq450 g p450 ts450 num450
lemma node448(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx448):False:=by
 rcases guardSplit w ctx448 g 157 with h|h
 · exact node449 w nn cap bad h
 · exact node450 w nn cap bad h
private def sq451:List LRow:=[]
private def p451:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(50,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(52,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(47,1),(49,1),(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts451:List QTerm:=[(0,0,20,2006788688132354930823548800),(0,8,20,7835760791046701653515409600),(0,12,20,17065816771289299082996753600),(0,19,21,26502963816155366676307200),(0,6,22,7028579966834074615397324800),(0,9,22,104971089017510467487860480),(0,21,27,43595211834468035128195840),(0,22,29,35544453014676468187925760),(0,20,35,1050120503866289635891040),(0,20,43,39454383298763753717970560),(0,20,44,31968409552604173243377120),(0,22,45,76923797844980533049690240),(0,22,46,29778968055661045698326400),(0,21,47,1674699970074428774374924800),(0,46,47,15059452711574871028995840),(0,0,48,9414329531634668651397459200),(0,7,48,20584588172994217814017920),(0,44,48,16112897687208894928610560),(0,46,48,23268538908017246297035520),(0,1,49,156511991359397120400283090),(0,10,49,5961513319400091667955724800),(0,12,49,3185895509606127302912448000),(0,15,49,11028773794544600682637365),(0,17,49,34227709094118189663203465),(0,48,49,2515031979142003801001900800),(0,49,49,47740559085140085915143200),(0,1,50,10782686254410539790804160),(0,32,50,51945533534548783911333120),(0,47,50,438922055627538111560164400),(0,4,51,202138823641645176210720000),(0,6,51,3948914812180609881181568000),(0,9,51,79260871644816833872872640),(0,32,51,5241475043781566611496320),(0,7,52,47217337111204560519238680),(0,15,52,17986789906127344699791320),(0,6,53,6235562372625312787558547200),(0,10,53,995880258318497656184300800),(0,14,53,1442254561333215968765683200),(0,19,53,32385547911638246065878640),(0,35,53,46193758993204718275184640),(2,0,0,503659803259086099100866272),(2,1,0,305182332799657599957573024),(2,2,0,270068568349454551032759872),(2,3,0,18504634148226754654974368),(2,4,0,84638271023816479621008544),(2,5,0,44974273878957267116811008),(2,6,0,100601279165680152040076032),(2,7,0,668204335158462565156459904),(2,8,0,137608503988209729136164480),(2,9,0,21856743257107449417364224),(2,10,0,92595097350861570403004160),(2,11,0,345306793340477882276321024),(2,12,0,21856743257107449417364224),(2,13,0,169536563745861006188159744)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num451: Check ctx451 sq451 p451 ts451:=by decide +kernel
lemma node451(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx451):False:=close w nn cap bad ctx451 sq451 g p451 ts451 num451
lemma node447(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx447):False:=by
 rcases guardSplit w ctx447 g 569 with h|h
 · exact node448 w nn cap bad h
 · exact node451 w nn cap bad h
lemma node445(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx445):False:=by
 rcases guardSplit w ctx445 g 327 with h|h
 · exact node446 w nn cap bad h
 · exact node447 w nn cap bad h
private def sq452:List LRow:=[getrow #[879,(-1305),(-1656),1207,1324,1614,(-1445),371,737,(-1726)]]
private def p452:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(51,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(20,2),(47,1),(49,1),(50,1)]⟩]
private def ts452:List QTerm:=[(0,0,20,87496114653816260221059632000),(0,2,20,51191216619141501601532272000),(0,4,20,62400435570178546612382865600),(0,8,20,516320582506183511454320000000),(0,10,20,36292329920089595559199206400),(0,12,20,401908353875832867750399206400),(0,14,20,96100271466413073301588350400),(0,16,20,186226165750449386905185718400),(0,1,21,963970829419869774567451100),(0,10,21,132472685985922531177099299200),(0,15,21,3369547303930950837291602340),(0,6,22,62190153389490255583568416000),(0,9,22,6430240110596040638857946560),(0,21,22,207888894920496928267880392000),(0,21,23,2141605004369115570732970560),(0,21,24,1479740247395024932147979520),(0,22,25,226062341797700438599716160),(0,22,32,630596637350200642166279200),(0,20,43,1225228788743012955463997600),(0,22,45,2833609204918451763287697760),(0,12,47,102552760885547098995661543200),(0,19,47,1201011934228484671407558960),(0,44,47,82481792689987542018603120),(0,47,47,5577613258837714169451814800),(0,0,48,388364432856090148256010638400),(0,7,48,2671547058793222211699112895),(0,13,48,957933252124667014056650625),(0,45,48,282892257384944638810105040),(0,48,48,75690907085057720571557570000),(0,1,49,5825353531555265322799153970),(0,10,49,194965929799673375951824153600),(0,12,49,351360544197297705547781569600),(0,17,49,1208675585672839544659098830),(0,1,50,1320853663570547709365627960),(0,4,50,413929786304076628840481912000),(0,9,50,2045160898958062133469000),(0,26,50,390730204225986062089828080),(0,32,50,646409383424566746717418240),(0,2,51,12734877993877143440772174400),(0,6,51,17502248901623899626137169600),(0,8,51,427640422269279973402265464000),(0,10,51,2031529083509520076832776000),(0,22,51,16026043946403327505185972800),(2,0,0,14957433939754621840459394176),(2,1,0,14671692563017918234625011232),(2,2,0,10735126110137051972871121952),(2,3,0,8864551053571838346648818592),(2,4,0,1633985339140078840621380192),(2,5,0,5625349310477762176676892256),(2,6,0,21440111508051489074222718848),(2,7,0,3098613188385600477506540896),(2,8,0,8866094174904568553989735360),(2,9,0,11767710876983230266565848640),(2,10,0,1508357195014834318590457856),(1,0,0,47808568022980486720000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num452: Check ctx452 sq452 p452 ts452:=by decide +kernel
lemma node452(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx452):False:=close w nn cap bad ctx452 sq452 g p452 ts452 num452
lemma node444(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx444):False:=by
 rcases guardSplit w ctx444 g 601 with h|h
 · exact node445 w nn cap bad h
 · exact node452 w nn cap bad h
private def sq454:List LRow:=[getrow #[(-945),1370,1758,(-818),(-1435),(-1561),1352,(-805),(-617),1701]]
private def p454:List PItem:=[⟨⟨2,0,27,2,7,0⟩,1,[]⟩,⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(50,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(50,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(50,1)]⟩]
private def ts454:List QTerm:=[(0,0,20,10799011924284738098064000),(0,4,20,16175843564934027765484800),(0,6,20,2756223391594306791504000),(0,8,20,2176508702190324971040000),(0,10,20,17237309597702274616608000),(0,12,20,37388577966582583591627200),(0,1,21,44696245781401262189850),(0,10,21,16762071180473257803048000),(0,15,21,200180764463298374352300),(0,17,21,20071953291982884075450),(0,9,22,367493596935499392288480),(0,21,24,21919146534151172173200),(0,22,25,29711206411661202346080),(0,21,33,112251429476664414426000),(0,22,41,25480185595887877435680),(0,22,45,187557586981340340691200),(0,0,47,2155732902565002029104800),(0,10,47,932397162106874848936800),(0,17,47,101750637247228069004400),(0,0,48,21716299146612806088672000),(0,28,48,11095278678227347341840),(0,36,48,9873034609959836719920),(0,44,48,43589145058238497744240),(0,48,48,1111794761592983819141200),(0,1,49,217203586835031706659030),(0,10,49,30000291832296490349894400),(0,12,49,14496920801114885455137600),(0,15,49,95485121208945366293355),(0,17,49,102823703012673819865110),(0,19,49,13187651162228181249705),(0,21,50,7038683424693810478616000),(0,22,50,13190160906799029678928800),(0,37,50,38148506621295236648000),(0,47,50,2392960203996822241623600),(0,49,50,3617848981564551056373800),(0,5,51,119758600981650630932280),(0,8,51,1074243954778395537186000),(0,22,51,3739339835859234895842000),(0,27,51,58948521819293848150320),(0,28,51,18450458236342452630840),(0,33,51,19650404179238622124080),(0,37,51,38415138089646060984120),(0,49,51,1057612709398544031469200),(2,0,0,22889103972777141988800),(2,1,0,1485043535662216358759616),(2,2,0,93634028129524196925408),(2,3,0,1108110881789608695232416),(2,4,0,119335067365727610105120),(2,5,0,271454886480126786282656),(2,6,0,902524288704227762089184),(2,7,0,504826183656032703860000),(2,8,0,243492838215933446288144),(2,9,0,880830478351555289518336),(2,10,0,42687109324931576484720),(1,0,0,2600285975186364000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num454: Check ctx454 sq454 p454 ts454:=by decide +kernel
lemma node454(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx454):False:=close w nn cap bad ctx454 sq454 g p454 ts454 num454
private def sq456:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,1,0,0,0,(-1),0,0,0,0]]
private def p456:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(50,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(50,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(50,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(51,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(52,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(47,1),(49,1),(52,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(47,1),(49,1),(52,1)]⟩]
private def ts456:List QTerm:=[(0,0,20,13036530658250097990400),(0,8,20,1598924202203368281600),(0,10,20,17669564494449406115200),(0,12,20,23298092891141094788800),(0,19,20,36375816960471738880),(0,21,22,21550928597642403148800),(0,21,23,130144297046316418880),(0,21,24,92680654356250897920),(0,21,28,41849648402636383520),(0,21,33,67778684045658559680),(0,20,35,1183684482085091360),(0,22,41,106491673346761691360),(0,20,44,7320565417497346400),(0,22,45,112115033446149953920),(0,22,46,69777416426949733920),(0,12,47,14316703980311315163200),(0,19,47,50774811014138140800),(0,20,48,6261156053132700448000),(0,46,48,78109726481627872800),(0,48,48,3219487492168781584800),(0,1,49,125230758168513744385),(0,10,49,10184439031677106623200),(0,12,49,18564514130683205576800),(0,15,49,53694917642704356010),(0,17,49,137501815659867334805),(0,24,49,71711362298610836400),(0,11,50,1877144182645036400),(0,21,50,11476860806376918906400),(0,22,50,25511304040898699267200),(0,46,50,11298288387487465600),(0,49,50,5969422580462783824400),(0,48,51,4831198197993893927600),(0,51,51,3029429959618607172800),(0,22,52,4365181516964360313600),(0,26,52,25792993529582311920),(0,30,52,22095927385995158640),(0,40,52,30490277137684593840),(0,51,52,310523494103044102000),(2,0,0,698604977875071891232),(2,1,0,231500813813177855648),(2,2,0,358749993476154788288),(2,3,0,303114279879202038752),(2,4,0,326640129437825299520),(2,5,0,437170628494854655968),(2,6,0,337346731009915905312),(2,7,0,93522906146767107296),(2,8,0,425431830997754848736),(2,9,0,67452547032419650688),(2,10,0,461573808091641686688),(2,11,0,72597215100020922912),(2,12,0,29368465149143961120),(2,13,0,17177286415908466400),(2,14,0,12335184603993727840),(1,0,0,3372627351620982534400),(1,1,0,616759230199686392000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num456: Check ctx456 sq456 p456 ts456:=by decide +kernel
lemma node456(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx456):False:=close w nn cap bad ctx456 sq456 g p456 ts456 num456
private def sq457:List LRow:=[]
private def p457:List PItem:=[⟨⟨1,0,30,0,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(50,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(50,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(51,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts457:List QTerm:=[(0,0,20,382211541286589090664000),(0,4,20,130411666329729335920000),(0,10,20,295185897729833302225600),(0,12,20,796747442963172780536000),(0,10,21,295185897729833302225600),(0,6,22,196092335990478269182400),(0,11,22,219911633744745189440),(0,21,23,3317885340179200650400),(0,22,29,110535821950786321120),(0,21,33,12718131636346460000),(0,22,41,1181175985838800862400),(0,20,43,603943486486610407200),(0,22,45,3793580442115373276960),(0,22,46,2382362090397843726400),(0,15,47,828560167900616400175),(0,17,47,1163336754403161347330),(0,19,47,351703211530978300095),(0,0,48,454989369388453023155200),(0,44,48,1457624150215193561600),(0,48,48,71284586097031406078400),(0,1,49,5808320199736676967625),(0,10,49,192446437358252711228000),(0,12,49,294532143738734338601600),(0,15,49,1184973525153880958325),(0,17,49,2544278042679109510610),(0,22,49,200075175407663181001600),(0,24,49,802660229536888994320),(0,22,50,673658878472484302664000),(0,49,50,145489868941226148636400),(0,9,51,865464339190271177200),(0,26,51,60100133429581410000),(0,48,51,21702538241422617452000),(0,51,51,59860576185622353563600),(0,3,52,4148502724815487828885),(0,19,52,2614434613934354219755),(0,27,52,99124733561256969600),(0,36,52,630111328269708984880),(2,0,0,20137851634474586669312),(2,1,0,8351118298278617477440),(2,2,0,8351118298278617477440),(2,3,0,14849545414247112753248),(2,4,0,4041650533886588396672),(2,5,0,3528267129764647432896),(2,6,0,18131533996522776212032),(2,7,0,72822375648355656992),(2,8,0,5538971770817735534080),(2,9,0,20772123854331360443808),(2,10,0,4332085080784969569088),(2,11,0,6470016758940132869792)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num457: Check ctx457 sq457 p457 ts457:=by decide +kernel
lemma node457(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx457):False:=close w nn cap bad ctx457 sq457 g p457 ts457 num457
lemma node455(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx455):False:=by
 rcases guardSplit w ctx455 g 569 with h|h
 · exact node456 w nn cap bad h
 · exact node457 w nn cap bad h
lemma node453(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx453):False:=by
 rcases guardSplit w ctx453 g 295 with h|h
 · exact node454 w nn cap bad h
 · exact node455 w nn cap bad h
lemma node443(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx443):False:=by
 rcases guardSplit w ctx443 g 617 with h|h
 · exact node444 w nn cap bad h
 · exact node453 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq463:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0]]
private def p463:List PItem:=[⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(48,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(22,2),(48,1),(49,1),(54,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(22,2),(48,1),(49,1),(54,1)]⟩]
private def ts463:List QTerm:=[(0,1,20,74190612001870),(0,2,20,592699093584000),(0,21,28,9717602701440),(0,9,47,15263903951815),(0,11,47,15854860137760),(0,13,47,15854860137760),(0,20,47,147380428707200),(0,8,48,227995663896000),(0,12,48,4450458349392000),(0,19,48,2169021916560),(0,47,48,980596830887600),(0,3,49,15834703359810),(0,5,49,10358452984380),(0,9,49,1194534467945),(0,11,49,54431903742995),(0,13,49,24447517142735),(0,20,49,165543108359200),(0,22,50,1570291125232000),(0,3,51,1351032234965),(0,5,51,40885998907890),(0,23,51,1056960747760),(0,24,51,5741309705760),(0,33,51,18760838085200),(0,9,52,6313960055660),(0,11,52,5996423320315),(0,20,52,575583960266400),(0,32,52,16282390068080),(0,40,52,3487606908080),(0,22,53,2151774386925600),(0,50,53,575583960266400),(0,5,54,6994447158485),(0,7,54,8044665890050),(0,9,54,6056435003760),(0,11,54,54435308678750),(0,13,54,2172426852315),(0,14,54,614177558509600),(0,16,54,282546552070400),(0,23,54,423811206320),(0,26,54,6505879026320),(0,53,54,177472587006000),(2,0,0,13881740265984),(2,1,0,13881740265984),(2,2,0,150615271130496),(2,3,0,335485148112960),(2,4,0,165605727858176),(2,5,0,23023358410656),(2,6,0,49805845070400),(2,7,0,23023358410656),(2,8,0,12773023804288),(2,9,0,191900074241664),(2,10,0,27015262794336),(1,0,0,2876874280929600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num463: Check ctx463 sq463 p463 ts463:=by decide +kernel
lemma node463(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx463):False:=close w nn cap bad ctx463 sq463 g p463 ts463 num463
private def sq464:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0]]
private def p464:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(52,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(54,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts464:List QTerm:=[(0,2,20,302215478317234096400),(0,8,20,24390975066334246400),(0,12,20,2731243460428030400),(0,14,20,120095277108199494800),(0,21,23,603182835640151040),(0,20,25,1607086938090204040),(0,7,47,211596337251003230),(0,9,47,1860780002934120215),(0,11,47,8535135813837595),(0,22,47,35777898509386892800),(0,12,48,53412654544554803200),(0,19,48,73779085741154560),(0,47,48,15182545957561337200),(0,3,49,1494389261636755685),(0,11,49,1387950047363552640),(0,13,49,1396485183177390235),(0,21,49,461383112542485600),(0,22,50,28302899200905689600),(0,0,51,46274779638449948800),(0,5,51,108763821041687760),(0,10,51,84527529399867371200),(0,14,51,86077606044326356200),(0,16,51,81113209485370927000),(0,18,51,143892091499898704800),(0,23,51,7959306595589520),(0,51,51,29873950167561690800),(0,36,52,764514280158488000),(0,1,53,18330815368499200),(0,22,53,320557460691136044000),(0,49,53,1862992393033920400),(0,50,53,28999470184908659200),(0,52,53,57446310657495022800),(0,8,54,2698181959550177600),(0,10,54,85893151130081386400),(0,17,54,150974220438430160),(0,19,54,230715056638961520),(0,28,54,290235373578245600),(0,35,54,1223518905903961040),(0,47,54,24155400662487121600),(2,0,0,5499244610549760),(2,1,0,643270085399620000),(2,2,0,445424118894947360),(2,3,0,472186148743389184),(2,4,0,5387652663721651872),(2,5,0,871271412405075936),(2,6,0,1340016671400140384),(2,7,0,7102050340595467616),(2,8,0,4595704852599601824),(2,9,0,1159978807396346368),(2,10,0,13458345680423213888),(2,11,0,2531847610992387392),(2,12,0,1132115968036227584),(2,13,0,2608692330525581312),(1,0,0,110289441959733328000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num464: Check ctx464 sq464 p464 ts464:=by decide +kernel
lemma node464(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx464):False:=close w nn cap bad ctx464 sq464 g p464 ts464 num464
lemma node462(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx462):False:=by
 rcases guardSplit w ctx462 g 155 with h|h
 · exact node463 w nn cap bad h
 · exact node464 w nn cap bad h
private def sq465:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)]]
private def p465:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(51,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(52,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,99,8,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(49,1),(51,1),(53,1)]⟩]
private def ts465:List QTerm:=[(0,6,20,937217778951558682572800),(0,8,20,246363325247287480652800),(0,10,20,663845138687754673612800),(0,5,22,301920525523401099840),(0,21,22,232573422192657337907200),(0,22,45,2531738822563773741440),(0,22,46,1274053061508915735040),(0,13,47,6429165520418973705760),(0,37,47,351000612064591565760),(0,45,47,123305022040707044160),(0,47,47,24153642041872087987200),(0,12,48,570561651842138747113600),(0,19,48,4006760367584363201600),(0,3,49,5373893540299602904580),(0,5,49,1507076269727609210715),(0,9,49,7029575374758179702780),(0,11,49,15689701238611262066270),(0,13,49,30664768629382782315255),(0,48,49,187542377232465032206000),(0,9,50,20706894326399084000000),(0,18,50,355580670534798129233600),(0,13,51,11085147953405016153760),(0,16,51,1236197031633178624629600),(0,18,51,591648000066998426336000),(0,33,51,3675591798643419237120),(0,50,51,116144568194673772281200),(0,11,52,8072132299049454237200),(0,12,52,708855383200042758556800),(0,32,52,1957864848991005207040),(0,40,52,3434688114638856367760),(0,4,53,614005873386265847340000),(0,6,53,678267072985494394185600),(0,8,53,25676331204111684311200),(0,12,53,739775929024510061182400),(0,14,53,610310027856868632360800),(0,16,53,30920545824467302625600),(0,32,53,632854555938896390000),(2,0,0,4870202356137989187456),(2,1,0,230832393333754658688),(2,2,0,35681312919708634513728),(2,3,0,968594223301282422016),(2,4,0,22912194795182773209600),(2,5,0,100336480157600514380864),(2,6,0,17699478022391759278336),(2,7,0,16734509028369334831904),(2,8,0,19721298647600618841472),(2,9,0,35113895941343030550432),(2,10,0,34444491086729942408704),(2,11,0,72727005814786109567616),(2,12,0,434895339992490384768),(2,13,0,1932291363349767038976),(2,14,0,4283409111796748065024),(2,15,0,63419627877174290216416),(1,0,0,1213063669428031759641600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num465: Check ctx465 sq465 p465 ts465:=by decide +kernel
lemma node465(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx465):False:=close w nn cap bad ctx465 sq465 g p465 ts465 num465
lemma node461(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx461):False:=by
 rcases guardSplit w ctx461 g 625 with h|h
 · exact node462 w nn cap bad h
 · exact node465 w nn cap bad h
private def sq467:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p467:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(20,2),(47,1),(51,1),(53,1)]⟩,⟨⟨1,0,135,3,0,143⟩,1,[(20,2),(47,1),(51,1),(53,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts467:List QTerm:=[(0,0,20,31175960000),(0,2,20,337405530200),(0,4,20,108777473800),(0,6,20,501016016000),(0,21,21,15587980000),(0,6,22,371247140800),(0,22,32,150063900),(0,22,41,2435050180),(0,22,45,1175255720),(0,47,47,97837498000),(0,0,48,92471052500),(0,7,48,782837525),(0,30,48,147802425),(0,47,48,6247240375),(0,21,49,125254004000),(0,21,51,125254004000),(0,22,51,137525889300),(0,22,52,214408961800),(0,47,52,133047994000),(0,52,52,31313501000),(0,1,53,880262400),(0,17,53,440131200),(0,22,53,81257425400),(0,30,53,1884311700),(0,47,53,97837498000),(0,48,53,6247240375),(0,49,53,269053119500),(0,51,53,125254004000),(2,0,0,5010160160),(2,1,0,5633679360),(2,2,0,8923660080),(2,3,0,1435058030),(2,4,0,311759600),(2,5,0,10876268344),(2,6,0,837593226),(2,7,0,13783405448),(2,8,0,11890914552),(2,9,0,20040640640),(2,10,0,5633679360),(2,11,0,311759600),(2,12,0,7630113024),(2,13,0,5518806576),(1,0,0,250508008000),(1,1,0,626270020000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num467: Check ctx467 sq467 p467 ts467:=by decide +kernel
lemma node467(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx467):False:=close w nn cap bad ctx467 sq467 g p467 ts467 num467
private def sq468:List LRow:=[getrow #[1,0,0,0,0,0,0,0,0,(-1)],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p468:List PItem:=[⟨⟨2,0,139,2,4,0⟩,1,[]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨0,0,151,3,0,0⟩,1,[(51,1)]⟩,⟨⟨1,2,616,0,0,617⟩,1,[(52,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(52,1)]⟩,⟨⟨1,2,553,6,0,617⟩,1,[(52,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts468:List QTerm:=[(0,0,20,6548975345096969576000),(0,4,20,2648224794402977048000),(0,10,20,3455767267325167921600),(0,12,20,2708098045309507846400),(0,14,20,312893542768856416000),(0,21,21,674575988230589657600),(0,22,29,17198926806977947520),(0,22,41,22685813394560224320),(0,22,45,66116495110504835360),(0,13,47,2211952567448348000),(0,47,47,618723325851257215200),(0,3,48,1746051982108831520),(0,8,48,616715777380141521600),(0,28,48,8993322630482086240),(0,48,48,25642739086636930400),(0,13,49,41411830281159127200),(0,5,50,13950874164193088240),(0,16,50,1962315553208209215200),(0,18,50,1811302256138144107200),(0,27,50,8594615913366120480),(0,5,51,27849565527700352800),(0,21,51,338005321825154897600),(0,50,51,983483617057602106800),(0,51,51,631663614736981016800),(0,17,52,5375008362667518240),(0,22,52,1511877786421949831200),(0,37,52,5199604479119802080),(0,47,52,2950289760945997430000),(0,52,52,835545167221312889600),(0,3,53,61102628991064242470),(0,5,53,98457925334884299125),(0,7,53,14450378068601226160),(0,9,53,2464853242332012650),(0,11,53,34901175945500436765),(0,13,53,24819583299728758430),(0,48,53,1077454461907790681600),(2,0,0,13087134854582242560),(2,1,0,80637132622948659392),(2,2,0,32693132944942529952),(2,3,0,2780755148239134496),(2,4,0,65837183978100135552),(2,5,0,358913315852387495776),(2,6,0,49125890544780398752),(2,7,0,166575931976782517024),(2,8,0,184936686969260510016),(2,9,0,818980849255151840),(2,10,0,88544436579643412640),(2,11,0,117376702556663512512),(2,12,0,169931749412133850912),(2,13,0,72452090245525764288),(2,14,0,20270071339446004384),(2,15,0,146450063559023597184),(1,0,0,2232894071976778409600),(1,1,0,612563495722372425600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num468: Check ctx468 sq468 p468 ts468:=by decide +kernel
lemma node468(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx468):False:=close w nn cap bad ctx468 sq468 g p468 ts468 num468
lemma node466(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx466):False:=by
 rcases guardSplit w ctx466 g 632 with h|h
 · exact node467 w nn cap bad h
 · exact node468 w nn cap bad h
lemma node460(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx460):False:=by
 rcases guardSplit w ctx460 g 617 with h|h
 · exact node461 w nn cap bad h
 · exact node466 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq470:List LRow:=[getrow #[1,0,0,0,0,0,0,(-1),0,0],getrow #[0,1,0,0,(-1),0,0,0,0,0]]
private def p470:List PItem:=[⟨⟨2,1,291,2,6,0⟩,1,[]⟩,⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,101,8,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,135,4,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(22,2),(48,1),(49,1),(52,1)]⟩,⟨⟨1,1,294,6,0,358⟩,1,[(22,2),(48,1),(49,1),(52,1)]⟩]
private def ts470:List QTerm:=[(0,1,20,277683017956160),(0,2,20,13207033993350400),(0,8,20,17774055266240000),(0,12,20,42607733845737600),(0,12,21,46074842394848000),(0,21,23,486574936597120),(0,21,24,242499170499200),(0,20,33,130703571471040),(0,20,40,148951511203200),(0,22,45,1886719141907200),(0,9,47,1500993094257220),(0,11,47,143983882483900),(0,12,48,297074149387646000),(0,15,48,55543922707000),(0,19,48,38972866439680),(0,29,48,121249585249600),(0,48,48,24839034106311400),(0,3,49,1890317515362435),(0,5,49,1229441357626070),(0,9,49,752496889746595),(0,11,49,3449394623824315),(0,13,49,1749285280661865),(0,21,49,211444234933816800),(0,22,50,243538019323654400),(0,49,50,46671746312207600),(0,47,51,125716597640097200),(0,51,51,63343657735315200),(0,9,52,757152119521100),(0,11,52,3681818466085115),(0,13,52,1181265780913225),(0,14,52,178324130586652000),(0,21,52,126796773604383200),(0,46,52,324263369115840),(0,50,52,87669792475538800),(2,0,0,566015742572160),(2,1,0,1402262326415360),(2,2,0,1519595799794128),(2,3,0,538501846002384),(2,4,0,2568934540686896),(2,5,0,9456738717010032),(2,6,0,1872787166350752),(2,7,0,10134985237650432),(2,8,0,8776547455477248),(2,9,0,3894483246481248),(2,10,0,716953273924736),(2,11,0,7538570700533792),(2,12,0,3564183958746272),(2,13,0,8068456939160032),(2,14,0,5837727368656608),(1,0,0,314830330808057600),(1,1,0,253374630941260800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num470: Check ctx470 sq470 p470 ts470:=by decide +kernel
lemma node470(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx470):False:=close w nn cap bad ctx470 sq470 g p470 ts470 num470
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq474:List LRow:=[getrow #[0,1,0,0,0,(-1),0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p474:List PItem:=[⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(52,1)]⟩,⟨⟨0,1,295,6,0,0⟩,1,[(53,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts474:List QTerm:=[(0,8,20,201215590327547233600),(0,12,20,385903476461948838400),(0,14,20,154819192457760353600),(0,20,32,1328709461635178720),(0,22,41,1371944202273986240),(0,20,44,1106040391933295680),(0,3,47,2457612886275650060),(0,5,47,352509391795215480),(0,0,48,215297794608095241600),(0,8,48,548907651089770380800),(0,48,48,78419231503663438000),(0,3,49,5471618057263469900),(0,5,49,2785493370781570785),(0,9,49,607045564074500295),(0,11,49,5485356385293817485),(0,13,49,7074242229903652715),(0,9,50,5118110648107806180),(0,17,51,1747603997688474160),(0,48,51,234709288231739295600),(0,19,52,709703307695846640),(0,35,52,744614073654133440),(0,47,52,183879467638275465600),(0,8,53,370801200342205881600),(0,10,53,58432736479469456800),(0,13,53,1126070228527872180),(0,24,53,793118334685505600),(0,50,53,15840693576112489200),(0,51,53,80408653432832785200),(0,22,54,66957648012500510400),(0,50,54,115399418501847032000),(0,3,55,5882407302195081780),(0,11,55,1537649986074703100),(0,14,55,27475830735380922400),(0,16,55,199957064942735478400),(0,32,55,718890389735698480),(0,54,55,76805055444127379200),(2,0,0,107721500357048768),(2,1,0,11921023018585500352),(2,2,0,8504190283966760896),(2,3,0,1474640153928979072),(2,4,0,15367366970238653856),(2,5,0,19252458580315455744),(2,6,0,33816496005696557280),(2,7,0,13443741774031920992),(2,8,0,14121446943744140128),(2,9,0,386212548925563488),(2,10,0,11606437151130750560),(2,11,0,1453714567394960352),(2,12,0,10035283025005314880),(2,13,0,9927561524648266112),(2,14,0,7832903484579031680),(1,0,0,150462894629019598400),(1,1,0,229251973562211684800),(1,2,0,312139577548990537600),(1,3,0,77968248214297832000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num474: Check ctx474 sq474 p474 ts474:=by decide +kernel
lemma node474(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx474):False:=close w nn cap bad ctx474 sq474 g p474 ts474 num474
private def sq475:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[696,(-1461),(-1461),1286,1286,1531,(-1461),696,696,(-1808)]]
private def p475:List PItem:=[⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(54,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(55,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(55,1)]⟩]
private def ts475:List QTerm:=[(0,6,22,150992145112398962324800),(0,10,22,85220471441979132707200),(0,17,22,3584930506541061776160),(0,22,25,4432653353526753087200),(0,22,35,2899852303861392933440),(0,22,41,4957307064846532968160),(0,20,44,514983886339104648000),(0,3,47,10035285408530441397235),(0,5,47,1189388318436668852605),(0,7,47,1627143317619506003000),(0,9,47,4178055194186203586090),(0,11,47,2506578887075362479870),(0,0,48,731128557830664424248800),(0,2,48,364394930779872433881600),(0,7,48,6548483811519158714800),(0,18,48,8448959809486892894400),(0,3,49,13156779814873077140335),(0,5,49,6054027789348365907085),(0,7,49,4736722670427350325240),(0,11,49,3469718565934778417690),(0,13,49,6050069485585796095490),(0,9,50,15368732905745603229360),(0,18,50,100450579298156537500800),(0,41,50,959086886900085612960),(0,17,51,691721063035855629920),(0,20,51,121579278917352953516800),(0,48,51,412895509499294607817600),(0,49,51,677585419410740500881600),(0,51,51,36637644030563616095200),(0,17,52,6625390445656394240),(0,47,52,177182321276284701384000),(0,8,53,491741770947787936324800),(0,14,53,1248929034586413747432800),(0,23,53,1088667099584996833920),(0,24,53,520446680248747239360),(0,33,53,1371118502098365924560),(0,50,53,274934968086341647569200),(0,33,54,257491943169552324000),(0,50,54,282084956630080733301600),(0,17,55,3703665869276265503520),(0,22,55,1810865126006599240506400),(0,51,55,82255266701199258339200),(2,0,0,3963844950945960969408),(2,1,0,11857468635196436371808),(2,2,0,4941494971012319252000),(2,3,0,22761778069259277486976),(2,4,0,71441469293307616497792),(2,5,0,64442539086598874674560),(2,6,0,47873982423108717430400),(2,7,0,68674853517694292100480),(2,8,0,12456336835155907387968),(2,9,0,38010686061060535283392),(2,10,0,1100140123346656827136),(1,0,0,182470490682542568976000),(1,1,0,140337679234723200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num475: Check ctx475 sq475 p475 ts475:=by decide +kernel
lemma node475(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx475):False:=close w nn cap bad ctx475 sq475 g p475 ts475 num475
lemma node473(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx473):False:=by
 rcases guardSplit w ctx473 g 143 with h|h
 · exact node474 w nn cap bad h
 · exact node475 w nn cap bad h
private def sq476:List LRow:=[getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,1,0,0,0,(-1),0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,1,0,0,(-1),0,0,0]]
private def p476:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(52,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(54,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(54,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts476:List QTerm:=[(0,17,20,10033781855184053593600),(0,20,22,1938707823618661829854400),(0,21,23,4552844013127706120160),(0,22,38,2445315457674584090560),(0,20,43,1564110176608348342400),(0,22,45,21716606018417726450400),(0,0,48,1867711260443430120774400),(0,19,48,1321483298392721657600),(0,44,48,4960004326316149575520),(0,3,49,21332359294302541243760),(0,5,49,9896119650400072354045),(0,7,49,11462768199976787455255),(0,9,49,14913287658251609454185),(0,11,49,25682552548075319893385),(0,13,49,28359576732156398462650),(0,9,50,32668350462922678848180),(0,11,50,5138900393806681891100),(0,12,50,86483199366614073924800),(0,18,50,235073666144407166452800),(0,29,50,4714715188941850238640),(0,17,51,3824076981367560492640),(0,48,51,1289330828602527835117200),(0,49,51,523707387368960589573600),(0,51,51,3662235878103141191000),(0,17,52,227937541399943307520),(0,20,52,749188925646487533445600),(0,47,52,1328366160354320577190000),(0,48,52,402516235098532099612400),(0,52,52,46405454118582480647800),(0,7,53,4767422708746328482960),(0,14,53,953771697531076810467200),(0,16,53,1656317380121462951179200),(0,0,54,1216381563424353033069600),(0,6,54,908006101675126531959200),(0,14,54,167084832472868575696800),(0,36,54,6162570438997849830560),(0,46,54,1442273431681819827120),(0,52,54,236671605309899997077200),(2,0,0,70467868494191321927104),(2,1,0,784210451269413429024),(2,2,0,82068267848747024866784),(2,3,0,89027365910326862163296),(2,4,0,144301827142869526540320),(2,5,0,112004372015412777400800),(2,6,0,6994980105668816330112),(2,7,0,55765450363502186394944),(2,8,0,14304563292914372509984),(2,9,0,22807429467034504811584),(2,10,0,32536624660160426501856),(2,11,0,47883189977048436861088),(2,12,0,54731928531637977078944),(1,0,0,1036829529753654783790400),(1,1,0,1730931325384752279076800),(1,2,0,1393278695363290266938400),(1,3,0,86483199366614073924800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num476: Check ctx476 sq476 p476 ts476:=by decide +kernel
lemma node476(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx476):False:=close w nn cap bad ctx476 sq476 g p476 ts476 num476
lemma node472(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx472):False:=by
 rcases guardSplit w ctx472 g 625 with h|h
 · exact node473 w nn cap bad h
 · exact node476 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq478:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p478:List PItem:=[⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(48,1),(49,1),(54,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(48,1),(49,1),(54,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(48,1),(49,1),(54,1)]⟩]
private def ts478:List QTerm:=[(0,9,20,350639991117542880),(0,11,20,236539189419854400),(0,21,23,207522610788957920),(0,21,33,65648059457717440),(0,20,40,96084885640158720),(0,22,41,288543812436554080),(0,22,45,132543599801470080),(0,3,47,84036726046977720),(0,9,47,470315481436308540),(0,19,48,39778059479054240),(0,3,49,85871991187730060),(0,5,49,301432355993187300),(0,11,49,620859725682799535),(0,13,49,571814100368475245),(0,21,49,40449773792264956800),(0,9,50,484451097304751700),(0,22,50,6286462853984222400),(0,50,50,6748844625323598000),(0,17,51,118269594709927200),(0,36,51,41124954316390000),(0,47,51,4436864661263580800),(0,48,51,21905293539500766000),(0,17,52,437316615185433520),(0,35,52,311737303066882080),(0,48,52,3346163306557112000),(0,49,52,327955655599039200),(0,9,53,14345357932054325),(0,19,53,65501853187699175),(0,47,53,17470512485389196800),(0,48,53,938266229532031200),(0,0,54,33456295696067246400),(0,9,54,167022908875860240),(0,14,54,7662490496016366400),(0,16,54,19714648024951002400),(0,18,54,409644706409804800),(2,0,0,375538475670875520),(2,1,0,1735103093304044544),(2,2,0,401048428732404096),(2,3,0,1752423483160061280),(2,4,0,624570863466535456),(2,5,0,74489900909130944),(2,6,0,1269450279113611328),(2,7,0,242349800035201312),(2,8,0,789370195965214112),(2,9,0,1661955541602025056),(2,10,0,2966839668848956256),(2,11,0,166871589127710176),(2,12,0,499390113490458080),(2,13,0,553306332289823680),(2,14,0,5116954726620864),(2,15,0,748852739429784352),(2,16,0,158922184829258144),(1,0,0,3724495045456547200),(1,1,0,56102398578806860800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num478: Check ctx478 sq478 p478 ts478:=by decide +kernel
lemma node478(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx478):False:=close w nn cap bad ctx478 sq478 g p478 ts478 num478
private def sq482:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p482:List PItem:=[⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts482:List QTerm:=[(0,2,20,9319421382929061226474400),(0,6,20,3248264545126833023892000),(0,22,25,691839579580464338560),(0,20,32,18261338367431660590880),(0,20,34,16057235675243317697120),(0,22,41,105031526173027387133840),(0,5,47,51498336494684810183400),(0,11,47,38006839000453075084680),(0,0,48,581020338233876468820800),(0,8,48,2585151355607062301344400),(0,3,49,73378289258888997251585),(0,7,49,72957716521938981907975),(0,9,49,65124798578240614418620),(0,11,49,129486669901335308214180),(0,13,49,124684959742304205550560),(0,9,50,2428391949410535216520),(0,41,50,18744822747889112147480),(0,17,51,96566704176662297880920),(0,32,51,30633453646496950781320),(0,36,51,39599071061238916816120),(0,48,51,6096611719382816294178600),(0,19,52,65069243463570361716080),(0,35,52,32274936039155914672560),(0,48,52,1215471512798625272054600),(0,29,53,8788807633232562215960),(0,48,53,1780758161049465654010600),(0,53,53,2205610394879152596258200),(0,54,54,317761126921554915777400),(0,50,55,1578105346756984578222600),(0,26,56,40372648501960686422600),(0,3,57,45382015339467092094080),(0,12,57,3364302034560861736942800),(0,16,57,8590299861190309789858400),(0,32,57,14639411724843477989120),(0,36,57,42206529069912647025040),(2,0,0,26054507483558559792080),(2,1,0,88917068716645593931216),(2,2,0,574062507593297043148960),(2,3,0,192936712777210100788960),(2,4,0,591082917715644660776144),(2,5,0,266932175132199332299856),(2,6,0,25065337419834775965936),(2,7,0,155200939520318288125488),(2,8,0,149510983034650982683056),(2,9,0,3124334868200766104656),(2,10,0,249516261207226014740624),(2,11,0,449320065836454377515904),(2,12,0,30994273731551926135344),(2,13,0,151669317894283159520000),(2,14,0,363393938748306839801456),(2,15,0,134624155441697604289632),(2,16,0,195641651007622211538688),(1,0,0,1253266870991738798296800),(1,1,0,6520529068108245874720000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num482: Check ctx482 sq482 p482 ts482:=by decide +kernel
lemma node482(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx482):False:=close w nn cap bad ctx482 sq482 g p482 ts482 num482
private def sq484:List LRow:=[getrow #[0,0,1,0,0,0,(-1),0,0,0]]
private def p484:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(56,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(57,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts484:List QTerm:=[(0,17,20,14950765921847840),(0,20,20,1110604122129614400),(0,15,21,14950765921847840),(0,6,22,15640351970216428800),(0,22,27,5464726268495520),(0,22,29,65967624732471360),(0,22,45,28095525883199360),(0,3,47,103639677995210155),(0,9,47,16309190326687115),(0,11,47,10294483403055700),(0,13,47,26330555117666310),(0,11,48,22488321466289200),(0,21,48,3105293208438068800),(0,46,48,2389754935901440),(0,3,49,4424860822469005),(0,5,49,75317559674821020),(0,9,49,24030972023115115),(0,11,49,135430345395147900),(0,20,49,3170592389856129600),(0,17,51,28281030414594160),(0,47,51,2238634028087503200),(0,47,52,1476636500053964000),(0,48,52,6896186903906994800),(0,53,53,246419113084101600),(0,47,54,636097948303052800),(0,22,55,1932568116325883200),(0,50,55,2982126076819622000),(0,18,56,451056070741084800),(0,24,56,33702893217815040),(0,41,56,14703472440963760),(0,17,57,1936695649069760),(0,20,57,3214008841393976800),(0,22,57,8095214013179758400),(0,14,58,211409268300196800),(0,19,58,13508743197054880),(0,23,58,59844036314169600),(0,25,58,3173678269604560),(0,49,58,26770334211294800),(0,52,58,4141087545998009600),(0,55,58,875681667406317200),(2,0,0,89932439076827328),(2,1,0,169018755868561344),(2,2,0,306445440423428928),(2,3,0,139306737494583424),(2,4,0,78953953320875424),(2,5,0,282810605925572416),(2,6,0,104153713465240448),(2,7,0,420371010089399712),(2,8,0,322871610823383936),(2,9,0,378534132265845056),(2,10,0,99263348650986336),(2,11,0,167470918133037408),(2,12,0,41691857158819200),(1,0,0,4601643075229822400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num484: Check ctx484 sq484 p484 ts484:=by decide +kernel
lemma node484(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx484):False:=close w nn cap bad ctx484 sq484 g p484 ts484 num484
private def sq487:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p487:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(53,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(56,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(57,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(57,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(58,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(58,1)]⟩,⟨⟨0,1,103,8,0,0⟩,1,[(60,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨0,2,632,0,0,0⟩,1,[(20,2),(53,1),(58,1),(60,1)]⟩]
private def ts487:List QTerm:=[(0,4,20,42894494656235607455500),(0,10,20,62388431807674144296300),(0,12,20,151619372325986872598400),(0,21,27,354255768825977464250),(0,22,41,1379449504069802551240),(0,22,45,360548885182957637270),(0,46,47,31042467910447338765),(0,9,50,1163517829053785848065),(0,41,50,18887629178115297330),(0,1,51,477452758020405552480),(0,4,51,1219444137543588329300),(0,32,51,508424244033618520730),(0,36,51,244985891289275691425),(0,47,51,25200351936675461908650),(0,49,51,22648994184423702695125),(0,19,52,628816529783410455455),(0,27,52,39078015374351727585),(0,35,52,124605388464351097940),(0,53,53,4103119912531739164750),(0,26,56,172710801218963277650),(0,30,56,329066653983448782845),(0,22,57,83726204766495366588400),(0,33,57,103515921335251328495),(0,37,57,157212468118386614175),(0,51,57,31772077190916388135925),(0,53,57,25770887708273004921375),(0,30,58,108273225037220369880),(0,53,58,1794324771920953246350),(0,48,59,83725702331038085807000),(0,1,60,1772821940147435237550),(0,47,60,6355286506307870433450),(0,49,60,69720923584637970924325),(2,0,0,1096208129969447773498),(2,1,0,1768605083453450984560),(2,2,0,700559382741118675388),(2,3,0,1144001020137817513574),(2,4,0,6992088106451712084330),(2,5,0,6802114722006537740400),(2,6,0,5459093043578851211896),(2,7,0,504520295420859317274),(2,8,0,1312075373342151643388),(2,9,0,3504183021275952844856),(2,10,0,328249593002539133180),(2,11,0,2194536927916499642706),(2,12,0,1838340109603395008322),(2,13,0,2347361003413727612070),(2,14,0,576795709052390546814),(2,15,0,1247768636153482885926),(2,16,0,2379941479348023113470),(2,17,0,651937994015971443510),(2,18,0,1035741310661377518032),(2,19,0,85689781793341893912),(2,20,0,1382158793148449008634),(1,0,0,127088308763665552543700)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num487: Check ctx487 sq487 p487 ts487:=by decide +kernel
lemma node487(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx487):False:=close w nn cap bad ctx487 sq487 g p487 ts487 num487
private def sq489:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0]]
private def p489:List PItem:=[⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(57,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(57,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(58,1)]⟩,⟨⟨1,1,101,1,0,103⟩,1,[(60,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(60,1)]⟩,⟨⟨1,1,71,5,0,103⟩,1,[(60,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts489:List QTerm:=[(0,4,20,35918374070539233920950700),(0,6,20,12151169795308553071583900),(0,10,20,709632523561736751883500),(0,12,20,16218908298339639366829400),(0,21,23,87438433181216384943070),(0,21,27,32331787189538972080080),(0,22,41,446956697826064449521610),(0,22,45,363797452407194587763940),(0,48,48,3218249283811337824713625),(0,35,49,17442816209248487056435),(0,41,50,39375310814898052290650),(0,36,51,50875370392229981231455),(0,35,52,121107114752932440144100),(0,47,52,3263470774805554174052675),(0,53,53,9768585583573295116644475),(0,13,55,15296340996601511802230),(0,41,55,47167345010499878189565),(0,24,56,8859584969630919042045),(0,28,56,30891154952987892662780),(0,37,57,44523512470694910158010),(0,3,59,112935769088319483163115),(0,32,59,54072045456981576469015),(0,0,60,20428776590365770792934750),(0,60,60,2643116735540399923859025),(0,1,61,175977795823547850962460),(0,26,61,42370809992904999870585),(0,41,61,47039281208349927415370),(0,49,61,28231316816925104916621700),(0,60,61,11328356266287764967377575),(2,0,0,34468200676528322448286),(2,1,0,443324002892137279632232),(2,2,0,1494183800526579032939248),(2,3,0,1523492475718735027698872),(2,4,0,518367822342076229776280),(2,5,0,556301866385822277584942),(2,6,0,261077661984444333924214),(2,7,0,714657765904929959905920),(2,8,0,476770972174304762685336),(2,9,0,1939530956120715111581288),(2,10,0,45811866682522572687958),(2,11,0,163683501889089593607734),(2,12,0,135777628784543375913958),(2,13,0,578484900305156806156232),(2,14,0,584100277417777505009484),(2,15,0,507368420672075095597112),(2,16,0,453924062047746317532904),(2,17,0,468909281548139019885812),(2,18,0,135188718678385500028586),(2,19,0,1302149295982339582552572),(2,20,0,108251755168719555090408),(2,21,0,947124318846573030552322),(1,0,0,20498713028836017764031600),(1,1,0,42939587362081315242039500)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num489: Check ctx489 sq489 p489 ts489:=by decide +kernel
lemma node489(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx489):False:=close w nn cap bad ctx489 sq489 g p489 ts489 num489
private def sq490:List LRow:=[]
private def p490:List PItem:=[⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,263,5,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,569,6,0,0⟩,1,[(56,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(57,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(58,1)]⟩,⟨⟨1,1,323,2,0,327⟩,1,[(58,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(58,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(59,1)]⟩,⟨⟨1,2,616,4,0,632⟩,1,[(61,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(50,1),(58,1),(61,1)]⟩,⟨⟨1,1,354,2,0,358⟩,1,[(50,1),(58,1),(61,1)]⟩]
private def ts490:List QTerm:=[(0,21,23,199701501147792000),(0,22,41,363867994986713440),(0,22,45,773777542631728160),(0,48,48,11772088050327192000),(0,3,49,855109042076002015),(0,5,49,34233178572009710),(0,7,49,175288530075223225),(0,9,49,288985349578055225),(0,11,49,167721059729044700),(0,13,49,448931917014311125),(0,25,50,260612633680066000),(0,52,52,21586617180793130800),(0,15,53,155891472448748000),(0,47,53,1427725338298786000),(0,54,54,11651726810518293200),(0,33,55,23850693354484000),(0,24,56,167859965138282000),(0,50,56,4188157077799800000),(0,56,56,4188157077799800000),(0,15,58,53516381441242000),(0,47,58,6017344849424060000),(0,32,59,308092742111564000),(0,51,60,17907249071696040000),(0,52,60,7656947758743678400),(0,54,60,4333011681281111600),(0,3,61,605574695035631980),(0,5,61,1200499726008007970),(0,11,61,134593029613624050),(2,0,0,1595830133484906080),(2,1,0,948764956697189920),(2,2,0,2811287067048079200),(2,3,0,1385050400950673920),(2,4,0,1265710747465795680),(2,5,0,281442496414735552),(2,6,0,809561282005360480),(2,7,0,1601197291151795648),(2,8,0,181265269494078400),(2,9,0,2114683847804253600),(2,10,0,1044071198416937920),(2,11,0,516308660406555008),(2,12,0,1537220926823485280),(2,13,0,615932118441284992),(2,14,0,680130120033115520),(2,15,0,1265710747465795680),(2,16,0,990761607447761120),(2,17,0,177979926322868480),(2,18,0,389694448357570400),(2,19,0,113275577573595360),(2,20,0,711124831723320000),(2,21,0,439845299532303840),(2,22,0,153946370616433920),(2,23,0,2005004429846183200),(2,24,0,1122873239633725440),(2,25,0,941767044026175360)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num490: Check ctx490 sq490 p490 ts490:=by decide +kernel
lemma node490(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx490):False:=close w nn cap bad ctx490 sq490 g p490 ts490 num490
lemma node488(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx488):False:=by
 rcases guardSplit w ctx488 g 632 with h|h
 · exact node489 w nn cap bad h
 · exact node490 w nn cap bad h
lemma node486(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx486):False:=by
 rcases guardSplit w ctx486 g 103 with h|h
 · exact node487 w nn cap bad h
 · exact node488 w nn cap bad h
private def sq491:List LRow:=[]
private def p491:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(54,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(55,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(57,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(57,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(58,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(58,1)]⟩,⟨⟨1,2,609,3,0,617⟩,1,[(59,1)]⟩,⟨⟨1,2,585,5,0,617⟩,1,[(59,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts491:List QTerm:=[(0,21,23,259583792567883360),(0,21,27,718364147950955040),(0,22,41,144276899304863360),(0,22,45,966039438863339840),(0,11,47,99300482051367415),(0,13,47,392998704540022585),(0,0,48,9524206360842984000),(0,3,49,1272337750368786290),(0,7,49,1050853672195177880),(0,9,49,1063761551988112690),(0,11,49,521926758891591195),(0,13,49,445269054637839545),(0,41,50,144596926961951200),(0,47,51,17130524319226739200),(0,48,51,26178258463560971200),(0,51,51,2410236812710699200),(0,49,52,34456951380641590800),(0,52,52,5289010948695956800),(0,19,54,444472595674040000),(0,47,54,26543440471446497600),(0,52,54,529645364887192000),(0,1,55,156269375166407680),(0,22,55,24162510784147484800),(0,26,55,135519636765882560),(0,50,55,14140371621513488800),(0,26,56,154950394805432000),(0,17,57,17093878104331200),(0,22,57,65712871938003110400),(0,47,57,2636023778339268400),(0,49,57,6779210233064080000),(0,51,58,331310970991385600),(0,53,58,13736708061385364000),(0,58,58,24148126273231704000),(0,0,59,98466393754149070400),(0,22,59,78231941665068452800),(0,52,59,20736016027815309600),(2,0,0,1286454141173404064),(2,1,0,3376478779351297088),(2,2,0,1713052189728586816),(2,3,0,77428843313744896),(2,4,0,1963788345024662272),(2,5,0,2260564186150866848),(2,6,0,8055925245201936000),(2,7,0,517114184903321408),(2,8,0,603991105662689344),(2,9,0,995135499993121024),(2,10,0,135905697547030528),(2,11,0,2940402571133353344),(2,12,0,192818945016855936),(2,13,0,1931850101858536320),(2,14,0,1931850101858536320),(2,15,0,1577146492181556288),(2,16,0,1984859857217158016),(2,17,0,303320403390956288)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num491: Check ctx491 sq491 p491 ts491:=by decide +kernel
lemma node491(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx491):False:=close w nn cap bad ctx491 sq491 g p491 ts491 num491
lemma node485(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx485):False:=by
 rcases guardSplit w ctx485 g 617 with h|h
 · exact node486 w nn cap bad h
 · exact node491 w nn cap bad h
lemma node483(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx483):False:=by
 rcases guardSplit w ctx483 g 327 with h|h
 · exact node484 w nn cap bad h
 · exact node485 w nn cap bad h
lemma node481(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx481):False:=by
 rcases guardSplit w ctx481 g 143 with h|h
 · exact node482 w nn cap bad h
 · exact node483 w nn cap bad h
private def sq493:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p493:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,149,1,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(52,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(56,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(56,1)]⟩,⟨⟨0,2,617,4,0,0⟩,1,[(57,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts493:List QTerm:=[(0,17,20,9669175863870259200),(0,6,22,1973810574316786396800),(0,9,22,6061369502467046400),(0,22,29,7781400063849117600),(0,22,35,5944777308598818720),(0,22,45,6832426737069901920),(0,7,47,773008433161145600),(0,9,47,2789121683809598720),(0,11,47,5736940937569678080),(0,13,47,1299131007687422720),(0,21,47,66870569967694438400),(0,0,48,534265514167041638400),(0,11,48,1386808073713582080),(0,27,48,4275411239486013440),(0,29,48,67820291081379840),(0,46,48,975661063583784960),(0,48,48,110944645897086566400),(0,3,49,13867026887142872825),(0,5,49,16053828398463091975),(0,7,49,205422219592243200),(0,11,49,12452177948010654720),(0,47,51,820526567951661158400),(0,19,52,229855640963604480),(0,20,52,453542925371202355200),(0,48,52,811950353624278487600),(0,52,52,3574010739224985600),(0,15,53,1333023564354109440),(0,47,53,89405697086760140800),(0,48,54,2827831119392910800),(0,1,55,1196067248737374720),(0,7,55,470250512413109760),(0,22,55,408550343986028587200),(0,50,55,406434091714599936000),(0,6,56,549432074755858022400),(0,27,56,5759520621194362880),(0,52,56,678944708738340311600),(0,54,56,66880099097808424400),(0,55,56,92687801040459571200),(0,1,57,261882033647370240),(0,32,57,786682286391582720),(2,0,0,50393430002155462656),(2,1,0,25573223591325548544),(2,2,0,1830136417608843264),(2,3,0,5460881304346107904),(2,4,0,51122692928476430336),(2,5,0,63456090101552824320),(2,6,0,38416456842586275840),(2,7,0,14768336348156616704),(2,8,0,51521775367240400896),(2,9,0,8875571671766925312),(2,10,0,628251196471492608),(2,11,0,29505124057724092416),(2,12,0,7894636700601630720),(1,0,0,241986984852637286400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num493: Check ctx493 sq493 p493 ts493:=by decide +kernel
lemma node493(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx493):False:=close w nn cap bad ctx493 sq493 g p493 ts493 num493
private def sq494:List LRow:=[getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p494:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(52,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,1,291,2,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,156,0,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,153,2,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(56,1)]⟩,⟨⟨1,2,561,3,0,569⟩,1,[(56,1)]⟩,⟨⟨1,2,553,4,0,569⟩,1,[(56,1)]⟩,⟨⟨1,2,585,5,0,617⟩,1,[(57,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(51,1),(55,1),(57,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(51,1),(55,1),(57,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts494:List QTerm:=[(0,21,27,54605790513600),(0,22,41,13873201486720),(0,22,45,52706272607040),(0,11,47,28202790605700),(0,13,47,9008994812300),(0,48,48,797583458204400),(0,3,49,129982182312850),(0,5,49,25847885572660),(0,7,49,72432270709705),(0,9,49,66779024068035),(0,11,49,24517852781700),(0,13,49,23626628021050),(0,9,50,25943071792800),(0,14,50,761548568308800),(0,47,51,1739925550703600),(0,48,51,433301763012000),(0,19,52,17246208195040),(0,47,52,2500837105632400),(0,49,52,3108869073368000),(0,52,52,90886110735600),(0,47,53,468779719002400),(0,53,53,1066723944469600),(0,19,54,18982137412960),(0,1,55,43712156138630),(0,17,55,833729850170),(0,22,55,8317531287369600),(0,50,55,696876356908800),(0,6,56,1425950115520000),(0,27,56,27302895256800),(0,0,57,5396682153990400),(0,22,57,8584324839424000),(0,52,57,2563530693793600),(0,57,57,779673445773600),(2,0,0,263157615106976),(2,1,0,134657122347008),(2,2,0,126993791134784),(2,3,0,145610446666016),(2,4,0,89673770421056),(2,5,0,431811554207616),(2,6,0,198126028731072),(2,7,0,28299910936768),(2,8,0,93570971097120),(2,9,0,33460374376704),(2,10,0,35659133676928),(2,11,0,95218207034592),(2,12,0,69955786513984),(2,13,0,60127835850880),(2,14,0,57038004620800),(2,15,0,91702145661760),(2,16,0,202741209461312),(2,17,0,62373875661888),(2,18,0,244159631606464),(2,19,0,35418431838272),(1,0,0,307455492881600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num494: Check ctx494 sq494 p494 ts494:=by decide +kernel
lemma node494(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx494):False:=close w nn cap bad ctx494 sq494 g p494 ts494 num494
lemma node492(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx492):False:=by
 rcases guardSplit w ctx492 g 617 with h|h
 · exact node493 w nn cap bad h
 · exact node494 w nn cap bad h
lemma node480(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx480):False:=by
 rcases guardSplit w ctx480 g 569 with h|h
 · exact node481 w nn cap bad h
 · exact node492 w nn cap bad h
private def sq495:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,1,(-1),0,0,0,0]]
private def p495:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,150,3,0,158⟩,1,[(49,1)]⟩,⟨⟨0,2,601,5,0,0⟩,1,[(50,1)]⟩,⟨⟨1,0,150,0,0,151⟩,1,[(51,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(53,1)]⟩,⟨⟨1,0,149,3,0,157⟩,1,[(54,1)]⟩,⟨⟨1,0,29,7,0,157⟩,1,[(54,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(55,1)]⟩,⟨⟨1,2,593,5,0,625⟩,1,[(55,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(55,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts495:List QTerm:=[(0,17,20,942693617639757967360),(0,20,20,99972289557111476438400),(0,9,22,735475646026105011360),(0,21,23,796501549008238420480),(0,22,41,1183524382134310369280),(0,22,45,2523252866035904830560),(0,13,47,229794807168605219600),(0,0,48,263045610577478344928000),(0,8,48,36767169146976835136000),(0,16,48,10359163833427506728000),(0,46,48,1358543230226497744160),(0,3,49,4905299351493596240075),(0,5,49,552966814883481550455),(0,7,49,2507489785918930164480),(0,9,49,1993620438782008757325),(0,11,49,3746741932602962527520),(0,13,49,2947637504481822112545),(0,9,50,2899233696608610264000),(0,25,50,406496796376239621280),(0,32,50,10662669908873854480),(0,48,51,84943021001556929330800),(0,17,52,864030738476622455600),(0,47,52,213204342970315777327600),(0,49,52,49643373907169662483600),(0,52,52,8581503706171325055600),(0,15,53,605588859505430276160),(0,29,53,149856777644022404560),(0,47,53,21246564723597362629200),(0,19,54,272579656068394424720),(0,54,54,20168024449109085969200),(0,0,55,146266687394316564497600),(0,3,55,1262266944726198469440),(0,6,55,173361871685606081476000),(0,36,55,493160394897551832480),(0,54,55,63161386674920789201600),(2,0,0,13517376052050587972000),(2,1,0,5831856441426716812480),(2,2,0,4770125556996133175520),(2,3,0,8266128446003627751904),(2,4,0,4962476820982296591520),(2,5,0,10345275755051512033760),(2,6,0,10128948550904622697920),(2,7,0,767556587801147298496),(2,8,0,13546310060856819196960),(2,9,0,6461965840990670065120),(2,10,0,3064670062638992249984),(2,11,0,7096547450039125847136),(2,12,0,10739295103058483124736),(2,13,0,11450514303377079798464),(1,0,0,68243209104688687337600),(1,1,0,56161058374450516987200),(1,2,0,439744373563339193761600),(1,3,0,4051814565372064702400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num495: Check ctx495 sq495 p495 ts495:=by decide +kernel
lemma node495(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx495):False:=close w nn cap bad ctx495 sq495 g p495 ts495 num495
lemma node479(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx479):False:=by
 rcases guardSplit w ctx479 g 625 with h|h
 · exact node480 w nn cap bad h
 · exact node495 w nn cap bad h
lemma node477(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx477):False:=by
 rcases guardSplit w ctx477 g 157 with h|h
 · exact node478 w nn cap bad h
 · exact node479 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq497:List LRow:=[getrow #[0,1,0,0,0,(-1),0,0,0,0],getrow #[0,0,1,0,0,(-1),0,0,0,0],getrow #[0,0,0,0,0,1,(-1),0,0,0]]
private def p497:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨0,0,155,2,0,0⟩,1,[(51,1)]⟩,⟨⟨1,1,101,1,0,103⟩,1,[(20,2),(22,2),(47,1),(48,1),(51,1)]⟩,⟨⟨1,1,99,2,0,103⟩,1,[(20,2),(22,2),(47,1),(48,1),(51,1)]⟩,⟨⟨0,0,157,1,0,0⟩,1,[(22,2),(51,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,356,1,0,358⟩,1,[(22,2),(48,1),(49,1),(51,1)]⟩]
private def ts497:List QTerm:=[(0,2,20,2969930509611200),(0,4,20,236320237529600),(0,8,20,12482729020662400),(0,12,20,9786732241764800),(0,8,21,12482729020662400),(0,10,21,9086289944001600),(0,12,21,3270340579083200),(0,16,21,6028402252824000),(0,4,22,12815633898472000),(0,6,22,2969930509611200),(0,10,22,4288172901916800),(0,21,23,29934088274720),(0,21,32,2091345081280),(0,22,41,28280245935200),(0,22,45,20012074204800),(0,44,48,21574299785600),(0,47,48,2834325271494800),(0,3,49,67606489088105),(0,5,49,18604272175725),(0,7,49,25619480995400),(0,11,49,167968965721520),(0,13,49,103055400659250),(0,0,50,6645449635447200),(0,4,50,616316019149600),(0,8,50,10340481469595200),(0,18,50,1569533583725600),(0,3,51,49514173609935),(0,7,51,87176603756905),(0,11,51,86338950107960),(0,14,51,414095387079200),(0,16,51,7941508859834400),(0,21,51,1155438196646400),(0,23,51,11247257652560),(0,40,51,13860996730640),(2,0,0,163964678370560),(2,1,0,467882111832544),(2,2,0,289770673434880),(2,3,0,255041797707936),(2,4,0,217884613948512),(2,5,0,195734644835296),(2,6,0,453091632960640),(2,7,0,38548756639904),(2,8,0,148061494598912),(2,9,0,39472374176832),(2,10,0,50088709823360),(2,11,0,196360225590624),(1,0,0,2969930509611200),(1,1,0,6816801732153600),(1,2,0,276874613915200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num497: Check ctx497 sq497 p497 ts497:=by decide +kernel
lemma node497(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx497):False:=close w nn cap bad ctx497 sq497 g p497 ts497 num497
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
private def sq501:List LRow:=[getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p501:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(22,2),(48,2),(49,1),(50,1),(54,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts501:List QTerm:=[(0,20,20,603232200888038400),(0,9,22,4555252676951040),(0,14,22,867671970340812800),(0,20,22,1209323857439744000),(0,21,23,5302404356428800),(0,21,24,438830834480640),(0,22,38,2112448269314560),(0,22,45,8520071155942400),(0,3,47,1141063171356800),(0,9,47,3093949428234880),(0,13,47,1308553901636720),(0,0,48,1107531256962393600),(0,8,48,701600960258265600),(0,14,48,11079581725836800),(0,44,48,5855184329472000),(0,3,49,11616532322414960),(0,7,49,4158492399711345),(0,9,49,6178255595068175),(0,11,49,11675426857560480),(0,13,49,11297263522920960),(0,0,50,160332438270863200),(0,35,50,1386917944774400),(0,50,50,111974560156101200),(0,17,51,4806622590371840),(0,22,51,493055914473459200),(0,47,51,767630722561510400),(0,48,51,493055914473459200),(0,50,51,301889093410617600),(0,7,52,5397733957232240),(0,8,52,890267805281730400),(0,2,53,40453688102246400),(0,10,53,46428391883929600),(0,33,53,330864518060800),(0,0,54,307677206774950400),(0,3,54,3248328164426240),(0,6,54,539877447223116800),(0,14,54,241848585117875200),(0,16,54,255187708560089600),(0,51,54,235506957183737600),(2,0,0,7536165667036576),(2,1,0,56897112959629824),(2,2,0,5426609492742656),(2,3,0,39443382453232736),(2,4,0,15272797989979040),(2,5,0,8957964812488096),(2,6,0,21652669166015776),(2,7,0,27337442007739808),(2,8,0,6858016077384192),(2,9,0,847013166235648),(2,10,0,69785202775395840),(2,11,0,25119790735308288),(2,12,0,25694443346169856),(2,13,0,20828348086298624),(1,0,0,315741658874547200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num501: Check ctx501 sq501 p501 ts501:=by decide +kernel
lemma node501(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx501):False:=close w nn cap bad ctx501 sq501 g p501 ts501 num501
private def sq503:List LRow:=[]
private def p503:List PItem:=[⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,353,2,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts503:List QTerm:=[(0,2,20,5386888787058269624328174400),(0,12,20,11234359327215460886556105600),(0,17,20,14164917737435975064059180),(0,13,22,20740351383580676648594720),(0,21,27,119390394822798628559360),(0,22,38,56910304787984573869249280),(0,22,41,97409889239677032061442720),(0,20,43,7977890568174846211467840),(0,20,44,12936902191695709734543520),(0,9,47,15117089926908019961418150),(0,7,48,92621899653210223492098435),(0,8,48,10441852201330312768278867200),(0,13,48,6653577958236555474807485),(0,46,48,29282647379551350970747200),(0,3,49,111453426310244093791486680),(0,7,49,107878518084615425120095955),(0,11,49,159033820726480819646775685),(0,13,49,232079805060984979873629370),(0,8,50,4680066119692881132141110400),(0,50,50,1059562427515061448713501200),(0,17,51,24731446345054180078269555),(0,19,51,126653135522447917110543165),(0,29,51,20132477847128815105099280),(0,35,51,39589577004295401719700160),(0,48,51,431355961360430294686478800),(0,7,52,16306088698881789138877040),(0,8,52,11732740330322479769780853600),(0,18,52,2092420282525017536089548000),(0,38,52,15733749804303859931361760),(0,40,52,15710425915642359208142960),(0,13,53,63083368465698166524034070),(0,33,53,33997283562313758228283200),(0,40,54,10012816370945548762775360),(0,54,54,2839212658750591530855624800),(0,11,55,22407339834374374442727590),(0,14,55,5138356190394331225830653600),(0,16,55,4261943448355490642740808000),(0,18,55,4083937263441679883913574400),(0,32,55,22193722830932058872175840),(2,0,0,119399236958881929981886496),(2,1,0,3264505452542248804878304),(2,2,0,118498354729344571223836224),(2,3,0,412570227863818331676100032),(2,4,0,490746663914513409341859584),(2,5,0,283515042139795144095405120),(2,6,0,404173035521254633996019584),(2,7,0,507398648279320338944509312),(2,8,0,164241206688713028491923264),(2,9,0,375010966294513380739416672),(2,10,0,70077196258762937613785984),(2,11,0,168495031961256241932073504),(2,12,0,509494182480041743177452640),(2,13,0,299401925550584916279266720),(2,14,0,184554113767333367429682080)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num503: Check ctx503 sq503 p503 ts503:=by decide +kernel
lemma node503(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx503):False:=close w nn cap bad ctx503 sq503 g p503 ts503 num503
private def sq505:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p505:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(55,1)]⟩,⟨⟨0,1,358,0,0,0⟩,1,[(56,1)]⟩]
private def ts505:List QTerm:=[(0,22,29,37206186533697238670750560),(0,21,33,1013591384608976016110400),(0,22,41,68762090843333055047654880),(0,22,45,20492095785187403875750560),(0,0,47,4008139413010864727768510400),(0,46,47,34153689055428174968497920),(0,47,47,1481899564428954433652773200),(0,0,48,2113720536455468425499184000),(0,8,48,11629429820794502650710427200),(0,44,48,31822611530188434309716400),(0,13,49,9796855334054118035745360),(0,16,49,6454727297884819497711237600),(0,27,50,25050044002493258408599200),(0,35,50,10757571801911883115406880),(0,50,50,649360988772296429688585600),(0,19,51,7514683273745758555800480),(0,27,51,10573380265654141915633360),(0,35,51,33698177866865136630582000),(0,48,51,232220502113568284853924000),(0,7,52,32568756967089611986377840),(0,8,52,9326508606730375909204077600),(0,14,52,542369299353740599560756000),(0,24,52,8439904744604348942142000),(0,7,53,1036499090353475167126080),(0,33,53,18230378653998567911706720),(0,34,53,3999983294939121188921520),(0,40,53,22523275914271260133405920),(0,49,53,560723074016033760019534800),(0,54,54,648469657630014848383376400),(0,17,55,51605484645785883131932800),(0,22,55,13457778731939353693748754400),(0,55,55,816659953156181327965831200),(0,1,56,134599738971420943708384245),(0,6,56,1481361231860195217870655200),(0,19,56,29070518947833480862115355),(0,47,56,2418958482620017599657087600),(0,49,56,4094764153838429681845045200),(0,50,56,1676280527054382039280642800),(2,0,0,426213974927543339209929120),(2,1,0,130739017039180248736556896),(2,2,0,204134416016308317481886528),(2,3,0,12163783892307094799682624),(2,4,0,52985226084407071533754656),(2,5,0,168373841075026233441391584),(2,6,0,471071820848826040011491904),(2,7,0,628725417677791880583689280),(2,8,0,320256138627511061517579584),(2,9,0,479048390405349527186662336),(2,10,0,306508822869754572078173280),(2,11,0,253454342600400085920358656),(2,12,0,103826451712184902245756960),(2,13,0,173785617817542413427929184),(2,14,0,155366544128513735764801248),(2,15,0,109868839441656419581565760),(1,0,0,13392211950137152380551332800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num505: Check ctx505 sq505 p505 ts505:=by decide +kernel
lemma node505(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx505):False:=close w nn cap bad ctx505 sq505 g p505 ts505 num505
private def sq506:List LRow:=[getrow #[0,0,1,(-1),0,0,0,0,0,0]]
private def p506:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,325,1,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,263,6,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(55,1)]⟩,⟨⟨1,0,139,2,0,143⟩,1,[(55,1)]⟩,⟨⟨1,1,326,5,0,358⟩,1,[(56,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts506:List QTerm:=[(0,21,23,3927030388616356160),(0,22,35,398179083471556000),(0,22,41,7231254522963102240),(0,22,45,10841596697962734240),(0,0,47,83982500802661330400),(0,5,47,5506971781801852400),(0,8,48,1153905555335724328800),(0,19,48,7394051194348944560),(0,47,48,98908574859982005600),(0,7,49,4835456361269818570),(0,11,49,15036726121580066750),(0,13,49,13234903773887410120),(0,8,50,203273804626096520800),(0,10,50,477164613486300546400),(0,50,50,440557828547228068800),(0,17,51,9025450703479203735),(0,19,51,5029771591170944265),(0,48,51,76008916690350523200),(0,7,52,4743750182165512880),(0,8,52,458790908650710120800),(0,14,52,996124444336671547200),(0,24,52,1242169877274461440),(0,7,53,945943305096852115),(0,13,53,4432524700646742685),(0,28,54,4694277654462354720),(0,47,54,314257771150898442400),(0,17,55,3419099537716195200),(0,22,55,767584828235915200000),(0,55,55,229551185001433267200),(0,3,56,3195538833820055055),(0,5,56,79502970352408900),(0,7,56,16372826827919363540),(0,9,56,12515519516246142900),(0,11,56,9847196604471752130),(0,13,56,4869357171797972115),(2,0,0,32190538183494043296),(2,1,0,2883778625758640352),(2,2,0,62843320320498591744),(2,3,0,807612104810228480),(2,4,0,1243617471367204448),(2,5,0,40758864417397768864),(2,6,0,457911119540255200),(2,7,0,2644269166895451520),(2,8,0,68172692611837528896),(2,9,0,55792213062403970560),(2,10,0,26039740888021013056),(2,11,0,63612784367917398688),(2,12,0,16158041744326223648),(2,13,0,52461561479184379072),(2,14,0,29549135085442724416),(2,15,0,45238123975554091232),(2,16,0,41698186931514236224),(2,17,0,19265322487572643744),(1,0,0,1646403316402964169600)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num506: Check ctx506 sq506 p506 ts506:=by decide +kernel
lemma node506(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx506):False:=close w nn cap bad ctx506 sq506 g p506 ts506 num506
lemma node504(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx504):False:=by
 rcases guardSplit w ctx504 g 358 with h|h
 · exact node505 w nn cap bad h
 · exact node506 w nn cap bad h
lemma node502(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx502):False:=by
 rcases guardSplit w ctx502 g 143 with h|h
 · exact node503 w nn cap bad h
 · exact node504 w nn cap bad h
lemma node500(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx500):False:=by
 rcases guardSplit w ctx500 g 327 with h|h
 · exact node501 w nn cap bad h
 · exact node502 w nn cap bad h
private def sq507:List LRow:=[getrow #[1516,(-940),(-940),1641,(-940),1641,(-940),1516,(-1277),(-1277)]]
private def p507:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,15,4,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,89,9,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,561,6,0,625⟩,1,[(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts507:List QTerm:=[(0,0,22,1374153624290058869232000),(0,9,22,5430543453007069465920),(0,20,22,362485425049073000803200),(0,21,27,3045194201322411060800),(0,22,35,27061526017718101120),(0,22,38,266540299721529045120),(0,20,43,583532142003661132800),(0,22,45,1266484574516577249600),(0,20,47,120082239340149642966400),(0,0,48,574096799900399638068800),(0,14,48,346251028618826317066400),(0,38,48,2245152437993544540480),(0,44,48,4484974267759831644320),(0,46,48,474156461924626367600),(0,3,49,34825069825650466555),(0,7,49,5265406643501263743910),(0,9,49,6241379584785062063540),(0,11,49,10474754035831783839340),(0,13,49,7623215256968663430655),(0,50,50,56126208899418155300000),(0,1,51,360513939108176922600),(0,19,51,1683216948718982136600),(0,47,51,320735234256564028500400),(0,49,51,153574685084016198296400),(0,7,52,2155478298250394318850),(0,8,52,207694966129327883649600),(0,11,52,1901879483697214264835),(0,13,52,1747613651706942800715),(0,14,52,517624812740514422371200),(0,16,52,247331256887435204439200),(0,51,52,94768199349743733103200),(0,6,53,239461989286242485448000),(0,12,53,25588459314690185353600),(0,20,53,255273286350386403792000),(0,36,53,2439183628104730920000),(0,47,53,85764982947851330923200),(0,50,53,21352441610152757961600),(2,0,0,8935850490021546307008),(2,1,0,1756014669897684592960),(2,2,0,17222319337601098713792),(2,3,0,14278578742994128669408),(2,4,0,13575288798021163218272),(2,5,0,13958743483168547099840),(2,6,0,11842059735108510108576),(2,7,0,15055877608140889212288),(2,8,0,170681375733299417024),(2,9,0,14605588097091693658912),(2,10,0,13258504912764153740480),(2,11,0,9066179479708150269504),(2,12,0,22454024310259281048960),(2,13,0,11959643251821577616256),(2,14,0,8275763712305917057856),(2,15,0,17185943719821821684864),(1,0,0,71893656542736000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num507: Check ctx507 sq507 p507 ts507:=by decide +kernel
lemma node507(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx507):False:=close w nn cap bad ctx507 sq507 g p507 ts507 num507
lemma node499(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx499):False:=by
 rcases guardSplit w ctx499 g 625 with h|h
 · exact node500 w nn cap bad h
 · exact node507 w nn cap bad h
private def sq510:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p510:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(52,1)]⟩,⟨⟨1,2,113,3,0,121⟩,1,[(22,2),(48,2),(49,1),(50,1),(54,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(20,2),(50,1),(52,1),(53,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(50,1),(52,1),(54,1)]⟩,⟨⟨1,2,537,5,0,569⟩,1,[(50,1),(52,1),(54,1)]⟩]
private def ts510:List QTerm:=[(0,17,20,20942733846765440),(0,20,20,8953534338344974400),(0,9,22,115229396496485600),(0,14,22,44110539398060881600),(0,21,23,77740211141570880),(0,21,24,34231009454187840),(0,22,38,80392298874193440),(0,22,45,169792145359417760),(0,9,47,105664240986734340),(0,13,47,112344348653413580),(0,0,48,28100402922604449600),(0,44,48,167014588755978640),(0,48,48,1406154674795436800),(0,3,49,307131627506145065),(0,7,49,268917715355495300),(0,9,49,27530888534020405),(0,11,49,510786100562623135),(0,13,49,106052552317946575),(0,8,50,31412848605501526400),(0,50,50,5393327221001477600),(0,17,51,126521725830558080),(0,22,51,25202463931694648000),(0,47,51,19626082673090019200),(0,48,51,25510959721959344800),(0,49,51,3513307504423527200),(0,6,52,16139144199061583200),(0,47,52,2169799154781124000),(0,33,53,25809094429744800),(0,52,53,5906301108021706000),(0,3,54,32017888010260000),(0,6,54,17688367055653950400),(0,14,54,10311359907715585600),(0,51,54,10538158211666222400),(0,53,54,6124385922799787200),(2,0,0,873664139766823712),(2,1,0,853549435839704192),(2,2,0,142344808942097280),(2,3,0,543958551663753152),(2,4,0,431466177680118208),(2,5,0,426342910620345184),(2,6,0,610536864447017696),(2,7,0,125038245501429632),(2,8,0,1402363573341456032),(2,9,0,119716637531588928),(2,10,0,1304174243017516416),(2,11,0,1038887442600191008),(2,12,0,58966963761282944),(2,13,0,479872940440017248),(2,14,0,54239856553017824),(2,15,0,352743385353360448),(2,16,0,87812710762459200),(2,17,0,288675949375863776),(2,18,0,258168562823872320),(1,0,0,12193171937371704000)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num510: Check ctx510 sq510 p510 ts510:=by decide +kernel
lemma node510(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx510):False:=close w nn cap bad ctx510 sq510 g p510 ts510 num510
private def sq512:List LRow:=[]
private def p512:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,325,5,0,357⟩,1,[(48,1)]⟩,⟨⟨1,1,293,6,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,142,0,0,143⟩,1,[(20,2),(50,1),(52,1),(53,1)]⟩,⟨⟨1,1,291,6,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts512:List QTerm:=[(0,2,20,159337793937331733363200),(0,17,20,1115676299384573304000),(0,9,22,1958862995980868795520),(0,21,23,133906733780126552960),(0,21,24,302830294512716765760),(0,20,25,2580573573697157606720),(0,22,36,134182206219472343680),(0,22,41,2439864752993711492480),(0,22,45,1773194494031286946080),(0,5,47,576610969772621932880),(0,9,47,927467597650117603540),(0,13,47,251571891932463633500),(0,8,48,56932212045187845998400),(0,28,48,535619289744220687040),(0,3,49,3108750783733482683155),(0,5,49,1072552600371462822475),(0,7,49,2074907255479385716800),(0,11,49,3150288421022515435230),(0,13,49,2392668847674037218820),(0,10,50,130205713140378934315200),(0,22,50,86443164991412405687200),(0,27,50,880817985284092949600),(0,50,50,54683720911043036589600),(0,17,51,950192629278023903730),(0,19,51,2286190237675399943310),(0,35,51,312313700728662187520),(0,51,51,36393750045575946180800),(0,48,52,3965303330207615805600),(0,52,52,10419135659146430568000),(0,22,53,102406558595751217934400),(0,26,53,409599469809505662400),(0,26,54,195394089984447170880),(0,30,54,783989837900598412320),(0,5,55,530602583044905047200),(0,13,55,416014836233417956480),(0,16,55,184669263529172201065600),(0,22,55,30350609074298423461600),(0,33,55,630928635603158353760),(2,0,0,9470971179187408631488),(2,1,0,2867216480038530298176),(2,2,0,6330537837547557786176),(2,3,0,2136353720620474037504),(2,4,0,7756701339672241683008),(2,5,0,317224266416609264448),(2,6,0,11068914361042549344128),(2,7,0,19713521511898745421568),(2,8,0,2692596012851682472832),(2,9,0,5208228525615157372608),(2,10,0,3570164158030634572800),(2,11,0,3570164158030634572800),(2,12,0,2695435684764883766080),(2,13,0,8581286107495829989760),(2,14,0,3095205358395632805824)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num512: Check ctx512 sq512 p512 ts512:=by decide +kernel
lemma node512(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx512):False:=close w nn cap bad ctx512 sq512 g p512 ts512 num512
private def sq513:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[0,0,1,(-1),0,0,0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p513:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,23,3,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,156,1,0,158⟩,1,[(49,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,154,0,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,139,4,0,155⟩,1,[(51,1)]⟩,⟨⟨0,2,625,3,0,0⟩,1,[(53,1)]⟩,⟨⟨1,1,326,0,0,327⟩,1,[(54,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(54,1)]⟩,⟨⟨1,0,23,7,0,151⟩,1,[(55,1)]⟩,⟨⟨1,0,15,7,0,143⟩,1,[(20,2),(50,1),(52,1),(53,1)]⟩]
private def ts513:List QTerm:=[(0,17,20,3420700416000),(0,3,22,749050169280),(0,13,22,2057904598080),(0,20,22,1193221439539200),(0,22,38,2115581137920),(0,9,47,941133441120),(0,13,47,1612919141280),(0,20,47,209326824806400),(0,0,48,101453621222150),(0,8,48,93256164914950),(0,13,48,535624990240),(0,27,48,1264936661155),(0,3,49,5277766709440),(0,7,49,4874193487840),(0,11,49,1308292655040),(0,13,49,6756819966880),(0,0,50,6259061350400),(0,8,50,440364787763200),(0,47,50,104313730201600),(0,50,50,5694632332800),(0,47,51,160132635968000),(0,48,51,99301845145600),(0,50,51,70363748800000),(0,51,51,11053462374400),(0,29,52,2203086118400),(0,30,52,462732441600),(0,48,52,37251069491200),(0,22,53,596610719769600),(0,15,54,1710350208000),(0,1,55,122446725120),(0,22,55,57005483673600),(0,25,55,72702743040),(0,48,55,437949202611325),(0,49,55,82858633254400),(0,53,55,168992620876800),(2,0,0,15446933435392),(2,1,0,7856726531072),(2,2,0,1728850159616),(2,3,0,4640526161920),(2,4,0,6863656083456),(2,5,0,455570586624),(2,6,0,17927546465280),(2,7,0,22707191669760),(2,8,0,2218158812160),(2,9,0,13519409670144),(2,10,0,13519409670144),(2,11,0,4357448856576),(2,12,0,5199464632320),(2,13,0,20055074190336),(1,0,0,128658416947200),(1,1,0,703597525862400),(1,2,0,171399996876800)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num513: Check ctx513 sq513 p513 ts513:=by decide +kernel
lemma node513(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx513):False:=close w nn cap bad ctx513 sq513 g p513 ts513 num513
lemma node511(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx511):False:=by
 rcases guardSplit w ctx511 g 151 with h|h
 · exact node512 w nn cap bad h
 · exact node513 w nn cap bad h
lemma node509(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx509):False:=by
 rcases guardSplit w ctx509 g 327 with h|h
 · exact node510 w nn cap bad h
 · exact node511 w nn cap bad h
private def sq515:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0],getrow #[0,1,0,0,(-1),0,0,0,0,0],getrow #[0,0,0,0,0,0,0,1,0,(-1)]]
private def p515:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,154,2,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,153,1,0,155⟩,1,[(51,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(52,1)]⟩,⟨⟨1,2,624,0,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,1,71,8,0,327⟩,1,[(50,1),(52,1),(54,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts515:List QTerm:=[(0,17,20,964383676465551330),(0,19,20,8154486554932990),(0,20,20,25722122470655982400),(0,9,22,350148327572534720),(0,20,25,92073993645658240),(0,22,35,882075854711858560),(0,22,37,698286668227663840),(0,22,38,999816070034141280),(0,22,41,261287160582742240),(0,22,45,1290670966695096320),(0,0,48,170309626133564971200),(0,3,48,65268881254787155),(0,7,48,292375767532827740),(0,13,48,242253468543493585),(0,44,48,418111858992277760),(0,48,48,1372096746239181200),(0,3,49,1706699222693322860),(0,7,49,840411963868866135),(0,9,49,421646540750072465),(0,11,49,2458751517379169920),(0,13,49,1871044048197197020),(0,8,50,80437673541934893600),(0,47,50,24151462586474200400),(0,17,51,116757238452540400),(0,22,51,84108898250972620800),(0,48,51,160902811243778846400),(0,49,51,134220243433495045600),(0,50,51,71594135492858810000),(0,47,52,26364515130281895200),(0,4,53,55032499213418942400),(0,6,53,7726144529112014400),(0,36,53,378114350852524400),(0,26,54,61752485207100720),(0,30,54,584783137581238640),(0,34,54,19204915097045440),(0,40,54,209907278950000800),(2,0,0,7211551049505309472),(2,1,0,1464288884359134656),(2,2,0,2492628814347543520),(2,3,0,1750664770262167872),(2,4,0,529006546604045184),(2,5,0,1595295320020006080),(2,6,0,3307947184514548032),(2,7,0,3466123586470803264),(2,8,0,1555815152443221664),(2,9,0,3924737293418884064),(2,10,0,5427555988442417536),(2,11,0,797750152477993376),(2,12,0,2254222277037987968),(2,13,0,5890434916740789600),(2,14,0,4283622580808111040),(2,15,0,2010277121529451872),(1,0,0,27435601394017713600),(1,1,0,15452289058224028800),(1,2,0,20961940345245534400)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num515: Check ctx515 sq515 p515 ts515:=by decide +kernel
lemma node515(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx515):False:=close w nn cap bad ctx515 sq515 g p515 ts515 num515
private def sq516:List LRow:=[getrow #[1,0,0,0,0,0,0,0,(-1),0]]
private def p516:List PItem:=[⟨⟨1,0,29,1,0,31⟩,1,[(47,1)]⟩,⟨⟨1,0,27,2,0,31⟩,1,[(47,1)]⟩,⟨⟨1,1,356,0,0,357⟩,1,[(48,1)]⟩,⟨⟨1,0,142,4,0,158⟩,1,[(49,1)]⟩,⟨⟨1,2,600,0,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,593,3,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,585,4,0,601⟩,1,[(50,1)]⟩,⟨⟨1,2,537,6,0,601⟩,1,[(50,1)]⟩,⟨⟨1,0,27,7,0,155⟩,1,[(51,1)]⟩,⟨⟨1,1,294,0,0,295⟩,1,[(52,1)]⟩,⟨⟨1,1,39,8,0,295⟩,1,[(52,1)]⟩,⟨⟨1,2,609,4,0,625⟩,1,[(53,1)]⟩,⟨⟨1,2,568,0,0,569⟩,1,[(54,1)]⟩,⟨⟨1,1,354,0,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,353,1,0,355⟩,1,[(22,2),(48,1)]⟩,⟨⟨1,1,323,5,0,355⟩,1,[(22,2),(48,1)]⟩]
private def ts516:List QTerm:=[(0,17,20,1825641782490567680),(0,20,20,457061734196275280800),(0,9,22,16799323234309586400),(0,14,22,1406969574832847174400),(0,22,25,3178889101549129120),(0,21,33,1787742260252413440),(0,22,38,9724642751890418400),(0,22,45,5942170189485181280),(0,11,47,2341012783491822640),(0,0,48,1107875545455343637600),(0,7,48,6150538151860677680),(0,44,48,3403629981940526240),(0,3,49,11763139588326312895),(0,7,49,14500192316745259755),(0,9,49,4307843561330207165),(0,11,49,19360972085799065345),(0,13,49,9619341423312071400),(0,8,50,986681117893193642400),(0,47,50,116813570939835346400),(0,50,50,15497773200751117000),(0,17,51,683763766281175255),(0,19,51,4297939319521611305),(0,22,51,897836720149485133600),(0,47,51,249942548340093748000),(0,48,51,1199831184796652400000),(0,49,51,678444978044977340000),(0,50,51,65392219969843484800),(0,47,52,137565233306852386800),(0,48,52,146373353321996360800),(0,52,52,99911726852290586600),(0,3,54,236999887867929600),(0,6,54,631201504033092463200),(0,8,54,202118891747702701600),(0,51,54,696945355399229715200),(0,54,54,86618404530279963600),(2,0,0,74207614963230673536),(2,1,0,8976582928574336960),(2,2,0,4430101177393662080),(2,3,0,5233661763916045504),(2,4,0,20942628270003045152),(2,5,0,16162232366665733376),(2,6,0,2362384079058967168),(2,7,0,42927091810344181344),(2,8,0,65231032034656336576),(2,9,0,29284097838698872160),(2,10,0,50884490663910151424),(2,11,0,36349621974584495264),(2,12,0,17163304491415590464),(2,13,0,11339706329824369984),(2,14,0,8840335144795634976),(2,15,0,12387268579244761632),(1,0,0,721843061213338799200)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma num516: Check ctx516 sq516 p516 ts516:=by decide +kernel
lemma node516(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx516):False:=close w nn cap bad ctx516 sq516 g p516 ts516 num516
lemma node514(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx514):False:=by
 rcases guardSplit w ctx514 g 569 with h|h
 · exact node515 w nn cap bad h
 · exact node516 w nn cap bad h
lemma node508(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx508):False:=by
 rcases guardSplit w ctx508 g 625 with h|h
 · exact node509 w nn cap bad h
 · exact node514 w nn cap bad h
lemma node498(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx498):False:=by
 rcases guardSplit w ctx498 g 295 with h|h
 · exact node499 w nn cap bad h
 · exact node508 w nn cap bad h
end ThreeMatchLedger37
namespace ThreeMatchLedger37
open H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37 ThreeMatchRows37 ThreeMatchPacked37
lemma node471(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx471):False:=by
 rcases guardSplit w ctx471 g 295 with h|h
 · exact node472 w nn cap bad h
 · exact node477 w nn cap bad h
lemma node469(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx469):False:=by
 rcases guardSplit w ctx469 g 155 with h|h
 · exact node470 w nn cap bad h
 · exact node471 w nn cap bad h
lemma node459(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx459):False:=by
 rcases guardSplit w ctx459 g 151 with h|h
 · exact node460 w nn cap bad h
 · exact node469 w nn cap bad h
lemma node496(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx496):False:=by
 rcases guardSplit w ctx496 g 155 with h|h
 · exact node497 w nn cap bad h
 · exact node498 w nn cap bad h
lemma node458(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx458):False:=by
 rcases guardSplit w ctx458 g 601 with h|h
 · exact node459 w nn cap bad h
 · exact node496 w nn cap bad h
lemma node442(w:Wt 10)(nn:∀j,0≤ w j)(cap:Cap w)(bad:¬Goal w)(g:good w ctx442):False:=by
 rcases guardSplit w ctx442 g 158 with h|h
 · exact node443 w nn cap bad h
 · exact node458 w nn cap bad h
end ThreeMatchLedger37

end OMA.R_Erdos128_erdos_128_R36_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R36_H1_R1.H4 :=by
 intro w nn cap bad g
 exact OMA.R_Erdos128_erdos_128_R36_H1_R1_H4.ThreeMatchLedger37.node442 w nn cap bad g
