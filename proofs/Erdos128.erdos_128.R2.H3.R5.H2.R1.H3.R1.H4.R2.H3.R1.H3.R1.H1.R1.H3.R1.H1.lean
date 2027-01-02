import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib
/-
Exact 130-cell subregion of the mask10400 chart from @damred,
all integer coefficients and finite half-mass capacity tests explicitly
replayed; inherited strict profile and original chart queries only.
This is one spectral template chamber, not the unrestricted problem.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1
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
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
private structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
private def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
private def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0< p.m)(hs:∀p∈l,t< F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil => exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t< p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil => simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=> mp x (List.mem_cons_of_mem _ mem)) (fun x mem=> hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0< p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2< qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=> qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment

namespace H14Packet
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment
private abbrev Desc:=ℤ×ℕ×ℤ×ℕ
private abbrev Rows:=Array Desc
private def bits(m:ℕ)(i:Fin 14):ℤ:=if m.testBit i.val then 1 else 0
private def sites(m:ℕ):Finset (Fin 14):=univ.filter fun i=> m.testBit i.val
private def vec(d:Desc):Vec 14:=fun i=> d.1*bits d.2.1 i+d.2.2.1*bits d.2.2.2 i
private def flip(d:Desc):Desc:=(-d.1,d.2.1,-d.2.2.1,d.2.2.2)
private def row(L:Rows)(k:ℕ):Vec 14:=vec (L[k]?.getD (0,0,0,0))
private def Zone(L:Rows)(w:Wt 14):Prop:=∀d∈L,0≤ lval (vec d) w
theorem rowPos {L:Rows}{w:Wt 14}(h:Zone L w)(k:ℕ):0≤ lval (row L k) w:=by
 cases a:L[k]? with
 | none=> simp [row,a,lval,vec]
 | some d=> simpa [row,a] using h d (Array.mem_of_getElem? a)
theorem flipVal(d:Desc)(w:Wt 14):lval (vec (flip d)) w= -lval (vec d) w:=by
 unfold lval;rw[←sum_neg_distrib];apply sum_congr rfl;intro i _
 simp only[vec,flip,Int.cast_add,Int.cast_mul,Int.cast_neg];ring
theorem zonePush {L:Rows}{w:Wt 14}(h:Zone L w)(d:Desc)(ok:0≤ lval (vec d) w):Zone (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
private def graph :Mat 14:=fun i j=> if i.val=j.val then 0 else
 let v:=max i.val j.val; if Nat.testBit 468884201944595128743211008 (v*(v-1)/2+min i.val j.val) then 1 else 0
private structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:ℕ
 D:ℕ
 hi:ℕ
 E:ℕ
private def asP(e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩

private abbrev Mult:=ℕ×ℕ×ℕ
private structure Data where
 entries:List Choice
 mult:List Mult
private def combination(L:Rows)(mult:List Mult):Mat 14:=qsum mult (fun t i j=>(2*(t.2.2:ℤ))*sym (row L t.1) (row L t.2.1) i j)
private def capOK(L:Rows)(e:Choice):Prop:=e.k∉(asP e).s ∧ 0< e.m ∧ 0< e.D ∧ 0< e.E ∧
 (∀i,2*((e.D:ℤ)*indicator (asP e).s i+row L e.lo i)≤ e.D) ∧
 (∀i,2*((e.E:ℤ)*indicator (insert e.k (asP e).s)ᶜ i+row L e.hi i)≤ e.E)
private instance (L:Rows)(e:Choice):Decidable (capOK L e):=by unfold capOK;infer_instance
theorem symmetric:∀i j,graph i j=graph j i:=by decide +kernel
theorem noLoops:∀i,graph i i=0:=by decide +kernel
theorem capsBoth (L:Rows)(w:Wt 14)(hw:∀i,0≤ w i)(zone:∀j,0≤ lval (row L j) w)(e:Choice)(h:capOK L e):feasible w (asP e):=by
 obtain ⟨out,_,dl,dh,gl,gh⟩:=h
 have a:=capProof e.D dl (indicator (asP e).s) (row L e.lo) w hw (zone _) gl
 have b:=capProof e.E dh (indicator (insert e.k (asP e).s)ᶜ) (row L e.hi) w hw (zone _) gh
 have poles(i:Fin 14):((indicator (asP e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (asP e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(asP e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (asP e).s) w+lval (indicator (insert e.k (asP e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (asP e).s) w+w e.k);linarith only[b,sumPoles]⟩

private def Valid(L:Rows)(d:Data):Prop:=
 d.entries.all (fun e=> decide (capOK L e))=true ∧ 0< d.entries.length ∧
 ∀i j,25*folded graph (d.entries.map asP) (combination L d.mult) i j≤
  (2*(((d.entries.map asP).map Pivot.m).sum:ℤ))*normMat 14 i j
private instance (L:Rows)(d:Data):Decidable (Valid L d):=by unfold Valid;infer_instance
private def Conclusion(w:Wt 14):Prop:= ∃x:Wt 14,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval graph x≤(totalW w)^2
theorem dataSound(L:Rows)(d:Data)(v:Valid L d)(w:Wt 14)(hw:∀i,0≤ w i)(zone:Zone L w):Conclusion w:=by
 obtain ⟨capData,ne,concreteMatrix⟩:=v
 have rpos:=rowPos zone
 have good(e:Choice)(mem:e∈d.entries):capOK L e:=of_decide_eq_true ((List.all_eq_true.mp capData) e mem)
 have ok(p:Pivot 14)(mem:p∈d.entries.map asP):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact capsBoth L w hw rpos e (good e he)
 have mp(p:Pivot 14)(mem:p∈d.entries.map asP):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (good e he).2.1
 have pos:0≤ qval (combination L d.mult) w:=by
   unfold combination;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale,valSym];exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (rpos t.1)) (rpos t.2.1))
 have nn:d.entries.map asP≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok pos nn mp concreteMatrix
private inductive Tree where
 | leaf(d:Data)
 | cut(s:Desc)(left right:Tree)
private def Check(L:Rows):Tree→ Bool
 | .leaf d=> decide (Valid L d)
 | .cut s l r=> Check (L.push s) l && Check (L.push (flip s)) r
theorem treeSound(t:Tree)(L:Rows)(test:Check L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Zone L w):Conclusion w:=by
 induction t generalizing L with
 | leaf d=> exact dataSound L d (of_decide_eq_true test) w hw hz
 | cut s l r il ir=>
   obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0≤ lval (vec s) w
   · exact il _ pl (zonePush hz s h)
   · exact ir _ pr (zonePush hz (flip s) (by rw[flipVal];linarith))
end H14Packet

/- An exact packed-coefficient comparison for the sparse-half quadratic matrices.
A bounded signed coefficient occupies a single digit after adding a common positive offset. -/
namespace H14Pack
private def pack (b:ℤ):List ℤ→ℤ
 | []=>0
 | x::xs=> x+b*pack b xs
private def geo (b:ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>1+b*geo b n
private def digitCheck (k:ℤ):ℕ→ℤ→ Bool
 | 0,_=> true
 | n+1,z=> decide (k≤ z%(2*k)) && digitCheck k n (z/(2*k))
theorem shifted (k:ℤ)(l:List ℤ):
 pack (2*k) l+k*geo (2*k) l.length=pack (2*k) (l.map (fun v=> v+k)):=by
 induction l with
 | nil => simp [pack,geo]
 | cons x t ih =>
   simp only[List.length_cons,geo,List.map_cons,pack]
   rw[←ih];ring
theorem sound (k:ℤ)(h:0< k)(l:List ℤ)(bounds:∀x∈l,-k≤ x ∧ x< k)
 (pass:digitCheck k l.length (pack (2*k) l+k*geo (2*k) l.length)=true):
 ∀x∈l,0≤ x:=by
 rw[shifted] at pass
 induction l with
 | nil => simp
 | cons a t ih =>
   have ha:=bounds a (by simp)
   have az:0≤ a+k:=by omega
   have lt:a+k<2*k:=by omega
   have den:2*k≠0:=by omega
   simp only [List.length_cons,List.map_cons,pack,digitCheck,Bool.and_eq_true,decide_eq_true_eq,
     Int.add_mul_emod_self_left,Int.emod_eq_of_lt az lt,Int.add_mul_ediv_left _ _ den,
     Int.ediv_eq_zero_of_lt az lt,zero_add] at pass
   intro x hx;rcases List.mem_cons.mp hx with hx|hx
   · subst x;omega
   · apply ih (fun v hv=> bounds v (by simp[hv])) pass.2 x hx
theorem packAdd (a b:List ℤ)(len:a.length=b.length)(D:ℤ):
 pack D (List.zipWith (·+·) a b)=pack D a+pack D b:=by
 induction a generalizing b with
 | nil => cases b <;> simp_all [pack]
 | cons h t ih =>
  cases b with
  | nil => simp at len
  | cons k v => simp only[List.length_cons,Nat.succ.injEq]at len;simp only[List.zipWith_cons_cons,pack,ih v len];ring
theorem packScale (c D:ℤ)(a:List ℤ):pack D (a.map (fun x=> c*x))=c*pack D a:=by
 induction a with
 | nil => simp [pack]
 | cons h t ih=> simp only[List.map_cons,pack,ih];ring
end H14Pack

namespace H14Packing
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment
variable {n:ℕ}
private def vecCode (D:ℤ)(v:Vec n):ℤ:=∑i,D^i.val*v i
private def matCode (D:ℤ)(A:Mat n):ℤ:=∑i,∑j,D^(n*i.val+j.val)*A i j
theorem outerCode (D:ℤ)(u v:Vec n):matCode D (out u v)=vecCode (D^n) u*vecCode D v:=by
  unfold matCode vecCode out
  rw[Finset.sum_mul];apply sum_congr rfl;intro i _
  rw[Finset.mul_sum];apply sum_congr rfl;intro j _
  rw[pow_add,pow_mul];ring
theorem matAdd (D:ℤ)(A B:Mat n):matCode D (fun i j=> A i j+B i j)=matCode D A+matCode D B:=by
  simp[matCode,mul_add,sum_add_distrib]
theorem matScale (D c:ℤ)(A:Mat n):matCode D (fun i j=> c*A i j)=c*matCode D A:=by
  unfold matCode;simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem symCode (D:ℤ)(u v:Vec n):matCode D (sym u v)=vecCode (D^n) u*vecCode D v+vecCode (D^n) v*vecCode D u:=by
  have eq:sym u v=fun i j=> out u v i j+out v u i j:=by funext i j;simp [sym,out,mul_comm]
  rw[eq,matAdd,outerCode,outerCode]
theorem sumCode {K:Type}(D:ℤ)(l:List K)(g:K→ Mat n):
    matCode D (qsum l g)=(l.map fun k=> matCode D (g k)).sum:=by
  induction l with
  | nil=> simp [qsum,matCode]
  | cons k t ih=>
    have h:qsum (k::t) g=fun i j=> g k i j+qsum t g i j:=by rfl
    rw[h,matAdd,ih];rfl
end H14Packing

namespace H14Packing
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Pack
theorem packAppend (D:ℤ)(l r:List ℤ):pack D (l++r)=pack D l+D^l.length*pack D r:=by
 induction l with
 | nil=> simp [pack]
 | cons x t ih=> simp only[List.cons_append,pack,List.length_cons,pow_succ,ih];ring
theorem packFn {n:ℕ}(D:ℤ)(v:Vec n):pack D (List.ofFn v)=vecCode D v:=by
 induction n with
 | zero=> simp [pack,vecCode]
 | succ n ih=>
   rw[List.ofFn_succ,pack,ih];unfold vecCode
   rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_sum]
   congr 1;apply sum_congr rfl;intro i _;ring
theorem packRows {m n:ℕ}(D:ℤ)(v:Fin m→ Fin n→ℤ):
 pack D (List.ofFn (fun i=> List.ofFn (v i))).flatten=vecCode (D^n) (fun i=> vecCode D (v i)):=by
 induction m with
 | zero=> simp [pack,vecCode]
 | succ m ih=>
   rw[List.ofFn_succ,List.flatten_cons,packAppend,packFn,List.length_ofFn,ih]
   unfold vecCode;rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_sum]
   congr 1;apply sum_congr rfl;intro i _;ring
theorem packMatrix {n:ℕ}(D:ℤ)(A:Mat n):
 pack D (List.ofFn (fun i=> List.ofFn (A i))).flatten=matCode D A:=by
 rw[packRows];unfold vecCode matCode;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;rw[pow_add,pow_mul];ring
theorem matrixSound {n:ℕ}(K:ℤ)(kp:0< K)(A:Mat n)(bnd:∀i j,-K≤ A i j ∧ A i j< K)
 (pass:digitCheck K (n*n) (matCode (2*K) A+K*geo (2*K) (n*n))=true):∀i j,0≤ A i j:=by
 let L:List ℤ:=(List.ofFn (fun i=> List.ofFn (A i))).flatten
 have mem(i j:Fin n):A i j∈L:=by
   exact List.mem_flatten.mpr ⟨List.ofFn (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
 have inv(z:ℤ)(h:z∈L):∃i j,z=A i j:=by
   obtain ⟨l,hl,hz⟩:=List.mem_flatten.mp h
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hz
   exact ⟨i,j,rfl⟩
 have len:L.length=n*n:=by simp[L,List.length_flatten,Function.comp_def,List.ofFn_const]
 have ok:=sound K kp L (fun z hz=> by obtain ⟨i,j,rfl⟩:=inv z hz;exact bnd i j) (by rwa[len,show pack (2*K) L=matCode (2*K) A by exact packMatrix ..])
 exact fun i j=> ok _ (mem i j)
end H14Packing

namespace H14Fast
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packing
private def rowsOK(L:Rows):Bool:=L.all fun d=> decide (|d.1|+|d.2.2.1|≤64)
theorem boundRow(L:Rows)(h:rowsOK L=true)(k:ℕ)(i:Fin 14):|row L k i|≤64:=by
 cases a:L[k]? with
 | none=> simp [row,a,vec]
 | some d=>
   have hd:|d.1|+|d.2.2.1|≤64:=of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h d (Array.mem_of_getElem? a))
   change |vec (L[k]?.getD _) i|≤64
   rw[a];simp only[Option.getD_some,vec]
   calc
    _ ≤ |d.1 * bits d.2.1 i|+|d.2.2.1 * bits d.2.2.2 i|:=abs_add_le .. 
    _ ≤ |d.1|+|d.2.2.1|:=by
      unfold bits;split <;> split <;> simp
      positivity
    _ ≤ _:=hd
theorem boundSym(L:Rows)(h:rowsOK L=true)(u v:ℕ)(i j:Fin 14):|sym (row L u) (row L v) i j|≤8192:=by
 have b (x y:ℕ)(i j:Fin 14):|row L x i * row L y j|≤4096:=by
   rw[abs_mul]
   exact (mul_le_mul (boundRow L h x i) (boundRow L h y j) (abs_nonneg _) (by norm_num : (0:ℤ)≤64))
 unfold sym
 exact le_trans (abs_add_le ..) (add_le_add (b u v i j) (b u v j i))
theorem graph01:∀i j,graph i j=0 ∨ graph i j=1:=by decide +kernel
theorem boundCand(p:Pivot 14)(i j:Fin 14):|cand graph p.k p.s i j|≤8:=by
 by_cases bi:i∈p.s <;> by_cases bj:j∈p.s <;>
 rcases graph01 i j with gij|gij <;> rcases graph01 p.k i with gki|gki <;> rcases graph01 p.k j with gkj|gkj <;>
 simp only[cand,masked,sym,indicator,nbrMask,bi,bj,gij,gki,gkj,if_true,if_false,and_true,and_false] <;> norm_num
theorem sumBound {X:Type}(l:List X)(w:X→ℕ)(g:X→ℤ)(c:ℤ)(hh:∀z∈l,|g z|≤ c*(w z:ℤ)):
 |(l.map g).sum|≤ c*((l.map w).sum:ℤ):=by
 induction l with
 | nil=> simp
 | cons z l ih=>
   have a:=hh z (List.mem_cons_self ..)
   have b:=ih fun x hx=> hh x (List.mem_cons_of_mem _ hx)
   simp only[List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
   exact le_trans (abs_add_le ..) (add_le_add a b)
private def mass(d:Data):ℕ:=((d.entries.map asP).map Pivot.m).sum
private def num(d:Data):ℕ:=(d.mult.map fun t=> t.2.2).sum
private def residual(L:Rows)(d:Data):Mat 14:=fun i j=>2*(mass d:ℤ)*normMat 14 i j+(-25)*folded graph (d.entries.map asP) (combination L d.mult) i j
private def rad(d:Data):ℤ:=1+202*(mass d:ℤ)+409600*(num d:ℤ)
theorem radPos(d:Data):0< rad d:=by unfold rad;positivity
theorem residualBound(L:Rows)(d:Data)(h:rowsOK L=true)(i j:Fin 14):
 -rad d≤ residual L d i j ∧ residual L d i j< rad d:=by
 have ci(p:Pivot 14)(_ : p∈d.entries.map asP):|(p.m:ℤ)*cand graph p.k p.s i j|≤8*(p.m:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤(p.m:ℤ)),mul_comm 8]
   exact mul_le_mul_of_nonneg_left (boundCand p i j) (by positivity)
 have si(t:Mult)(_ : t∈d.mult):|(2*(t.2.2:ℤ))*sym (row L t.1) (row L t.2.1) i j|≤16384*(t.2.2:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2*(t.2.2:ℤ))]
   calc
    _ ≤ (2*(t.2.2:ℤ))*8192:=mul_le_mul_of_nonneg_left (boundSym L h ..) (by positivity)
    _ = _:=by ring
 have cb:=sumBound (d.entries.map asP) Pivot.m _ 8 ci
 have sb:=sumBound d.mult (fun t=> t.2.2) _ 16384 si
 have fb:|folded graph (d.entries.map asP) (combination L d.mult) i j|≤8*(mass d:ℤ)+16384*(num d:ℤ):=le_trans (abs_add_le ..) (add_le_add cb sb)
 obtain ⟨fl,fu⟩:=abs_le.mp fb
 unfold residual normMat rad
 constructor <;> omega
end H14Fast

namespace H14Fast
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packing _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Pack
private def cross(D:ℤ)(u v:Vec 14):ℤ:=vecCode (D^14) u*vecCode D v+vecCode (D^14) v*vecCode D u
private def candCode(D:ℤ)(p:Pivot 14):ℤ:=2*matCode D (masked graph p.s)+cross D (fun _=>1) (nbrMask graph p.k p.s)+(-2)*cross D (indicator p.s) (nbrMask graph p.k p.s)
theorem candEq(D:ℤ)(p:Pivot 14):matCode D (cand graph p.k p.s)=candCode D p:=by
 unfold cand candCode;rw[matAdd,matAdd,matScale,matScale,symCode,symCode];rfl
private def pivotCode(D:ℤ)(d:Data):ℤ:=((d.entries.map asP).map fun p=>(p.m:ℤ)*candCode D p).sum
private def multiplierCode(D:ℤ)(L:Rows)(d:Data):ℤ:=(d.mult.map fun t=>(2*(t.2.2:ℤ))*cross D (row L t.1) (row L t.2.1)).sum
theorem foldedEq(D:ℤ)(L:Rows)(d:Data):matCode D (folded graph (d.entries.map asP) (combination L d.mult))=pivotCode D d+multiplierCode D L d:=by
 unfold folded combination pivotCode multiplierCode
 rw[matAdd,sumCode,sumCode]
 congr 1
 · congr 1;apply List.map_congr_left;intro p _;rw[matScale,candEq]
 · congr 1;apply List.map_congr_left;intro t _;rw[matScale,symCode];rfl
theorem normCode(D:ℤ):matCode D (normMat 14)=vecCode (D^14) (fun _ : Fin 14=>1)*vecCode D (fun _ : Fin 14=>1):=by
 have eq:normMat 14=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,outerCode]
private def residualCode(D:ℤ)(L:Rows)(d:Data):ℤ:=2*(mass d:ℤ)*(vecCode (D^14) (fun _:Fin 14=>1)*vecCode D (fun _:Fin 14=>1))+(-25)*(pivotCode D d+multiplierCode D L d)
theorem residualEq(D:ℤ)(L:Rows)(d:Data):matCode D (residual L d)=residualCode D L d:=by
 unfold residualCode residual
 rw[matAdd,matScale,matScale,normCode,foldedEq]
private def cheap(L:Rows)(d:Data):Bool:=
 let K:=rad d;let D:=2*K
 digitCheck K 196 (residualCode D L d+K*geo D 196)
theorem cheapSound(L:Rows)(d:Data)(r:rowsOK L=true)(v:cheap L d=true):
 ∀i j,25*folded graph (d.entries.map asP) (combination L d.mult) i j≤
  (2*(((d.entries.map asP).map Pivot.m).sum:ℤ))*normMat 14 i j:=by
 have hr:∀i j,0≤ residual L d i j:=matrixSound (rad d) (radPos d) _ (residualBound L d r) (by rwa[residualEq])
 intro i j
 have b:=hr i j
 unfold residual at b
 change 25*folded graph (d.entries.map asP) (combination L d.mult) i j≤(2*(mass d:ℤ))*normMat 14 i j
 linarith
private def packedValid(L:Rows)(d:Data):Bool:=
 rowsOK L && d.entries.all (fun e=> decide (capOK L e)) && decide (0< d.entries.length) && cheap L d
theorem unpack(L:Rows)(d:Data)(h:packedValid L d=true):Valid L d:=by
 simp only[packedValid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact ⟨h.1.1.2,h.1.2,cheapSound L d h.1.1.1 h.2⟩
private def packedCheck(L:Rows):Tree→ Bool
 | .leaf d=> packedValid L d
 | .cut s l r=> packedCheck (L.push s) l && packedCheck (L.push (flip s)) r
theorem packedImp(t:Tree)(L:Rows)(pass:packedCheck L t=true):Check L t=true:=by
 induction t generalizing L with
 | leaf d=> exact decide_eq_true (unpack _ _ pass)
 | cut s l r il ir=>
   obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp pass
   exact Bool.and_eq_true_iff.mpr ⟨il _ u,ir _ v⟩
end H14Fast

namespace H14Bits
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packing _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Pack _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Fast
private def word(D:ℤ):ℕ→ℕ→ℤ
 | 0,_=>0
 | n+1,s=>(if s.testBit 0 then 1 else 0)+D*word D n (s/2)
private def indicatorMask(m:ℕ){n:ℕ}(i:Fin n):ℤ:=if m.testBit i.val then 1 else 0
theorem wordEq(D:ℤ)(n s:ℕ):vecCode D (indicatorMask (n:=n) s)=word D n s:=by
 induction n generalizing s with
 | zero=> simp[word,vecCode]
 | succ n ih=>
   rw[word,←ih]
   unfold vecCode;rw[Fin.sum_univ_succ];simp only[Fin.val_zero,pow_zero,one_mul,indicatorMask,Fin.val_succ,Nat.testBit_succ]
   rw[mul_sum];congr 1;apply sum_congr rfl;intro i _;rw[pow_succ];ring
theorem addCode{n:ℕ}(D:ℤ)(a b:Vec n):vecCode D (fun i=> a i+b i)=vecCode D a+vecCode D b:=by simp[vecCode,mul_add,sum_add_distrib]
theorem scaleCode{n:ℕ}(D t:ℤ)(a:Vec n):vecCode D (fun i=> t*a i)=t*vecCode D a:=by
 unfold vecCode;rw[mul_sum];apply sum_congr rfl;intro i _;ring
private def descCode(D:ℤ)(d:Desc):ℤ:=d.1*word D 14 d.2.1+d.2.2.1*word D 14 d.2.2.2
theorem descEq(D:ℤ)(d:Desc):vecCode D (vec d)=descCode D d:=by
 unfold vec descCode;rw[addCode,scaleCode,scaleCode,←wordEq,←wordEq];rfl
private abbrev Pair:=ℤ×ℤ
private def rowPair(D:ℤ)(d:Desc):Pair:=(descCode (D^14) d,descCode D d)
private def bank(D:ℤ)(L:Rows):Array Pair:=L.map (rowPair D)
private def bi(d e:Pair):ℤ:=d.1*e.2+e.1*d.2
private def cell(T:Array Pair)(k:ℕ):Pair:=T[k]?.getD (0,0)
theorem cellEq(D:ℤ)(L:Rows)(k:ℕ):cell (bank D L) k=(vecCode (D^14) (row L k),vecCode D (row L k)):=by
 cases a:L[k]? with
 | none=> simp [cell,bank,Array.getElem?_map,a,row,vecCode,vec]
 | some d=> simp [cell,bank,Array.getElem?_map,a,row,rowPair,descEq]
private def cheapProducts(D:ℤ)(L:Rows)(d:Data):ℤ:=
 let T:=bank D L
 (d.mult.map fun t=>(2*(t.2.2:ℤ))*bi (cell T t.1) (cell T t.2.1)).sum
theorem productsEq(D:ℤ)(L:Rows)(d:Data):multiplierCode D L d=cheapProducts D L d:=by
 unfold multiplierCode cheapProducts
 congr 1;apply List.map_congr_left;intro t _;rw[cellEq,cellEq];rfl
private def maskPair(D:ℤ)(s:ℕ):Pair:=(word (D^14) 14 s,word D 14 s)
private def rowMask(k:Fin 14):ℕ:=(#[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]:Array ℕ)[k.val]?.getD 0
theorem adjBits:∀i j,graph i j=bits (rowMask i) j:=by decide +kernel
theorem indExact(s:ℕ):indicator (sites s)=bits s:=by funext i;simp [indicator,sites,bits]
theorem nbrExact(s:ℕ)(i:Fin 14):nbrMask graph i (sites s)=bits (s &&& rowMask i):=by
 funext j;unfold nbrMask;rw[adjBits];simp only[sites,mem_filter,mem_univ,true_and,bits,Nat.testBit_and]
 cases s.testBit j.val <;> simp
theorem maskRows(D:ℤ)(s:ℕ):matCode D (masked graph (sites s))=vecCode (D^14) (fun i=> if s.testBit i.val then word D 14 (s &&& rowMask i) else 0):=by
 rw[←packMatrix,packRows]
 apply congrArg;funext i
 by_cases bi:s.testBit i.val=true
 · have inc:i∈sites s:=by simp[sites,bi]
   have eq:masked graph (sites s) i=nbrMask graph i (sites s):=by funext j;simp [masked,inc,nbrMask]
   rw[eq,nbrExact,if_pos bi];exact wordEq D 14 _
 · have exc:i∉sites s:=by simp[sites,bi]
   have eq:masked graph (sites s) i=fun _=>0:=by funext j;simp [masked,exc]
   rw[eq,if_neg bi];simp[vecCode]
private def edgeCode(D:ℤ)(s:ℕ):ℤ:=vecCode (D^14) (fun i=> if s.testBit i.val then word D 14 (s &&& rowMask i) else 0)
private def fastPivot(D:ℤ)(e:Choice):ℤ:=
 let N:=maskPair D (e.s &&& rowMask e.k)
 2*edgeCode D e.s+bi (maskPair D 16383) N+(-2)*bi (maskPair D e.s) N
theorem bitFull:bits 16383=fun _=>1:=by funext i;decide +revert
theorem pivotEq(D:ℤ)(e:Choice):candCode D (asP e)=fastPivot D e:=by
 unfold candCode fastPivot
 change 2*matCode D (masked graph (sites e.s))+cross D (fun _=>1) (nbrMask graph e.k (sites e.s))+(-2)*cross D (indicator (sites e.s)) (nbrMask graph e.k (sites e.s))=_
 rw[maskRows,nbrExact,indExact,←bitFull];unfold cross bi maskPair
 simp only[show ∀(D:ℤ)(s:ℕ),vecCode D (bits s)=word D 14 s by intro D s;exact wordEq D 14 s]
 rfl
private def betterPivot(D:ℤ)(d:Data):ℤ:=(d.entries.map fun e=>(e.m:ℤ)*fastPivot D e).sum
theorem betterEq(D:ℤ)(d:Data):pivotCode D d=betterPivot D d:=by
 unfold pivotCode betterPivot
 rw[List.map_map];congr 1;apply List.map_congr_left;intro e _
 change (e.m:ℤ)*candCode D (asP e)=_
 rw[pivotEq]
private def betterResidual(D:ℤ)(L:Rows)(d:Data):ℤ:=2*(mass d:ℤ)*(maskPair D 16383).1*(maskPair D 16383).2+(-25)*(betterPivot D d+cheapProducts D L d)
theorem betterResEq(D:ℤ)(L:Rows)(d:Data):residualCode D L d=betterResidual D L d:=by
 unfold residualCode betterResidual;rw[betterEq,productsEq,←bitFull]
 unfold maskPair;rw[←wordEq,←wordEq];change _=2*(mass d:ℤ)*vecCode (D^14) (bits 16383)*vecCode D (bits 16383)+_;ring
end H14Bits

namespace H14Signs
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Pack
private def marker(s:ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>2^s+2^(s+1)*marker s n
theorem bitlt(s:ℕ):(2:ℕ)^s<2^(s+1):=by
 rw[pow_succ]
 have p:0<(2:ℕ)^s:=by positivity
 omega
theorem low(s n:ℕ):marker s (n+1)%2^(s+1)=2^s:=by rw[marker,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bitlt s)]
theorem high(s n:ℕ):marker s (n+1)/2^(s+1)=marker s n:=by
 rw[marker,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (bitlt s),Nat.zero_add]
theorem natSound(s n z:ℕ)(pass:(z &&& marker s n)=marker s n):digitCheck (((2:ℕ)^s:ℕ):ℤ) n (z:ℤ)=true:=by
 induction n generalizing z with
 | zero=> rfl
 | succ n ih=>
   have a:=congrArg (fun x:ℕ=> x%2^(s+1)) pass
   change (z &&& marker s (n+1))%2^(s+1)=marker s (n+1)%2^(s+1)at a
   rw[Nat.and_mod_two_pow,low]at a
   have b:=congrArg (fun x:ℕ=> x/2^(s+1)) pass
   change (z &&& marker s (n+1))/2^(s+1)=marker s (n+1)/2^(s+1)at b
   rw[Nat.and_div_two_pow,high]at b
   have k:2^s≤ z%2^(s+1):=by rw[←a];exact Nat.and_le_left
   have q:2*(((2:ℕ)^s:ℕ):ℤ)=((2^(s+1):ℕ):ℤ):=by push_cast;ring
   simp only[digitCheck,Bool.and_eq_true,decide_eq_true_eq,q]
   exact ⟨by exact_mod_cast k,by exact_mod_cast ih (z/2^(s+1)) b⟩
private def test(s n:ℕ)(z:ℤ):Bool:=decide (0≤ z ∧ (z.toNat &&& marker s n)=marker s n)
theorem sound(s n:ℕ)(z:ℤ)(h:test s n z=true):digitCheck (((2:ℕ)^s:ℕ):ℤ) n z=true:=by
 obtain ⟨hz,chk⟩:=of_decide_eq_true h
 have res:=natSound s n z.toNat chk
 rwa[Int.toNat_of_nonneg hz]at res
end H14Signs

namespace H14Detailed
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet
private abbrev Term:=ℕ×ℕ
private structure Cap where
 D:ℕ
 v:List Term
private structure Choice where
 s:ℕ
 k:Fin 14
 m:ℕ
 lo:Cap
 hi:Cap
private def pivot(e:Choice):Pivot 14:=⟨sites e.s,e.k,e.m⟩
private def dualVec(R:ℕ→ Vec 14)(v:List Term):Vec 14:=lsum v fun t i=>(t.2:ℤ)*R t.1 i
theorem lscale (a:ℤ)(v:Vec 14)(w:Wt 14):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by
 simp[lval,mul_sum,mul_assoc]
theorem dualNonneg(R:ℕ→ Vec 14)(v:List Term)(w:Wt 14)(h:∀j,0≤ lval (R j) w):0≤ lval (dualVec R v) w:=by
 unfold dualVec;rw[lsumEval];apply List.sum_nonneg;intro a ha
 obtain ⟨t,_,rfl⟩:=List.mem_map.mp ha;rw[lscale];exact mul_nonneg (by positivity) (h t.1)
private def capOK(R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Prop:=0< e.D ∧ ∀i,2*((e.D:ℤ)*indicator S i+dualVec R e.v i)≤ e.D
instance(R:ℕ→ Vec 14)(S:Finset (Fin 14))(e:Cap):Decidable (capOK R S e):=by unfold capOK;infer_instance
private def feasibleOK(R:ℕ→ Vec 14)(e:Choice):Prop:=e.k∉(pivot e).s ∧ 0< e.m ∧ capOK R (pivot e).s e.lo ∧ capOK R (insert e.k (pivot e).s)ᶜ e.hi
instance(R:ℕ→ Vec 14)(e:Choice):Decidable (feasibleOK R e):=by unfold feasibleOK;infer_instance
theorem ofCap(R:ℕ→ Vec 14)(S:Finset (Fin 14))(c:Cap)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:capOK R S c):
 2*lval (indicator S) w≤ totalW w:=capProof c.D hc.1 _ _ w hw (dualNonneg R c.v w h) hc.2
theorem ofFeasible(R:ℕ→ Vec 14)(e:Choice)(w:Wt 14)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:feasibleOK R e):feasible w (pivot e):=by
 obtain ⟨out,_,lo,hi⟩:=hc
 have a:=ofCap R _ e.lo w hw h lo
 have b:=ofCap R _ e.hi w hw h hi
 have poles(i:Fin 14):((indicator (pivot e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (pivot e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(pivot e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=> poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (pivot e).s) w+lval (indicator (insert e.k (pivot e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (pivot e).s) w+w e.k);linarith only[b,sumPoles]⟩
private def role(s:ℕ)(i:Fin 14):ℕ:=(s/5^i.val)%5
private def defect(s:ℕ):Mat 14:=fun i j=> if (role s i+1)%5=role s j ∨ (role s j+1)%5=role s i then 0 else graph i j
private def pen(s:ℕ):Mat 14:=fun i j=>40000*defect s i j+(-2)*normMat 14 i j
private def sepVec(s:Array ℤ):Vec 14:=fun i=> s[i.val]?.getD 0
private inductive Atom where
 | product (i j:ℕ)
 | square (s:Array ℤ)
 | five (roles:ℕ)
private def source(R:ℕ→ Vec 14):Atom→ Mat 14
 | .product i j=> sym (R i) (R j)
 | .square s=> sym (sepVec s) (sepVec s)
 | .five s=> pen s
private def Far(w:Wt 14):Prop:=∀s:ℕ,0≤ qval (pen s) w
theorem sourceNonneg(R:ℕ→ Vec 14)(w:Wt 14)(h:∀i,0≤ lval (R i) w)(f:Far w)(a:Atom):0≤ qval (source R a) w:=by
 cases a with
 | product i j=> rw[source,valSym];exact mul_nonneg (mul_nonneg (by norm_num) (h i)) (h j)
 | square s=> rw[source,valSym];nlinarith only[sq_nonneg (lval (sepVec s) w)]
 | five s=> exact f s
private structure Data where
 h:List Choice
 r:List (Atom×ℕ)
private def combo(R:ℕ→ Vec 14)(v:List (Atom×ℕ)):Mat 14:=qsum v fun t i j=>(2*(t.2:ℤ))*source R t.1 i j
private def Valid(R:ℕ→ Vec 14)(d:Data):Prop:=
 d.h.all (fun e=> decide (feasibleOK R e))=true ∧ 0< d.h.length ∧
 ∀i j,25*folded graph (d.h.map pivot) (combo R d.r) i j≤(2*(((d.h.map pivot).map Pivot.m).sum:ℤ))*normMat 14 i j
instance(R:ℕ→ Vec 14)(d:Data):Decidable (Valid R d):=by unfold Valid;infer_instance
theorem normalSound(R:ℕ→ Vec 14)(d:Data)(v:Valid R d)(w:Wt 14)(hw:∀i,0≤ w i)(pos:∀j,0≤ lval (R j) w)(f:Far w):Conclusion w:=by
 obtain ⟨caps,nz,mat⟩:=v
 have allcap(e:Choice)(mem:e∈d.h):feasibleOK R e:=of_decide_eq_true ((List.all_eq_true.mp caps) e mem)
 have ok(p:Pivot 14)(mem:p∈d.h.map pivot):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact ofFeasible R e w hw pos (allcap e he)
 have mp(p:Pivot 14)(mem:p∈d.h.map pivot):0< p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (allcap e he).2.1
 have zp:0≤ qval (combo R d.r) w:=by
   unfold combo;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale];exact mul_nonneg (by positivity) (sourceNonneg R w pos f t.1)
 have ne:d.h.map pivot≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok zp ne mp mat
private def Strict(L:Rows)(w:Wt 14):Prop:=∀e∈L,0< lval (vec e) w
theorem weaken{L:Rows}{w:Wt 14}(h:Strict L w):Zone L w:=fun e he=>(h e he).le
theorem rowStrict(L:Rows)(w:Wt 14)(h:Strict L w)(k:ℕ)(hk:k< L.size):0< lval (row L k) w:=by
 have e:L[k]?=some L[k]:=getElem?_pos .. 
 simpa only[row,e,Option.getD_some] using h L[k] (Array.mem_of_getElem? e)
private def Void(L:Rows)(v:List Term):Prop:=0< v.length ∧ v.all (fun t=> decide (t.1< L.size ∧ 0< t.2))=true ∧ ∀i,dualVec (row L) v i≤0
instance(L:Rows)(v:List Term):Decidable (Void L v):=by unfold Void;infer_instance
theorem voidSound(L:Rows)(v:List Term)(t:Void L v)(w:Wt 14)(hw:∀i,0≤ w i)(h:Strict L w):False:=by
 obtain ⟨ne,good,neg⟩:=t
 have pos:0< lval (dualVec (row L) v) w:=by
   cases v with
   | nil=> simp at ne
   | cons x v=>
     have g:=of_decide_eq_true ((List.all_eq_true.mp good) x (List.mem_cons_self ..))
     have tail:=dualNonneg (row L) v w (rowPos (weaken h))
     have eq:dualVec (row L) (x::v)=fun i=>(x.2:ℤ)*row L x.1 i+dualVec (row L) v i:=by funext i;rfl
     rw[eq];have add (a b:Vec 14):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
     rw[add,lscale];exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast g.2) (rowStrict L w h x.1 g.1)) tail
 exact cubeContradiction w hw pos neg
private abbrev Mask:=Fin 16384
private def cutRow(s:Mask):Desc:=(1,16383,-2,s.val)
private def NoTies(w:Wt 14):Prop:=∀s:Mask,lval (vec (cutRow s)) w≠0
theorem pushStrict {L:Rows}{w:Wt 14}(h:Strict L w)(d:Desc)(ok:0< lval (vec d) w):Strict (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
private inductive Chart where
 | normal(d:Data)
 | void(v:List Term)
 | cut(s:Mask)(l r:Chart)
private def pass(L:Rows):Chart→ Bool
 | .normal d=> decide (Valid (row L) d)
 | .void v=> decide (Void L v)
 | .cut s l r=> pass (L.push (cutRow s)) l && pass (L.push (flip (cutRow s))) r
theorem chartSound(t:Chart)(L:Rows)(test:pass L t=true)(w:Wt 14)(hw:∀i,0≤ w i)(hz:Strict L w)(noTie:NoTies w)(g:Far w):Conclusion w:=by
 induction t generalizing L with
 | normal d=> exact normalSound (row L) d (of_decide_eq_true test) w hw (rowPos (weaken hz)) g
 | void v=> exact (voidSound L v (of_decide_eq_true test) w hw hz).elim
 | cut s l r il ir=>
   obtain ⟨gl,gr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0< lval (vec (cutRow s)) w
   · exact il _ gl (pushStrict hz _ h)
   · exact ir _ gr (pushStrict hz _ (by rw[flipVal];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (noTie s))))
end H14Detailed

namespace H14Rich
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Fast
private abbrev A:=H14Detailed.Atom
private abbrev C:=H14Detailed.Choice
private abbrev Info:=H14Detailed.Data
private def atomOK:A→ Bool
 | .product ..=> true
 | .five _=> true
 | .square s=> s.all fun z=> decide (|z|≤128)
theorem boundSep(s:Array ℤ)(h:atomOK (.square s)=true)(i:Fin 14):|H14Detailed.sepVec s i|≤128:=by
 cases a:s[i.val]? with
 | none=> simp[H14Detailed.sepVec,a]
 | some z=>
   have v:=of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h z (Array.mem_of_getElem? a))
   simpa [H14Detailed.sepVec,a] using v
theorem boundSource(L:Rows)(hr:rowsOK L=true)(a:A)(ok:atomOK a=true)(i j:Fin 14):
 |H14Detailed.source (row L) a i j|≤40002:=by
 cases a with
 | product x y=>
   have v:=boundSym L hr x y i j;exact v.trans (by norm_num)
 | square s=>
   have u(k l:Fin 14):|H14Detailed.sepVec s k*H14Detailed.sepVec s l|≤16384:=by
    rw[abs_mul];exact mul_le_mul (boundSep s ok k) (boundSep s ok l) (abs_nonneg _) (by norm_num)
   change |H14Detailed.sepVec s i*H14Detailed.sepVec s j+H14Detailed.sepVec s j*H14Detailed.sepVec s i|≤_
   exact (abs_add_le ..).trans ((add_le_add (u i j) (u j i)).trans (by norm_num))
 | five s=>
   simp only [H14Detailed.source,H14Detailed.pen,H14Detailed.defect,normMat]
   rcases graph01 i j with g|g <;> split <;> norm_num[g]
private def mass(d:Info):ℕ:=((d.h.map H14Detailed.pivot).map Pivot.m).sum
private def num(d:Info):ℕ:=(d.r.map Prod.snd).sum
private def delta(L:Rows)(d:Info):Mat 14:=fun i j=>2*(mass d:ℤ)*normMat 14 i j+(-25)*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j
private def rad(d:Info):ℤ:=1+202*(mass d:ℤ)+2000100*(num d:ℤ)
theorem bnd(L:Rows)(d:Info)(h:rowsOK L=true)(s:d.r.all (fun t=> atomOK t.1)=true)(i j:Fin 14):
 -rad d≤ delta L d i j ∧ delta L d i j< rad d:=by
 have ci(p:Pivot 14)(_ : p∈d.h.map H14Detailed.pivot):|(p.m:ℤ)*cand graph p.k p.s i j|≤8*(p.m:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤(p.m:ℤ)),mul_comm 8]
   exact mul_le_mul_of_nonneg_left (boundCand p i j) (by positivity)
 have si(t:A×ℕ)(hm:t∈d.r):|(2*(t.2:ℤ))*H14Detailed.source (row L) t.1 i j|≤80004*(t.2:ℤ):=by
   rw[abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2*(t.2:ℤ))]
   calc
    _ ≤ (2*(t.2:ℤ))*40002:=mul_le_mul_of_nonneg_left (boundSource L h _ ((List.all_eq_true.mp s) _ hm) i j) (by positivity)
    _ = _:=by ring
 have cb:=sumBound (d.h.map H14Detailed.pivot) Pivot.m _ 8 ci
 have sb:=sumBound d.r Prod.snd _ 80004 si
 have fb:|folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j|≤8*(mass d:ℤ)+80004*(num d:ℤ):=le_trans (abs_add_le ..) (add_le_add cb sb)
 obtain ⟨fl,fu⟩:=abs_le.mp fb
 unfold delta normMat rad
 constructor <;> omega
end H14Rich

namespace H14Rich
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Bits _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packing _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Pack
private def proto(e:C):H14Packet.Choice:=⟨e.s,e.k,e.m,0,0,0,0⟩
private def pivots(D:ℤ)(d:Info):ℤ:=(d.h.map fun e=>(e.m:ℤ)*fastPivot D (proto e)).sum
private def entriesCode(D:ℤ)(v:Vec 14):Pair:=(pack (D^14) (List.ofFn v),pack D (List.ofFn v))
theorem entEq(D:ℤ)(v:Vec 14):entriesCode D v=(vecCode (D^14) v,vecCode D v):=by unfold entriesCode;rw[packFn,packFn]
private def defCode(D:ℤ)(s:ℕ):ℤ:=pack D (List.ofFn (fun i=> List.ofFn (H14Detailed.defect s i))).flatten
private def allCode(D:ℤ):ℤ:=(maskPair D 16383).1*(maskPair D 16383).2
theorem allEq(D:ℤ):matCode D (normMat 14)=allCode D:=by
 rw[H14Fast.normCode,←bitFull];unfold allCode maskPair;rw[←wordEq,←wordEq];rfl
private def acode(D:ℤ)(T:Array Pair):A→ℤ
 | .product i j=> bi (cell T i) (cell T j)
 | .square s=> let p:=entriesCode D (H14Detailed.sepVec s);bi p p
 | .five s=>40000*defCode D s+(-2)*allCode D
theorem aeq(D:ℤ)(L:Rows)(a:A):matCode D (H14Detailed.source (row L) a)=acode D (bank D L) a:=by
 cases a with
 | product i j=> change matCode D (sym (row L i) (row L j))=_;rw[symCode,acode,cellEq,cellEq];rfl
 | square v=> change matCode D (sym (H14Detailed.sepVec v) (H14Detailed.sepVec v))=_;rw[symCode,acode,entEq];rfl
 | five s=>
   change matCode D (fun i j=>40000*H14Detailed.defect s i j+(-2)*normMat 14 i j)=_
   rw[matAdd,matScale,matScale,allEq];simp only[acode,defCode,packMatrix]
private def costCode(D:ℤ)(L:Rows)(d:Info):ℤ:=
 let T:=bank D L
 pivots D d+(d.r.map fun t=>(2*(t.2:ℤ))*acode D T t.1).sum
theorem costsEq(D:ℤ)(L:Rows)(d:Info):matCode D (folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r))=costCode D L d:=by
 unfold folded H14Detailed.combo costCode pivots
 rw[matAdd,sumCode,sumCode,List.map_map]
 congr 1
 · congr 1;apply List.map_congr_left;intro e _
   change matCode D (fun i j=>(e.m:ℤ)*cand graph e.k (sites e.s) i j)=_
   rw[matScale];congr 1;exact (H14Fast.candEq D (asP (proto e))).trans (pivotEq D (proto e))
 · congr 1;apply List.map_congr_left;intro t _;rw[matScale,aeq]
private def encoded(D:ℤ)(L:Rows)(d:Info):ℤ:=2*(mass d:ℤ)*allCode D+(-25)*costCode D L d
theorem encodedEq(D:ℤ)(L:Rows)(d:Info):matCode D (delta L d)=encoded D L d:=by
 unfold delta encoded;rw[matAdd,matScale,matScale,allEq,costsEq]
private def test(s:ℕ)(L:Rows)(d:Info):Bool:=
 let K:ℤ:=((2^s:ℕ):ℤ);let D:=2*K
 H14Signs.test s 196 (encoded D L d+K*geo D 196)
theorem kernelOK(s:ℕ)(L:Rows)(d:Info)(r:H14Fast.rowsOK L=true)(sq:d.r.all (fun t=> atomOK t.1)=true)(lim:rad d≤((2^s:ℕ):ℤ))(ok:test s L d=true):
 ∀i j,25*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j≤
  (2*(((d.h.map H14Detailed.pivot).map Pivot.m).sum:ℤ))*normMat 14 i j:=by
 let K:ℤ:=((2^s:ℕ):ℤ)
 have kp:0< K:=by dsimp[K];positivity
 have bn(i j:Fin 14):-K≤ delta L d i j ∧ delta L d i j< K:=by
   obtain ⟨hl,hu⟩:=bnd L d r sq i j;exact ⟨(neg_le_neg lim).trans hl,hu.trans_le lim⟩
 have digits:=H14Signs.sound s 196 _ ok
 have m:=matrixSound K kp (delta L d) bn (by rwa[encodedEq])
 intro i j
 have b:=m i j;unfold delta at b
 change 25*folded graph (d.h.map H14Detailed.pivot) (H14Detailed.combo (row L) d.r) i j≤(2*(mass d:ℤ))*normMat 14 i j
 linarith
private def valid(s:ℕ)(L:Rows)(d:Info):Bool:=
 H14Fast.rowsOK L && d.r.all (fun t=> atomOK t.1) && decide (rad d≤((2^s:ℕ):ℤ)) && d.h.all (fun e=> decide (H14Detailed.feasibleOK (row L) e)) && decide (0< d.h.length) && test s L d
theorem validSound(s:ℕ)(L:Rows)(d:Info)(v:valid s L d=true):H14Detailed.Valid (row L) d:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq]at v
 exact ⟨v.1.1.2,v.1.2,kernelOK s L d v.1.1.1.1.1 v.1.1.1.1.2 v.1.1.1.2 v.2⟩
private def fast(s:ℕ)(L:Rows):H14Detailed.Chart→ Bool
 | .normal d=> valid s L d
 | .void v=> decide (H14Detailed.Void L v)
 | .cut e l r=> fast s (L.push (H14Detailed.cutRow e)) l && fast s (L.push (flip (H14Detailed.cutRow e))) r
theorem fastSound(s:ℕ)(t:H14Detailed.Chart)(L:Rows)(pass:fast s L t=true):H14Detailed.pass L t=true:=by
 induction t generalizing L with
 | normal d=> exact decide_eq_true (validSound _ _ _ pass)
 | void v=> exact pass
 | cut d l r il ir=> obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp pass;exact Bool.and_eq_true_iff.mpr ⟨il _ u,ir _ v⟩
end H14Rich

namespace ErdosPhysicalShrink25
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
namespace HostPhysical29
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.ErdosPhysicalShrink25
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
end HostPhysical29

/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/namespace FourteenProfile41
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private def rows (g:Bool):Array Nat:=if g then #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] else #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
private def adj(g:Bool)(i j:Site):Bool:=((rows g)[i.val]?.getD 0).testBit j.val
private def mat(g:Bool)(i j:Site):Int:=if adj g i j then 1 else 0
private def Indep(g:Bool)(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj g i j=false
private def nbr(g:Bool)(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj g i j=true)
private def cutMat(g:Bool)(I:Finset Site)(i j:Site):Int:=if adj g i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(g:Bool)(C:Site→ Fin 5)(i j:Site):Int:=if adj g i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(g:Bool)(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep g I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep g I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr g I,w j))∧
 (∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat g I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat g C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
private def High:Prop:=∀w:W,Profile false w→(∀i,0< w i)→(∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i))→ ErdosPhysicalShrink25.Sol (mat false) w
end FourteenProfile41

namespace Low36Certificate42
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.HostPhysical29 FourteenProfile41
private def indepMasks:List Nat:=[31, 51, 92, 547, 673, 802, 928, 1100, 1220, 1352, 1472, 1551, 1669, 1802, 1920, 2069, 2097, 2132, 2181, 2209, 2244, 4122, 4146, 4184, 4362, 4386, 4424, 8608, 8640, 10400, 10432, 12576, 12608, 14384, 14416]
-- The complete mask list is filled with all 35 independent maximal masks,
-- not merely the 15 representatives used by the high-independent chart.

instance(g:Bool)(I:Finset (Fin 14)):Decidable (Indep g I):=by unfold Indep;infer_instance
lemma masksOK:∀m∈indepMasks,Indep false (sites m):=by decide +kernel
end Low36Certificate42
namespace FourteenOrbitCore42
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.HostPhysical29 FourteenProfile41
private abbrev W:=Wt 14
private abbrev M:=Low36Certificate42.indepMasks
private def NoHalf(w:W):Prop:=∀m:Fin 16384,2*mass m.val w≠totalW w
private def Region(m:Nat)(w:W):Prop:=Profile false w∧(∀i,0< w i)∧NoHalf w∧9*totalW w<25*mass m w∧∀j∈M,j≠m→ mass j w< mass m w
end FourteenOrbitCore42
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.HostPhysical29 FourteenProfile41 _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.FourteenOrbitCore42
private def side(s:Nat)(p:Bool)(w:Wt 14):Prop:=if p then 2*mass s w< totalW w else totalW w<2*mass s w
private def Case(a b:Nat)(p q:Bool):Prop:=∀w:Wt 14,Region 10400 w→ side a p w→ side b q w→ ErdosPhysicalShrink25.Sol (mat false) w

namespace H14ProfileBridge42
open Finset _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.HostPhysical29 FourteenProfile41 _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.FourteenOrbitCore42
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet (Desc Rows vec)
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed (Strict NoTies Far cutRow)
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private abbrev M:=Low36Certificate42.indepMasks
private def baseList(m:Nat):List Desc:=
 (List.finRange 14).map (fun i=>(1,2^i.val,0,0))++
 M.map (fun j=>(2,16383,-5,j))++[(25,m,-9,16383)]++
 (M.filter (fun j=> j != m)).map (fun j=>(1,m,-1,j))
private def baseOf(m:Nat):Rows:=(baseList m).toArray
lemma valDesc(a b:ℤ)(s t:Nat)(w:W):lval (vec (a,s,b,t)) w=a*mass s w+b*mass t w:=by
 have e:vec (a,s,b,t)=fun i=> a*vmask s i+b*vmask t i:=by
  funext i;unfold vec H14Packet.bits vmask H14Moment.indicator HostPhysical29.sites;by_cases x:s.testBit i.val=true <;> by_cases y:t.testBit i.val=true <;> simp[x,y]
 rw[e,lAdd,lScale,lScale];rfl
lemma massAll(w:W):mass 16383 w=totalW w:=by
 have e:(HostPhysical29.sites 16383:Finset Site)=univ:=by decide +kernel
 rw[massEq,e]
lemma massSingle(i:Site)(w:W):mass (2^i.val) w=w i:=by
 have e:(HostPhysical29.sites (2^i.val):Finset Site)={i}:=by ext j;simp [HostPhysical29.sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
 rw[massEq,e,sum_singleton]
lemma strictBase(m:Nat)(w:W)(h:Region m w):Strict (baseOf m) w:=by
 intro d hd
 have p:d∈baseList m:=by simpa [baseOf] using hd
 simp only[baseList,List.mem_append,List.mem_map,List.mem_singleton,List.mem_filter]at p
 rcases p with ((a|b)|c)|d0
 · obtain ⟨i,_,rfl⟩:=a;rw[valDesc,massSingle];norm_num;exact h.2.1 i
 · obtain ⟨j,hj,rfl⟩:=b;rw[valDesc,massAll];have q:=h.1.2.2.2.1 (HostPhysical29.sites j) (Low36Certificate42.masksOK j hj);rw[←massEq]at q;norm_num;linarith only[q]
 · subst d;rw[valDesc,massAll];norm_num;linarith only[h.2.2.2.1]
 · obtain ⟨j,⟨hj,ne⟩,rfl⟩:=d0
   rw[valDesc]
   have n:j≠m:=by simpa using ne
   have q:=h.2.2.2.2 j hj n
   norm_num
   linarith only[q]
lemma noHalf(m:Nat)(w:W)(h:Region m w):NoTies w:=by
 intro s e
 change lval (vec (1,16383,-2,s.val)) w=0 at e
 rw[valDesc,massAll]at e
 have z:2*mass s.val w=totalW w:=by norm_num at e;linarith only[e]
 exact h.2.2.1 s z
lemma graphEq:∀i j:Site,H14Packet.graph i j=mat false i j:=by decide +kernel
lemma matrixEq:H14Packet.graph=mat false:=funext fun i=> funext (graphEq i)
private def color(s:Nat)(i:Site):Fin 5:=⟨H14Detailed.role s i,Nat.mod_lt _ (by decide)⟩
lemma defectEq(s:Nat):H14Detailed.defect s=defectMat false (color s):=by
 funext i j;unfold H14Detailed.defect defectMat color
 rw[graphEq];unfold mat
 by_cases e:adj false i j=true
 · by_cases a:(H14Detailed.role s i+1)%5=H14Detailed.role s j
   · simp [e,a]
   · by_cases b:(H14Detailed.role s j+1)%5=H14Detailed.role s i
     · simp[e,a,b]
     · simp[e,a,b]
 · simp [Bool.eq_false_of_not_eq_true e]
lemma far(m:Nat)(w:W)(h:Region m w):Far w:=by
 intro s
 have q:=h.1.2.2.2.2.2.2.1 (color s)
 unfold H14Detailed.pen
 rw[valAdd,valScale,valScale,valNorm,defectEq];norm_num;linarith only[q,sq_nonneg (totalW w)]
lemma convert(w:W)(h:H14Packet.Conclusion w):ErdosPhysicalShrink25.Sol (mat false) w:=by
 obtain ⟨x,bd,sz,pay⟩:=h;rw[matrixEq]at pay;exact ⟨x,bd,sz,pay⟩
end H14ProfileBridge42

namespace H14Root10400.C032
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(1,16383,-2,5663)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,6,276541236,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,7,80683770,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,93186804,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,227482483,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,12,96988041,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1870,12,12535157,⟨2,[(89,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10417,12,16280475,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10416,12,196302034,⟨2,[(90,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 84 32),12516597),((.product 69 44),6308506),((.product 69 42),4759),((.product 69 43),2133927),((.product 69 35),1256371),((.product 85 54),19247898),((.product 84 69),39674042),((.product 90 84),2836353),((.product 84 71),35731225),((.product 84 63),16466869),((.product 84 74),5672706),((.product 85 72),16240817),((.product 87 72),13551993),((.product 85 58),1808413),((.product 87 70),10771954),((.product 85 73),13325148),((.product 88 79),24722115),((.product 79 61),19135864),((.product 64 54),3226589),((.product 72 64),9479891),((.product 64 58),3226589),((.product 73 64),9479891),((.product 79 73),5831339),((.product 54 6),155327997),((.product 72 6),184375630),((.product 87 56),9703563),((.product 68 8),80561623),((.product 70 8),110514652),((.product 77 60),9955789),((.product 88 10),2739587),((.product 64 11),6348481),((.product 77 77),16328065),((.product 77 56),9955789),((.product 77 70),16304270),((.product 87 8),25663799),((.product 44 8),8845360),((.product 77 49),3045748),((.product 79 79),44548825),((.product 79 0),28439673),((.product 87 60),10771954),((.product 87 79),35788730),((.product 84 64),27873354),((.product 83 73),7151163),((.product 83 72),12982501),((.product 82 54),29399797),((.product 88 83),65862716),((.product 74 73),12830214),((.product 90 73),6415107),((.product 73 68),9479891),((.product 74 58),6576912),((.product 63 58),28839427),((.product 90 58),3288456),((.product 68 58),32066017),((.product 89 70),9556035),((.product 74 72),12830214),((.product 90 72),6415107),((.product 74 54),6576912),((.product 63 54),28839427),((.product 72 68),9479891),((.product 89 63),15511900),((.product 90 54),3288456),((.product 68 54),32066017),((.product 88 69),24329499),((.product 89 68),5955865),((.product 87 87),12143136),((.product 89 61),24408816),((.product 87 84),24355178),((.product 89 88),11961006),((.product 87 36),537011),((.product 87 22),2726301),((.product 84 34),1899309),((.product 87 37),3830544),((.product 84 28),4999944)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,6,361795122,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14384,7,220284519,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,53066803,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5454,4,122008368,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10913,4,17874477,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11173,6,86694561,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10401,4,125355649,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,6,12920502,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩],[((.product 61 24),12310775),((.product 61 43),15070599),((.product 51 43),11668048),((.product 89 34),2500990),((.product 54 43),8421757),((.product 54 35),5369038),((.five 2030395677),1395),((.product 84 69),28009062),((.product 89 0),3948240),((.product 51 0),45419737),((.product 91 84),19207695),((.product 90 88),15478294),((.product 87 72),33799000),((.product 90 71),2945729),((.product 84 70),10439555),((.product 54 2),16470334),((.product 69 2),92617532),((.product 72 2),155210532),((.product 87 73),23447699),((.product 73 2),78995816),((.product 82 0),138276151),((.product 88 79),67889417),((.product 79 51),9034555),((.product 69 60),14627615),((.product 72 60),45140851),((.product 79 58),56736402),((.product 73 60),33472803),((.product 83 79),23263598),((.product 72 6),66588672),((.product 71 8),86895561),((.product 63 8),33601633),((.product 67 8),17977753),((.product 70 8),326076375),((.product 77 60),60317992),((.product 72 9),100803266),((.product 58 9),93320461),((.product 73 9),12920502),((.product 88 13),24420165),((.product 60 9),14763221),((.product 77 63),47835248),((.product 87 8),47997347),((.product 90 60),22845188),((.product 90 79),4517277),((.product 87 79),4920502),((.product 84 60),28675661),((.product 83 73),23263598),((.product 82 58),24468619),((.product 83 72),14229044),((.product 88 83),30720972),((.product 73 71),33472803),((.product 91 73),56234310),((.product 63 58),78995816),((.product 90 2),8988876),((.product 91 58),39497908),((.product 66 58),45690377),((.product 72 63),11668048),((.product 72 71),39249393),((.product 91 72),106009715),((.product 71 51),5891458),((.product 89 63),40972140),((.product 91 54),105205021),((.product 91 89),15037004),((.product 87 87),2460251),((.product 88 88),39964507),((.product 85 84),8306746),((.product 90 27),5834024),((.product 84 28),10191244),((.product 61 33),4565070),((.product 88 18),4735969),((.product 88 26),529148),((.product 88 15),12025341),((.product 89 14),5834024)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5663,6,41646586,⟨2,[(88,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,6,163601071,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,7,18112450,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,208433735,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,157081660,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5966,4,22088353,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10401,4,126024096,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10917,8,255903614,⟨2,[(92,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5210,8,7108434,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 88 43),2538153),((.product 88 31),10456493),((.product 88 36),12943775),((.product 88 27),4349398),((.five 2026489427),1092),((.product 84 68),13072289),((.product 88 0),3826417),((.product 89 0),104196787),((.product 91 88),15097055),((.product 90 68),722892),((.product 72 48),642570),((.product 87 71),16581883),((.product 84 63),27289157),((.product 85 72),64658635),((.product 91 71),23012048),((.product 90 63),5180723),((.product 52 44),642570),((.product 58 43),11132530),((.product 85 52),19156627),((.product 87 58),19319500),((.product 72 2),7831325),((.product 52 2),7831325),((.product 82 22),4591700),((.product 86 79),16706827),((.product 79 72),20401606),((.product 79 52),53815261),((.product 79 58),42771084),((.product 54 6),5421687),((.product 56 47),7831325),((.product 85 77),3112450),((.product 77 0),97233378),((.product 77 64),103172691),((.product 70 9),46305221),((.product 89 12),6787149),((.product 79 9),70441767),((.product 64 8),73694779),((.product 77 63),98915663),((.product 77 71),58473896),((.product 77 69),16947791),((.product 88 56),27817938),((.product 90 79),18253012),((.product 90 5),26244980),((.product 91 79),60220884),((.product 91 64),3433735),((.product 79 0),46108880),((.product 84 64),26445783),((.product 83 70),23614458),((.product 88 83),16947791),((.product 88 82),33719322),((.product 63 58),66787149),((.product 90 2),21907631),((.product 92 70),82208835),((.product 68 58),28313253),((.product 58 33),3566265),((.product 92 63),29959839),((.product 71 54),30642570),((.product 89 63),33534137),((.product 88 74),18527443),((.product 90 0),6224900),((.product 91 0),37489960),((.product 92 68),71927711),((.product 92 50),4257028),((.product 91 85),5833333),((.product 69 69),16947791),((.product 69 54),40080321),((.product 89 69),48734940),((.product 69 50),1445783),((.product 88 88),2263498),((.product 85 84),33925703),((.product 90 27),321285),((.product 87 36),3863900),((.product 47 0),14041053),((.product 42 0),3870593),((.product 87 34),1233378),((.product 87 37),4185185),((.product 87 47),8144578),((.product 87 48),2260598),((.product 87 20),4304775),((.product 87 24),2747434),((.product 87 42),3594824)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10656,6,280612957,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,7,116612123,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,91169365,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,250410284,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5966,0,10599590,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10416,0,40181969,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1871,12,76613121,⟨2,[(89,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10416,12,133800591,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 84 32),13878920),((.product 92 33),2695223),((.product 88 44),13757677),((.product 84 68),23036269),((.product 85 54),50898099),((.product 84 69),34222038),((.product 92 89),4331943),((.product 90 69),4484762),((.product 85 72),747636),((.product 85 58),3100037),((.product 84 70),30300731),((.product 92 58),1427348),((.product 90 70),13813981),((.product 87 83),3797804),((.product 60 50),2509554),((.product 89 79),1420071),((.product 64 54),16724814),((.product 52 5),11651648),((.product 79 52),2885883),((.product 58 5),8137857),((.product 64 58),8911307),((.product 83 79),38556061),((.product 54 6),128612857),((.product 72 6),213981210),((.product 68 8),153942576),((.product 63 8),1525756),((.product 70 9),11144332),((.product 56 9),4665649),((.product 90 13),1792241),((.product 92 12),1090523),((.product 90 10),5385041),((.product 77 77),25328404),((.product 77 56),28334879),((.product 77 70),23694180),((.product 77 69),3971208),((.product 87 8),14206424),((.product 93 8),25891897),((.product 77 50),13626856),((.product 91 79),30475381),((.product 84 79),5394397),((.product 84 64),13652326),((.product 83 70),11847090),((.product 83 72),13456365),((.product 83 54),38264977),((.product 82 54),27534400),((.product 83 51),1081166),((.product 73 69),11115223),((.product 73 68),731867),((.product 74 58),4540899),((.product 63 58),5530582),((.product 63 52),12928256),((.product 90 2),16194627),((.product 68 58),11847090),((.product 88 70),2251049),((.product 88 58),4437874),((.product 88 52),7135592),((.product 72 69),11115223),((.product 74 54),12009265),((.product 63 54),5530582),((.product 72 68),731867),((.product 63 51),12928256),((.product 89 63),13535373),((.product 90 90),2649897),((.product 92 90),5732262),((.product 92 92),452738),((.product 92 87),5417268),((.product 69 69),2336983),((.product 69 54),794242),((.product 68 54),26837879),((.product 88 69),17035894),((.product 68 50),13626856),((.product 62 50),1860854),((.product 88 86),307231),((.product 87 87),4767322),((.product 93 87),10136975),((.product 93 84),3975347),((.product 89 50),13186073),((.product 84 35),3016143),((.product 84 27),10328398),((.product 87 36),5161115),((.product 92 41),5064641),((.product 92 43),3249321),((.product 87 22),6614868),((.product 87 37),6614868),((.product 87 47),4967793),((.product 93 43),723550),((.product 87 42),2369418),((.product 87 44),5867990),((.product 84 20),4537365),((.product 88 49),2910394)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,6,343937935,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1871,7,45683931,⟨2,[(89,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,61581137,⟨5,[(47,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10464,8,144065606,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,4,31606906,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10400,4,286183361,⟨5,[(43,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5903,4,86941124,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩],[((.product 87 18),8498971),((.product 92 18),106242),((.five 2026489429),954),((.product 88 84),8869499),((.product 93 85),3474989),((.product 93 87),8845452),((.product 84 68),73364694),((.product 85 54),94599380),((.product 93 0),8100930),((.product 91 88),7307052),((.product 92 89),2301903),((.product 84 71),4957946),((.product 84 63),19654714),((.product 85 52),1947764),((.product 85 58),59052678),((.product 84 70),24978975),((.product 88 3),23691829),((.product 82 48),11104258),((.product 82 16),7076362),((.product 82 27),7071457),((.product 88 79),137260824),((.product 93 64),37051793),((.product 79 51),1150952),((.product 79 54),20362992),((.product 72 64),12217795),((.product 64 52),13368747),((.product 64 58),28419655),((.product 72 6),88888889),((.product 56 47),259221),((.product 56 27),1363435),((.product 68 8),84966052),((.product 69 8),101018150),((.product 56 2),40637450),((.product 70 8),34858340),((.product 73 10),1150952),((.product 56 12),3895529),((.product 79 12),16113324),((.product 90 10),8632138),((.product 92 10),11730854),((.product 92 9),12262063),((.product 77 56),74811864),((.product 83 56),19743249),((.product 87 8),3051274),((.product 88 56),51352547),((.product 77 50),27268703),((.product 56 50),12217795),((.product 56 15),230190),((.product 56 25),442674),((.product 79 79),40106242),((.product 87 78),26856295),((.product 84 79),78840195),((.product 82 59),15897380),((.product 92 4),7038513),((.product 63 58),17264276),((.product 63 52),5577689),((.product 92 2),7569721),((.product 68 52),27268703),((.product 58 50),16201859),((.product 63 54),33466135),((.product 72 68),27268703),((.product 63 51),5577689),((.product 89 63),15050907),((.product 93 63),19212041),((.product 92 87),12226645),((.product 92 85),7569721),((.product 68 54),47543161),((.product 88 66),26310867),((.product 87 87),6038213),((.product 89 88),3024118),((.product 93 50),13634351),((.product 88 88),16214209),((.product 92 36),212483),((.product 87 36),5127919),((.product 92 40),212483),((.product 92 41),2726870),((.product 92 43),8021248),((.product 92 44),4214254),((.product 87 22),2316401),((.product 87 34),2644389),((.product 88 26),3713494),((.product 43 20),9155770),((.product 43 43),2318334)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨10656,6,215753487,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨1615,8,1932142,⟨2,[(61,2),(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5663,8,72526225,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,223172411,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14512,8,486615736,⟨2,[(89,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 87 49),1182189),((.product 69 45),1853147),((.product 69 43),14086198),((.product 69 47),21391774),((.product 54 27),18800649),((.product 88 87),3247337),((.product 89 61),1149481),((.product 89 51),2855945),((.product 84 68),24211680),((.product 85 69),657105),((.product 89 69),55908515),((.product 87 54),14426955),((.product 90 68),68443100),((.product 91 90),13248118),((.product 72 27),982795),((.product 84 63),70701360),((.product 84 74),22198727),((.product 89 63),22028816),((.product 90 63),43937730),((.product 58 43),8315129),((.product 89 67),44041714),((.product 85 58),88474878),((.product 87 58),24648750),((.product 69 2),22654775),((.product 70 2),1673671),((.product 89 82),133973404),((.product 91 79),50390668),((.product 91 60),26033118),((.product 79 76),2768977),((.product 83 79),14609174),((.product 85 77),16942550),((.product 84 56),36258903),((.product 87 56),523728),((.product 87 77),57944219),((.product 56 4),17304803),((.product 56 9),717027),((.product 54 10),15659652),((.product 69 10),49893482),((.product 77 10),50446453),((.product 88 12),11209744),((.product 54 12),14981003),((.product 75 12),252997),((.product 89 12),178020295),((.product 87 10),2719716),((.product 84 10),29025539),((.product 77 77),105706454),((.product 77 56),27653282),((.product 77 63),24462999),((.product 91 56),7217403),((.product 77 69),129193233),((.product 77 61),251593523),((.product 56 25),482452),((.product 60 4),3693389),((.product 79 4),7103100),((.product 90 79),5590215),((.product 84 79),30412020),((.product 60 43),11234552),((.product 83 82),62265794),((.product 83 70),4977322),((.product 84 4),17188699),((.product 73 70),45723136),((.product 75 59),884273),((.product 74 73),451867),((.product 73 63),72180774),((.product 76 50),239009),((.product 72 70),34305102),((.product 63 58),23260127),((.product 75 52),789399),((.product 91 70),32730835),((.product 70 54),59058379),((.product 68 58),33912057),((.product 70 51),9631852),((.product 88 70),3564853),((.product 58 25),14767919),((.product 75 63),62274044),((.product 72 63),6220031),((.product 63 54),7916210),((.product 91 69),41419772),((.product 91 51),676888),((.product 90 87),10035713),((.product 90 89),17528461),((.product 91 61),23464710),((.product 86 54),282189),((.product 68 61),8429095),((.product 61 51),6290255),((.product 89 87),32407624),((.product 87 38),211824),((.product 87 39),234174),((.product 87 40),135895),((.product 69 33),6545273),((.product 69 18),2466719),((.product 61 18),6869754),((.product 61 26),5898000),((.product 69 17),273553),((.product 69 25),4210753),((.product 61 14),2586390),((.product 91 49),2884558),((.product 61 49),11136613),((.product 50 49),891571),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),26151)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨10656,6,140083041,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5663,8,4272284,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,363401867,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14512,8,492242808,⟨2,[(89,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 87 49),3312669),((.product 91 25),16880143),((.product 91 26),2195760),((.product 91 32),395259),((.product 61 42),28718327),((.product 61 21),1973894),((.product 69 46),343527),((.product 69 44),2480668),((.product 69 43),7771672),((.product 69 41),22690003),((.product 69 47),11028956),((.product 85 61),23081712),((.product 89 88),54727123),((.product 88 87),4068975),((.product 84 68),96871189),((.product 84 69),9276908),((.product 89 66),32010094),((.product 87 54),16022414),((.product 84 63),78689757),((.product 89 63),2764685),((.product 87 72),14451551),((.product 87 75),1520003),((.product 69 1),16152664),((.product 58 44),5159510),((.product 58 24),1249921),((.product 58 47),127671),((.product 58 27),5339802),((.product 89 67),41713048),((.product 88 2),17003251),((.product 85 58),56314805),((.product 87 58),26044791),((.product 87 70),1511284),((.product 70 2),930021),((.product 87 73),15971554),((.product 58 3),558013),((.product 89 83),9207497),((.product 59 4),418509),((.product 60 25),571211),((.product 60 33),126305),((.product 61 60),2122175),((.product 79 54),15469323),((.product 72 64),712047),((.product 79 72),8308480),((.product 79 73),10680034),((.product 80 61),106755773),((.product 77 21),483611),((.product 85 77),51835148),((.product 87 77),23735011),((.product 77 4),1921075),((.product 69 10),7602393),((.product 54 12),2429680),((.product 72 12),3853775),((.product 58 12),2136142),((.product 73 12),1002679),((.product 76 12),712047),((.product 89 13),64308855),((.product 89 12),166560927),((.product 60 9),26365138),((.product 91 9),16423625),((.product 84 9),528789),((.product 77 77),108801787),((.product 77 56),12348616),((.product 77 70),30317728),((.product 77 25),6312051),((.product 79 79),9028427),((.product 60 4),5481312),((.product 87 78),5102742),((.product 84 79),100429258),((.product 84 4),5786475),((.product 73 70),28201896),((.product 73 63),60108771),((.product 73 68),28186791),((.product 73 62),14532),((.product 86 73),465011),((.product 72 70),25876843),((.product 70 54),28419869),((.product 62 58),15033732),((.product 58 32),6961732),((.product 58 25),39182292),((.product 72 63),58745709),((.product 91 1),186004),((.product 63 54),80594752),((.product 72 68),28930808),((.product 91 87),4886880),((.product 91 85),14699515),((.product 68 54),22787176),((.product 62 61),77617690),((.product 89 87),90688321),((.product 89 84),5307000),((.product 61 50),83572472),((.product 85 84),50541931),((.product 91 47),738303),((.product 91 41),2814111),((.product 91 43),11564703),((.product 91 45),537959),((.product 69 33),2524936),((.product 69 32),4808875),((.product 69 17),3202632),((.product 69 25),25090933),((.product 61 15),2283707),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),14532)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨10656,6,338426668,⟨2,[(85,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14640,7,70528849,⟨2,[(87,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨1615,8,23651786,⟨2,[(61,2),(84,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨5663,8,124009252,⟨2,[(88,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,8,44739046,⟨2,[(84,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨14512,8,398644398,⟨2,[(89,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩],[((.product 87 49),2900136),((.product 61 20),1365122),((.product 69 41),9747404),((.product 69 20),4230102),((.product 69 16),592305),((.product 61 38),9499967),((.product 69 36),786374),((.product 54 27),10853375),((.product 69 27),459523),((.product 89 86),2094318),((.product 84 69),37147542),((.product 89 66),110231092),((.product 89 69),4418544),((.product 87 54),32672344),((.product 90 84),25997243),((.product 90 87),3725915),((.product 84 63),33906524),((.product 85 72),13948470),((.product 87 72),25150155),((.product 87 75),135800),((.product 58 34),6525),((.product 58 16),482693),((.product 58 27),21085778),((.product 89 67),79726107),((.product 88 2),2380305),((.product 85 58),3399642),((.product 84 70),5373752),((.product 87 58),29649282),((.product 87 70),1629595),((.product 58 0),1955719),((.product 73 27),608662),((.product 87 73),24413118),((.product 84 76),12921542),((.product 89 82),19005972),((.product 63 4),45119401),((.product 88 79),31026584),((.product 79 54),65298509),((.product 83 79),28372892),((.product 87 77),5645282),((.product 63 8),144640716),((.product 70 8),244430341),((.product 56 4),72320359),((.product 54 10),5675642),((.product 72 10),57429291),((.product 58 10),17392753),((.product 73 10),43620698),((.product 54 12),62639728),((.product 60 10),4466297),((.product 77 77),43735610),((.product 77 56),84453453),((.product 56 56),9755542),((.product 70 56),12131427),((.product 58 56),25572610),((.product 57 56),26496003),((.product 77 52),543198),((.product 75 56),7474823),((.product 89 8),37280545),((.product 60 4),79312339),((.product 87 78),60355),((.product 84 79),8702197),((.product 83 70),663909),((.product 88 82),67459299),((.product 84 4),53791695),((.product 76 59),211244),((.product 74 73),7827032),((.product 73 63),50637567),((.product 90 73),27181976),((.product 86 73),467754),((.product 73 33),2193896),((.product 73 25),6107654),((.product 73 14),1444696),((.product 70 70),1448529),((.product 75 52),30178),((.product 90 58),41679032),((.product 70 54),21748742),((.product 67 54),9835062),((.product 69 57),8634929),((.product 86 58),6541790),((.product 89 2),56146445),((.product 58 14),12775130),((.product 72 63),62951806),((.product 90 72),22387800),((.product 75 69),2720103),((.product 72 33),3563031),((.product 72 25),8102992),((.product 72 14),72426),((.product 90 54),12566592),((.product 90 61),79617135),((.product 69 54),33445079),((.product 86 54),3494219),((.product 89 0),30712305),((.product 88 69),21303957),((.product 89 89),529804),((.product 89 84),14672424),((.product 61 50),82206150),((.product 69 33),559688),((.product 61 26),5011374),((.product 54 25),38145515),((.square #[-7,0,-1,5,-1,-4,-8,-3,-7,12,9,6,-2,1]),30178)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1871 (.cut 10417 (.normal d0) (.cut 11173 (.normal d1) (.cut 10917 (.normal d2) (.cut 10416 (.normal d3) (.normal d4))))) (.cut 4666 (.cut 11461 (.normal d5) (.normal d6)) (.normal d7)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1871)).push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 1871)).push (flip (cutRow 10417))).push (cutRow 11173))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 1871)).push (flip (cutRow 10417))).push (flip (cutRow 11173))).push (cutRow 10917))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((((base.push (cutRow 1871)).push (flip (cutRow 10417))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (cutRow 10416))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (cutRow 1871)).push (flip (cutRow 10417))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (flip (cutRow 10416)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 1871))).push (cutRow 4666)).push (cutRow 11461))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(((base.push (flip (cutRow 1871))).push (cutRow 4666)).push (flip (cutRow 11461)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 52 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 52 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=((base.push (flip (cutRow 1871))).push (flip (cutRow 4666)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 53 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 53 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩),p7⟩)⟩)
end H14Root10400.C032

namespace H14Root10400.C033
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(1,16383,-2,4671),(1,16383,-2,14154)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1991,3,1400,⟨2,[(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨4639,10,1400,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,5800,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14560,4,1400,⟨2,[(92,1)]⟩,⟨2,[(61,2),(92,1)]⟩⟩,⟨5903,4,500,⟨2,[(61,2),(92,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨1807,4,500,⟨2,[(61,2),(92,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1807,7,1000,⟨2,[(61,2),(92,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 43 25),189),((.product 47 25),67),((.product 61 48),80),((.product 61 34),80),((.product 61 27),460),((.product 50 0),500),((.product 62 0),500),((.product 69 0),400),((.product 63 24),40),((.product 63 41),120),((.product 63 27),140),((.product 90 63),100),((.product 50 2),500),((.product 62 2),100),((.product 68 2),800),((.product 70 0),400),((.product 82 46),190),((.product 82 45),45),((.product 82 22),110),((.product 82 35),280),((.product 83 0),400),((.product 89 6),3600),((.product 91 6),700),((.product 82 6),950),((.product 50 8),500),((.product 68 8),3400),((.product 69 8),1000),((.product 71 8),1400),((.product 70 8),600),((.product 83 8),1000),((.product 82 10),550),((.product 64 8),1900),((.product 60 6),5800),((.product 64 2),400),((.product 82 30),190),((.product 82 29),45),((.product 92 2),500),((.product 89 63),100),((.product 69 61),400),((.product 92 0),500),((.product 92 35),70),((.product 92 27),50),((.product 92 47),70),((.product 92 43),90),((.product 92 28),70),((.product 47 27),83),((.product 43 27),117),((.product 47 47),31),((.product 47 43),241),((.product 43 43),232)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10720,10,522278649,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10469,4,378714948,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10405,4,99006403,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 61 28),15779201),((.product 61 43),5671892),((.product 92 34),5280636),((.product 61 34),37548245),((.product 94 28),26094944),((.product 92 35),35744756),((.product 94 35),34328108),((.five 2026489426),3447),((.five 2026489427),2696),((.product 50 0),3435637),((.product 94 0),28509605),((.product 63 41),40381541),((.product 63 48),22737028),((.product 63 31),1697505),((.product 63 21),1135792),((.product 63 27),16793111),((.product 63 35),12582027),((.product 87 71),135248399),((.product 50 2),3435637),((.product 61 2),192907927),((.product 94 2),39704129),((.product 82 28),53769044),((.product 84 82),32766615),((.product 88 82),34930448),((.product 82 0),33473173),((.product 90 82),16736586),((.product 82 1),23448885),((.product 64 49),7992934),((.product 89 64),6871274),((.product 64 50),10306911),((.product 91 64),6871274),((.product 64 62),10306911),((.product 79 70),44557297),((.product 64 59),13742548),((.product 89 6),428218150),((.product 91 6),122857143),((.product 93 6),165361007),((.product 28 12),52961802),((.product 60 6),280000000),((.product 88 6),108218150),((.product 79 64),13742548),((.product 87 64),1126076),((.product 91 82),11724442),((.product 92 83),23819828),((.product 82 33),6694635),((.product 82 25),75933760),((.product 94 70),36056525),((.product 88 2),68942371),((.product 93 63),51163612),((.product 86 63),2839479),((.product 89 63),54003091),((.product 63 25),36170457),((.product 71 49),11428571),((.product 93 68),22278649),((.product 90 0),46663723),((.product 94 68),108933539),((.product 92 69),23819828),((.product 92 68),94767057),((.product 89 68),22278649),((.product 87 47),27049680)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1991,3,196957403651,⟨2,[(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨4942,4,31643002028,⟨2,[(68,2),(88,1),(89,1),(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨2101,7,80933062880,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4639,10,174442190670,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,361866125760,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10720,12,154158215010,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 47 25),6752535497),((.product 89 43),489350913),((.product 61 43),63062880325),((.product 89 34),3836206897),((.product 69 28),720081136),((.product 93 44),4059330629),((.product 93 34),4120182556),((.product 89 27),6511156187),((.product 93 27),3204868154),((.product 93 35),425963489),((.five 5602888828),496957),((.product 89 87),7910750507),((.product 68 0),54462474645),((.product 90 69),26470588235),((.product 95 94),28144016227),((.product 63 0),8569979716),((.product 70 28),2763691684),((.product 70 44),22276876268),((.product 89 2),5578093306),((.product 70 0),42799188642),((.product 70 2),31414807303),((.product 82 24),12439148073),((.product 82 20),6394523326),((.product 82 48),12723123732),((.product 82 38),21861054767),((.product 83 0),14655172414),((.product 89 5),40466531440),((.product 89 64),9127789047),((.product 79 68),8924949290),((.product 95 79),15821501013),((.product 93 79),11346348884),((.product 71 64),9127789045),((.product 71 60),25963488844),((.product 89 6),223529411770),((.product 91 6),114300202840),((.product 68 8),310344827585),((.product 63 8),93103448276),((.product 82 8),235927991888),((.product 69 13),65111561864),((.product 71 13),13032454361),((.product 64 13),3904665316),((.product 60 6),287423935087),((.product 94 6),9026369168),((.product 88 6),72312373223),((.product 64 60),16835699798),((.product 64 64),9127789046),((.product 90 79),6693711968),((.product 79 0),20740365106),((.product 87 64),13691683570),((.product 82 62),17469574038),((.product 82 14),32895537525),((.product 90 2),15212981743),((.product 70 62),4437119675),((.product 71 69),12728194726),((.product 92 63),60141987830),((.product 63 26),1825557809),((.product 63 25),8803245436),((.product 93 93),3955375254),((.product 90 90),9888438134),((.product 93 69),6997971602),((.product 94 85),12322515213),((.product 90 87),4944219067),((.product 90 88),4944219067),((.product 92 68),32555780933),((.product 89 89),3955375254),((.product 90 35),415821501),((.product 90 27),8488843813),((.product 90 38),4137931034),((.product 27 0),13955375253),((.product 90 34),5172413793),((.product 90 28),4553752536),((.product 89 32),1683569980),((.product 47 27),6273833671),((.product 43 27),1801217039),((.product 47 47),9855983773),((.product 47 43),6809330629),((.product 43 43),21910750507),((.product 25 25),632860041)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1991,3,138991281,⟨2,[(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨2101,7,142442357,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,10,522258660,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1567,12,138595957,⟨2,[(92,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,12,57711744,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 25),16414222),((.product 47 25),4205503),((.product 43 33),1618572),((.product 88 14),13837158),((.product 88 32),909547),((.product 95 17),4102900),((.product 33 0),22793055),((.product 95 26),1284011),((.product 61 44),24879685),((.product 61 22),5316580),((.product 93 48),3493128),((.product 92 87),12080246),((.product 61 0),85444666),((.product 90 89),5458993),((.product 95 89),20202219),((.product 93 88),2892814),((.product 90 68),1806574),((.product 90 69),9103003),((.product 95 93),32103727),((.product 63 43),1162751),((.product 63 0),2630830),((.product 70 44),2601966),((.product 70 0),88644657),((.product 90 70),7393492),((.product 82 45),3157776),((.product 82 48),17745274),((.product 82 16),12635540),((.product 82 39),3061946),((.product 82 35),21580555),((.product 89 64),6730818),((.product 79 70),219297046),((.product 89 6),169194303),((.product 91 6),142926406),((.product 52 6),146861530),((.product 83 6),39498404),((.product 61 8),39239204),((.product 68 8),217090991),((.product 69 8),95736820),((.product 50 9),160267),((.product 62 9),181636),((.product 77 9),523538),((.product 79 9),352587),((.product 77 58),14765904),((.product 77 62),566276),((.product 95 80),13426666),((.product 60 6),246798854),((.product 95 6),48570979),((.product 79 0),28772895),((.product 82 59),16245747),((.product 82 55),48805051),((.product 95 4),22647451),((.product 90 4),57630708),((.product 86 82),7654331),((.product 92 82),17267622),((.product 82 30),3379908),((.product 82 49),11156362),((.product 62 59),138898),((.product 73 68),5230273),((.product 89 59),1960213),((.square #[0,0,8,0,-11,12,4,-11,1,-1,0,0,-1,1]),21369),((.product 93 70),6478204),((.product 68 58),12779514),((.product 68 52),13271598),((.product 93 63),53421939),((.product 89 63),57140878),((.product 95 95),5657597),((.product 95 90),23279280),((.product 90 90),6261013),((.product 93 69),12684350),((.product 93 68),99537149),((.product 90 85),9673574),((.product 89 54),1949529),((.product 91 68),9250936),((.product 91 62),69449),((.product 89 68),98658067),((.product 92 61),73785446),((.product 89 50),6661369),((.product 95 39),1336365),((.product 95 16),5439266),((.product 95 34),14532029),((.product 20 0),68380),((.product 88 43),13280121),((.product 93 32),265429),((.product 89 30),459281),((.product 61 26),81202),((.product 89 32),5742806),((.product 89 15),392043),((.product 34 27),127618),((.product 34 34),461629),((.product 47 43),36691762)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1991,3,97857142857,⟨2,[(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨4639,10,39285714286,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,515833333334,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10720,12,84880952380,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10405,4,245714285715,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4954,10,16428571429,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 25),5216666667),((.product 47 33),1257142857),((.product 27 25),4366666667),((.product 61 28),12285714286),((.product 61 24),142857143),((.product 92 47),2970238095),((.product 69 43),11797619048),((.product 92 27),4428571429),((.product 61 35),8714285714),((.five 2026489426),821429),((.five 2026489427),2053571),((.product 92 0),25714285709),((.product 94 0),53571428568),((.product 93 62),7857142857),((.product 63 41),13630952381),((.product 88 71),43154761905),((.product 89 2),11428571428),((.product 61 2),130000000000),((.product 82 44),6333333333),((.product 82 37),47892857143),((.product 82 39),6333333333),((.product 82 35),15107142857),((.product 62 60),15714285714),((.product 79 71),28571428572),((.product 82 78),33392857144),((.product 89 6),300357142857),((.product 91 6),114642857142),((.product 58 6),50000000000),((.product 68 8),390000000002),((.product 63 8),40595238094),((.product 70 8),39285714286),((.product 82 8),37500000003),((.product 77 64),12857142857),((.product 63 9),30297619048),((.product 61 13),158571428571),((.product 93 8),357142857),((.product 60 6),321428571429),((.product 79 0),171428571429),((.product 88 64),23511904762),((.product 83 62),9999999999),((.product 91 82),102916666666),((.product 86 82),982142857),((.product 83 61),158571428572),((.product 82 26),261904762),((.product 71 58),28571428572),((.product 63 57),29702380952),((.product 90 2),11428571429),((.product 87 2),8214285714),((.product 41 2),10285714286),((.product 43 2),17345238095),((.product 94 63),14851190477),((.product 94 71),28928571428),((.product 89 63),30357142858),((.product 89 71),14285714286),((.product 63 15),5940476190),((.product 90 0),53571428568),((.product 69 62),10000000000),((.product 68 62),2857142857),((.product 87 0),1071428571),((.product 90 27),9041666667),((.product 92 25),1642857143),((.product 47 27),14433333333),((.product 47 47),12714285714),((.product 47 43),8278571429),((.product 43 43),5161904762)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1735,3,5894706,⟨2,[(91,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1991,3,249447090,⟨2,[(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨2101,7,166503375,⟨2,[(86,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4639,10,160668103,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,334974354,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10720,12,82512373,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 25),14919927),((.product 47 25),9308545),((.product 43 33),962748),((.product 34 32),74994),((.product 88 14),7040328),((.product 87 14),341111),((.product 94 33),772889),((.product 89 28),935306),((.product 89 42),861140),((.product 89 20),3579835),((.product 89 48),855553),((.product 89 37),89372),((.product 92 87),26023694),((.product 90 89),6433200),((.product 94 89),21051419),((.product 94 61),69786436),((.product 90 68),3890182),((.product 94 62),64204727),((.product 90 69),2694311),((.product 63 47),9504347),((.product 62 1),8459344),((.product 70 44),372269),((.product 82 42),7213102),((.product 82 43),41347768),((.product 82 41),787705),((.product 82 38),2246580),((.product 89 6),123836176),((.product 91 6),94264864),((.product 51 6),66812068),((.product 54 6),73697329),((.product 68 8),230363588),((.product 49 9),491897),((.product 15 9),1802811),((.product 32 9),11461091),((.product 69 9),37322488),((.product 71 9),30167360),((.product 63 9),18330395),((.product 77 9),2427035),((.product 14 13),3112145),((.product 94 13),44932119),((.product 43 13),43062870),((.product 64 9),38659122),((.product 93 9),18625224),((.product 46 9),1673138),((.product 77 62),30053454),((.product 94 6),29219966),((.product 90 6),34378580),((.product 88 6),47519649),((.product 22 6),12958267),((.product 43 6),36917767),((.product 79 0),97785838),((.product 83 70),62638228),((.product 82 71),234098598),((.product 94 4),88438596),((.product 90 4),81630779),((.product 82 30),15472477),((.square #[0,0,8,0,-11,12,4,-11,1,-1,0,0,-1,1]),32418),((.product 88 2),4148627),((.product 94 85),28907111),((.product 90 88),744267),((.product 91 62),4229672),((.product 92 61),48119385),((.product 92 89),4646268),((.product 94 22),829801),((.product 87 47),2932466),((.product 88 47),8794422),((.product 87 43),19811740),((.product 69 26),1753824),((.product 68 26),24163431),((.product 89 18),141968),((.product 89 30),625401),((.product 89 32),11186057),((.product 69 14),40343),((.product 89 15),89372),((.product 61 14),15608994),((.product 47 34),9978),((.product 47 47),5848935),((.product 32 32),450469),((.product 33 25),591668),((.product 32 25),2790269),((.product 25 25),1515082),((.product 89 49),1973138)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨4639,10,74320416,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4671,10,45008676,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,491683054,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1989,1,15292076,⟨2,[(62,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,90017351,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,135026027,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14448,7,51370735,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨14384,7,97281666,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.product 47 26),2874263),((.product 33 28),102256),((.product 43 33),3908849),((.product 61 44),6364372),((.product 61 43),17304800),((.product 61 34),4677848),((.product 62 43),11194910),((.product 62 34),1290920),((.product 62 35),9934066),((.five 5602888828),966),((.product 69 0),92585309),((.product 88 71),10832851),((.product 91 63),13794101),((.product 90 71),11255061),((.product 68 2),75650665),((.product 69 2),54759977),((.product 70 0),37825333),((.product 82 28),9533835),((.product 82 44),10551764),((.product 82 42),784268),((.product 82 24),50903412),((.product 82 47),32115674),((.product 82 35),16090226),((.product 64 26),9934066),((.product 89 64),26344708),((.product 71 60),8062464),((.product 58 5),45008676),((.product 64 58),18264893),((.product 89 6),200832851),((.product 51 6),45020243),((.product 72 6),44997108),((.product 58 6),25517640),((.product 68 8),371023713),((.product 69 8),29843840),((.product 63 9),24187392),((.product 26 13),2454598),((.product 60 6),225829960),((.product 88 6),49861191),((.product 79 79),45008676),((.product 90 64),11255061),((.product 79 0),37825333),((.product 91 79),22504338),((.product 64 34),245228),((.product 64 24),6884905),((.product 83 82),130318103),((.product 82 70),23389242),((.product 89 82),127258531),((.product 82 32),608444),((.product 71 70),2984384),((.product 71 58),39930596),((.product 90 2),37154425),((.product 71 69),19525737),((.product 86 63),13794101),((.product 63 50),14864083),((.product 89 63),12093696),((.product 89 71),23996530),((.product 63 25),13587045),((.product 90 0),37154425),((.product 90 27),6496241),((.product 90 47),2251012),((.product 90 43),2507808),((.product 43 0),43444766),((.product 61 32),2796992),((.product 43 27),3532678),((.product 47 43),21588895)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1991 (.cut 14816 (.normal d0) (.cut 11425 (.cut 14565 (.normal d1) (.cut 10469 (.normal d2) (.normal d3))) (.cut 10405 (.normal d4) (.normal d5)))) (.normal d6))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1991)).push (cutRow 14816))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 36 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 36 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((((base.push (cutRow 1991)).push (flip (cutRow 14816))).push (cutRow 11425)).push (cutRow 14565))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((((base.push (cutRow 1991)).push (flip (cutRow 14816))).push (cutRow 11425)).push (flip (cutRow 14565))).push (cutRow 10469))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((((base.push (cutRow 1991)).push (flip (cutRow 14816))).push (cutRow 11425)).push (flip (cutRow 14565))).push (flip (cutRow 10469)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (cutRow 1991)).push (flip (cutRow 14816))).push (flip (cutRow 11425))).push (cutRow 10405))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((base.push (cutRow 1991)).push (flip (cutRow 14816))).push (flip (cutRow 11425))).push (flip (cutRow 10405)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=(base.push (flip (cutRow 1991)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 53 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 53 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩),p6⟩)
end H14Root10400.C033

namespace H14Root10400.C034
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(1,16383,-2,4671),(-1,16383,2,14154)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10720,10,524470339,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1871,12,155561441,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1871,7,144438559,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨10416,12,175529661,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.five 5602888828),4375),((.five 2026489427),1236),((.product 88 61),12235170),((.product 88 62),17081568),((.product 88 71),3575212),((.product 82 48),23445445),((.product 82 37),274100),((.product 82 22),11440678),((.product 82 21),12004767),((.product 82 19),12278867),((.product 82 35),13391155),((.product 64 62),14300847),((.product 79 62),42902542),((.product 71 64),20656780),((.product 78 71),41313559),((.product 82 78),61394333),((.product 89 6),174725238),((.product 91 6),262235169),((.product 73 6),175019862),((.product 83 6),174430614),((.product 68 8),524470339),((.product 77 62),14300847),((.product 88 6),87509931),((.product 82 54),55832892),((.product 82 33),12278867),((.product 73 71),20656780),((.product 76 62),14300847),((.product 73 62),14300847),((.product 71 70),20656780),((.product 71 71),6355932),((.product 71 69),20656780),((.product 91 71),10328390),((.product 71 49),953390),((.product 90 62),7150424),((.product 91 62),14300847),((.product 61 61),26059322),((.product 61 25),12235169),((.product 47 43),3701536),((.product 43 43),1298464),((.product 62 49),2542373)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4639,10,118867925,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,500000000,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14448,7,140566038,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨1871,7,240566038,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩],[((.product 43 25),2075472),((.product 28 26),4811321),((.product 47 26),815514),((.product 27 25),4811321),((.product 62 47),1111111),((.product 69 43),6320755),((.product 69 35),2641509),((.five 5602888828),967),((.product 63 38),1981132),((.product 92 71),4952830),((.product 71 2),12596087),((.product 82 44),8018868),((.product 82 24),7662474),((.product 82 41),1174004),((.product 82 20),14643606),((.product 82 22),6981132),((.product 82 35),43123690),((.product 82 3),15880503),((.product 89 64),24764151),((.product 79 71),53773585),((.product 78 71),4245283),((.product 79 63),40566038),((.product 82 81),24161426),((.product 89 6),132547170),((.product 61 6),45283019),((.product 91 6),203301887),((.product 73 6),166037736),((.product 68 8),482075472),((.product 77 6),17924528),((.product 71 9),53773585),((.product 63 9),49528302),((.product 64 9),49528302),((.product 43 8),43113208),((.product 79 6),10377358),((.product 88 6),217452830),((.product 79 64),14622642),((.product 64 2),15897973),((.product 64 38),1981132),((.product 64 48),5188679),((.product 82 52),15880503),((.product 82 32),7798742),((.product 82 26),30555556),((.product 92 2),49528302),((.product 27 2),3179595),((.product 47 2),13661775),((.product 44 2),3584906),((.product 71 62),114622642),((.product 89 63),24764151),((.product 89 71),26886792),((.product 92 0),49528302),((.product 92 47),162474),((.product 92 43),4790356),((.product 44 0),3584906),((.product 62 32),1792453),((.product 61 32),1792453),((.product 47 47),9467505)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1807,7,150000000,⟨2,[(63,2),(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,9615385,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,161538462,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4671,10,19230769,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,519230769,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1871,12,140384615,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 25),8076923),((.product 61 27),3846154),((.five 5602888828),2692),((.product 88 62),31730769),((.product 84 71),10256410),((.product 88 71),11858974),((.product 82 44),43115385),((.product 82 24),55307692),((.product 82 48),8346154),((.product 63 4),19230769),((.product 79 61),19230769),((.product 79 62),38461538),((.product 62 60),57692308),((.product 79 71),17692308),((.product 71 60),57692308),((.product 58 5),19230769),((.product 89 6),228846154),((.product 72 6),130769231),((.product 82 7),20384615),((.product 32 8),3333333),((.product 68 8),415384615),((.product 69 8),43589744),((.product 70 8),43589744),((.product 82 8),8076923),((.product 83 8),24358974),((.product 64 8),58974359),((.product 27 8),1794872),((.product 38 8),3846154),((.product 60 6),307692308),((.product 91 79),9615385),((.product 83 71),20769231),((.product 89 82),138269231),((.product 82 26),4153846),((.product 89 71),28846154),((.product 92 61),9615385),((.product 89 62),28846154),((.product 61 61),82692308),((.product 47 47),7100000),((.product 43 43),7130769)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1807,7,142857143,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,14285714,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,171428571,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4671,10,28571429,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,514285714,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨1871,12,128571429,⟨2,[(61,2),(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 43 25),4571429),((.product 61 27),5714286),((.five 5602888828),2857),((.product 88 62),28571429),((.product 87 62),7142857),((.product 92 62),14285714),((.product 84 71),14285714),((.product 88 71),7142857),((.product 82 46),2142857),((.product 82 44),42500000),((.product 82 24),40000000),((.product 82 20),2857143),((.product 82 48),2500000),((.product 82 27),1428571),((.product 63 4),28571429),((.product 79 61),28571429),((.product 79 62),28571429),((.product 62 60),57142857),((.product 71 60),57142857),((.product 79 58),28571429),((.product 89 6),228571429),((.product 93 6),28571429),((.product 72 6),114285714),((.product 68 8),485714286),((.product 90 8),14285714),((.product 64 8),57142857),((.product 60 6),342857143),((.product 91 79),14285714),((.product 82 58),53571429),((.product 83 71),28571429),((.product 93 82),21428571),((.product 89 82),119642857),((.product 82 33),2142857),((.product 89 71),28571429),((.product 89 62),28571429),((.product 92 35),2857143),((.product 92 47),6071429),((.product 92 43),5357143),((.product 61 25),14285714),((.product 47 47),8500000),((.product 43 43),9785714)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1807,7,192014486920,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,54619770875,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,84846648702,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,47597635286,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨4639,10,52111713482,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨4671,10,57338738125,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,477957946023,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨2225,13,2248123049,⟨2,[(90,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨2229,13,28545970250,⟨2,[(90,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5966,13,2718967301,⟨2,[(93,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 26),146423996),((.product 43 33),1581566917),((.product 27 25),1474143119),((.product 93 25),23542213),((.product 93 26),1038833882),((.product 61 44),3633767835),((.product 62 28),21230919631),((.product 69 47),6397689763),((.product 61 38),286017027),((.product 61 27),14022604203),((.product 61 35),4964015887),((.product 62 35),18753014747),((.product 69 35),15014378834),((.five 5602888828),1706661),((.product 94 89),5485393527),((.product 94 61),25511699954),((.product 91 89),1),((.product 63 44),1436290008),((.product 63 39),3),((.product 63 38),5177150717),((.product 93 71),37653658141),((.product 33 2),449624604),((.product 82 28),14659616203),((.product 82 24),51536616208),((.product 82 48),40068868590),((.product 82 47),14095743532),((.product 82 35),14095743527),((.product 89 64),6909804803),((.product 62 60),36),((.product 71 60),14255292728),((.product 83 79),6),((.product 89 6),188867690365),((.product 68 8),383186955032),((.product 77 6),63976897728),((.product 79 9),57338738101),((.product 64 9),13819609556),((.product 94 9),10970787090),((.product 77 77),10),((.product 77 71),43083445335),((.product 60 6),7196151662),((.product 92 6),112842522529),((.product 94 6),62864742765),((.product 88 6),34893422829),((.product 93 5),28425324528),((.product 91 79),28669369056),((.product 87 79),1),((.product 94 5),58356282535),((.product 64 41),6158818654),((.product 64 43),33593131409),((.product 89 82),128841540527),((.product 82 26),15644135036),((.product 93 3),7),((.product 88 2),2483545164),((.product 38 2),637962312),((.product 75 72),2),((.product 90 72),1),((.product 86 72),1),((.product 89 63),18),((.product 89 71),7127646380),((.product 93 93),679741825),((.product 92 92),10591394954),((.product 90 62),2413055517),((.product 68 62),44613702841),((.product 93 27),224812303),((.product 94 38),4508454710),((.product 93 48),2903405940),((.product 93 43),12229712474),((.product 92 47),39118694),((.product 92 43),8505040386),((.product 92 44),888628251),((.product 94 47),5465711194),((.product 94 43),11738330706),((.product 69 26),2668545642),((.product 61 32),6397689767),((.product 61 14),257776437),((.product 47 43),12676719875),((.product 43 43),6725204566),((.product 26 26),57203405)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1807,7,146120059,⟨2,[(94,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,93411420,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,148169839,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4671,10,120937042,⟨2,[(89,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,10,491361640,⟨2,[(88,1)]⟩,⟨2,[(89,1)]⟩⟩],[((.product 44 26),93704),((.product 61 44),21200586),((.product 61 35),1874085),((.product 62 35),8081991),((.five 2026489427),688),((.product 94 0),49633968),((.product 88 63),10688141),((.product 94 2),49633968),((.product 82 24),52825769),((.product 82 43),18330893),((.product 82 48),39472914),((.product 82 47),12064422),((.product 82 35),12064422),((.product 64 26),10073206),((.product 89 64),34553441),((.product 71 60),66764275),((.product 64 58),39531479),((.product 89 6),178916545),((.product 32 8),52415813),((.product 33 8),5036603),((.product 94 8),60761347),((.product 69 8),19326501),((.product 90 8),92386530),((.product 63 9),11713031),((.product 64 9),9956076),((.product 93 8),22254758),((.product 35 8),819912),((.product 60 6),239531479),((.product 88 6),45387994),((.product 91 79),60468521),((.product 79 27),16163982),((.product 79 22),24187408),((.product 64 43),17569546),((.product 64 24),3923865),((.product 89 82),132064422),((.product 82 26),17979502),((.product 93 2),20204978),((.product 47 2),17276720),((.product 28 2),7906296),((.product 89 63),5856515),((.product 71 61),36017570),((.product 89 71),33382138),((.product 63 25),22254758),((.product 63 14),3748170),((.product 92 0),20204978),((.product 94 61),9370425),((.product 47 0),17276720),((.product 43 0),7906296),((.product 43 27),2834553),((.product 47 43),7109810),((.product 47 28),527086),((.product 44 43),2670571)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1959 (.cut 10417 (.normal d0) (.normal d1)) (.cut 10421 (.normal d2) (.cut 10417 (.normal d3) (.cut 10480 (.normal d4) (.normal d5)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1959)).push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (cutRow 1959)).push (flip (cutRow 10417)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 1959))).push (cutRow 10421))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (flip (cutRow 1959))).push (flip (cutRow 10421))).push (cutRow 10417))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 1959))).push (flip (cutRow 10421))).push (flip (cutRow 10417))).push (cutRow 10480))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((base.push (flip (cutRow 1959))).push (flip (cutRow 10421))).push (flip (cutRow 10417))).push (flip (cutRow 10480)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)⟩)
end H14Root10400.C034

namespace H14Root10400.C035
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(1,16383,-2,14390),(1,16383,-2,14532)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5215,9,50000000,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,250000000,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,325000000,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,7,175000000,⟨2,[(93,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5903,4,100000000,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,4,100000000,⟨2,[(84,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 47 25),1500000),((.product 27 25),2500000),((.product 25 0),2500000),((.product 61 43),32500000),((.five 5602888828),1875),((.product 93 0),25000000),((.product 25 2),2500000),((.product 93 2),25000000),((.product 82 21),17333333),((.product 82 36),17333333),((.product 87 82),50000000),((.product 82 0),63333333),((.product 90 64),25000000),((.product 90 79),12500000),((.product 64 61),37500000),((.product 79 62),25000000),((.product 90 6),87500000),((.product 54 6),100000000),((.product 32 8),7500000),((.product 68 8),337500000),((.product 69 8),100000000),((.product 70 8),100000000),((.product 64 56),50000000),((.product 56 6),125000000),((.product 61 12),37500000),((.product 71 56),25000000),((.product 27 8),5000000),((.product 28 8),10000000),((.product 91 6),25000000),((.product 88 6),44166667),((.product 79 79),25000000),((.product 79 2),50000000),((.product 79 0),75000000),((.product 87 5),118333333),((.product 88 79),144166667),((.product 84 79),12500000),((.product 83 54),25000000),((.product 82 54),125000000),((.product 90 82),31666667),((.product 82 49),1500000),((.product 71 71),25000000),((.product 71 62),25000000),((.product 93 63),50000000),((.product 90 71),12500000),((.product 61 14),12500000),((.product 47 27),2000000),((.product 43 27),5000000),((.product 47 43),19000000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5215,9,28571428577,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,244571428578,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,241142857120,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1839,4,10285714285,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1839,7,18285714289,⟨2,[(94,1)]⟩,⟨5,[(48,1)]⟩⟩,⟨1807,7,142857142860,⟨2,[(94,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1807,12,114285714283,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10480,12,200000000007,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 93 32),2857142857),((.product 92 33),2857142857),((.five 5602888828),3428571),((.product 88 62),12000000000),((.product 63 35),1371428571),((.product 88 71),26285714289),((.product 69 2),28571428573),((.product 82 47),34514285714),((.product 82 35),43885714282),((.product 85 82),16571428564),((.product 88 83),143999999980),((.product 82 0),48000000005),((.product 79 49),5942857142),((.product 90 5),13142857142),((.product 90 64),5142857142),((.product 79 71),2285714284),((.product 90 6),58857142848),((.product 94 6),109142857139),((.product 54 6),23999999993),((.product 68 8),457142857141),((.product 82 8),26285714284),((.product 64 56),10285714285),((.product 56 6),119999999987),((.product 61 13),28571428571),((.product 83 77),33142857156),((.product 71 56),79999999991),((.product 91 8),1),((.product 56 54),2),((.product 62 56),69714285718),((.product 47 8),17142857142),((.product 87 6),45142857145),((.product 84 6),49142857142),((.product 64 2),28571428574),((.product 79 1),28571428570),((.product 92 5),12000000001),((.product 87 79),21714285721),((.product 88 64),14285714289),((.product 89 79),1142857143),((.product 83 70),2285714298),((.product 82 62),219428571408),((.product 94 82),25714285712),((.product 83 33),457142857),((.product 82 33),5714285714),((.product 82 25),8000000000),((.product 47 2),3885714288),((.product 43 2),13257142857),((.product 74 71),1),((.product 63 62),6857142857),((.product 90 71),40000000000),((.product 63 25),11200000003),((.product 92 0),14285714284),((.product 94 62),10285714284),((.product 90 62),34857142859),((.product 61 61),24000000000),((.product 43 0),4571428567),((.product 92 43),114285714),((.product 92 44),457142857),((.product 92 28),2857142858),((.product 93 43),571428571),((.product 93 28),2857142857)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨10656,9,341176471,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,97478992,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,7,156302521,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1807,12,156302521,⟨2,[(61,2),(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10480,12,206722689,⟨2,[(93,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨10416,12,13445378,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14388,7,28571429,⟨2,[(91,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.product 89 61),14285714),((.product 94 90),27731092),((.product 88 68),22383499),((.product 87 68),22154316),((.product 93 68),14285714),((.product 61 0),15126050),((.product 94 54),32773109),((.product 92 69),14285714),((.product 69 0),20168067),((.product 63 43),11092437),((.product 63 41),5714286),((.product 87 63),14285714),((.product 69 2),20168067),((.product 82 28),10634072),((.product 82 45),12895340),((.product 82 43),9381207),((.product 82 47),9075630),((.product 82 37),10267380),((.product 82 36),10267380),((.product 82 27),9106188),((.product 82 35),366692),((.product 79 63),60504202),((.product 90 6),35294118),((.product 54 6),52100840),((.product 88 77),58823529),((.product 94 56),6722689),((.product 92 56),2521008),((.product 68 8),270588235),((.product 69 8),68907563),((.product 70 8),50420168),((.product 94 13),2100840),((.product 92 9),2521008),((.product 56 56),48739496),((.product 71 56),18487395),((.product 62 56),23529412),((.product 77 61),60504202),((.product 61 56),33613445),((.product 56 50),5042017),((.product 90 56),57983193),((.product 92 6),35294118),((.product 93 6),23529412),((.product 88 79),5042017),((.product 82 62),64476700),((.product 82 33),4033613),((.product 82 14),12895340),((.product 70 61),31932773),((.product 74 61),28571429),((.product 63 33),1680672),((.product 94 0),28571429),((.product 68 61),48739496),((.product 90 62),2521008),((.product 94 92),17647059),((.product 92 88),5882353),((.product 94 93),10504202),((.product 94 87),20187166),((.product 94 94),2731092),((.product 94 88),63636364),((.product 90 61),11764706),((.product 90 50),2521008),((.product 90 90),16806723),((.product 47 0),5042017),((.product 94 20),1344538),((.product 94 41),3277311)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1551,7,17700,⟨5,[(25,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14704,7,17700,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨5151,9,17700,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,9,92000,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,114400,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 25),5944),((.product 47 33),732),((.product 27 25),1140),((.product 25 0),8940),((.product 88 18),450),((.product 95 26),1050),((.product 95 33),1830),((.product 61 45),520),((.product 61 48),5580),((.product 93 61),18750),((.product 95 61),6450),((.product 85 54),6600),((.product 61 0),15600),((.product 82 46),3220),((.product 82 20),6880),((.product 82 21),6880),((.product 82 36),3660),((.product 88 83),200),((.product 63 4),17700),((.product 82 2),23900),((.product 78 61),32400),((.product 90 6),29200),((.product 50 6),5300),((.product 61 6),11400),((.product 63 6),7900),((.product 74 6),5300),((.product 61 7),21000),((.product 80 61),17200),((.product 69 8),187500),((.product 63 8),42900),((.product 56 6),55800),((.product 77 6),2600),((.product 63 13),18300),((.product 95 8),85800),((.product 27 8),25260),((.product 60 6),10600),((.product 78 6),15700),((.product 87 5),18400),((.product 86 82),8050),((.product 88 2),1650),((.product 90 63),9150),((.product 63 18),3660),((.product 69 54),15600),((.product 90 69),9150),((.product 88 88),825),((.product 89 88),4425),((.product 95 36),1050),((.product 94 27),1830),((.product 95 37),1050),((.product 95 44),1050),((.product 94 47),810),((.product 88 44),14820),((.product 69 18),540),((.product 48 47),732),((.product 47 43),7436),((.product 33 25),2820),((.product 25 25),1956)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 5903 (.normal d0) (.cut 1839 (.normal d1) (.cut 1835 (.normal d2) (.normal d3))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 5903))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 5903))).push (cutRow 1839))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 5903))).push (flip (cutRow 1839))).push (cutRow 1835))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (flip (cutRow 5903))).push (flip (cutRow 1839))).push (flip (cutRow 1835)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 41 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 41 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩)
end H14Root10400.C035

namespace H14Root10400.C036
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(1,16383,-2,14390),(-1,16383,2,14532),(1,16383,-2,11493)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14448,7,217922078,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨10656,9,291048763,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,189860328,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5466,9,2337662,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10405,9,192717471,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10469,9,106113698,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 26 0),51948),((.product 92 43),337662),((.product 92 47),129870),((.product 61 34),29103896),((.product 61 27),25127787),((.five 5602888828),4834),((.five 5602848203),188),((.product 63 42),5885200),((.product 63 41),23919995),((.product 63 48),21166748),((.product 94 71),5129870),((.product 82 47),29846484),((.product 82 21),5430777),((.product 82 39),5430777),((.product 82 35),32904803),((.product 88 83),68490566),((.product 82 4),10530507),((.product 79 49),1298701),((.product 64 61),1720779),((.product 64 62),68701299),((.product 93 5),221461039),((.product 71 64),62564935),((.product 83 79),1298701),((.product 92 6),107337662),((.product 93 6),50644450),((.product 68 8),182077922),((.product 77 64),8961039),((.product 63 11),140844156),((.product 62 13),8051948),((.product 83 56),1298701),((.product 77 71),2077922),((.product 71 56),10259740),((.product 62 56),2337662),((.product 91 6),4935065),((.product 47 6),1428571),((.product 87 79),22024014),((.product 88 5),71401005),((.product 82 18),5171037),((.product 82 26),40415707),((.product 82 14),7510904),((.product 82 49),4332026),((.product 70 62),909091),((.product 71 71),66493506),((.product 71 68),2077922),((.product 71 62),76136364),((.product 71 50),1168831),((.product 63 26),123377),((.product 63 25),17313771),((.product 93 62),1168831),((.product 92 62),584416),((.product 69 61),96515560),((.product 43 0),1116883),((.product 61 33),9567018),((.product 92 25),116883)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5151,9,21757194,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5215,9,21485105,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,344758273,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,55241727,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨794,12,230863163,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨827,12,348841,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10469,12,325545697,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 92 47),5371276),((.product 94 28),10714326),((.product 94 34),5796433),((.product 94 31),8260741),((.product 94 21),82322),((.five 5602888828),7000),((.product 96 0),13055425),((.product 61 0),72946673),((.product 62 0),28291044),((.product 93 89),10989487),((.product 97 94),23406757),((.product 99 94),23612563),((.product 63 47),29921258),((.product 63 27),38703080),((.product 88 71),41188004),((.product 89 74),174420),((.product 92 2),13229845),((.product 82 45),8594042),((.product 82 43),44373711),((.product 82 47),5388406),((.product 82 37),30871124),((.product 82 36),30871124),((.product 87 82),18416213),((.product 83 0),177573609),((.product 82 2),37231293),((.product 90 64),108090315),((.product 64 61),62772848),((.product 92 64),1255855),((.product 93 64),21643563),((.product 94 5),86307735),((.product 63 5),189257447),((.product 73 64),80000000),((.product 83 79),79651159),((.product 93 6),75293645),((.product 75 6),21136265),((.product 96 8),58378850),((.product 92 8),11633604),((.product 68 8),60173229),((.product 70 8),14281075),((.product 79 56),79651159),((.product 56 6),193756622),((.product 63 56),29257447),((.product 71 56),41046522),((.product 89 8),35606002),((.product 87 6),45012529),((.product 99 64),40000000),((.product 95 79),174420),((.product 87 64),71887227),((.product 87 5),80322442),((.product 88 79),59117991),((.product 88 64),48112773),((.product 93 82),9859002),((.product 82 33),8594042),((.product 82 25),52407838),((.product 71 70),118688123),((.product 94 71),24848015),((.product 92 71),8644972),((.product 96 63),5371276),((.product 63 18),34148511),((.product 94 69),52300492),((.product 94 68),28307513),((.product 94 62),15046436),((.product 93 68),53742551),((.product 96 93),1724058),((.product 92 62),4115422),((.product 90 69),36408860),((.product 89 0),60756199),((.product 90 68),67019927),((.product 96 90),19015005),((.product 89 88),10192573),((.product 27 0),28291044),((.product 93 33),1120302),((.product 94 32),2375795)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14390,7,61523028468,⟨2,[(91,1)]⟩,⟨8,[(56,4),(61,4),(63,2),(88,3),(93,1),(94,1),(97,1),(99,3)]⟩⟩,⟨10656,9,459734607221,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,108438449003,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨794,12,73686922061,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨795,12,45570744401,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10469,12,230412068269,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11493,12,20634180579,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 91 26),8277006151),((.product 61 28),13387923810),((.product 92 46),7155653952),((.product 61 34),4554849130),((.product 99 28),2524425974),((.product 99 42),3589375960),((.product 93 28),16544913948),((.product 99 23),6730478575),((.product 94 23),13301716783),((.product 99 22),8489015697),((.product 99 31),1270033979),((.product 99 16),3581784573),((.five 5602879428),128231),((.five 5602888827),2878385),((.five 2026501902),3369653),((.five 2026501977),391519),((.five 5602888803),232212),((.product 96 84),3953573138),((.product 69 0),36629738738),((.product 93 89),26285743472),((.product 97 94),11292959812),((.product 91 61),33456716072),((.product 91 69),7271358973),((.product 71 47),9740370904),((.product 71 40),2293997782),((.product 74 23),8927062780),((.product 75 28),11460153941),((.product 63 16),14052441294),((.product 97 63),16763739858),((.product 91 72),20300440064),((.product 71 2),37734550788),((.product 76 35),666806499),((.product 82 28),14739895307),((.product 82 47),21826665266),((.product 82 38),16276055882),((.product 82 27),4755204821),((.product 97 82),5328484068),((.product 83 0),22984029363),((.product 74 4),71556539516),((.product 82 2),112496273893),((.product 79 32),6753621328),((.product 64 63),16552095787),((.product 73 64),45691194131),((.product 92 6),38113216290),((.product 63 7),37873188834),((.product 33 8),6044954705),((.product 56 24),11070184995),((.product 68 8),10476454557),((.product 69 8),17811352310),((.product 71 8),7051079555),((.product 70 8),84074845841),((.product 82 8),38292975280),((.product 94 10),49013375754),((.product 74 11),22774245652),((.product 92 13),24391146931),((.product 34 10),7095858425),((.product 56 56),47051778309),((.product 64 8),27661205912),((.product 71 56),57218789073),((.product 98 56),62200130924),((.product 56 50),88200729331),((.product 91 7),11384792608),((.product 81 79),56542352289),((.product 64 4),44675185964),((.product 79 0),208648803214),((.product 97 64),37809764899),((.product 84 64),58792338170),((.product 79 38),3777807373),((.product 79 16),2547600552),((.product 82 72),26996675811),((.product 92 83),5964008329),((.product 97 2),24772431469),((.product 27 2),54532053811),((.product 45 2),10369650114),((.product 71 63),38935099531),((.product 93 71),71725615132),((.product 99 63),26894770686),((.product 96 55),1941435806),((.product 63 26),17132933184),((.product 94 65),5486517048),((.product 69 54),14542717945),((.product 90 69),169641199823),((.product 96 90),24793440857),((.product 38 0),14676808792),((.product 91 21),8220048314),((.product 87 41),1454271795),((.product 88 42),3444354880),((.product 94 33),30553511990),((.product 99 18),11932834583),((.product 94 26),3939558718),((.product 93 32),4898626675),((.product 99 32),3773613776),((.product 92 26),1561539475),((.product 92 25),4803392371),((.product 94 49),2205097117)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10656,9,333333333,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨826,12,333333333,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11493,12,333333333,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 98 17),11253742),((.product 98 26),19433272),((.product 91 25),13424962),((.product 93 28),54377151),((.product 94 43),12641915),((.product 93 48),3090425),((.product 93 40),6059565),((.product 94 37),13395360),((.product 94 31),9320557),((.product 94 19),21851704),((.product 93 36),12829496),((.product 94 27),14025776),((.product 94 35),18751235),((.five 5602888828),16989),((.five 5602888803),2678),((.product 92 0),227640146),((.product 71 20),30944079),((.product 63 20),5204209),((.product 87 71),77890386),((.product 74 0),400000000),((.product 49 2),13868616),((.product 33 2),15524525),((.product 50 2),34810833),((.product 51 2),98092086),((.product 61 4),35720625),((.product 83 0),4820788),((.product 91 82),117547873),((.product 79 49),3968854),((.product 64 18),48337857),((.product 96 64),49142142),((.product 64 53),44907214),((.product 92 64),3642781),((.product 71 64),7414739),((.product 63 5),167624075),((.product 78 63),49375084),((.product 79 70),37457915),((.product 76 64),105569848),((.product 54 6),177792353),((.product 93 6),26708900),((.product 63 6),93094829),((.product 72 6),38271385),((.product 96 8),139026520),((.product 56 2),131529564),((.product 56 6),183936262),((.product 93 9),29361016),((.product 94 10),33120029),((.product 71 13),75808910),((.product 91 13),22553225),((.product 91 11),22553225),((.product 79 10),68275668),((.product 98 10),65459463),((.product 83 56),37457915),((.product 98 8),30747969),((.product 80 2),184738495),((.product 79 60),112995374),((.product 79 78),37457915),((.product 79 0),637721297),((.product 64 0),427563448),((.product 98 5),61106675),((.product 97 64),105502891),((.product 64 37),21552697),((.product 64 20),6892549),((.product 94 70),120063883),((.product 69 63),16504189),((.product 63 54),50337341),((.product 71 54),37834888),((.product 65 63),32870896),((.product 63 53),68843377),((.product 98 1),19319830),((.product 74 61),2204649),((.product 96 63),2527189),((.product 71 50),93205567),((.product 93 62),252102527),((.product 96 93),38450304),((.product 61 54),83075189),((.product 90 68),128762212),((.product 90 90),29560581),((.product 91 21),11005658),((.product 91 22),16950900),((.product 91 48),415608),((.product 91 20),28270702),((.product 91 28),9558080),((.product 98 21),18395433),((.product 98 43),22214550),((.product 94 18),16544878),((.product 93 32),7580891),((.product 94 17),3949643),((.product 61 26),16510063)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5151,9,53333333,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10656,9,376374269,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,23625731,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨794,12,176491228,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨795,12,16491228,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10469,12,353684211,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 92 35),6596491),((.product 94 27),1497076),((.product 93 35),3333333),((.five 5602888828),7000),((.product 97 0),8245614),((.product 93 89),25701754),((.product 63 28),18491228),((.product 63 43),34573099),((.product 63 48),20280702),((.product 63 27),48526316),((.product 63 35),690058),((.product 88 71),12163743),((.product 85 63),4912281),((.product 63 0),48771930),((.product 96 2),16491228),((.product 94 2),50643275),((.product 82 24),50416040),((.product 82 47),64584795),((.product 82 36),4090226),((.product 82 27),46979114),((.product 82 35),35913116),((.product 95 82),2339181),((.product 93 64),123333333),((.product 79 74),11812865),((.product 72 64),20350877),((.product 64 55),59649123),((.product 73 64),80000000),((.product 83 79),72280702),((.product 83 78),3859649),((.product 93 6),76081871),((.product 82 7),9874687),((.product 96 8),36842105),((.product 68 8),46315789),((.product 79 56),73784461),((.product 56 6),183625731),((.product 94 10),12222222),((.product 83 10),44561404),((.product 63 11),36140351),((.product 93 13),25087719),((.product 94 13),21169591),((.product 64 10),163976608),((.product 83 56),2355890),((.product 71 56),76023392),((.product 94 56),32865497),((.product 88 6),27309942),((.product 79 0),108187135),((.product 88 64),8187135),((.product 88 5),129883041),((.product 82 59),15772765),((.product 83 71),12631579),((.product 96 83),5906433),((.product 82 18),11602339),((.product 82 25),46786967),((.product 82 49),516291),((.product 73 70),3859649),((.product 97 70),1929825),((.product 70 61),36140351),((.product 89 2),24327485),((.product 71 68),90175439),((.product 92 71),11345029),((.product 96 63),8245614),((.product 63 18),23578947),((.product 93 69),20000000),((.product 94 68),21695906),((.product 96 93),18040936),((.product 95 0),8245614),((.product 90 68),111754386),((.product 96 90),7660819),((.product 94 32),12900585),((.product 94 29),10280702),((.product 92 26),1649123)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1807,7,40000000,⟨40,[(14,2),(63,30),(74,10),(85,5),(93,10),(94,10)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,107200000,⟨2,[(63,2),(93,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨5215,9,56800000,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,382400000,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,155200000,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨794,12,66400000,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10469,12,192000000,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 94 44),3168000),((.product 94 20),9248000),((.product 94 34),496000),((.product 94 35),3664000),((.five 5602888828),8100),((.product 96 50),4800000),((.product 92 89),2400000),((.product 90 0),33200000),((.product 50 0),9600000),((.product 93 89),16600000),((.product 94 89),1720000),((.product 94 88),21240000),((.product 95 94),1840000),((.product 94 0),10800000),((.product 63 21),101818),((.product 63 27),5774545),((.product 63 35),31796364),((.product 96 63),43890909),((.product 84 63),55927273),((.product 88 63),8472727),((.product 71 0),38400000),((.product 63 0),78181818),((.product 82 20),14935273),((.product 82 48),6647273),((.product 82 35),25835636),((.product 84 82),70000000),((.product 87 83),47090909),((.product 82 0),41760000),((.product 82 2),41760000),((.product 64 62),16800000),((.product 93 64),20400000),((.product 79 63),128654545),((.product 90 6),47200000),((.product 92 6),159600000),((.product 68 8),345600000),((.product 82 8),213003636),((.product 77 64),57600000),((.product 89 10),42800000),((.product 82 56),132741818),((.product 63 56),49963636),((.product 77 71),143200000),((.product 91 6),82000000),((.product 96 6),164400000),((.product 64 64),5600000),((.product 79 0),182400000),((.product 87 79),14909091),((.product 85 79),15200000),((.product 88 5),94400000),((.product 89 79),4800000),((.product 83 74),9600000),((.product 93 82),49098182),((.product 94 75),3680000),((.product 94 63),32938182),((.product 93 71),12400000),((.product 71 68),143200000),((.product 92 63),26930909),((.product 92 71),14400000),((.product 63 53),509091),((.product 91 89),2400000),((.product 94 50),30640000),((.product 68 62),57600000),((.product 90 68),67200000),((.product 95 89),2400000),((.product 92 61),12160000),((.product 92 50),4800000),((.product 92 90),10520000),((.product 89 87),12545455),((.product 89 88),12254545),((.product 94 32),12944000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨1871,7,1472000,⟨2,[(74,2),(79,2),(92,1),(93,1),(94,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨5215,9,568000,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,3950000,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,1426000,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨794,12,664000,⟨2,[(92,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10469,12,1920000,⟨2,[(93,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 94 28),55000),((.product 94 41),28400),((.product 94 38),67800),((.product 94 27),400),((.five 5602888828),81),((.product 89 50),48000),((.product 90 0),332000),((.product 50 0),192000),((.product 93 89),166000),((.product 94 87),221500),((.product 94 0),481000),((.product 63 37),272000),((.product 89 71),428000),((.product 88 63),300000),((.product 50 1),96000),((.product 71 0),192000),((.product 63 0),2336000),((.product 63 2),512000),((.product 82 24),273600),((.product 82 43),451200),((.product 82 20),104000),((.product 82 47),217600),((.product 82 37),252800),((.product 82 36),252800),((.product 92 79),48000),((.product 64 62),168000),((.product 93 64),204000),((.product 94 5),529000),((.product 79 63),672000),((.product 92 6),1644000),((.product 95 6),1692000),((.product 93 6),1089000),((.product 73 6),1344000),((.product 68 8),3456000),((.product 63 8),344000),((.product 82 8),528000),((.product 77 64),576000),((.product 56 6),274000),((.product 63 10),408000),((.product 77 71),1432000),((.product 88 6),1499000),((.product 64 64),56000),((.product 87 79),892000),((.product 88 79),409000),((.product 85 79),415000),((.product 89 79),48000),((.product 83 74),96000),((.product 83 63),496000),((.product 93 82),44000),((.product 72 63),400000),((.product 63 63),112000),((.product 93 71),124000),((.product 71 68),1432000),((.product 95 63),480000),((.product 92 63),432000),((.product 92 71),96000),((.product 94 68),507000),((.product 94 92),240500),((.product 68 62),576000),((.product 90 68),672000),((.product 95 50),48000),((.product 92 50),48000),((.product 92 90),166000),((.product 89 88),462000),((.product 94 32),13800),((.product 94 29),47600)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 5466 (.normal d0) (.cut 220 (.cut 159 (.cut 936 (.cut 1671 (.cut 930 (.normal d1) (.normal d2)) (.normal d3)) (.normal d4)) (.normal d5)) (.normal d6)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 5466))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((((((base.push (flip (cutRow 5466))).push (cutRow 220)).push (cutRow 159)).push (cutRow 936)).push (cutRow 1671)).push (cutRow 930))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((((base.push (flip (cutRow 5466))).push (cutRow 220)).push (cutRow 159)).push (cutRow 936)).push (cutRow 1671)).push (flip (cutRow 930)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((((base.push (flip (cutRow 5466))).push (cutRow 220)).push (cutRow 159)).push (cutRow 936)).push (flip (cutRow 1671)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 54 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 54 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 5466))).push (cutRow 220)).push (cutRow 159)).push (flip (cutRow 936)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 5466))).push (cutRow 220)).push (flip (cutRow 159)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((base.push (flip (cutRow 5466))).push (flip (cutRow 220)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 46 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 46 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩),p3⟩),p4⟩),p5⟩),p6⟩)⟩)
end H14Root10400.C036

namespace H14Root10400.C037
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(1,16383,-2,14390),(-1,16383,2,14532),(-1,16383,2,11493)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1807,7,142722269,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14384,7,132095249,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,84618882,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨5151,9,21565155,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5215,9,32552351,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,305327271,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,123841091,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨4890,5,21565155,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨826,12,32552351,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11461,5,103160225,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 47 26),684935),((.product 61 44),5103027),((.product 61 43),6297714),((.product 61 34),12186191),((.product 61 27),1362690),((.product 61 35),1378724),((.five 5602888828),2350),((.product 84 62),1703961),((.product 88 62),21274979),((.product 90 0),1431734),((.product 94 88),50253680),((.product 93 61),9110327),((.product 93 92),13649635),((.product 94 0),5141199),((.product 93 74),2479359),((.product 93 76),10782577),((.product 82 28),1653703),((.product 82 44),12202704),((.product 82 43),60851262),((.product 82 47),45592198),((.product 82 35),13820270),((.product 63 4),48793826),((.product 78 63),35415819),((.product 90 6),12293287),((.product 92 6),17707910),((.product 54 6),42834749),((.product 32 8),15500778),((.product 89 77),17707910),((.product 68 8),127410554),((.product 69 8),60546847),((.product 70 8),60546847),((.product 93 10),49100754),((.product 64 8),73808783),((.product 82 77),8268517),((.product 82 56),207312433),((.product 77 63),32328587),((.product 94 56),5511547),((.product 62 56),78991265),((.product 90 77),12084480),((.product 89 8),31705157),((.product 79 79),11023094),((.product 79 1),32552351),((.product 79 0),57462008),((.product 87 79),56873280),((.product 93 4),15469068),((.product 90 82),113078856),((.product 82 32),1653703),((.product 82 26),13195884),((.product 94 70),17707910),((.product 74 63),5323681),((.product 92 71),1431734),((.product 90 74),1431734),((.product 90 63),7990906),((.product 93 88),26949862),((.product 90 68),12084480),((.product 90 62),65194448),((.product 92 61),27058753),((.product 90 90),12133541),((.product 93 43),1359938),((.product 61 33),1362690),((.product 43 43),926696),((.product 25 25),2821778)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1807,7,300000000003,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1869,7,12,⟨2,[(61,2),(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14448,7,63452914811,⟨2,[(87,1)]⟩,⟨2,[(61,2),(85,1)]⟩⟩,⟨5215,9,136547085207,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10720,9,500000000072,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 26),5113901349),((.product 94 25),4334080717),((.product 94 26),21624439467),((.product 61 43),18843049337),((.product 62 28),8484304934),((.product 69 48),3363228700),((.product 61 38),8789237666),((.product 62 38),8789237669),((.five 5602888828),913677),((.product 89 69),5),((.product 93 90),3800448435),((.product 94 69),9871076232),((.product 84 74),1),((.product 94 63),21104260098),((.product 94 74),47494394611),((.product 94 70),9871076228),((.product 32 4),1),((.product 82 28),3881913307),((.product 82 44),40399850506),((.product 82 41),2124065769),((.product 82 20),55101644275),((.product 82 47),34688340816),((.product 82 35),236173408),((.product 87 83),20005605406),((.product 82 2),16816143469),((.product 90 64),27174887899),((.product 79 62),47600896878),((.product 79 75),6950672654),((.product 79 76),6950672654),((.product 90 6),76704035855),((.product 92 6),35874439474),((.product 54 6),89461883429),((.product 69 6),57399103137),((.product 75 6),27802690592),((.product 32 8),40941704057),((.product 68 8),228026905865),((.product 82 8),242683109200),((.product 77 6),91031390162),((.product 43 13),30269058306),((.product 94 10),7600896869),((.product 83 56),36334080693),((.product 77 68),1),((.product 90 77),3363228700),((.product 89 8),40067264588),((.product 38 8),9426008965),((.product 94 80),2926008962),((.product 91 6),54372197316),((.product 94 6),79473094178),((.product 79 79),40358744391),((.product 79 64),24080717473),((.product 88 79),58688340794),((.product 88 5),159641255644),((.product 83 70),16816143494),((.product 94 4),39063901354),((.product 83 62),21580717498),((.product 90 83),695067252),((.product 90 82),132193572497),((.product 89 4),67511210752),((.product 47 4),8789237670),((.product 43 4),29147982066),((.product 44 4),6008968608),((.product 82 32),2124065768),((.product 76 62),1),((.product 38 2),304932735),((.product 92 74),1),((.product 90 74),25336322870),((.product 63 25),8484304936),((.product 68 62),33632287013),((.product 90 68),20179372198),((.product 90 62),54551569517),((.product 92 90),2),((.product 90 61),13452914821),((.product 90 50),3363228696),((.product 38 0),304932738),((.product 47 0),3363228694),((.product 61 32),6726457401),((.product 47 43),2154260096),((.product 26 26),4303139013),((.product 25 25),4303139014)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 11461 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 11461))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 11461)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C037

namespace H14Root10400.C038
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(-1,16383,2,14390),(1,16383,-2,14386),(1,16383,-2,10452)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,9,187500000013,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,443749999994,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,7,150000000006,⟨2,[(94,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1823,12,150000000002,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10720,12,68750000000,⟨2,[(88,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 25),17200000000),((.product 48 25),250000000),((.product 47 25),4550000000),((.product 27 25),500000000),((.five 5602888828),1093750),((.product 61 0),6250000024),((.product 93 62),3125000000),((.product 63 38),2500000000),((.product 82 28),22749999998),((.product 82 46),24000000000),((.product 82 48),1250000000),((.product 82 37),20250000000),((.product 82 35),3750000000),((.product 83 35),5000000000),((.product 63 4),118750000004),((.product 64 62),18750000001),((.product 94 6),19),((.product 90 6),203125000002),((.product 61 6),174999999976),((.product 54 6),12499999968),((.product 68 8),450000000003),((.product 69 8),131250000020),((.product 71 8),25000000000),((.product 63 8),187500000001),((.product 70 8),118749999963),((.product 82 8),149999999979),((.product 56 6),368750000000),((.product 64 8),25000000000),((.product 71 56),18749999997),((.product 80 6),23),((.product 64 4),18750000000),((.product 92 79),9),((.product 88 79),153125000001),((.product 84 79),59375000001),((.product 88 5),103124999990),((.product 86 82),50624999999),((.product 82 30),3750000000),((.product 82 26),6250000000),((.product 71 62),18750000008),((.product 90 71),9374999999),((.product 91 61),1),((.product 94 62),6250000000),((.product 94 61),65625000001),((.product 35 0),1250000006),((.product 47 0),5000000003),((.product 44 0),4),((.product 43 27),1500000000),((.product 47 43),23300000000),((.product 43 43),13949999999)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨5215,9,52592593,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,285925926,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,210740741,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1839,12,90000000,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,183703704,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,177037037,⟨2,[(87,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 25 0),6037037),((.product 26 0),6037037),((.product 91 44),2925926),((.product 91 47),4796296),((.product 61 27),12962963),((.product 61 35),2518519),((.five 5602888828),2398),((.product 88 62),7777778),((.product 94 91),13148148),((.product 63 35),4740741),((.product 82 42),4944444),((.product 82 20),35962963),((.product 82 47),23222222),((.product 94 82),54166667),((.product 87 83),16481481),((.product 93 82),54166667),((.product 82 2),49814815),((.product 90 64),22129630),((.product 90 79),40370370),((.product 95 79),16296296),((.product 91 5),18703704),((.product 90 6),35833333),((.product 95 6),79814815),((.product 32 8),1962963),((.product 68 8),375370370),((.product 69 8),85925926),((.product 70 8),25555556),((.product 82 8),55185185),((.product 64 56),44259259),((.product 62 10),23703704),((.product 77 71),51851852),((.product 71 56),4444444),((.product 62 56),36111111),((.product 88 6),160092593),((.product 79 0),118888889),((.product 93 79),11666667),((.product 88 79),192222222),((.product 89 79),4629630),((.product 79 40),4666667),((.product 79 47),4962963),((.product 64 47),370370),((.product 82 71),24537037),((.product 91 82),14629630),((.product 82 62),23055556),((.product 90 82),89907407),((.product 82 33),4944444),((.product 71 70),30185185),((.product 71 63),4444444),((.product 71 71),23703704),((.product 71 68),21666667),((.product 95 63),4166667),((.product 90 71),2222222),((.product 94 92),13148148),((.product 94 0),26296296),((.product 90 62),29907407),((.product 95 61),7314815),((.product 92 47),7722222),((.product 47 0),14722222),((.product 43 0),18833333),((.product 61 25),3111111)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1993,2,7106891,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1869,7,6209822,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,9,377798748,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,181532328,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10481,2,318517844,⟨2,[(96,1)]⟩,⟨2,[(63,2),(94,1)]⟩⟩,⟨5898,2,108834367,⟨2,[(63,2),(94,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 26 0),8257132),((.product 32 0),1948374),((.product 96 43),18925958),((.product 96 47),9829345),((.product 96 34),2339766),((.product 95 90),4734804),((.product 93 61),187806875),((.product 94 68),104993945),((.product 88 68),2302255),((.product 94 69),43499227),((.product 61 0),155475184),((.product 91 88),3152763),((.product 96 89),4375102),((.product 96 87),2835786),((.product 96 93),14334925),((.product 92 69),1129059),((.product 94 63),131747537),((.product 88 63),121216376),((.product 95 75),9506141),((.product 94 70),27113123),((.product 95 70),20170543),((.product 70 0),20694758),((.product 95 76),4117975),((.product 82 28),5098608),((.product 82 42),5511214),((.product 82 21),1862947),((.product 82 16),4347050),((.product 82 35),12934258),((.product 82 1),73615735),((.product 90 64),9116265),((.product 64 61),20960952),((.product 61 60),34118771),((.product 81 63),11766940),((.product 64 55),2399249),((.product 61 6),278286097),((.product 62 6),83988908),((.product 95 56),3386321),((.product 68 8),123572816),((.product 77 64),6403879),((.product 56 6),20544011),((.product 77 6),18218494),((.product 68 11),4480985),((.product 25 13),31131409),((.product 61 13),271192237),((.product 47 13),4075955),((.product 77 77),2161122),((.product 56 56),13211803),((.product 74 56),6986050),((.product 63 56),48173929),((.product 71 56),13648464),((.product 68 56),41822975),((.product 62 56),34356982),((.product 56 50),13343176),((.product 90 56),14676093),((.product 87 6),20421535),((.product 88 6),42199175),((.product 47 6),12525532),((.product 88 64),13466365),((.product 83 63),13781715),((.product 91 83),6799489),((.product 95 4),39236639),((.product 82 30),7672277),((.product 82 15),20876691),((.product 91 70),3951705),((.product 90 70),38108),((.product 96 63),19680375),((.product 91 63),4516234),((.product 72 68),141132),((.product 63 62),3313961),((.product 90 72),7621145),((.product 63 61),243485140),((.product 90 63),27284494),((.product 96 96),9099040),((.product 96 91),811511),((.product 96 62),28529549),((.product 96 61),75024825),((.product 93 0),12318506),((.product 95 0),158178311),((.product 89 0),5039569),((.product 62 50),5636472),((.product 90 68),26765654),((.product 93 93),160317),((.product 93 87),23243007),((.product 93 88),67903651),((.product 93 85),1639120),((.product 93 89),2700698),((.product 95 88),16488937),((.product 95 94),15231973),((.product 90 61),6540626),((.product 90 90),259806),((.product 47 0),29790020),((.product 43 0),22731524),((.product 28 0),2997044),((.product 87 28),3934055),((.product 47 43),3976838),((.product 43 43),9840322),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),141132),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),61745)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1993,2,26802707,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1869,7,26190746,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,9,359118400,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,128152445,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10480,0,318835778,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨5902,0,140899925,⟨2,[(96,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 97 26),6534340),((.product 93 18),2791846),((.product 61 20),5357146),((.product 68 41),928057),((.product 85 61),60902473),((.product 95 90),28509718),((.product 87 50),52709280),((.product 97 61),170894190),((.product 89 62),478090),((.product 94 68),34133914),((.product 94 69),96792658),((.product 84 69),1159083),((.product 91 88),16127128),((.product 96 90),3228671),((.product 93 91),373498),((.product 92 69),13206481),((.product 96 68),5988009),((.product 96 69),22265508),((.product 94 63),23606245),((.product 95 70),10977378),((.product 82 28),23994292),((.product 82 46),1371889),((.product 82 44),1448819),((.product 82 37),8161564),((.product 85 82),42834003),((.product 84 82),8067723),((.product 95 83),22927269),((.product 92 82),29661978),((.product 63 4),61041818),((.product 64 62),25199943),((.product 61 6),229958002),((.product 80 50),665833),((.product 94 56),10397634),((.product 95 56),15233564),((.product 68 8),119796389),((.product 69 8),10458346),((.product 77 64),23892091),((.product 56 6),14963185),((.product 91 10),1003829),((.product 56 10),36798014),((.product 61 13),56166978),((.product 95 10),9898121),((.product 77 56),17603749),((.product 77 63),8765991),((.product 91 56),5177635),((.product 77 61),17314273),((.product 77 50),1551661),((.product 90 56),27219755),((.product 96 6),4476261),((.product 87 6),45628423),((.product 94 6),22786009),((.product 82 52),59303076),((.product 97 4),5868512),((.product 95 4),64778289),((.product 90 82),4079162),((.product 82 30),3137384),((.product 82 26),6892522),((.product 82 15),2112117),((.product 97 3),3621203),((.product 70 61),146956455),((.product 90 70),7848126),((.product 91 63),3902413),((.product 63 54),44406141),((.product 63 62),11257373),((.product 63 61),60741193),((.product 71 61),5489027),((.product 90 71),3425443),((.product 96 96),14049742),((.product 91 91),2091089),((.product 91 68),13015508),((.product 96 95),17435047),((.product 96 94),20615048),((.product 91 61),16031683),((.product 68 54),32574662),((.product 54 50),3288196),((.product 90 69),5311136),((.product 66 61),42577439),((.product 86 62),9594905),((.product 68 61),8605837),((.product 62 50),32398062),((.product 93 88),30708605),((.product 97 88),16629139),((.product 95 88),36475221),((.product 90 61),51113898),((.product 90 50),14387812),((.product 90 90),877462),((.product 89 88),23338929),((.product 93 43),10554607),((.product 97 48),25028385),((.product 97 43),14221119),((.product 97 44),4428836),((.product 68 25),13873558),((.product 47 43),3340392),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),89414),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),11912),((.square #[-7,10,-5,-6,7,0,-1,12,-7,-2,4,-6,5,-6]),17537),((.square #[-7,-7,6,6,0,12,0,-1,-1,-3,4,-4,-2,-9]),16037),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),128611)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5215,9,4784689,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,311004785,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,148325359,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10464,4,217703349,⟨2,[(84,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨1807,7,148325359,⟨2,[(97,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1807,5,4784689,⟨2,[(97,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨5899,5,33492823,⟨2,[(97,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5903,4,110047847,⟨2,[(97,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10720,4,21531100,⟨2,[(88,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 25 0),29665072),((.product 26 0),1435407),((.product 89 61),14354067),((.product 95 90),12559809),((.product 87 50),25119617),((.product 97 84),41866029),((.product 93 90),9569378),((.product 93 61),34688995),((.product 89 54),2392344),((.product 97 0),39473684),((.product 93 54),33492823),((.product 91 88),5382775),((.product 84 63),3588517),((.product 87 63),43062201),((.product 96 71),1196172),((.product 97 2),38277512),((.product 91 2),16746411),((.product 82 43),25837321),((.product 82 41),12200957),((.product 82 20),29665072),((.product 82 47),23444976),((.product 82 37),3110048),((.product 82 39),3110048),((.product 89 82),12559809),((.product 94 82),32296651),((.product 95 82),69377990),((.product 90 64),27511962),((.product 61 6),64593301),((.product 95 56),27511962),((.product 68 8),26315789),((.product 69 8),437799043),((.product 56 6),4784689),((.product 77 56),16746411),((.product 56 56),55023923),((.product 71 56),4784689),((.product 93 8),45454545),((.product 90 56),33492823),((.product 84 6),11961722),((.product 95 79),1196172),((.product 82 58),40669856),((.product 82 65),61004785),((.product 90 82),41267943),((.product 82 25),24641148),((.product 97 73),15550239),((.product 63 54),45454545),((.product 97 63),17942584),((.product 63 61),35885167),((.product 71 61),28708134),((.product 90 71),19138756),((.product 97 91),598086),((.product 91 61),2392344),((.product 92 88),4186603),((.product 68 54),16746411),((.product 97 54),16746411),((.product 95 0),61004785),((.product 95 93),8373206),((.product 93 84),37081340),((.product 95 95),8971292),((.product 97 90),13755981),((.product 95 88),62200957),((.product 95 84),19138756),((.product 90 50),8373206),((.product 90 90),4186603),((.product 89 88),13755981),((.product 43 0),9569378)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1887 (.normal d0) (.cut 1839 (.normal d1) (.cut 10481 (.normal d2) (.cut 10480 (.normal d3) (.normal d4)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 1887))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 1887))).push (cutRow 1839))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 1887))).push (flip (cutRow 1839))).push (cutRow 10481))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 1887))).push (flip (cutRow 1839))).push (flip (cutRow 10481))).push (cutRow 10480))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 1887))).push (flip (cutRow 1839))).push (flip (cutRow 10481))).push (flip (cutRow 10480)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩)
end H14Root10400.C038

namespace H14Root10400.C039
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(-1,16383,2,14390),(1,16383,-2,14386),(-1,16383,2,10452)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨5898,2,31221020,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10481,2,144204019,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5931,4,7727975,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10436,4,163678516,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨5215,9,38948995,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,177567553,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,339279433,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1957,11,28438949,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1989,3,68933539,⟨2,[(97,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 47 25),1086180),((.product 93 28),1746522),((.product 93 43),2936631),((.product 94 47),18093055),((.product 93 38),3122102),((.five 5602888828),3060),((.product 61 0),226189842),((.product 93 0),14605873),((.product 62 0),39567233),((.product 94 88),4868624),((.product 63 44),19218675),((.product 63 41),29737249),((.product 88 63),4482226),((.product 95 71),29289026),((.product 71 0),16383308),((.product 70 0),38948995),((.product 82 47),57208336),((.product 82 27),22140383),((.product 82 35),46303896),((.product 88 83),95102063),((.product 71 4),23029366),((.product 83 1),7727975),((.product 64 61),5430901),((.product 93 5),15610510),((.product 97 5),2472952),((.product 70 5),9737249),((.product 90 6),113689176),((.product 61 6),235042371),((.product 93 6),81364920),((.product 97 6),172112669),((.product 68 8),319938176),((.product 70 8),23493045),((.product 77 64),24729521),((.product 71 10),63833076),((.product 61 13),148686244),((.product 94 77),67233385),((.product 92 6),15610510),((.product 43 6),26910409),((.product 24 6),2477216),((.product 95 5),5388264),((.product 88 79),23135959),((.product 89 79),12695198),((.product 97 82),52907318),((.product 93 82),36737196),((.product 82 50),103981240),((.product 90 82),3863988),((.product 82 26),32150509),((.product 82 17),1545595),((.product 70 62),24729521),((.product 93 70),4868624),((.product 74 71),44204019),((.product 97 71),3400309),((.product 74 62),38948995),((.product 71 61),10685924),((.product 90 71),2627512),((.product 63 25),37562224),((.product 94 61),68032831),((.product 62 62),24729521),((.product 93 62),5409583),((.product 62 61),14219474),((.product 93 61),63348079),((.product 94 25),23328892),((.product 47 27),9280605),((.product 47 43),6625593),((.product 43 43),13548580)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1993,2,10768735,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5899,2,78459583,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10481,2,286018844,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10436,4,66805952,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1869,7,15836509,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,9,371753100,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,170357276,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 25 0),78112600),((.product 26 0),45384740),((.product 93 20),1054577),((.product 94 44),376569),((.product 94 41),738218),((.product 94 20),1905543),((.product 94 47),29864746),((.product 89 62),10535822),((.product 95 68),22890239),((.product 93 0),38309522),((.product 92 90),2267149),((.product 97 90),13576884),((.product 93 92),2195017),((.product 97 93),44666945),((.product 91 87),8583437),((.product 91 0),3024855),((.product 94 0),12843556),((.product 94 92),411225),((.product 96 94),4663559),((.product 95 63),23576954),((.product 96 63),12960024),((.product 63 1),4924151),((.product 95 70),3949240),((.product 70 0),100924685),((.product 97 70),19657201),((.product 96 70),3405249),((.product 82 46),2689475),((.product 82 44),1785606),((.product 82 31),9081499),((.product 82 16),14322940),((.product 82 36),20765398),((.product 82 27),9038699),((.product 85 82),5251993),((.product 83 0),142451463),((.product 96 82),10396269),((.product 94 78),32055334),((.product 82 64),78869220),((.product 25 6),21725318),((.product 61 6),228922686),((.product 93 6),62701313),((.product 68 8),145164594),((.product 96 56),13790511),((.product 70 8),78374590),((.product 77 64),20875125),((.product 68 10),66529481),((.product 63 10),42733126),((.product 70 10),90198025),((.product 61 13),115149932),((.product 93 13),49368007),((.product 62 13),28684180),((.product 64 10),168904748),((.product 97 10),24796780),((.product 77 56),18535004),((.product 77 63),33553558),((.product 62 56),9253806),((.product 93 56),3546276),((.product 77 61),10539048),((.product 61 56),136776),((.product 77 50),30702134),((.product 47 6),56973569),((.product 78 64),15646805),((.product 96 64),14746339),((.product 95 64),63351446),((.product 91 82),8215969),((.product 97 4),67354370),((.product 82 14),6304048),((.product 93 70),35111420),((.product 90 70),24353194),((.product 70 26),9410214),((.product 94 63),6015808),((.product 63 61),13504662),((.product 63 25),2883322),((.product 91 91),930936),((.product 92 92),579891),((.product 97 0),64043893),((.product 91 61),13678072),((.product 97 88),15692458),((.product 68 62),65819099),((.product 93 62),153368714),((.product 86 62),4323286),((.product 62 50),44411288),((.product 90 68),10143112),((.product 93 93),15642207),((.product 93 61),10652872),((.product 95 89),2370513),((.product 61 50),26480487),((.product 97 34),3048053),((.product 97 47),848686),((.product 89 43),1563683),((.product 89 44),1191329),((.product 94 26),12932),((.product 68 26),10564021),((.product 94 25),46906895),((.square #[-4,0,-4,-4,2,0,3,-4,2,12,2,5,-7,1]),139547),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),20080),((.square #[-7,10,-5,-6,7,0,-1,12,-7,-2,4,-6,5,-6]),8241),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),59755)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨5930,2,32982456140,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10480,2,109473684211,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10436,4,205263157895,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14704,7,182807017544,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨5215,9,54385964912,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,201224661859,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,213863057439,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 61 24),4159867973),((.product 61 20),4159867973),((.product 97 43),14868510745),((.product 97 47),20884556740),((.product 94 42),4415240555),((.product 94 41),10251426111),((.product 94 48),15116941126),((.product 61 35),30717378825),((.product 97 35),14522001579),((.five 5602888828),7299613),((.five 2026489427),68808),((.product 90 0),10701754386),((.product 61 0),126569081190),((.product 95 62),49473684211),((.product 96 0),10701754386),((.product 71 43),11020342267),((.product 71 47),41587880745),((.product 95 71),54385964912),((.product 74 0),32982456140),((.product 61 2),219142001220),((.product 82 20),482545833),((.product 83 28),1988268217),((.product 82 47),29338374054),((.product 82 21),1799806264),((.product 82 36),9493847092),((.product 82 35),10046119901),((.product 93 5),82269221110),((.product 97 5),12982456140),((.product 91 79),16491228070),((.product 25 6),62980088257),((.product 90 6),47352635167),((.product 93 6),111371847307),((.product 94 6),77149840347),((.product 97 8),69224608044),((.product 77 64),80000000000),((.product 62 10),130175438597),((.product 94 10),10701754386),((.product 71 10),267251641373),((.product 83 77),63157894736),((.product 77 63),88070175439),((.product 93 77),26842105263),((.product 92 6),12077906935),((.product 87 6),99236447458),((.product 41 6),70906648010),((.product 79 0),173801528361),((.product 95 79),16491228070),((.product 43 5),31695727048),((.product 79 44),37660854591),((.product 82 63),111411760485),((.product 94 82),49280665878),((.product 91 82),22528253148),((.product 93 83),7146073261),((.product 82 26),21224679798),((.product 82 17),1317260431),((.product 74 62),83157894737),((.product 93 74),17719298246),((.product 93 63),1228070175),((.product 90 71),79239855774),((.product 71 32),93531374),((.product 71 26),1684210526),((.product 94 90),5350877193),((.product 97 93),4122807018),((.product 97 61),110455951997),((.product 62 50),44639256628),((.product 90 62),15614035088),((.product 93 50),1228070175),((.product 97 26),22568767266),((.product 94 25),20918146593),((.product 61 26),229989596),((.product 50 26),14300218850),((.product 61 29),2569188821),((.product 61 25),20561457324),((.product 50 25),10261184659)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨5898,2,19417476,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5930,2,19417476,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10480,2,205825243,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10436,4,213592233,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1869,7,54368932,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5215,9,40776699,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,289320388,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,157281553,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 43 25),4924982),((.product 48 26),751076),((.product 43 33),722600),((.product 89 25),776699),((.product 25 0),44503053),((.product 61 28),29408217),((.product 61 47),6667251),((.product 93 48),3495146),((.product 62 44),6719673),((.product 62 34),10020769),((.product 94 42),10485437),((.product 94 47),17346424),((.product 61 35),7272295),((.product 96 35),9077670),((.five 5602888828),1286),((.product 90 0),3883495),((.product 93 0),5825243),((.product 62 0),66845786),((.product 95 91),6796117),((.product 92 62),27184466),((.product 96 0),3883495),((.product 97 94),9708738),((.product 63 47),15981258),((.product 71 0),88349515),((.product 97 63),6796117),((.product 91 1),13592233),((.product 82 28),33234911),((.product 82 20),5825243),((.product 82 47),7961165),((.product 82 37),1769342),((.product 82 16),7205360),((.product 82 27),2242518),((.product 62 4),15533981),((.product 92 83),3883495),((.product 71 4),159223301),((.product 93 5),57281553),((.product 93 64),2427184),((.product 82 78),217696),((.product 25 6),10377965),((.product 61 6),46353593),((.product 26 8),1553398),((.product 90 8),54854369),((.product 96 8),25728155),((.product 62 10),23300971),((.product 91 10),13592233),((.product 71 10),73786408),((.product 77 63),97087379),((.product 94 77),31067961),((.product 92 6),10679612),((.product 88 6),4854369),((.product 79 79),80210314),((.product 78 64),48451106),((.product 79 0),81553398),((.product 64 41),10892303),((.product 82 72),9922055),((.product 93 82),44553536),((.product 82 30),18198879),((.product 82 14),22967045),((.product 70 26),9813958),((.product 94 63),4368932),((.product 90 71),42475728),((.product 63 25),39116955),((.product 94 94),4126214),((.product 92 92),6796117),((.product 94 61),38188432),((.product 91 61),27184466),((.product 90 62),44345223),((.product 93 93),5582524),((.product 90 61),82281553),((.product 95 35),5048544),((.product 47 0),19818462),((.product 89 43),16344773),((.product 89 44),1941748),((.product 96 26),9451569),((.product 94 25),30429824),((.product 96 25),20145631),((.product 93 26),6116505),((.product 93 25),5931588),((.product 48 27),197878),((.product 44 44),1878966)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨5898,2,22429906542,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5930,2,5937328203,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10448,2,10550363444,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10481,2,183622258874,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1551,7,67729521720,⟨5,[(25,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5151,9,14403518414,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5215,9,47498625622,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,374271577786,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,32875206159,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11456,2,240681693238,⟨2,[(89,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 44 25),2425313054),((.product 43 25),14735813329),((.product 89 25),8675096207),((.product 25 0),34722374927),((.product 26 0),18108851012),((.product 61 28),11323926455),((.product 90 47),4463991204),((.product 95 43),13617372183),((.product 95 47),15656954371),((.product 90 34),1418361737),((.product 94 47),22987722191),((.product 61 27),6674974041),((.five 5602888828),678944),((.product 87 61),77467472969),((.product 87 62),6954370532),((.product 90 0),29191863660),((.product 93 0),33754810334),((.product 62 1),23034634414),((.product 74 0),26223199561),((.product 70 43),21265408339),((.product 82 46),17600879604),((.product 82 41),3188565155),((.product 82 38),23999999988),((.product 95 4),30951072018),((.product 82 0),373299126429),((.product 83 0),90933968614),((.product 93 79),7534054121),((.product 64 62),5332600342),((.product 91 79),2968664101),((.product 61 6),185475536033),((.product 75 6),34969152773),((.product 77 0),52556349638),((.product 70 8),106212204503),((.product 77 6),28252397528),((.product 89 11),40681693238),((.product 89 10),7091808678),((.product 94 77),89994502469),((.product 80 0),64046179220),((.product 92 6),3296072321),((.product 79 79),83672347469),((.product 88 79),22704782797),((.product 79 34),837578646),((.product 83 70),4782847720),((.product 94 82),88953637496),((.product 93 82),20197910921),((.product 82 26),23186366135),((.product 82 29),24439802089),((.product 73 61),42295522571),((.product 71 70),8851017043),((.product 93 70),7091808686),((.product 70 61),23034634402),((.product 93 71),12534359539),((.product 91 61),4715655732),((.product 62 62),41286421110),((.product 93 62),70038482683),((.product 89 0),7091808686),((.product 86 62),11517317207),((.product 62 50),24463991205),((.product 90 62),40269378774),((.product 93 93),7091808687),((.product 95 93),13331500823),((.product 93 90),23969213853),((.product 95 90),11050027488),((.product 61 51),51726834034),((.product 90 90),14595931831),((.product 89 47),17932930181),((.product 89 41),15415063221),((.product 89 43),12919186368),((.product 89 45),1935129192),((.product 89 44),10687190762),((.product 94 25),20717610408),((.product 95 26),797141286),((.product 61 14),10209516829),((.product 44 34),353845214),((.product 47 43),14233754810),((.product 25 25),1632252153)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨5151,9,2539781,⟨2,[(90,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨5215,9,69788559,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,288379161,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,213448759,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨5931,2,69788559,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10448,2,16070750,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,203459035,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,136525395,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩],[((.product 27 25),608402),((.product 95 25),7313923),((.product 95 26),2227385),((.product 93 43),8567122),((.product 93 41),218728),((.product 93 35),1447140),((.five 5602888828),1346),((.product 87 62),3759225),((.product 62 0),78512752),((.product 94 50),2713543),((.product 94 93),14803351),((.product 92 62),5982001),((.product 94 71),17951608),((.product 94 63),2397783),((.product 70 0),5779591),((.product 94 70),2572790),((.product 82 24),13080061),((.product 82 43),32790459),((.product 82 20),36019058),((.product 83 44),824588),((.product 82 47),34599321),((.product 82 37),4963722),((.product 82 21),455641),((.product 82 36),5419363),((.product 82 35),4725065),((.product 90 5),13362813),((.product 90 64),15827235),((.product 64 54),28764675),((.product 91 79),32973562),((.product 79 52),191823),((.product 50 6),57245352),((.product 61 6),33755800),((.product 32 8),31996014),((.product 68 8),281356460),((.product 69 8),46990315),((.product 70 8),2575904),((.product 56 6),2163610),((.product 77 6),5145580),((.product 64 11),10925170),((.product 64 10),2889795),((.product 64 8),12873291),((.product 71 56),40475820),((.product 62 56),33689783),((.product 93 56),7224489),((.product 47 8),24047831),((.product 88 6),172515181),((.product 79 78),5145580),((.product 87 79),88383521),((.product 95 79),5517392),((.product 88 79),128060910),((.product 79 16),729922),((.product 90 83),21531467),((.product 90 82),37402921),((.product 82 18),1090400),((.product 71 71),141999),((.product 71 62),5539190),((.product 71 50),8286987),((.product 90 71),20237910),((.product 63 25),15754118),((.product 71 49),3496403),((.product 94 0),16142995),((.product 91 62),5982001),((.product 94 87),3349111),((.product 69 62),10925170),((.product 93 68),6556223),((.product 90 62),16844891),((.product 93 93),4000561),((.product 93 90),3612244),((.product 43 0),1757793),((.product 44 0),28930838),((.product 95 48),3510479),((.product 61 14),5716065),((.product 43 27),5227640),((.product 47 47),483592),((.product 25 25),300738)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨5215,9,80332410,⟨2,[(90,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,9,263465682,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,250415512,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1839,7,92397661,⟨2,[(95,1)]⟩,⟨5,[(48,1)]⟩⟩,⟨1807,7,113388735,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5935,4,38842721,⟨2,[(95,1)]⟩,⟨5,[(44,1)]⟩⟩,⟨5903,4,15204678,⟨2,[(95,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10464,4,145952601,⟨2,[(84,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 47 25),3200739),((.product 27 25),2499231),((.product 95 28),4016620),((.product 95 44),104648),((.product 93 43),6540474),((.product 95 27),9421360),((.five 5602888828),3727),((.product 63 43),5910742),((.product 82 28),10762081),((.product 82 42),15028624),((.product 82 43),23352416),((.product 82 48),8001847),((.product 82 37),22283164),((.product 82 31),14977532),((.product 82 36),22283164),((.product 79 49),677131),((.product 90 5),40966451),((.product 90 64),40166205),((.product 79 50),5724838),((.product 95 5),24130502),((.product 64 62),8925823),((.product 64 54),53554940),((.product 91 5),25453986),((.product 91 79),31240382),((.product 79 52),17851647),((.product 90 6),18867344),((.product 68 8),464635272),((.product 69 8),24622961),((.product 70 8),24622961),((.product 64 56),8925823),((.product 56 6),68759618),((.product 61 12),9418283),((.product 64 10),17851647),((.product 71 56),44629117),((.product 43 8),25055094),((.product 87 6),60872576),((.product 88 6),108718067),((.product 79 64),18898122),((.product 79 0),226777470),((.product 64 0),53554940),((.product 87 79),70734072),((.product 88 79),149241305),((.product 89 79),24653740),((.product 95 82),57654663),((.product 82 30),51093),((.product 82 26),11521083),((.product 47 2),14926439),((.product 71 62),17851647),((.product 95 71),33471837),((.product 71 50),26777470),((.product 90 71),22314558),((.product 43 0),28007387),((.product 61 14),8925823),((.product 27 27),714066),((.product 47 43),2179378)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10481 (.cut 11460 (.cut 13402 (.cut 2021 (.normal d0) (.normal d1)) (.cut 4069 (.normal d2) (.normal d3))) (.normal d4)) (.cut 10448 (.normal d5) (.normal d6)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((((base.push (cutRow 10481)).push (cutRow 11460)).push (cutRow 13402)).push (cutRow 2021))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((((base.push (cutRow 10481)).push (cutRow 11460)).push (cutRow 13402)).push (flip (cutRow 2021)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 10481)).push (cutRow 11460)).push (flip (cutRow 13402))).push (cutRow 4069))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 10481)).push (cutRow 11460)).push (flip (cutRow 13402))).push (flip (cutRow 4069)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((base.push (cutRow 10481)).push (flip (cutRow 11460)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((base.push (flip (cutRow 10481))).push (cutRow 10448))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 52 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 52 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((base.push (flip (cutRow 10481))).push (flip (cutRow 10448)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 52 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 52 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩),p4⟩),(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩)⟩)
end H14Root10400.C039

namespace H14Root10400.C040
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(1,16383,-2,5215),(-1,16383,2,14390),(-1,16383,2,14386)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1997,1,38461538462,⟨2,[(92,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨10656,9,161538461539,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,442307692308,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1823,12,142307692308,⟨2,[(93,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10720,12,96153846154,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,119230769231,⟨2,[(93,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 43 25),10269230769),((.product 47 25),13269230769),((.product 27 25),307692308),((.five 5602888828),1057692),((.product 63 38),3076923077),((.product 84 71),15384615385),((.product 82 28),9038461538),((.product 82 43),90576923077),((.product 82 41),19807692307),((.product 82 37),25576923077),((.product 82 34),3076923077),((.product 82 36),25576923077),((.product 87 83),38461538462),((.product 83 0),15384615385),((.product 63 4),126923076922),((.product 83 2),15384615384),((.product 64 61),7692307692),((.product 64 62),15384615385),((.product 90 6),186538461538),((.product 61 6),65384615385),((.product 54 6),38461538461),((.product 72 6),38461538461),((.product 68 8),461538461539),((.product 69 8),119230769231),((.product 71 8),7692307692),((.product 63 8),223076923077),((.product 70 8),119230769231),((.product 56 6),342307692307),((.product 87 79),33173076923),((.product 88 79),57211538462),((.product 84 79),51923076923),((.product 88 5),113461538462),((.product 90 83),7692307692),((.product 82 18),3076923077),((.product 82 32),16730769231),((.product 82 26),8846153846),((.product 71 55),7692307692),((.product 72 71),7692307692),((.product 92 71),7692307692),((.product 71 62),15384615385),((.product 90 71),3846153846),((.product 93 61),71153846154),((.product 47 27),2153846154),((.product 47 47),6000000000),((.product 43 43),32615384615)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨10656,9,305910165485,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,261465721040,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1839,7,154137115839,⟨2,[(94,1)]⟩,⟨5,[(48,1)]⟩⟩,⟨1839,4,37825059102,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14560,4,132624113475,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1807,4,78486997636,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1807,7,29550827423,⟨2,[(94,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 47 25),3536643026),((.product 27 25),1257683215),((.product 61 44),2789598109),((.product 61 35),1843971631),((.five 5602888828),4491726),((.product 68 0),10165484634),((.product 63 43),11855791962),((.product 87 63),1418439716),((.product 68 2),10165484634),((.product 82 44),9036643026),((.product 83 43),3055555556),((.product 82 36),38392434988),((.product 82 35),26725768322),((.product 87 83),137765957447),((.product 82 4),8096926714),((.product 79 14),3309692671),((.product 90 5),69739952719),((.product 90 64),14302600473),((.product 94 79),26241134752),((.product 64 62),38770685579),((.product 90 6),26241134752),((.product 94 6),66312056738),((.product 92 6),120567375887),((.product 72 6),49172576832),((.product 68 8),516548463357),((.product 69 8),20330969267),((.product 70 8),20330969267),((.product 64 56),9219858156),((.product 77 64),10165484634),((.product 62 13),10165484634),((.product 64 10),19385342790),((.product 87 6),143469267139),((.product 88 79),90455082742),((.product 88 5),12677304965),((.product 89 79),26241134752),((.product 79 38),3309692671),((.product 92 83),95981087470),((.product 82 50),8096926714),((.product 82 26),28345153664),((.product 82 25),14799054374),((.product 72 71),58156028369),((.product 92 71),29078014184),((.product 71 62),19385342790),((.product 94 63),32269503546),((.product 94 71),29078014184),((.product 27 27),1182033097),((.product 47 27),1761229314),((.product 47 43),12353427896),((.product 47 44),1752955083)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1933,1,93319120,⟨2,[(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1997,1,1554160,⟨2,[(92,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨10656,9,294874868,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,169485290,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10481,2,300103569,⟨2,[(95,1)]⟩,⟨2,[(63,2),(93,1)]⟩⟩,⟨5898,2,140662993,⟨2,[(63,2),(93,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 94 15),1586964),((.product 86 43),17324871),((.product 86 41),3769231),((.product 86 47),1775173),((.product 68 41),7372364),((.product 92 47),8486655),((.product 95 43),30559732),((.product 95 41),2660237),((.product 95 47),5109894),((.product 68 39),2101365),((.product 68 36),11005225),((.product 89 50),2458564),((.product 89 61),39093579),((.product 94 61),171625352),((.product 93 68),58374414),((.product 94 62),20110389),((.product 61 0),106527917),((.product 68 0),91356540),((.product 92 89),5077501),((.product 94 92),17715631),((.product 95 89),8799586),((.product 95 87),18145589),((.product 91 0),15313384),((.product 63 47),1116553),((.product 93 71),47116530),((.product 85 63),7676119),((.product 93 63),30276692),((.product 87 63),4368148),((.product 63 0),16692717),((.product 70 43),50031826),((.product 70 41),200890),((.product 70 48),877620),((.product 70 39),2366983),((.product 94 70),68865908),((.product 86 3),7580323),((.product 92 3),29469472),((.product 63 3),37591311),((.product 82 43),6971178),((.product 82 47),12882181),((.product 89 82),27619004),((.product 83 0),71978221),((.product 78 63),44281512),((.product 61 6),70642123),((.product 71 6),64144016),((.product 63 6),10134191),((.product 77 64),2772462),((.product 86 10),11043344),((.product 63 10),58822367),((.product 82 12),5888524),((.product 61 13),279610923),((.product 89 10),2260470),((.product 77 56),19565471),((.product 92 77),8151455),((.product 62 56),30732602),((.product 90 56),27934050),((.product 64 6),49257830),((.product 93 6),125121414),((.product 36 6),65379),((.product 89 79),1607223),((.product 86 83),2927950),((.product 82 50),119048735),((.product 82 30),8392808),((.product 82 15),31876012),((.product 82 25),11442711),((.product 90 70),6577782),((.product 70 14),1098942),((.product 75 75),10748695),((.product 74 74),18211492),((.product 63 61),34472409),((.product 71 61),33232826),((.product 95 86),5019803),((.product 92 61),133733725),((.product 92 50),33931865),((.product 87 0),42713423),((.product 85 0),22823391),((.product 89 0),30202580),((.product 62 50),38297919),((.product 90 68),4906609),((.product 86 61),143419119),((.product 94 87),49512958),((.product 94 88),27419908),((.product 94 93),27590413),((.product 90 61),2372974),((.product 50 50),16182586),((.product 89 88),10274209),((.product 94 19),463723),((.product 94 39),4673850),((.product 47 0),36809816),((.product 94 43),12182202),((.product 95 26),1369041),((.product 95 25),4477869),((.product 95 14),2008643),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),211808),((.square #[-7,10,-5,-6,7,0,-1,12,-7,-2,4,-6,5,-6]),55192),((.square #[-12,3,2,0,6,1,11,-3,1,6,-6,-4,-8,8]),193762)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10656,9,285168761,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,186904376,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10480,0,37079602,⟨2,[(96,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1807,5,23519193,⟨2,[(61,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14560,4,94071273,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨1807,7,177274173,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1807,12,195982622,⟨2,[(61,2),(88,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 43 33),1446182),((.product 96 14),133632),((.product 94 29),518779),((.product 96 30),444518),((.product 86 47),1050619),((.product 92 28),337372),((.product 92 22),559170),((.product 68 36),19888239),((.product 89 61),8953329),((.product 94 50),20384734),((.product 93 86),4147353),((.product 89 62),267264),((.product 93 68),62495030),((.product 94 62),17180848),((.product 94 68),24421856),((.product 96 68),76096300),((.product 94 69),13387369),((.product 92 89),2784843),((.product 95 90),3502625),((.product 95 61),10357160),((.product 95 69),7197363),((.product 70 28),427622),((.product 94 52),3958962),((.product 94 58),7563744),((.product 70 0),2169545),((.product 95 70),3702982),((.product 82 20),7376135),((.product 82 22),3934353),((.product 82 39),17429589),((.product 82 35),3506731),((.product 96 83),11807890),((.product 82 0),52922196),((.product 82 1),110698573),((.product 64 50),2672636),((.product 78 68),2405372),((.product 72 64),11775885),((.product 70 5),1382297),((.product 90 6),13921671),((.product 61 6),21317231),((.product 62 6),20846557),((.product 69 6),1559954),((.product 70 6),15717141),((.product 94 77),14750164),((.product 68 8),35881861),((.product 64 56),14480165),((.product 90 13),2616238),((.product 94 13),40385375),((.product 93 13),9255401),((.product 82 77),35042374),((.product 77 70),11980881),((.product 63 56),169634),((.product 71 56),10738475),((.product 92 77),3818924),((.product 77 68),647322),((.product 68 56),2785431),((.product 90 56),4810744),((.product 93 6),19456687),((.product 94 79),25508922),((.product 88 79),87701664),((.product 82 59),30037564),((.product 82 66),16055025),((.product 82 51),47640057),((.product 82 32),23978174),((.product 82 25),29617059),((.product 68 52),1603581),((.product 70 25),12724762),((.product 72 72),37923516),((.product 92 75),5633518),((.product 92 72),33220232),((.product 68 63),1069054),((.product 72 50),13646730),((.product 90 72),1360284),((.product 90 63),910574),((.product 92 92),8487542),((.product 92 68),43928453),((.product 95 93),881247),((.product 92 50),9785130),((.product 69 54),3148820),((.product 69 50),4610296),((.product 90 69),12588613),((.product 86 53),210866),((.product 96 87),7142912),((.product 94 87),42232538),((.product 94 93),21205664),((.product 90 61),1737213),((.product 88 88),183744),((.product 50 50),1870845),((.product 89 88),4276217),((.product 96 47),2095894),((.product 88 44),467711),((.product 69 26),1616945),((.product 92 25),7933022),((.product 69 25),11823846),((.product 68 25),51668162),((.product 86 25),5247230),((.product 43 34),2214585),((.product 47 43),2195791),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),66816)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨10656,9,301239841,⟨2,[(85,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10720,9,125583724,⟨2,[(88,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,5,67307423,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5903,5,39304488,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10464,4,162499762,⟨2,[(84,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1807,7,131069926,⟨2,[(96,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨5903,4,130776246,⟨2,[(96,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10720,4,42218588,⟨2,[(88,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 25 0),1988602),((.product 26 0),919997),((.product 92 35),5483851),((.product 88 50),17562336),((.product 89 61),10058),((.product 85 61),22409137),((.product 94 90),728669),((.product 96 87),20761737),((.product 94 86),777112),((.product 94 51),51658729),((.product 93 68),2052071),((.product 93 69),16598155),((.product 96 0),101032841),((.product 94 92),29517556),((.product 95 91),964267),((.product 93 71),116667),((.product 93 63),2703800),((.product 96 2),51195898),((.product 70 2),1169356),((.product 82 28),8598711),((.product 82 47),2122171),((.product 82 37),17677754),((.product 82 31),4743230),((.product 82 36),14779584),((.product 85 82),38223003),((.product 83 0),1587511),((.product 92 4),4912434),((.product 64 50),297703),((.product 64 51),2439624),((.product 72 64),27735644),((.product 90 6),14057619),((.product 92 7),21338243),((.product 88 77),13556705),((.product 86 8),72168368),((.product 68 8),170514312),((.product 69 8),57926206),((.product 70 8),55569694),((.product 92 10),459294),((.product 63 10),84483),((.product 96 12),4921278),((.product 70 12),38355823),((.product 64 12),7171018),((.product 89 12),13895480),((.product 77 77),597753),((.product 56 56),4675414),((.product 82 77),25923631),((.product 77 72),368106),((.product 72 56),32239984),((.product 77 63),1540815),((.product 92 77),2104708),((.product 86 77),599429),((.product 94 8),40062588),((.product 90 77),718444),((.product 90 56),3086826),((.product 93 6),17843565),((.product 94 79),8302148),((.product 88 78),4925560),((.product 82 53),39780018),((.product 82 32),107855),((.product 82 26),13288512),((.product 82 25),15524765),((.product 82 14),11462786),((.product 94 2),1710452),((.product 92 72),11802978),((.product 72 50),29378710),((.product 90 72),15400710),((.product 96 63),12467812),((.product 90 63),1955521),((.product 63 49),199618),((.product 92 92),6106663),((.product 95 93),2158242),((.product 92 61),40050684),((.product 94 0),49347858),((.product 69 61),3400885),((.product 93 0),2687799),((.product 86 62),299715),((.product 90 62),2369221),((.product 86 61),485731),((.product 94 87),21430055),((.product 94 94),10585025),((.product 88 87),1289665),((.product 96 90),18414414),((.product 89 87),9114922),((.product 94 88),41729332),((.product 94 93),33703679),((.product 90 61),15940390),((.product 90 50),2318933),((.product 89 88),298865),((.product 19 0),586690),((.product 48 0),3717040),((.product 42 0),431401),((.product 92 26),5726171),((.product 92 17),618907),((.product 47 47),2164224),((.square #[-7,-7,6,6,0,12,0,-1,-1,-3,4,-4,-2,-9]),23132),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),22797)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1823 (.normal d0) (.cut 1839 (.normal d1) (.cut 10481 (.normal d2) (.cut 10480 (.normal d3) (.normal d4)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 1823))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 1823))).push (cutRow 1839))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 1823))).push (flip (cutRow 1839))).push (cutRow 10481))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 1823))).push (flip (cutRow 1839))).push (flip (cutRow 10481))).push (cutRow 10480))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 1823))).push (flip (cutRow 1839))).push (flip (cutRow 10481))).push (flip (cutRow 10480)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩)
end H14Root10400.C040

namespace H14Root10400.C041
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(1,16383,-2,5151),(1,16383,-2,1631)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1871,7,55043890,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,164680089,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,306490194,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1119,12,1758058,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1631,12,32727177,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,103202338,⟨2,[(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10720,12,52405366,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10917,10,164992920,⟨2,[(94,1)]⟩,⟨2,[(71,2),(88,1)]⟩⟩,⟨4442,10,118699968,⟨2,[(71,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 62 43),13190609),((.product 62 21),695467),((.product 61 27),3350940),((.product 91 88),659272),((.product 90 61),8223663),((.product 88 62),34603301),((.product 62 0),45664706),((.product 54 0),9016944),((.product 89 58),14338087),((.product 90 58),9829615),((.product 82 47),12462738),((.product 82 37),13211637),((.product 82 22),7277500),((.product 82 36),13211637),((.product 63 4),27530563),((.product 91 79),14021378),((.product 91 78),439515),((.product 79 71),23833757),((.product 75 64),3477336),((.product 72 6),204751756),((.product 92 8),336746),((.product 50 8),83541241),((.product 69 8),240677766),((.product 93 8),48317952),((.product 63 8),3324799),((.product 70 8),56427212),((.product 82 8),88933625),((.product 77 64),47422764),((.product 77 60),10470789),((.product 61 13),55384585),((.product 56 56),879029),((.product 77 63),107099367),((.product 56 54),30223954),((.product 90 8),58083578),((.product 89 8),66614040),((.product 27 8),23368388),((.product 79 79),6457417),((.product 78 0),10470789),((.product 79 0),20209054),((.product 87 79),52076448),((.product 88 79),100135790),((.product 83 58),39267614),((.product 82 54),57552283),((.product 89 4),1738668),((.product 82 18),3620566),((.product 73 71),36748592),((.product 70 58),9016944),((.product 74 58),14728048),((.product 71 58),51641242),((.product 93 58),3800940),((.product 93 57),18780200),((.product 68 58),1453845),((.product 70 61),16754699),((.product 58 50),18205384),((.product 72 71),36748592),((.product 71 71),11548031),((.product 93 72),18780200),((.product 94 72),1738668),((.product 91 72),1738668),((.product 93 61),24653466),((.product 93 92),869334),((.product 69 62),47422764),((.product 69 61),34960083),((.product 91 69),439515),((.product 91 54),19180934),((.product 92 61),13765281),((.product 61 25),9413369)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨11168,6,1849421,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1631,7,8084194,⟨2,[(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14384,7,223472480,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,172485843,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1631,12,19279862,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,62966098,⟨2,[(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10720,12,158135726,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10913,2,82235739,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11169,6,89780908,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5210,2,36497076,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨4442,2,140311688,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨94,12,4900966,⟨2,[(92,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 61 43),30904291),((.product 61 20),4086648),((.product 61 40),118277),((.product 61 37),2853458),((.product 61 34),2126834),((.product 61 22),2148944),((.product 62 41),515037),((.product 62 20),792450),((.product 62 47),22183830),((.product 88 62),100727845),((.product 94 91),46236),((.product 93 88),5021146),((.product 95 0),647297),((.product 72 47),525166),((.product 72 37),1260946),((.product 72 0),26880086),((.product 75 0),39640193),((.product 58 0),34555183),((.product 94 58),17498490),((.product 14 4),2640170),((.product 94 82),4438611),((.product 71 4),150071672),((.product 79 57),6524608),((.product 79 58),21642696),((.product 78 70),13870658),((.product 79 76),37719724),((.product 72 6),109717260),((.product 90 77),28865455),((.product 50 8),55347773),((.product 86 8),9516940),((.product 95 8),262254786),((.product 63 8),20442309),((.product 74 8),6418573),((.product 77 4),6059922),((.product 82 8),131806646),((.product 72 10),58062246),((.product 82 11),22193053),((.product 77 56),52708502),((.product 77 75),1800118),((.product 95 77),2080599),((.product 94 8),20133031),((.product 77 68),6935329),((.product 91 77),693533),((.product 35 8),22150948),((.product 34 8),72383520),((.product 47 8),34346318),((.product 94 79),5039673),((.product 88 79),46276087),((.product 82 82),24979051),((.product 82 73),46533445),((.product 83 58),7397684),((.product 82 72),51519402),((.product 82 71),36856183),((.product 91 82),369884),((.product 88 4),60715992),((.product 35 4),2591468),((.product 76 72),1185425),((.product 73 71),25747790),((.product 91 76),369884),((.product 70 58),6472974),((.product 74 58),78059501),((.product 93 58),35986250),((.product 93 57),18898999),((.product 91 58),6020898),((.product 58 50),22328445),((.product 92 70),8553573),((.product 75 74),13794886),((.product 72 71),42170798),((.product 95 75),37421337),((.product 93 75),1113886),((.product 93 72),23678609),((.product 72 68),26767303),((.product 91 72),19414133),((.product 94 94),393002),((.product 95 54),11420175),((.product 95 62),1148886),((.product 95 61),5871912),((.product 54 54),28779002),((.product 61 54),53416797),((.product 86 62),2905836),((.product 92 62),28889712),((.product 91 61),9291908),((.product 91 91),184942),((.product 62 18),6663514),((.product 61 26),5531796),((.product 62 25),13863509),((.product 61 25),28988447),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),92471)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨11168,6,1178386,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1871,7,64759060,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,208640111,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,220721442,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1631,12,8702863,⟨2,[(92,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,10400939,⟨2,[(85,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10720,12,116049801,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10913,2,158921838,⟨2,[(96,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11169,6,80255908,⟨2,[(96,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨5466,2,75669043,⟨2,[(94,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨4190,10,54700608,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 61 43),11556034),((.product 61 41),5513570),((.product 61 20),14848240),((.product 61 40),1027311),((.product 61 37),804260),((.product 61 34),5570860),((.product 93 36),2215625),((.product 88 62),3331158),((.product 87 62),51157757),((.product 93 88),18726222),((.product 94 61),12901375),((.product 95 92),561879),((.product 95 50),758160),((.product 94 69),266079),((.product 90 72),382401),((.product 94 75),9715910),((.product 58 43),887627),((.product 58 47),1212200),((.product 90 58),8410090),((.product 58 0),13515411),((.product 94 58),14194938),((.product 94 70),9089019),((.product 95 70),5880332),((.product 94 73),4153431),((.product 82 47),25154350),((.product 82 35),10823373),((.product 94 82),14246729),((.product 94 83),23884863),((.product 96 4),23126706),((.product 95 82),39866118),((.product 79 75),7381328),((.product 79 57),46514937),((.product 72 6),172089068),((.product 32 8),1460652),((.product 90 77),64540930),((.product 86 8),7132100),((.product 93 8),54705323),((.product 96 8),116018149),((.product 70 8),142872264),((.product 77 56),26939859),((.product 82 77),12094531),((.product 77 70),1868410),((.product 77 75),2803051),((.product 77 74),11245972),((.product 94 8),19879051),((.product 56 54),7104861),((.product 47 8),17561743),((.product 95 79),26616673),((.product 87 79),12456737),((.product 88 79),56824618),((.product 82 72),3162957),((.product 94 4),60512139),((.product 91 82),403151),((.product 92 82),3628359),((.product 82 18),15932380),((.product 76 72),4093762),((.product 72 70),16504258),((.product 74 58),22380710),((.product 71 58),45426880),((.product 93 58),41783111),((.product 93 57),16007993),((.product 62 57),1600282),((.product 86 58),976142),((.product 58 50),28017152),((.product 74 72),4180716),((.product 72 71),15222440),((.product 96 72),11551330),((.product 93 75),7378862),((.product 93 72),8240088),((.product 92 74),2170066),((.product 95 95),2623299),((.product 95 94),6807301),((.product 94 94),4934641),((.product 96 61),24876695),((.product 95 88),526365),((.product 54 54),42267438),((.product 69 62),1396323),((.product 91 54),3346350),((.product 92 62),6840063),((.product 91 61),29036502),((.product 92 91),125629),((.product 61 33),3035906),((.product 61 26),3799735),((.product 61 25),29510992),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),50394),((.square #[-12,3,2,0,6,1,11,-3,1,6,-6,-4,-8,8]),1317)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨10885,5,14142320,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,6,34865727,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1871,7,186094531,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,137022752,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,22125934,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,395630048,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10720,12,210118688,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 90 18),7367744),((.product 61 44),527270),((.product 61 43),45206603),((.product 61 38),789614),((.product 61 27),2743321),((.product 90 61),12400304),((.product 90 54),15896624),((.product 93 87),31016276),((.product 96 50),11400582),((.product 94 54),29146483),((.product 96 68),22778461),((.product 96 93),11400582),((.product 84 71),72845380),((.product 87 71),92316844),((.product 96 74),11400582),((.product 82 47),35845954),((.product 82 34),1747681),((.product 82 0),25830738),((.product 93 4),10082406),((.product 94 83),4369202),((.product 96 82),64002213),((.product 79 69),20130239),((.product 83 79),38508465),((.product 54 6),282987186),((.product 72 6),186094531),((.product 90 56),1485629),((.product 68 8),72685216),((.product 69 8),237476918),((.product 93 8),76814069),((.product 96 77),2969383),((.product 71 8),13663286),((.product 70 8),253480803),((.product 82 8),15941403),((.product 70 10),14142320),((.product 69 11),5938766),((.product 71 11),14438904),((.product 77 77),5938766),((.product 77 56),5345598),((.product 56 56),7093862),((.product 94 8),70035744),((.product 77 62),14438904),((.product 90 8),51182859),((.product 77 49),2833379),((.product 96 6),40716393),((.product 94 79),2701957),((.product 88 79),155846271),((.product 82 33),2219050),((.product 82 18),30295664),((.product 82 26),12113717),((.product 93 70),7071160),((.product 74 54),12736044),((.product 71 61),198363205),((.product 96 94),17089521),((.product 93 54),12736044),((.product 96 90),25200080),((.product 93 92),5041203),((.product 68 54),45556922),((.product 91 69),7367744),((.product 54 50),12736044),((.product 91 91),2516280),((.product 61 33),2013024),((.product 61 32),1953707),((.product 61 14),789614),((.product 47 43),8871384),((.product 43 43),10702992),((.product 25 25),5933951)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨11168,6,11321360456,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,300000000001,⟨2,[(61,2),(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,81818181818,⟨2,[(87,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨10720,9,488678639542,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10720,12,118181818183,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 25),8849720280),((.product 47 25),1102422123),((.product 43 26),4022250477),((.product 47 33),1566433566),((.product 91 47),1131246027),((.product 91 34),292975207),((.product 61 34),1118881119),((.product 62 35),5811061666),((.product 69 35),2237762238),((.product 94 38),1512237762),((.five 5602888828),314685),((.product 91 89),25351080738),((.product 90 62),66783216781),((.product 94 89),46547202797),((.product 88 71),51953989193),((.product 87 71),28251350922),((.product 93 71),116394151304),((.product 71 2),83374443737),((.product 82 44),20469866497),((.product 82 41),5594405594),((.product 82 47),24113509218),((.product 82 37),16223776224),((.product 82 36),16223776224),((.product 90 83),13217418945),((.product 82 0),77884615384),((.product 82 2),94667832167),((.product 91 64),90010966308),((.product 91 6),51329465991),((.product 32 8),81969993643),((.product 68 8),185954227590),((.product 82 8),130630642089),((.product 94 77),39379370629),((.product 91 77),14118563255),((.product 90 8),36013986013),((.product 93 6),153816433566),((.product 79 79),38284488239),((.product 93 5),118404640815),((.product 88 79),37714240304),((.product 89 79),176933884301),((.product 64 28),18461538462),((.product 82 26),36980642085),((.product 93 3),1),((.product 71 58),94563254926),((.product 94 71),133684678958),((.product 71 61),252718372537),((.product 63 25),23076923077),((.product 94 68),39379370630),((.product 93 90),5760092179),((.product 93 89),46940559441),((.product 94 50),7561188811),((.product 68 62),11188811188),((.product 91 69),1464876033),((.product 91 91),24026462174),((.product 47 0),11188811188),((.product 90 41),2237762238),((.product 90 44),6684297521),((.product 89 44),1448887476),((.product 35 28),548607756),((.product 43 27),9878830261),((.product 44 27),223776224),((.product 47 43),3993858869),((.product 48 44),717215512),((.product 33 25),223776224),((.product 25 25),3692307692)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1807,7,300000000,⟨2,[(61,2),(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,12000000,⟨2,[(87,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨10720,9,500000000,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10720,12,188000000,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩],[((.product 43 25),2613333),((.product 47 25),2026667),((.product 34 25),640000),((.product 28 26),1280000),((.product 47 32),1280000),((.product 27 25),640000),((.product 90 25),622222),((.product 90 26),622222),((.product 91 43),7733333),((.product 91 41),6400000),((.product 68 43),12800000),((.product 61 35),56800000),((.five 5602888828),1200),((.product 88 71),20666667),((.product 87 71),107333333),((.product 93 71),22000000),((.product 82 23),6400000),((.product 82 21),1600000),((.product 88 83),80000000),((.product 82 3),40000000),((.product 91 6),32000000),((.product 62 6),212444444),((.product 32 8),83200000),((.product 68 8),160000000),((.product 69 8),24000000),((.product 82 8),390666667),((.product 71 13),32000000),((.product 94 8),126000000),((.product 91 56),25777778),((.product 90 8),119777778),((.product 34 8),4800000),((.product 93 6),272222222),((.product 47 6),9333333),((.product 79 79),68000000),((.product 93 5),38000000),((.product 88 79),120000000),((.product 84 79),12000000),((.product 82 62),190666667),((.product 83 61),16000000),((.product 82 18),1600000),((.product 71 62),104000000),((.product 90 35),622222),((.product 90 47),3822222),((.product 90 20),5155556),((.product 90 41),6400000),((.product 68 26),6400000),((.product 62 26),5600000),((.product 69 25),3200000),((.product 43 35),480000),((.product 43 27),3840000),((.product 47 47),5546667),((.product 47 43),10773333),((.product 48 44),320000),((.product 25 25),8960000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 11909 (.cut 10917 (.normal d0) (.cut 12193 (.normal d1) (.cut 11169 (.normal d2) (.normal d3)))) (.cut 10917 (.normal d4) (.normal d5)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 11909)).push (cutRow 10917))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 11909)).push (flip (cutRow 10917))).push (cutRow 12193))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 11909)).push (flip (cutRow 10917))).push (flip (cutRow 12193))).push (cutRow 11169))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 11909)).push (flip (cutRow 10917))).push (flip (cutRow 12193))).push (flip (cutRow 11169)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((base.push (flip (cutRow 11909))).push (cutRow 10917))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((base.push (flip (cutRow 11909))).push (flip (cutRow 10917)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)
end H14Root10400.C041

namespace H14Root10400.C042
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(1,16383,-2,5151),(-1,16383,2,1631),(1,16383,-2,14387)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1988,3,53216720,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14387,3,54947751,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1615,4,116299409,⟨2,[(61,2),(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1871,4,48466606,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,83882287,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,89493425,⟨2,[(92,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨11168,6,23693776,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14384,7,63857364,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,31735575,⟨2,[(87,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10720,9,434407088,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 28),566310),((.product 61 47),13834615),((.five 5602888828),365),((.product 84 61),35050317),((.product 84 62),12081022),((.product 88 62),33732244),((.product 90 54),6769650),((.product 72 47),3184310),((.product 72 35),5099803),((.product 92 72),81556868),((.product 90 72),1692413),((.product 90 58),1692413),((.product 61 2),46361581),((.product 92 73),32708996),((.product 90 73),1692413),((.product 61 3),39090983),((.product 84 83),74691036),((.product 87 83),7880509),((.product 79 58),18955020),((.product 54 6),133866372),((.product 33 8),36035606),((.product 92 56),27473876),((.product 95 8),17272837),((.product 61 8),109793197),((.product 93 8),42786612),((.product 56 0),3384825),((.product 82 8),161401322),((.product 79 56),7837347),((.product 61 11),6855139),((.product 94 8),118293644),((.product 90 8),17966807),((.product 35 8),48398390),((.product 79 79),7837347),((.product 79 0),20031804),((.product 87 79),3918673),((.product 88 79),119491153),((.product 83 73),54947751),((.product 82 73),11514085),((.product 83 58),19345752),((.product 82 54),28852820),((.product 93 82),28300772),((.product 73 71),19437756),((.product 73 61),33029723),((.product 95 73),32708996),((.product 73 26),2222853),((.product 71 58),42185370),((.product 62 58),33861881),((.product 61 58),1428974),((.product 88 2),82383008),((.product 71 54),58462089),((.product 72 62),17175526),((.product 95 72),81556868),((.product 63 61),115572885),((.product 95 54),27473876),((.product 90 0),3384825),((.product 91 91),3384825),((.product 54 26),10027720),((.product 61 33),1371028),((.product 61 26),19800932),((.product 54 25),2864174)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1988,3,42902273,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨14387,3,74560791,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1615,4,79830226,⟨2,[(61,2),(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,99273984,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,58324827,⟨2,[(92,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨5151,6,86651265,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,6,42411218,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1871,7,76150003,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,24879027,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,80575942,⟨2,[(87,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨10720,9,334440445,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 47),1044145),((.product 61 21),123928),((.product 61 27),20142123),((.five 5602888828),274),((.product 95 91),11295510),((.product 89 61),2108204),((.product 94 61),21606404),((.product 95 62),18543491),((.product 88 62),23263311),((.product 90 54),35193145),((.product 95 71),28852594),((.product 95 63),309819),((.product 90 72),21381293),((.product 71 0),5622952),((.product 25 2),20060245),((.product 33 2),7456079),((.product 90 58),32778166),((.product 90 73),13263311),((.product 90 82),17219685),((.product 84 83),28816060),((.product 87 82),10481921),((.product 87 83),12842637),((.product 82 0),16133885),((.product 79 52),37280395),((.product 79 73),16316553),((.product 79 59),20963842),((.product 54 6),161902971),((.product 72 6),65183474),((.product 25 8),35333369),((.product 68 8),99558373),((.product 69 8),54399613),((.product 82 8),136059385),((.product 77 64),6167732),((.product 79 12),20424793),((.product 77 63),68393059),((.product 62 56),30577553),((.product 94 8),103328856),((.product 90 8),24192768),((.product 35 8),16684038),((.product 79 60),53596948),((.product 88 79),70764519),((.product 84 79),6811547),((.product 82 73),33350884),((.product 82 54),25685274),((.product 93 82),16675442),((.product 73 71),26403052),((.product 71 58),21570945),((.product 62 58),26403052),((.product 62 52),16851663),((.product 94 2),16040939),((.product 87 2),21662816),((.product 91 58),18790630),((.product 95 2),14163219),((.product 35 2),169344),((.product 27 2),1039703),((.product 34 2),1039703),((.product 43 2),13560558),((.product 72 71),26403052),((.product 71 54),27193897),((.product 72 62),10999839),((.product 69 62),6167732),((.product 90 0),13087627),((.product 92 0),51443615),((.product 62 51),5851824),((.product 62 50),14383495),((.product 91 51),51443615),((.product 86 61),309819),((.product 91 61),40907609),((.product 89 88),1529039),((.product 95 89),14426297),((.product 61 33),4912122),((.product 61 25),1223016)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1871,4,100359231093,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,229959567394,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨11168,6,183121336034,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨14385,7,62378568426,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,33662246341,⟨2,[(87,1)]⟩,⟨20,[(27,2),(61,10),(95,5)]⟩⟩,⟨10720,9,390519050713,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 61 44),3192509650),((.product 61 43),3612285194),((.product 61 47),6478011745),((.product 54 27),12965643750),((.five 5602888828),228815),((.product 89 61),90320479994),((.product 61 0),130627737226),((.product 54 0),62378568427),((.product 72 28),28631482),((.product 72 47),114525930),((.product 84 71),38238544732),((.product 88 63),5245767570),((.product 89 72),16800244583),((.product 89 58),58283333970),((.product 69 2),62378568425),((.product 72 2),36510413880),((.product 73 2),36510413880),((.product 82 22),10527335958),((.product 90 82),40049986624),((.product 84 82),31873377409),((.product 88 83),22353855365),((.product 87 83),6734691278),((.product 94 64),31189284213),((.product 64 54),57249359881),((.product 64 58),35716283869),((.product 79 58),40476172278),((.product 79 73),33600489165),((.product 26 8),12807490350),((.product 33 8),17901020369),((.product 93 8),49893300722),((.product 56 0),162888523714),((.product 71 8),110379332747),((.product 70 8),203173615623),((.product 62 13),112529980510),((.product 95 13),29253945809),((.product 63 56),62168227156),((.product 95 56),1830167769),((.product 35 8),12577735316),((.product 28 8),30433935873),((.product 79 79),33600489166),((.product 79 0),31713838040),((.product 87 79),16800244583),((.product 88 79),128809492873),((.product 82 73),93636004637),((.product 82 72),64114622744),((.product 82 26),10759669304),((.product 82 17),5818381931),((.product 73 71),12799021668),((.product 95 73),18255206940),((.product 73 61),66186112279),((.product 91 73),40049986624),((.product 71 58),86089960637),((.product 95 58),76141475905),((.product 91 58),9102610158),((.product 88 2),44933847976),((.product 72 63),66329269691),((.product 72 71),46542668246),((.product 95 72),68291665074),((.product 63 54),16386593801),((.product 71 69),67367600413),((.product 94 71),33683800206),((.product 91 72),73286200176),((.product 71 61),14095616616),((.product 95 69),1935338403),((.product 95 54),98486032025),((.product 95 94),15594642106),((.product 95 61),40140864448),((.product 69 62),33829632744),((.product 94 69),1),((.product 94 62),41990522414),((.product 91 69),5110788397),((.product 92 0),31189284213),((.product 94 91),2555394199),((.product 91 61),15029082432),((.product 61 25),23320701647)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1871,4,7670118,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,168610569,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,76989645,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨5151,6,3483728,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14385,7,130450082,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,271538462,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10917,8,334807692,⟨2,[(96,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨5210,8,6449704,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 61 28),9150888),((.product 61 48),14575444),((.product 61 27),26684911),((.five 5602888828),2322),((.product 94 89),8953402),((.product 94 90),1838018),((.product 50 0),22884615),((.product 61 0),97964875),((.product 94 0),61249449),((.product 96 92),7035873),((.product 88 71),46442308),((.product 88 63),37124827),((.product 87 63),9372954),((.product 90 72),5318047),((.product 90 75),1741864),((.product 70 47),2884615),((.product 89 58),34659763),((.product 90 58),23287722),((.product 58 2),9164201),((.product 70 2),7951183),((.product 82 42),9651139),((.product 82 47),14496569),((.product 82 31),180725),((.product 82 35),11375016),((.product 89 82),8082903),((.product 95 82),3787376),((.product 95 83),2884615),((.product 94 64),56826923),((.product 64 58),26886095),((.product 79 58),100332840),((.product 94 6),26849112),((.product 58 6),83239645),((.product 50 8),79955621),((.product 61 8),44903846),((.product 56 2),5769231),((.product 64 56),53113905),((.product 56 6),28143491),((.product 62 13),116538462),((.product 96 13),12887763),((.product 71 13),35813609),((.product 79 9),16131657),((.product 63 56),57810651),((.product 79 0),192803254),((.product 64 0),104585799),((.product 88 79),192374260),((.product 82 73),64421503),((.product 83 70),35813609),((.product 82 75),16165806),((.product 82 53),32993516),((.product 82 26),21026155),((.product 82 15),3052436),((.product 82 49),282009),((.product 63 58),109859467),((.product 71 70),47071006),((.product 71 58),62551775),((.product 96 70),121675296),((.product 70 61),78587278),((.product 91 70),41871302),((.product 94 63),69005178),((.product 94 71),57906805),((.product 91 72),8801775),((.product 96 96),3786982),((.product 95 95),14770710),((.product 96 69),60481320),((.product 96 61),22540680),((.product 96 91),24243713),((.product 96 50),12588757),((.product 90 0),26379438),((.product 92 0),76667349),((.product 89 0),48516461),((.product 68 61),47241124),((.product 90 88),4023669),((.product 61 33),3013314)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1615,4,1718442,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1871,4,4450150,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,232013693,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,80688062,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨5151,6,1923834,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14385,7,68395379,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,277699615,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10916,0,333110826,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 61 44),21090971),((.product 61 45),4798631),((.product 61 43),5028669),((.product 61 37),6004279),((.product 61 34),1893025),((.product 61 22),20504236),((.five 5602888828),2309),((.product 94 90),60102696),((.product 97 62),72684638),((.product 94 0),27878477),((.product 95 62),2884039),((.product 96 62),65586650),((.product 88 71),28302953),((.product 92 63),961917),((.product 90 58),176445015),((.product 69 2),6319213),((.product 82 41),2887942),((.product 82 20),9563303),((.product 82 47),17083166),((.product 82 37),5860642),((.product 82 38),10079521),((.product 82 35),2509405),((.product 97 83),3327343),((.product 61 60),1697903),((.product 94 5),25304236),((.product 79 58),20802054),((.product 79 70),50608472),((.product 94 6),28587077),((.product 72 6),6168592),((.product 90 56),79363286),((.product 50 8),78764228),((.product 96 77),4046213),((.product 70 8),5648267),((.product 56 6),35560120),((.product 71 56),8243047),((.product 61 56),72273855),((.product 87 6),17881044),((.product 97 78),3159606),((.product 97 79),18940522),((.product 97 5),99548139),((.product 87 79),66689944),((.product 88 79),153909114),((.product 79 22),3159606),((.product 83 58),82403766),((.product 82 54),32006162),((.product 82 66),21094395),((.product 82 61),113513393),((.product 91 83),1074882),((.product 82 26),1968815),((.product 82 15),5860642),((.product 71 70),39205819),((.product 71 58),42567394),((.product 62 58),80000000),((.product 91 70),47236628),((.product 91 58),50731707),((.product 70 25),6654685),((.product 71 69),39205819),((.product 94 63),2273000),((.product 94 71),35878477),((.product 91 72),961917),((.product 63 61),96492940),((.product 96 0),18548567),((.product 69 62),115844245),((.product 94 62),54594780),((.product 91 54),886607),((.product 92 0),34197689),((.product 68 61),28097561),((.product 97 97),6557980),((.product 94 61),17821138),((.product 97 90),23618314),((.product 97 89),6557980),((.product 90 88),5244330),((.product 61 17),6004279),((.product 61 14),5183398)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨14496,4,276183892139,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,80207397178,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14385,7,22232976153,⟨2,[(93,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,9,279446940902,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨10912,2,313584514331,⟨2,[(90,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨5211,2,28344279294,⟨2,[(97,1)]⟩,⟨2,[(90,1)]⟩⟩],[((.product 61 28),10361243964),((.product 61 44),5111843136),((.product 61 48),3999973265),((.product 97 44),4408631672),((.product 97 40),49538294),((.product 54 47),1825095057),((.product 97 35),2256362649),((.five 5602888828),2335638),((.product 89 61),16825440720),((.product 91 87),13200829589),((.product 94 89),3166263395),((.product 94 90),82253715863),((.product 97 92),6838378352),((.product 84 62),16087106812),((.product 87 62),4223988939),((.product 90 69),14047701348),((.product 97 95),258160089),((.product 61 1),15462167974),((.product 90 58),172540615271),((.product 82 45),4191749103),((.product 82 23),10348921041),((.product 82 36),10348921041),((.product 84 82),2001876459),((.product 87 83),10509220399),((.product 82 0),70232581114),((.product 78 61),42457174579),((.product 94 79),15462940095),((.product 93 79),197521109),((.product 79 58),84600266640),((.product 79 70),43590933792),((.product 72 6),28344279296),((.product 90 56),92070515051),((.product 50 8),51863117869),((.product 61 8),107352902899),((.product 97 8),2232778630),((.product 56 0),18776356709),((.product 77 0),9567922573),((.product 70 8),46069823710),((.product 56 6),608365015),((.product 82 10),8447977874),((.product 82 12),20958745518),((.product 62 13),60698237130),((.product 92 13),1),((.product 82 77),9404199522),((.product 71 56),7023850673),((.product 87 79),56788197016),((.product 88 79),163179102264),((.product 84 79),1548565504),((.product 79 21),79008444),((.product 82 54),75865883166),((.product 82 32),6072589008),((.product 82 49),2462912668),((.product 71 70),36488074665),((.product 71 58),70279986167),((.product 62 58),81825095052),((.product 97 70),13181373760),((.product 91 70),41714483233),((.product 91 58),52374697546),((.product 61 52),65888924303),((.product 71 69),38313169720),((.product 72 62),1),((.product 97 75),247691472),((.product 94 71),43733148976),((.product 75 61),65888924305),((.product 63 61),21214401691),((.product 96 96),3166263395),((.product 69 62),25648116140),((.product 97 62),6466841144),((.product 94 62),43173176637),((.product 69 61),42457174582),((.product 91 54),13619080541),((.product 92 0),25288627724),((.product 62 61),8776102344),((.product 97 97),3166263394),((.product 97 94),3424423485),((.product 97 91),14266554738),((.product 94 91),17690978221),((.product 91 61),10384385058),((.product 90 88),6121673005),((.product 61 17),3092433594)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 4036 (.cut 1823 (.normal d0) (.normal d1)) (.cut 11173 (.normal d2) (.cut 10917 (.normal d3) (.cut 10916 (.normal d4) (.normal d5)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 4036)).push (cutRow 1823))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (cutRow 4036)).push (flip (cutRow 1823)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 4036))).push (cutRow 11173))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (flip (cutRow 4036))).push (flip (cutRow 11173))).push (cutRow 10917))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 4036))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (cutRow 10916))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((base.push (flip (cutRow 4036))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (flip (cutRow 10916)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 62 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 62 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,p5⟩)⟩)⟩)⟩)
end H14Root10400.C042

namespace H14Root10400.C043
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(1,16383,-2,5151),(-1,16383,2,1631),(-1,16383,2,14387)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1871,4,39578947,⟨2,[(61,2),(69,2),(89,1),(90,1),(98,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14752,4,34947368,⟨2,[(92,1)]⟩,⟨2,[(61,2),(69,2),(89,1),(90,1),(98,1)]⟩⟩,⟨5151,6,19789474,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,6,255578947,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,250526316,⟨60,[(25,6),(61,20),(63,10),(69,10),(86,5),(89,10),(90,10),(92,15),(93,5),(97,10),(98,10)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,126736842,⟨2,[(87,1)]⟩,⟨60,[(25,6),(61,20),(63,10),(69,10),(86,5),(89,10),(90,10),(92,15),(93,5),(97,10),(98,10)]⟩⟩,⟨10720,9,272842105,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 93 32),3831579),((.product 61 27),21073684),((.product 61 35),25031579),((.five 5602888828),5516),((.product 91 89),34421053),((.product 90 54),58947368),((.product 94 68),19157895),((.product 63 43),23410526),((.product 63 27),7789474),((.product 63 35),315789),((.product 87 71),20210526),((.product 32 2),7663158),((.product 71 2),58947368),((.product 82 43),28210526),((.product 82 47),41431579),((.product 82 36),26810526),((.product 82 38),84211),((.product 84 83),15657895),((.product 93 82),50815789),((.product 93 83),42736842),((.product 82 2),227421053),((.product 98 5),133184211),((.product 98 64),10526316),((.product 79 53),26105263),((.product 68 64),21052632),((.product 79 70),12210526),((.product 98 6),104078947),((.product 69 6),474526316),((.product 32 8),30652632),((.product 97 8),17473684),((.product 68 8),371789474),((.product 82 8),44526316),((.product 79 13),158894737),((.product 90 8),11105263),((.product 89 8),11105263),((.product 64 64),57789474),((.product 94 5),29684211),((.product 87 79),89263158),((.product 89 79),101684210),((.product 83 70),67789474),((.product 83 69),27473684),((.product 97 82),210526),((.product 98 82),47631579),((.product 82 26),30621053),((.product 71 58),98105263),((.product 90 2),60052632),((.product 92 2),9894737),((.product 89 2),11000000),((.product 35 2),2947368),((.product 72 71),14736842),((.product 71 69),39157895),((.product 98 63),19157895),((.product 98 71),19578947),((.product 63 25),5242105),((.product 94 92),4947368),((.product 62 62),22210526),((.product 90 0),60052632),((.product 89 0),11000000),((.product 93 90),34421053),((.product 93 92),4947368),((.product 93 35),1473684),((.product 90 36),11789474),((.product 94 47),5305263),((.product 90 48),4868421),((.product 89 48),910526),((.product 90 43),2331579),((.product 89 43),12142105),((.product 90 28),3957895),((.product 61 32),7663158)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14386,0,102689511,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1871,4,53186258,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,107359949,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,54426190,⟨2,[(92,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨1567,6,9012019,⟨2,[(97,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨5151,6,36715683,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1807,7,123364860,⟨2,[(61,2),(88,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1869,7,17934815,⟨2,[(61,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1871,7,1984642,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14448,7,72641850,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨5151,9,81086040,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,9,339598184,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 93 25),527787),((.product 93 32),3340994),((.product 69 43),5491351),((.product 69 48),2469120),((.product 61 27),20000000),((.five 5602888828),347),((.product 97 95),6174442),((.product 89 61),4790021),((.product 84 61),4222095),((.product 93 61),5412607),((.product 88 62),2655123),((.product 61 0),34929544),((.product 93 69),8967407),((.product 95 71),11385222),((.product 92 72),97602067),((.product 93 63),4784645),((.product 33 2),2911692),((.product 61 2),78466125),((.product 69 2),11113918),((.product 82 24),60470),((.product 82 20),5687902),((.product 82 47),11361445),((.product 82 40),1931729),((.product 82 35),3177619),((.product 92 82),6754814),((.product 88 83),8220945),((.product 87 82),20592063),((.product 93 82),8155793),((.product 79 69),29269717),((.product 79 72),9194570),((.product 79 58),3654124),((.product 54 6),58619782),((.product 69 6),20949039),((.product 61 8),2598294),((.product 68 8),204697338),((.product 70 8),33045972),((.product 82 8),113242077),((.product 77 63),9580043),((.product 77 71),6499273),((.product 92 8),37045206),((.product 98 8),40122554),((.product 93 6),9954274),((.product 95 6),2012461),((.product 79 79),51107740),((.product 93 79),10760701),((.product 87 79),75418602),((.product 88 79),57803933),((.product 84 79),22075038),((.product 88 64),34783335),((.product 95 64),74698),((.product 83 58),10831808),((.product 83 51),297853),((.product 82 18),5430829),((.product 73 71),11266050),((.product 97 73),6929200),((.product 70 62),12494995),((.product 62 58),1911332),((.product 61 58),27135641),((.product 90 2),12836189),((.product 92 2),42524515),((.product 89 2),12836189),((.product 34 2),5134476),((.product 72 71),48967407),((.product 71 54),14485932),((.product 72 62),50878740),((.product 97 72),51464827),((.product 71 50),17626210),((.product 96 94),4483704),((.product 95 94),8352485),((.product 62 54),16397265),((.product 97 69),12348884),((.product 97 54),11748976),((.product 62 51),10663268),((.product 62 50),30803592),((.product 93 93),4483704),((.product 93 90),11517600),((.product 93 92),10776008),((.product 93 89),5960162),((.product 91 51),7242966),((.product 97 51),1380648),((.product 89 87),1935955),((.product 95 90),10403829),((.product 92 92),5484118),((.product 95 89),10403829),((.product 69 25),4385128)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14386,0,118583807873,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1871,4,51792522891,⟨2,[(61,2),(97,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14752,4,88356854007,⟨2,[(92,1)]⟩,⟨2,[(61,2),(97,1)]⟩⟩,⟨5151,6,82974333587,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,6,38853676652,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,108941982339,⟨2,[(61,2),(97,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1869,7,36061731455,⟨2,[(61,2),(97,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1871,7,28226458692,⟨2,[(61,2),(97,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14448,7,90670958162,⟨2,[(87,1)]⟩,⟨2,[(61,2),(97,1)]⟩⟩,⟨5151,9,66980275648,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,9,288557398700,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 93 25),2073450525),((.product 97 32),1),((.product 61 43),17397705706),((.product 61 27),24349426423),((.five 5602888828),1185813),((.product 89 61),14258479824),((.product 93 61),13343236772),((.product 89 54),14909218455),((.product 90 54),34336056775),((.product 61 0),15421308906),((.product 93 62),1296938187),((.product 93 68),18030865737),((.product 94 91),2994140466),((.product 94 62),3121647274),((.product 97 63),6625732442),((.product 25 2),23152430472),((.product 82 43),244284888),((.product 82 20),4629528765),((.product 82 47),12346290341),((.product 82 37),8872163074),((.product 88 83),22047949164),((.product 97 83),6625732446),((.product 79 50),60790624737),((.product 64 54),16641908059),((.product 83 60),8299083920),((.product 51 6),87817116456),((.product 72 6),121036560184),((.product 61 8),109558471568),((.product 62 8),19634397958),((.product 68 8),288531814814),((.product 82 8),97002558377),((.product 77 64),7544771809),((.product 62 12),53643636),((.product 61 13),28516959643),((.product 77 63),28516959644),((.product 94 8),29390113064),((.product 90 8),29044317898),((.product 89 8),48426178096),((.product 34 8),18234876617),((.product 47 8),25932821654),((.product 97 6),22030783204),((.product 79 60),35639184628),((.product 79 79),19209375264),((.product 87 79),70865725858),((.product 88 79),21228439375),((.product 97 64),35209952966),((.product 89 79),5304530824),((.product 94 2),5199306754),((.product 70 62),6243294543),((.product 97 2),17547412727),((.product 89 2),12681769416),((.product 35 2),3563753403),((.product 27 2),2139638526),((.product 34 2),7212346294),((.product 47 2),7867624002),((.product 48 2),5468020140),((.product 43 2),25573491785),((.product 72 71),55297515887),((.product 71 54),49054221345),((.product 71 51),5466699680),((.product 91 63),11845341260),((.product 96 94),20630519106),((.product 97 94),29645951966),((.product 97 0),17547412730),((.product 62 51),55813320131),((.product 86 62),650738633),((.product 93 93),9015432863),((.product 93 90),32895725013),((.product 93 89),11615086242),((.product 91 51),5670958163),((.product 91 50),1296938188),((.product 97 90),4313155069),((.product 97 89),7797103244),((.product 89 88),20790831064),((.product 97 35),4990657754),((.product 90 36),2546669969),((.product 93 48),306016342),((.product 93 44),3300156803),((.product 90 47),9889246511),((.product 90 43),2947429232),((.product 97 44),1635074687)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14386,0,65175655616,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1871,4,92716476992,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,144215734785,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,27906976744,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨5151,6,22325581395,⟨2,[(91,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,6,19534883721,⟨2,[(90,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨1807,7,126076199901,⟨2,[(61,2),(90,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,26323602177,⟨2,[(87,1)]⟩,⟨2,[(61,2),(90,1)]⟩⟩,⟨10720,9,475724888669,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 93 26),7014914823),((.product 61 28),9483054194),((.product 61 40),2150390596),((.product 96 48),2046511628),((.product 96 47),3749359003),((.product 61 36),324141964),((.five 5602888828),983671),((.product 89 61),10477136531),((.product 90 51),232558140),((.product 96 90),116279070),((.product 93 50),11955891708),((.product 93 53),1341627200),((.product 96 93),5977945854),((.product 61 0),30648772306),((.product 94 61),12609729871),((.product 87 71),5517070757),((.product 95 63),5581395349),((.product 88 63),24933201385),((.product 90 72),10000000000),((.product 93 63),16744186047),((.product 86 2),2790697674),((.product 96 2),5581395349),((.product 68 2),5581395349),((.product 70 2),5581395349),((.product 82 44),19352335827),((.product 82 47),22404200341),((.product 82 23),596104539),((.product 82 22),9376276371),((.product 82 38),88974855),((.product 95 82),8739372947),((.product 88 83),23632740068),((.product 87 83),24975734585),((.product 93 82),36908082021),((.product 61 5),27403425647),((.product 51 5),20465116277),((.product 79 54),27906976745),((.product 79 58),48372093022),((.product 83 79),68837209303),((.product 51 6),60494804552),((.product 54 6),91321128154),((.product 72 6),152746165265),((.product 25 8),9294518665),((.product 32 8),20160206718),((.product 96 8),34245423059),((.product 62 8),45037110341),((.product 68 8),228451811537),((.product 61 11),35574198192),((.product 77 71),44651162793),((.product 90 8),45927758535),((.product 89 8),35462642256),((.product 34 8),3311232063),((.product 93 6),30196508094),((.product 95 6),30247402276),((.product 93 5),10393723050),((.product 88 79),125340065676),((.product 84 79),37431964374),((.product 95 64),8372093023),((.product 95 5),10232558139),((.product 82 72),60708470154),((.product 82 50),17923620169),((.product 82 18),14437497189),((.product 82 25),18697604446),((.product 71 70),11162790698),((.product 87 2),7471548738),((.product 91 58),10930232558),((.product 90 2),8372093023),((.product 89 2),8372093024),((.product 72 71),34418604651),((.product 71 54),930232558),((.product 72 62),56744186047),((.product 96 71),36984166254),((.product 63 61),68587258033),((.product 94 93),3583798685),((.product 95 94),9317169718),((.product 62 54),23255813953),((.product 91 54),1162790698),((.product 92 0),11162790698),((.product 62 50),16744186046),((.product 93 93),4254612285),((.product 93 90),10026860819),((.product 91 61),685654167),((.product 61 50),21914743676),((.product 95 90),116279070),((.product 93 31),399519333),((.product 93 44),2627270799),((.product 96 26),5722414646),((.product 96 25),8721694930),((.product 61 25),3154593935)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14386,0,144000000000,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1615,4,126704668158,⟨2,[(61,2),(84,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1871,4,17295331842,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,73171762366,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14752,4,176606015411,⟨2,[(92,1)]⟩,⟨2,[(61,2),(84,1)]⟩⟩,⟨14704,7,2666666667,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10720,9,459555555556,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 92 17),1354312702),((.product 92 26),784250559),((.product 92 18),288481233),((.product 61 28),15491722595),((.product 61 46),50708427),((.product 61 21),12571513796),((.product 54 44),7644444444),((.product 54 43),12355555556),((.product 61 27),11250708427),((.product 54 35),2755555556),((.five 5322888515),2863),((.five 5602888828),652693),((.product 88 61),5840417599),((.product 92 86),2571961223),((.product 93 61),5143922446),((.product 84 62),21777777778),((.product 72 47),444444444),((.product 92 72),40048023863),((.product 93 71),6000000000),((.product 58 44),7644444444),((.product 58 43),16815749441),((.product 58 41),60611484),((.product 58 35),355555556),((.product 90 58),2670345513),((.product 61 3),73589858315),((.product 84 83),116000000000),((.product 87 83),19463882675),((.product 82 81),3922843649),((.product 83 79),38222222222),((.product 54 6),122624906786),((.product 72 6),55111111111),((.product 82 80),35371613224),((.product 77 35),4176385782),((.product 95 8),133630643798),((.product 87 77),10440964454),((.product 86 8),27678846632),((.product 53 8),53431568481),((.product 72 11),50264578673),((.product 92 11),16691921452),((.product 79 9),5340691027),((.product 93 9),2670345513),((.product 77 56),27018841661),((.product 77 74),3922843649),((.product 77 51),27018841660),((.product 35 8),12805325379),((.product 34 8),1068138205),((.product 47 8),12862142680),((.product 48 8),22711890629),((.product 80 79),35371613224),((.product 88 79),107735520756),((.product 82 76),1777777778),((.product 83 61),19739497887),((.product 82 61),72775142928),((.product 73 71),41777777778),((.product 73 62),72888888889),((.product 95 73),28000000000),((.product 62 58),32888888889),((.product 95 58),21107432264),((.product 84 2),66856077554),((.product 58 25),4456972409),((.product 72 71),54222222222),((.product 72 62),73333333333),((.product 91 72),2670345513),((.product 91 71),3329654487),((.product 61 54),85142431022),((.product 95 54),34465324385),((.product 93 84),34664827243),((.product 91 91),1335172757),((.product 92 92),2571961223),((.product 92 35),570062143),((.product 92 37),1592701964),((.product 92 48),1279741486),((.product 92 20),1028784489),((.product 54 26),6577777778)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1871,4,16500,⟨2,[(61,2),(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨14496,4,9900,⟨2,[(92,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨1807,7,6600,⟨2,[(61,2),(92,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,13200,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14448,7,3300,⟨2,[(87,1)]⟩,⟨2,[(61,2),(92,1)]⟩⟩,⟨5151,9,6600,⟨2,[(91,1)]⟩,⟨2,[(88,1)]⟩⟩,⟨10720,9,75900,⟨2,[(88,1)]⟩,⟨2,[(91,1)]⟩⟩],[((.product 43 25),196),((.product 47 25),80),((.product 61 28),1120),((.product 61 27),3100),((.product 90 53),1000),((.product 61 0),2000),((.product 94 90),500),((.product 84 63),6600),((.product 61 2),2000),((.product 82 44),740),((.product 82 21),3060),((.product 82 36),3060),((.product 82 35),420),((.product 89 82),1950),((.product 94 5),4950),((.product 79 72),9900),((.product 54 6),27700),((.product 72 6),39600),((.product 32 8),9900),((.product 68 8),3300),((.product 71 8),3300),((.product 82 10),3900),((.product 90 8),1000),((.product 79 79),9900),((.product 87 79),12550),((.product 88 79),8900),((.product 84 79),6600),((.product 82 58),2100),((.product 82 18),3480),((.product 92 2),3300),((.product 72 71),9900),((.product 94 71),4950),((.product 72 62),9900),((.product 71 61),2300),((.product 94 62),4950),((.product 91 54),1000),((.product 92 0),3300),((.product 91 61),1000),((.product 90 84),1975),((.product 89 84),2475),((.product 47 47),384)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 14386 (.cut 12512 (.cut 10180 (.cut 1567 (.cut 12671 (.normal d0) (.normal d1)) (.normal d2)) (.normal d3)) (.normal d4)) (.normal d5))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(((((base.push (cutRow 14386)).push (cutRow 12512)).push (cutRow 10180)).push (cutRow 1567)).push (cutRow 12671))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((((base.push (cutRow 14386)).push (cutRow 12512)).push (cutRow 10180)).push (cutRow 1567)).push (flip (cutRow 12671)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 14386)).push (cutRow 12512)).push (cutRow 10180)).push (flip (cutRow 1567)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 62 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 62 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (cutRow 14386)).push (cutRow 12512)).push (flip (cutRow 10180)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((base.push (cutRow 14386)).push (flip (cutRow 12512)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(base.push (flip (cutRow 14386)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 39 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 39 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),p2⟩),p3⟩),p4⟩),p5⟩)
end H14Root10400.C043

namespace H14Root10400.C044
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(1,16383,-2,4703)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4403,3,84255700,⟨2,[(72,2),(94,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1615,7,81563602,⟨2,[(93,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,105222272,⟨2,[(61,2),(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,24491134,⟨5,[(47,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨4698,10,14227388,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨4702,10,43689465,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10661,10,166508717,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,166508717,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,12,132898227,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10657,12,11569066,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10720,12,169065713,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 91 26),1697114),((.product 61 43),11168529),((.product 54 43),7996424),((.product 61 35),19150648),((.five 2026489427),441),((.product 95 92),16870312),((.product 91 62),81071872),((.product 92 0),7385884),((.product 96 92),37934237),((.product 96 62),21627179),((.product 72 47),14705409),((.product 91 71),79508270),((.product 95 74),21618239),((.product 58 47),5826851),((.product 61 2),64228878),((.product 71 2),14126062),((.product 95 73),9190881),((.product 76 2),18381761),((.product 82 47),6521830),((.product 82 37),20091194),((.product 82 35),662792),((.product 79 73),65873938),((.product 72 6),159713903),((.product 25 8),16334178),((.product 18 8),81458),((.product 92 8),27743506),((.product 69 8),316312522),((.product 94 8),95101575),((.product 77 4),84255700),((.product 92 9),83254359),((.product 61 9),38945016),((.product 64 11),26340833),((.product 60 9),166508717),((.product 95 9),36343317),((.product 77 71),151736949),((.product 96 8),76080068),((.product 77 62),16913525),((.product 95 8),45929568),((.product 48 8),34475935),((.product 80 2),25307704),((.product 95 60),4783192),((.product 82 55),45310684),((.product 82 71),18113545),((.product 96 4),42127850),((.product 95 4),20509611),((.product 92 82),12653852),((.product 82 18),1287439),((.product 82 26),21626583),((.product 82 25),2875279),((.product 94 73),9190881),((.product 71 58),125221278),((.product 96 2),46911042),((.product 62 58),24735509),((.product 58 26),2630904),((.product 72 62),18381761),((.product 92 71),7063031),((.product 72 25),3676352),((.product 61 54),22637461),((.product 62 61),39570854),((.product 95 95),21063925),((.product 92 61),32114439),((.product 91 41),15173695),((.product 54 26),14641037),((.product 61 25),27579794)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1871,7,154792716,⟨2,[(61,2),(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,126137156,⟨5,[(47,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨4191,10,57621077,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10657,10,43827974,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10661,10,95172414,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10720,10,144378148,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,139000387,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1631,12,67586207,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,25277024,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10657,12,12413793,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10720,12,133793103,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 28),4720651),((.product 92 35),10000000),((.product 61 35),1633475),((.five 2026489427),172),((.product 91 62),70802015),((.product 92 0),19500194),((.product 96 0),35707090),((.product 91 71),13328167),((.product 25 2),3524215),((.product 89 58),6931422),((.product 95 58),18775668),((.product 82 43),9439752),((.product 82 48),12950019),((.product 82 47),3976753),((.product 82 37),17670670),((.product 82 22),7951957),((.product 82 36),17670670),((.product 82 35),4069740),((.product 95 82),11801627),((.product 71 4),43378535),((.product 82 2),94397520),((.product 92 6),3103448),((.product 61 6),37907788),((.product 54 6),50275087),((.product 72 6),286896552),((.product 68 8),191414181),((.product 69 8),322448663),((.product 94 8),28609066),((.product 63 8),30391321),((.product 77 64),80000000),((.product 92 9),55207284),((.product 60 9),96551724),((.product 95 9),29500194),((.product 95 8),93816350),((.product 91 8),36218520),((.product 89 8),67407981),((.product 83 58),28585819),((.product 92 82),49767532),((.product 82 26),19257652),((.product 71 58),151414181),((.product 38 2),22006974),((.product 43 2),1469198),((.product 45 2),3034483),((.product 93 71),21689268),((.product 94 62),1913987),((.product 69 62),80000000),((.product 91 0),35707090),((.product 62 61),9546687),((.product 92 61),15594731),((.product 91 35),5594731),((.product 61 25),21588532)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1871,7,219000000,⟨2,[(61,2),(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,111500000,⟨5,[(47,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨4191,10,27000000,⟨2,[(92,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10661,10,81000000,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10720,10,257000000,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,81000000,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨10656,12,28500000,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10720,12,195000000,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 91 25),3000000),((.product 91 26),6900000),((.product 62 47),1000000),((.product 61 27),7800000),((.product 61 35),30400000),((.five 2026489427),87),((.product 62 0),81000000),((.product 84 71),43000000),((.product 88 71),46000000),((.product 87 71),34500000),((.product 74 2),27000000),((.product 82 28),13800000),((.product 82 24),26900000),((.product 82 43),20300000),((.product 82 47),38500000),((.product 71 60),53000000),((.product 79 58),81000000),((.product 61 6),5000000),((.product 95 6),44500000),((.product 54 6),113500000),((.product 72 6),249500000),((.product 58 6),34000000),((.product 32 8),83500000),((.product 68 8),6000000),((.product 69 8),27000000),((.product 63 8),90000000),((.product 82 8),227000000),((.product 77 64),81000000),((.product 89 8),69000000),((.product 91 6),2500000),((.product 92 82),101750000),((.product 82 26),13000000),((.product 71 58),27000000),((.product 92 71),40000000),((.product 69 62),81000000),((.product 92 61),19500000),((.product 91 35),6900000),((.product 91 43),17700000),((.product 61 25),19800000)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1807,7,71957131921,⟨2,[(61,2),(85,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1871,7,107970067333,⟨2,[(61,2),(88,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,139288968969,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,10,373678208206,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,116180200072,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1631,12,76903208336,⟨2,[(93,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,88052449865,⟨2,[(85,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10720,12,25969765298,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 43 25),3212231358),((.product 47 33),2177315121),((.product 91 26),732694200),((.product 94 33),2759866896),((.product 61 34),205800105),((.product 61 27),6898677818),((.product 61 35),4900875379),((.five 2026489427),1028818),((.product 92 89),17180559389),((.product 92 91),111961090),((.product 89 62),514500263),((.product 85 62),683743771),((.product 91 62),26874306753),((.product 94 61),31685509111),((.product 88 74),245272899),((.product 82 24),20979112747),((.product 82 43),13490530175),((.product 82 41),12301347178),((.product 82 48),12507147284),((.product 82 47),28992193969),((.product 94 82),84238482328),((.product 71 4),7474834792),((.product 64 62),9626570710),((.product 62 60),58581166582),((.product 54 6),204307637829),((.product 72 6),179022137051),((.product 75 6),47003869167),((.product 58 6),11826215559),((.product 68 8),458961313538),((.product 69 8),14289359530),((.product 70 8),47833943478),((.product 61 9),77054225620),((.product 68 9),37660586051),((.product 74 9),46513323370),((.product 82 9),44272018580),((.product 62 13),2058001052),((.product 91 9),48898875702),((.product 89 9),83036072301),((.product 77 74),7474834792),((.product 77 71),59630997079),((.product 82 58),63564736944),((.product 94 4),30976769376),((.product 82 69),25904150892),((.product 91 4),26994079081),((.product 92 82),107098853831),((.product 89 4),3737417396),((.product 27 4),1494966958),((.product 47 4),1494966958),((.product 43 4),4484900875),((.product 82 26),9147481396),((.product 71 58),50920945056),((.product 92 70),9415146513),((.product 71 69),48275538845),((.product 71 54),19417698184),((.product 92 63),39259807010),((.product 92 71),25203222396),((.product 94 94),2515479272),((.product 94 0),8768375939),((.product 94 87),2515479272),((.product 94 91),2304055074),((.product 94 89),19372653374),((.product 92 69),9415146513),((.product 94 27),5092094506),((.product 94 34),1006191709),((.product 94 43),26274716061),((.product 69 26),3354458395),((.product 69 25),3560258500),((.product 61 25),15445214575),((.product 43 34),205800105),((.product 47 43),6196916123)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨4639,5,68571428466,⟨2,[(92,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨10720,10,400357143006,⟨2,[(88,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,78214285667,⟨2,[(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1871,7,143928571321,⟨2,[(61,2),(91,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14752,4,84,⟨2,[(93,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨14496,4,174285714170,⟨2,[(93,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨1871,4,134642857285,⟨2,[(61,2),(91,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 91 25),4857142853),((.product 61 27),13571428588),((.product 69 36),1),((.five 5602888828),35714),((.product 87 62),714285712),((.product 61 0),48928571561),((.product 54 0),25714285568),((.product 89 72),2),((.product 92 1),30714285614),((.product 61 1),14),((.product 62 1),1),((.product 89 58),12857142777),((.product 61 2),48928571472),((.product 71 2),11428571284),((.product 50 3),2),((.product 91 59),12),((.product 59 2),4),((.product 82 44),7607142825),((.product 82 24),31821428607),((.product 82 41),1428571433),((.product 82 47),10071428554),((.product 82 37),7607142834),((.product 82 22),7607142810),((.product 84 82),11339285887),((.product 91 82),18749999949),((.product 89 83),1),((.product 69 64),31428571508),((.product 78 71),4),((.product 54 6),212857142934),((.product 72 6),210000000130),((.product 58 6),2857142864),((.product 82 7),66785714392),((.product 32 8),41249999961),((.product 91 77),11),((.product 68 8),150178571750),((.product 63 8),4285714312),((.product 71 9),47857142874),((.product 82 12),1),((.product 69 13),2),((.product 64 11),31428571398),((.product 64 9),36428571311),((.product 91 9),8749999992),((.product 89 9),10535714288),((.product 77 62),19642857052),((.product 77 50),1),((.product 89 8),61071428654),((.product 35 8),1928571501),((.product 37 8),1),((.product 47 8),10035714353),((.product 80 64),95),((.product 89 60),15714285771),((.product 92 82),46339285872),((.product 82 32),1428571432),((.product 82 17),7607142835),((.product 73 71),14),((.product 92 73),3571428607),((.product 71 58),79999999726),((.product 62 58),31428571446),((.product 93 2),34285714197),((.product 63 61),25714285630),((.product 71 61),31071428346),((.product 92 71),41071428559),((.product 69 66),5),((.product 62 62),3),((.product 91 0),21428571539),((.product 93 0),34285714193),((.product 62 61),21071428493),((.product 91 27),4249999986),((.product 91 24),6071428541),((.product 62 33),3928571398),((.product 62 18),1214285705),((.product 69 26),9),((.product 61 30),1),((.product 92 26),2928571439),((.product 62 25),3428571437),((.product 92 25),1714285729)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1631 (.cut 10661 (.cut 11972 (.cut 6458 (.normal d0) (.normal d1)) (.normal d2)) (.normal d3)) (.normal d4))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((((base.push (cutRow 1631)).push (cutRow 10661)).push (cutRow 11972)).push (cutRow 6458))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((((base.push (cutRow 1631)).push (cutRow 10661)).push (cutRow 11972)).push (flip (cutRow 6458)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (cutRow 1631)).push (cutRow 10661)).push (flip (cutRow 11972)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((base.push (cutRow 1631)).push (flip (cutRow 10661)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(base.push (flip (cutRow 1631)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 62 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 62 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),p2⟩),p3⟩),p4⟩)
end H14Root10400.C044

namespace H14Root10400.C045
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(1,16383,-2,4639),(1,16383,-2,1887)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14368,7,346667,⟨5,[(47,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,10,287200000,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1887,12,43200000,⟨2,[(94,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,12,273253333,⟨5,[(43,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10464,12,10506667,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,12,97493333,⟨2,[(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨12193,6,100800000,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨4126,6,23200000,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨350,12,101600000,⟨2,[(94,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11169,12,62400000,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 61 43),5805333),((.product 61 47),4024000),((.product 93 16),5200000),((.product 61 35),7794667),((.five 2029614429),700),((.five 2026489427),200),((.product 93 84),10400000),((.product 87 61),72400000),((.product 84 71),2200000),((.product 88 74),12880000),((.product 91 74),4520000),((.product 58 45),5569778),((.product 58 16),1510222),((.product 88 58),3548889),((.product 91 58),7300000),((.product 49 4),2474667),((.product 89 82),1200000),((.product 84 82),116973333),((.product 87 82),38800000),((.product 95 4),2675556),((.product 79 74),40000000),((.product 60 58),6200000),((.product 61 6),69253333),((.product 72 6),152293333),((.product 75 6),51706667),((.product 32 8),2832000),((.product 94 8),34946667),((.product 77 0),191200000),((.product 95 8),242617778),((.product 70 8),315706667),((.product 82 8),135493333),((.product 71 9),9040000),((.product 58 12),66551111),((.product 92 8),39453333),((.product 35 8),89509333),((.product 34 8),43605333),((.product 83 58),55951111),((.product 82 57),2400000),((.product 82 72),2400000),((.product 82 71),117600000),((.product 91 4),14053333),((.product 94 82),19653333),((.product 35 4),17600000),((.product 38 4),69333),((.product 59 58),18800000),((.product 74 73),40000000),((.product 95 73),45600000),((.product 76 62),29600000),((.product 67 58),27848889),((.product 74 58),19448889),((.product 61 58),61848889),((.product 93 57),14400000),((.product 58 15),2920000),((.product 74 72),40000000),((.product 95 75),28124444),((.product 72 62),41351111),((.product 93 72),34524444),((.product 95 95),12400000),((.product 95 54),97200000),((.product 93 54),40400000),((.product 94 93),13600000),((.product 61 26),3954667),((.product 61 25),25394667)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1871,7,58888889023,⟨2,[(94,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,7,108429783779,⟨5,[(47,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,10,218888888889,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1887,12,26666666699,⟨2,[(94,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,12,126251929174,⟨5,[(43,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,12,70133101851,⟨2,[(85,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,12,81111111180,⟨2,[(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11173,10,171481481381,⟨2,[(96,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨4186,10,138148148141,⟨2,[(95,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 62 47),7358024691),((.five 5602888828),740741),((.product 85 61),23159722217),((.product 91 61),3310185178),((.product 87 61),16006944444),((.product 84 62),23234953702),((.product 88 62),42689043210),((.product 91 62),3520447540),((.product 92 72),13240740712),((.product 89 58),39629629618),((.product 92 58),3333333333),((.product 82 44),5333333332),((.product 82 48),7432098735),((.product 82 36),8222222221),((.product 84 82),19550540175),((.product 61 60),6620370371),((.product 79 71),53333333306),((.product 82 78),26666666666),((.product 72 6),170740740794),((.product 92 77),78910107968),((.product 91 77),65576774643),((.product 68 8),145947144895),((.product 96 8),59193672928),((.product 70 8),19930555555),((.product 82 8),108869598766),((.product 71 11),157820216042),((.product 64 11),7040895058),((.product 79 9),65555555551),((.product 77 63),6620370370),((.product 92 8),21166087963),((.product 89 8),80990547782),((.product 34 8),8454861111),((.product 91 80),13333333333),((.product 79 0),65555555553),((.product 92 60),4),((.product 82 73),63827160492),((.product 83 58),26666666513),((.product 82 72),35956790122),((.product 82 69),26666666666),((.product 92 4),13333333335),((.product 76 74),3),((.product 76 71),26666666643),((.product 71 58),112592592519),((.product 96 58),42962962935),((.product 62 57),52962962963),((.product 72 71),66388888851),((.product 96 72),13240740742),((.product 71 54),26666666666),((.product 72 68),2),((.product 75 61),6620370370),((.product 71 61),13530092684),((.product 72 26),13240740739),((.product 62 54),45922067904),((.product 94 62),4),((.product 86 61),3310185185),((.product 92 84),1),((.product 62 33),1408179012),((.product 62 25),17159722222),((.product 61 25),18344907416)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1871,7,43333333333,⟨2,[(94,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨10720,10,163333333333,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10464,12,114686868687,⟨2,[(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,12,325555555556,⟨2,[(85,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,12,21979797980,⟨2,[(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10917,8,185555555556,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1370,12,145555555556,⟨2,[(94,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 61 47),31666666667),((.product 97 47),9632323232),((.five 5602888828),1277778),((.product 89 61),1944444444),((.product 88 62),101111111111),((.product 91 62),20555555556),((.product 97 92),21916666667),((.product 96 69),50383838384),((.product 97 0),68227272727),((.product 97 96),4411616162),((.product 96 63),94959595960),((.product 92 58),71111111111),((.product 82 48),15666666667),((.product 82 47),4333333333),((.product 84 82),65000000000),((.product 91 82),7777777778),((.product 61 4),51777777778),((.product 96 83),46494949495),((.product 95 82),3888888889),((.product 97 64),64075757576),((.product 61 6),10111111111),((.product 72 6),188888888889),((.product 32 8),24755555556),((.product 94 8),71111111111),((.product 92 77),72222222222),((.product 91 77),45030303030),((.product 70 8),97434343435),((.product 77 64),41111111111),((.product 83 9),15555555555),((.product 91 11),27191919192),((.product 77 71),144444444444),((.product 95 79),41944444444),((.product 96 64),17090909091),((.product 79 0),15555555555),((.product 79 22),3888888889),((.product 83 58),66666666667),((.product 97 82),10671717172),((.product 82 54),74444444444),((.product 93 82),28888888889),((.product 71 58),142222222222),((.product 71 57),40000000000),((.product 62 57),41111111111),((.product 72 71),40000000000),((.product 97 71),19575757576),((.product 71 54),40000000000),((.product 72 62),41111111111),((.product 97 68),98994949495),((.product 97 94),833333333),((.product 96 90),9292929293),((.product 96 92),36454545455),((.product 69 62),41111111111),((.product 94 61),25888888889),((.product 96 31),333333333),((.product 96 47),13515151515),((.product 96 43),29076767677),((.product 97 33),9166666667),((.product 61 26),17666666667),((.product 62 25),2222222222),((.product 61 25),9977777778),((.product 61 49),5377777778)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1871,7,42857142857,⟨2,[(94,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨10720,10,154000000000,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨10400,12,309714285714,⟨5,[(43,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,12,16000000000,⟨2,[(85,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,12,146000000000,⟨2,[(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10913,2,182857142857,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨5466,2,74285714286,⟨2,[(97,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4190,10,41714285714,⟨2,[(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨5210,2,32571428571,⟨2,[(96,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 61 47),7428571429),((.five 5602888828),1285714),((.product 93 91),1500000000),((.product 89 61),14944444444),((.product 92 61),3626984127),((.product 92 62),2857142857),((.product 84 62),71000000000),((.product 88 62),19142857143),((.product 91 62),20000000000),((.product 96 69),11428571429),((.product 97 69),857142857),((.product 97 74),4428571429),((.product 97 75),6142857143),((.product 89 58),11428571429),((.product 97 58),7285714286),((.product 97 70),8000000000),((.product 97 73),6142857143),((.product 82 48),1428571429),((.product 84 82),71857142857),((.product 96 82),39571428571),((.product 95 83),15142857143),((.product 61 6),40063492064),((.product 72 6),191428571429),((.product 58 6),117142857143),((.product 80 62),40000000000),((.product 98 80),20857142857),((.product 32 8),17485714286),((.product 77 0),41714285714),((.product 70 8),22857142857),((.product 91 11),20285714286),((.product 90 11),50285714286),((.product 92 11),20285714286),((.product 97 9),13571428571),((.product 77 71),46571428571),((.product 47 8),514285714),((.product 95 79),30571428571),((.product 97 60),3285714286),((.product 97 79),27142857143),((.product 79 22),11428571429),((.product 83 82),4285714286),((.product 83 58),11428571428),((.product 97 4),63714285714),((.product 93 82),12000000000),((.product 82 49),10000000000),((.product 62 57),40000000000),((.product 93 58),14285714286),((.product 61 57),18460317460),((.product 93 57),18571428571),((.product 71 69),6000000000),((.product 72 62),40000000000),((.product 93 72),18571428571),((.product 97 97),2357142857),((.product 96 91),14428571429),((.product 69 62),40000000000),((.product 93 54),18428571429),((.product 62 61),25714285714),((.product 94 62),20000000000),((.product 61 17),3692063492),((.product 61 25),10022222222),((.product 61 49),2015873016)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14448,7,60245902,⟨2,[(87,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10720,10,299754098,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1823,12,150000000,⟨2,[(94,1)]⟩,⟨2,[(84,1)]⟩⟩,⟨10400,12,125409836,⟨5,[(43,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10656,12,14344262,⟨2,[(85,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,0,200245902,⟨2,[(90,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨1807,7,150000000,⟨2,[(94,1)]⟩,⟨2,[(87,1)]⟩⟩],[((.product 69 44),6573770),((.five 5602888828),3250),((.product 93 91),26475410),((.product 91 61),17172131),((.product 91 62),52950820),((.product 89 69),15737705),((.product 97 61),14672131),((.product 98 93),20389344),((.product 97 69),38913934),((.product 98 62),40778689),((.product 82 24),16262295),((.product 82 48),14516393),((.product 85 82),13483607),((.product 88 82),11270492),((.product 87 83),8135246),((.product 98 83),40000000),((.product 82 4),23360656),((.product 79 54),15655738),((.product 54 6),111311475),((.product 69 6),51311475),((.product 93 80),81024590),((.product 32 8),44344262),((.product 90 77),65122951),((.product 68 8),264426230),((.product 70 8),12540984),((.product 82 8),97213115),((.product 77 5),6393443),((.product 77 64),70000000),((.product 83 9),39631148),((.product 61 13),1557377),((.product 97 8),34344262),((.product 92 80),46024590),((.product 98 6),103319672),((.product 91 6),13319672),((.product 79 78),57950820),((.product 83 83),22049180),((.product 82 52),23360656),((.product 82 72),23360656),((.product 97 4),75000000),((.product 91 4),75000000),((.product 92 4),28975410),((.product 82 33),1565574),((.product 82 18),21918033),((.product 71 54),10000000),((.product 98 97),20389344),((.product 97 91),26475410),((.product 69 62),77827869),((.product 62 54),10000000),((.product 93 69),54651639),((.product 62 61),29344262),((.product 92 87),3012295),((.product 61 61),2622951),((.product 93 61),8647541),((.product 94 93),3012295),((.product 98 47),778689),((.product 91 47),7553279),((.product 91 44),10397541),((.product 69 25),1254098),((.product 61 25),19344262)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 12193 (.normal d0) (.cut 11173 (.normal d1) (.cut 10917 (.normal d2) (.cut 11169 (.normal d3) (.normal d4)))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 12193))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 12193))).push (cutRow 11173))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 12193))).push (flip (cutRow 11173))).push (cutRow 10917))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 63 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 63 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 12193))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (cutRow 11169))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 62 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 62 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 12193))).push (flip (cutRow 11173))).push (flip (cutRow 10917))).push (flip (cutRow 11169)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩)⟩)⟩)⟩)
end H14Root10400.C045

namespace H14Root10400.C046
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(1,16383,-2,4639),(-1,16383,2,1887)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1871,4,204476193,⟨2,[(61,2),(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14496,4,197640289,⟨2,[(94,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨14384,7,41455127,⟨5,[(47,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨14448,7,37533803,⟨2,[(87,1)]⟩,⟨2,[(61,2),(91,1)]⟩⟩,⟨10720,10,382113672,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,114250831,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1119,12,11625502,⟨2,[(95,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,12,10904584,⟨2,[(90,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 91 29),167180),((.product 61 28),18013855),((.product 61 44),1465015),((.product 61 47),2261248),((.product 54 42),784952),((.product 54 21),415917),((.product 61 39),205098),((.product 54 38),1401809),((.product 92 61),15045971),((.product 91 61),29772202),((.product 87 61),15651565),((.product 91 54),24449924),((.product 96 54),28229361),((.product 72 45),72726),((.product 72 31),72726),((.product 72 39),95100),((.product 89 72),22031986),((.product 96 72),12696700),((.product 58 45),39352),((.product 58 23),1363525),((.product 58 39),22374),((.product 69 2),37351328),((.product 96 58),10593490),((.product 73 47),996365),((.product 73 16),119716),((.product 73 39),214817),((.product 89 73),9458365),((.product 92 73),6073973),((.product 91 73),12696700),((.product 54 3),15275816),((.product 82 45),573767),((.product 82 16),176638),((.product 84 82),36795187),((.product 88 82),25170288),((.product 91 82),9835447),((.product 62 4),13836628),((.product 61 60),44692965),((.product 83 79),35439137),((.product 54 6),170121206),((.product 72 6),205271878),((.product 58 6),23459765),((.product 32 8),46307731),((.product 69 8),230908076),((.product 74 8),11625502),((.product 82 10),2868836),((.product 62 11),45748200),((.product 60 9),35081726),((.product 96 8),79911184),((.product 89 8),4879504),((.product 35 8),2031161),((.product 36 8),365653),((.product 34 8),7640298),((.product 48 8),33341974),((.product 80 60),6620863),((.product 88 60),12604421),((.product 82 76),49932634),((.product 83 58),45724172),((.product 82 51),54103118),((.product 82 29),573767),((.product 82 49),2894175),((.product 73 71),26713089),((.product 76 62),26713089),((.product 76 61),1880885),((.product 93 73),15233047),((.product 86 58),3408811),((.product 84 2),31062905),((.product 72 54),12074091),((.product 93 72),21850170),((.product 63 61),44626648),((.product 95 71),3437813),((.product 96 84),14261994),((.product 96 94),3324325),((.product 69 62),45748200),((.product 93 54),16713285),((.product 95 62),25232569),((.product 91 91),6050471),((.product 92 91),30954494),((.product 94 35),182195),((.product 94 22),22074),((.product 94 48),748455),((.product 91 42),167180),((.product 94 24),500464),((.product 54 32),784952),((.product 61 25),13537563)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1871,4,292266666667,⟨2,[(61,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14496,4,53346684782,⟨2,[(94,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,5,45831111111,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14384,7,53114764493,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14448,7,44685217391,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨10720,10,332266666666,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,135652560387,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨1119,12,18488888889,⟨2,[(95,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11168,12,24347439613,⟨2,[(90,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 91 49),1131748792),((.product 91 25),7962589372),((.product 61 28),4508444444),((.product 61 27),14709333333),((.five 5602888828),768889),((.product 92 61),69164444444),((.product 91 53),7621835749),((.product 87 62),33351111111),((.product 61 0),40853333334),((.product 96 89),20000000000),((.product 96 92),21022222222),((.product 92 72),15617777778),((.product 92 58),25404444444),((.product 74 2),20942222223),((.product 92 73),2488888889),((.product 82 40),7358022947),((.product 92 82),379972826),((.product 84 82),127547330918),((.product 96 64),16106666666),((.product 72 64),9760000000),((.product 75 64),9813333333),((.product 79 58),80000000001),((.product 82 81),10828363526),((.product 82 60),19478985506),((.product 54 6),147626666668),((.product 96 6),3840000000),((.product 72 6),264924444441),((.product 25 8),5198222222),((.product 32 8),54670222222),((.product 91 56),16742608696),((.product 93 8),7768888889),((.product 68 8),94791111113),((.product 69 8),80000000001),((.product 82 8),60620229468),((.product 77 73),1),((.product 77 62),50808888889),((.product 94 8),8302222222),((.product 34 8),8824888889),((.product 60 0),48853333333),((.product 83 82),35372318840),((.product 82 70),10828363527),((.product 82 52),9410567633),((.product 82 75),20983973430),((.product 83 71),19573333334),((.product 82 71),35762693237),((.product 95 82),29595942029),((.product 82 17),5043341787),((.product 76 71),6791111111),((.product 73 71),12782222222),((.product 71 58),65404444443),((.product 62 57),29191111111),((.product 94 2),942222222),((.product 38 2),4977777778),((.product 96 71),20595555555),((.product 72 62),9617777778),((.product 63 61),25671111111),((.product 69 62),50808888889),((.product 93 54),25404444444),((.product 94 0),23857777778),((.product 62 61),117671111111),((.product 95 62),4906666667),((.product 91 90),7466666667),((.product 92 91),37639806763),((.product 94 91),1177777778),((.product 92 92),11457777778),((.product 94 92),1697777778),((.product 91 19),1169777778),((.product 91 21),4434666667),((.product 91 31),8811594),((.product 91 40),216811594),((.product 91 41),8811594)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1103,4,112157074,⟨2,[(61,2),(84,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1359,4,94673844,⟨2,[(61,2),(88,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14496,4,221060707,⟨2,[(94,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨4639,5,64780,⟨2,[(93,1)]⟩,⟨2,[(89,1)]⟩⟩,⟨14384,7,46940453,⟨5,[(47,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨14704,7,11363874,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10720,10,299831174,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,213908095,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 61 42),6290348),((.product 61 45),5558378),((.product 61 16),1895647),((.product 54 20),9324596),((.product 92 61),47087929),((.product 84 62),3369218),((.product 88 62),9492686),((.product 95 69),97169),((.product 54 0),33291303),((.product 72 37),502477),((.product 72 35),8257611),((.product 61 1),7646094),((.product 96 72),36499588),((.product 72 0),12893326),((.product 58 42),207295),((.product 58 43),7521770),((.product 58 48),10600562),((.product 58 47),1548324),((.product 58 35),1019289),((.product 95 52),32390),((.product 89 58),259119),((.product 95 58),226729),((.product 96 58),15147622),((.product 69 2),259119),((.product 73 44),631602),((.product 73 35),7380094),((.product 95 73),500955),((.product 91 73),972783),((.product 96 73),40710265),((.product 73 2),777356),((.product 84 82),75276233),((.product 61 60),84509126),((.product 64 54),28561248),((.product 82 78),2898889),((.product 82 60),1360373),((.product 83 79),22942874),((.product 54 6),96280065),((.product 72 6),200320381),((.product 25 8),35540513),((.product 86 8),549887),((.product 69 8),512506498),((.product 77 0),502042),((.product 82 8),2717835),((.product 83 8),62324692),((.product 62 9),67901158),((.product 71 9),84321596),((.product 82 9),24799790),((.product 50 11),64780),((.product 69 11),404873),((.product 95 13),32390),((.product 96 11),437263),((.product 60 9),117353780),((.product 96 9),323898),((.product 92 9),874525),((.product 77 73),2105339),((.product 77 54),161949),((.product 77 62),49976419),((.product 96 8),197956199),((.product 35 8),66629887),((.product 16 8),1988040),((.product 47 8),11434669),((.product 82 76),53781706),((.product 82 74),2630676),((.product 82 71),4057823),((.product 83 69),3708635),((.product 82 54),61501132),((.product 83 50),1619491),((.product 82 15),11023358),((.product 82 49),6253563),((.product 73 71),18543901),((.product 73 15),44911),((.product 91 2),22769093),((.product 84 2),14423552),((.product 58 25),12632395),((.product 72 71),8479004),((.product 63 54),11102511),((.product 71 69),1052669),((.product 71 54),63604144),((.product 72 62),4703625),((.product 63 61),77265780),((.product 71 50),259119),((.product 69 62),51093868),((.product 93 54),19831880),((.product 54 50),518237),((.product 61 51),18248877),((.product 95 91),145754),((.product 92 88),33273356),((.product 61 33),3900970),((.product 61 32),7915367),((.square #[-7,-7,6,6,0,12,0,-1,-1,-3,4,-4,-2,-9]),16195)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1103,4,35043810,⟨2,[(61,2),(84,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1871,4,196067301,⟨2,[(61,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14496,4,143985608,⟨2,[(94,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨1807,7,33792170,⟨20,[(14,2),(61,20),(88,5),(92,5),(95,5)]⟩,⟨2,[(87,1)]⟩⟩,⟨14448,7,47514513,⟨2,[(87,1)]⟩,⟨20,[(14,2),(61,20),(88,5),(92,5),(95,5)]⟩⟩,⟨10720,10,308041042,⟨2,[(88,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,235555556,⟨2,[(91,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 91 14),4826220),((.product 61 28),11833804),((.product 61 42),599671),((.product 61 24),7546613),((.product 96 47),757265),((.product 62 20),7773231),((.product 62 21),939357),((.product 54 27),792602),((.five 5602888828),1222),((.product 92 53),24674871),((.product 96 89),20000000),((.product 96 95),15661188),((.product 92 69),8172163),((.product 95 54),53430733),((.product 96 0),28717446),((.product 54 0),11282554),((.product 72 47),8700699),((.product 91 63),43026475),((.product 95 72),15469126),((.product 61 1),19955254),((.product 72 0),6838109),((.product 58 47),861173),((.product 89 58),69082391),((.product 95 58),40988466),((.product 58 0),68717446),((.product 61 3),6892927),((.product 82 44),33916118),((.product 96 64),38018494),((.product 82 81),11046315),((.product 96 6),27886572),((.product 72 6),150823118),((.product 80 71),5211962),((.product 25 8),13020112),((.product 32 8),63061249),((.product 92 77),8172163),((.product 69 8),143993607),((.product 71 8),84112067),((.product 82 8),53022010),((.product 61 12),22948847),((.product 64 8),31758168),((.product 77 62),30366276),((.product 47 8),5375344),((.product 91 6),35844252),((.product 79 79),80000000),((.product 82 73),28876611),((.product 83 58),17390773),((.product 82 57),94792550),((.product 82 75),40584710),((.product 82 69),11046315),((.product 82 18),10473153),((.product 82 15),10326205),((.product 71 58),24394939),((.product 58 50),81976931),((.product 58 26),7039250),((.product 71 69),5211962),((.product 96 71),7826567),((.product 71 51),5211962),((.product 75 61),22948847),((.product 91 1),3419055),((.product 93 72),12624800),((.product 72 50),30938251),((.product 63 61),87857639),((.product 72 26),3349372),((.product 66 62),30366276),((.product 96 62),9808167),((.product 62 50),17895922),((.product 96 50),55453475),((.product 91 90),11854733),((.product 92 91),31518674),((.product 91 35),3195439),((.product 91 47),9742583),((.product 61 32),599671),((.product 61 26),11957569),((.product 54 14),11719853),((.product 61 17),432710)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1119 (.cut 5918 (.normal d0) (.normal d1)) (.cut 12228 (.normal d2) (.normal d3)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 1119)).push (cutRow 5918))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 52 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 52 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (cutRow 1119)).push (flip (cutRow 5918)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 62 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 62 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 1119))).push (cutRow 12228))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((base.push (flip (cutRow 1119))).push (flip (cutRow 12228)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 52 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 52 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)
end H14Root10400.C046

namespace H14Root10400.C047
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(1,16383,-2,4191),(1,16383,-2,14386)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1989,3,148514851492,⟨40,[(41,2),(62,30),(68,10),(91,10),(93,10),(94,5)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,127722772273,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,112376237618,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨4191,9,73762376242,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,386138613860,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨4890,5,58415841591,⟨2,[(71,2),(91,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨11461,5,93069306926,⟨2,[(96,1)]⟩,⟨2,[(71,2),(91,1)]⟩⟩],[((.product 43 25),6986138614),((.product 47 25),15952475248),((.product 43 32),2087128713),((.product 47 32),1932673267),((.product 27 25),526732673),((.product 91 25),25930693070),((.product 61 24),21306930693),((.product 68 47),12376237624),((.product 61 38),17267326733),((.five 5602888828),2747525),((.product 94 90),8539603960),((.product 93 61),20693069306),((.product 93 62),49257425745),((.product 96 93),36509900990),((.product 96 0),46534653464),((.product 71 41),10495049505),((.product 71 40),11683168317),((.product 82 42),13920792078),((.product 82 43),10257425742),((.product 82 37),22435643566),((.product 82 19),13920792079),((.product 82 35),23346534651),((.product 95 82),21287128718),((.product 71 4),127722772280),((.product 94 5),100247524749),((.product 54 6),315346534642),((.product 75 6),15346534657),((.product 90 77),46534653465),((.product 68 8),339603960414),((.product 71 8),93069306923),((.product 77 6),81188118817),((.product 91 9),26485148519),((.product 93 8),52970297028),((.product 93 80),46534653463),((.product 91 6),3712871284),((.product 93 5),120049504951),((.product 94 83),2722772280),((.product 91 4),7673267327),((.product 93 4),46534653469),((.product 90 4),85396039607),((.product 82 26),5425742574),((.product 91 1),29207920793),((.product 96 94),45049504950),((.product 68 62),40594059411),((.product 62 62),34405940592),((.product 94 62),11881188119),((.product 91 47),7475247525),((.product 93 47),5673267327),((.product 91 43),29138613862),((.product 93 43),18831683168),((.product 92 43),11554455446),((.product 61 26),19009900990),((.product 68 25),8118811881),((.product 61 14),17267326732),((.product 35 35),722772277),((.product 43 35),2007920792),((.product 47 47),6730693069),((.product 25 25),8647524753)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1989,3,39130435,⟨2,[(97,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,273913043,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,108695652,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11744,9,491304348,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11232,10,86956522,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 14),7362319),((.product 43 25),19550725),((.product 47 14),463768),((.product 47 25),5797101),((.product 35 25),15173913),((.product 61 28),4782609),((.product 61 46),9130435),((.product 61 16),8695652),((.product 97 43),34927536),((.product 97 47),30942029),((.product 97 35),38043478),((.five 5602888828),5326),((.product 88 61),27173913),((.product 93 62),35869565),((.product 91 62),35869565),((.product 90 74),41304348),((.product 93 74),41304348),((.product 82 41),14202899),((.product 82 47),31304348),((.product 82 35),69782609),((.product 63 4),21739130),((.product 94 5),26086957),((.product 94 79),17391304),((.product 61 5),43478261),((.product 78 61),56521739),((.product 74 64),4347826),((.product 74 6),132608696),((.product 97 8),45652174),((.product 35 8),15652174),((.product 47 8),3913043),((.product 96 6),108695652),((.product 93 79),200000000),((.product 93 5),89130435),((.product 82 67),71014493),((.product 82 62),117391304),((.product 82 33),14202899),((.product 74 62),67391304),((.product 71 62),120652174),((.product 94 71),84782609),((.product 61 51),43478261),((.product 97 26),38043478),((.product 97 25),48260870),((.product 50 26),30869565),((.product 61 25),42608696),((.product 35 35),7521739),((.product 43 35),8260870),((.product 47 43),13347826),((.product 25 14),2521739)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1989,3,152365931,⟨40,[(41,2),(62,30),(68,10),(91,10),(93,10),(94,5)]⟩,⟨2,[(95,1)]⟩⟩,⟨14704,7,204311251,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,173922187,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,291377497,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨3269,13,178023134,⟨2,[(68,2),(93,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 43 14),974263),((.product 43 25),17524148),((.product 47 25),514659),((.product 47 32),1762355),((.product 35 25),2167405),((.product 91 25),4517112),((.product 93 17),2329878),((.product 93 26),15239973),((.product 61 46),4601234),((.product 61 48),9044802),((.product 61 40),7095038),((.product 61 19),7095038),((.product 61 27),6229470),((.five 5602888828),1514),((.product 96 62),40247108),((.product 93 52),4081230),((.product 93 58),4081230),((.product 83 45),2884683),((.product 82 47),16806870),((.product 82 21),5334735),((.product 82 36),5334735),((.product 82 27),1003079),((.product 82 35),26455736),((.product 90 82),66726441),((.product 97 82),50648440),((.product 79 26),6961094),((.product 94 79),112933754),((.product 78 62),12933754),((.product 18 6),44490011),((.product 94 6),136803365),((.product 54 6),107939012),((.product 89 77),1384508),((.product 68 8),289169295),((.product 71 8),21661409),((.product 82 8),105590606),((.product 92 8),24079916),((.product 92 80),22406239),((.product 91 6),9674027),((.product 97 79),49132492),((.product 93 5),53565795),((.product 41 5),9663512),((.product 82 67),29617946),((.product 96 4),79363828),((.product 93 4),72123016),((.product 90 4),7597266),((.product 82 33),11258325),((.product 82 26),501227),((.product 71 62),26235542),((.product 94 71),13696109),((.product 96 96),16377497),((.product 97 96),40943743),((.product 96 91),28128286),((.product 97 91),3562040),((.product 97 93),34353876),((.product 62 62),28286015),((.product 93 31),697386),((.product 93 23),1513632),((.product 93 48),461920),((.product 91 43),29263119),((.product 68 26),5436383),((.product 61 26),15974601),((.product 50 26),3038906),((.product 61 29),7450866),((.product 50 25),7284312),((.product 43 35),2690639),((.product 47 43),3863890),((.product 48 43),2649141),((.product 43 43),1657866),((.product 25 25),4975865)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 11461 (.normal d0) (.cut 4069 (.normal d1) (.normal d2)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 11461))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 62 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 62 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 11461))).push (cutRow 4069))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 11461))).push (flip (cutRow 4069)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩)
end H14Root10400.C047

namespace H14Root10400.C048
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(1,16383,-2,4191),(-1,16383,2,14386)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1997,1,40399386,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14384,1,123041475,⟨5,[(47,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨4127,9,106144393,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,353533026,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨4890,5,265360983,⟨2,[(71,2),(91,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨4914,3,75345622,⟨2,[(72,2),(91,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨11461,5,36175115,⟨2,[(97,1)]⟩,⟨2,[(71,2),(91,1)]⟩⟩],[((.product 43 26),962494),((.product 47 26),609575),((.product 43 33),2458635),((.product 91 14),10652842),((.product 90 25),8907176),((.product 91 25),32997586),((.product 91 17),2772657),((.product 25 0),12293175),((.product 61 43),77067149),((.product 61 40),12293175),((.five 5602888828),6880),((.product 93 62),77918587),((.product 95 90),73847926),((.product 96 91),12500000),((.product 97 93),2419355),((.product 97 0),18087558),((.product 71 38),13394777),((.product 71 35),10185520),((.product 91 55),1152074),((.product 91 67),13863287),((.product 82 37),37072453),((.product 82 38),15131848),((.product 82 27),27332309),((.product 93 83),40312980),((.product 82 3),185362263),((.product 94 5),123502304),((.product 81 61),22295370),((.product 95 5),2457757),((.product 95 79),35215054),((.product 18 6),15314900),((.product 94 6),89554531),((.product 68 8),245007680),((.product 96 8),117281106),((.product 97 9),2649770),((.product 25 13),11694097),((.product 43 13),12187843),((.product 77 62),19585253),((.product 45 6),14470046),((.product 93 79),62336790),((.product 93 5),70890937),((.product 64 43),34881592),((.product 83 74),39170507),((.product 96 82),43433180),((.product 82 68),36175115),((.product 91 4),78648233),((.product 93 4),36175115),((.product 82 50),27963390),((.product 82 25),52491588),((.product 95 71),132680492),((.product 75 62),55760369),((.product 63 25),24474435),((.product 71 25),23894009),((.product 97 97),18836406),((.product 95 62),55760369),((.product 97 50),19585253),((.product 97 94),17645929),((.product 96 61),11147685),((.product 62 62),30721966),((.product 86 62),27880184),((.product 91 88),25019201),((.product 93 90),21044547),((.product 91 38),9393241),((.product 91 47),29014977),((.product 93 43),9661190),((.product 92 41),238095),((.product 90 43),21959851),((.product 92 43),7081688),((.product 92 45),3379416),((.product 91 42),6390169),((.product 61 26),35803160),((.product 61 15),12293175),((.product 35 35),872266),((.product 47 47),2904506),((.product 47 43),6105625),((.product 25 25),2761246)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1997,1,220000000,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,270000000,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10469,10,270000000,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨4922,10,240000000,⟨2,[(97,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 90 25),11508306),((.product 91 25),6079734),((.product 93 26),4413068),((.product 61 44),14279070),((.product 61 35),12697674),((.product 98 35),7837209),((.five 5602888828),14500),((.product 89 61),39507198),((.product 97 62),70498339),((.product 74 44),19767442),((.product 93 71),16866002),((.product 97 71),27358804),((.product 82 47),25222591),((.product 83 48),6584718),((.product 82 27),245847),((.product 82 35),37614618),((.product 61 4),89767442),((.product 83 0),25315615),((.product 97 82),7906977),((.product 82 4),12923588),((.product 61 5),35337763),((.product 95 79),120000000),((.product 98 79),120000000),((.product 71 64),25282392),((.product 61 6),50730897),((.product 54 6),131794020),((.product 95 6),10000000),((.product 98 6),250083056),((.product 92 77),9700997),((.product 61 8),352790698),((.product 62 8),12558140),((.product 98 8),401627907),((.product 97 77),135000000),((.product 74 8),310465116),((.product 82 8),6843854),((.product 89 11),125299003),((.product 93 8),30686600),((.product 90 8),59119601),((.product 97 6),178222591),((.product 93 6),225337763),((.product 81 79),19401993),((.product 79 0),244684385),((.product 93 79),119529347),((.product 79 44),37534884),((.product 82 18),5063123),((.product 82 14),4305648),((.product 74 71),69767442),((.product 75 62),54883721),((.product 95 62),27441860),((.product 96 61),49186047),((.product 91 35),7588040),((.product 90 47),5667774),((.product 93 48),94131),((.product 91 43),22096346),((.product 98 26),6348837),((.product 62 26),6279070),((.product 61 25),26744186)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨1933,1,63874346,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1997,1,136125654,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,165445026,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,182198953,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,340314136,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10389,5,94240838,⟨2,[(96,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨10293,7,17801047,⟨20,[(25,2),(41,2),(47,6),(61,10),(86,5),(91,5),(93,5),(94,5),(95,5),(96,5)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 47 25),8519864),((.product 93 25),18271225),((.product 91 25),16211888),((.product 97 25),7360641),((.product 61 28),4952264),((.product 61 42),5395750),((.product 61 43),33951340),((.product 68 43),10939329),((.product 96 41),2578791),((.product 96 47),3229648),((.product 61 35),13612565),((.five 5602888828),2225),((.product 94 93),19731034),((.product 94 91),32460733),((.product 93 62),2289293),((.product 98 94),20026178),((.product 97 62),28795812),((.product 96 0),21661020),((.product 71 43),39519557),((.product 82 47),209424),((.product 82 22),5445026),((.product 82 35),22827225),((.product 97 82),94764398),((.product 71 4),137172775),((.product 94 79),35340314),((.product 54 6),118324607),((.product 72 6),136125654),((.product 96 80),25130890),((.product 89 77),4383534),((.product 61 8),141299661),((.product 68 8),339267016),((.product 99 77),38024843),((.product 74 8),40837696),((.product 82 8),58638743),((.product 93 8),17934504),((.product 92 8),34031414),((.product 91 6),71727749),((.product 79 0),17801047),((.product 93 5),64921466),((.product 83 82),163350785),((.product 96 82),10553331),((.product 82 66),27225131),((.product 94 83),16753927),((.product 82 50),2094241),((.product 82 49),6701571),((.product 96 58),25459398),((.product 75 62),11518325),((.product 74 62),36649215),((.product 94 71),72251309),((.product 99 99),17015707),((.product 96 62),9095575),((.product 95 62),5759162),((.product 96 94),46301714),((.product 62 62),24083770),((.product 91 38),209424),((.product 97 41),3455497),((.product 97 45),5026178),((.product 93 48),5627759),((.product 91 41),2722513),((.product 91 43),25746843),((.product 93 46),10327482),((.product 68 26),5445026),((.product 96 25),4662766),((.product 61 14),17271327),((.product 47 43),26370188),((.product 44 43),2148445),((.product 32 25),2168155),((.product 25 25),5191253)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨1997,1,114150943259,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,202830188700,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4191,10,7075471696,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11232,10,388679245294,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10421,6,280188679242,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨5898,6,7075471698,⟨2,[(98,1)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 35 25),7963374029),((.product 61 44),10663237427),((.product 61 20),10948945615),((.product 61 48),3748527277),((.product 61 22),11520532741),((.product 99 47),29219873218),((.product 99 22),4129012635),((.product 99 21),7862215060),((.product 61 27),27502774694),((.product 99 36),3904998719),((.five 5602888828),6898585),((.product 93 61),7228079905),((.product 61 0),174861265260),((.product 98 94),47420454303),((.product 96 93),53845166697),((.product 71 45),15283018867),((.product 71 41),1582835311),((.product 71 47),41551139759),((.product 91 71),17033050883),((.product 61 2),232463928966),((.product 83 47),30256701955),((.product 82 27),17373879450),((.product 93 83),44484653783),((.product 99 4),36194559460),((.product 97 82),27451602940),((.product 94 79),111114493509),((.product 72 6),128301886869),((.product 89 77),97929704175),((.product 68 8),311320754719),((.product 97 77),97929704175),((.product 63 8),38207547170),((.product 82 8),155923546661),((.product 98 8),56830925064),((.product 93 8),85849056604),((.product 90 8),85849056602),((.product 97 6),175235849055),((.product 91 6),36607081875),((.product 79 0),280188679241),((.product 97 4),18),((.product 96 82),27451602971),((.product 82 26),21294437804),((.product 61 52),17314095449),((.product 74 62),183018867900),((.product 94 71),156839622640),((.product 99 99),18097279738),((.product 98 0),79481132075),((.product 99 61),145107839576),((.product 96 94),41612564565),((.product 98 91),19786081704),((.product 98 93),41555776700),((.product 62 62),69339622642),((.product 61 53),17314095450),((.product 91 35),16593389823),((.product 93 35),20000000000),((.product 97 47),15128350977),((.product 91 47),8430237769),((.product 93 47),20151978580),((.product 91 41),8432927089),((.product 93 42),8432927089),((.product 99 18),20864200034),((.product 99 17),3249669171),((.product 47 35),2603773588),((.product 25 25),93229745)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨1997,1,37649063,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,117717206,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4191,9,104258944,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11232,10,419761499,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨10405,4,320613288,⟨2,[(97,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 43 14),3004309),((.product 47 25),2038280),((.product 93 25),32172562),((.product 91 25),32172562),((.product 93 26),6558773),((.product 91 26),6558773),((.product 50 48),10716505),((.product 50 47),3393126),((.product 61 31),6908508),((.product 61 35),67744263),((.five 5602888828),7053),((.product 71 41),15672913),((.product 96 71),3662692),((.product 96 63),33901193),((.product 82 44),10405852),((.product 82 47),29798577),((.product 82 37),12838962),((.product 82 36),10405852),((.product 82 35),64589638),((.product 96 83),26791262),((.product 94 79),183089488),((.product 79 61),48762401),((.product 97 64),33901193),((.product 78 71),21545245),((.product 82 78),12165548),((.product 83 79),53582523),((.product 94 6),20272572),((.product 50 6),95400341),((.product 97 6),106473595),((.product 72 6),141908007),((.product 90 77),88285399),((.product 93 77),88285399),((.product 61 8),16053713),((.product 68 8),216865417),((.product 74 8),44804089),((.product 82 8),41797775),((.product 77 64),74957411),((.product 61 12),27848482),((.product 77 63),69085079),((.product 77 71),76660988),((.product 96 6),95059625),((.product 91 6),50045095),((.product 79 0),141908007),((.product 91 5),7109931),((.product 93 5),38330494),((.product 82 70),12165548),((.product 82 63),119510973),((.product 82 62),174135685),((.product 82 51),12165548),((.product 97 71),118654174),((.product 63 61),92714701),((.product 97 62),43611584),((.product 68 62),74957411),((.product 62 50),29131175),((.product 91 38),3645656),((.product 93 38),3645656),((.product 91 47),35732037),((.product 93 48),35732037),((.product 61 30),6908508),((.product 61 26),33177673),((.product 61 25),7429602),((.product 61 49),1378896)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨1933,1,87804877984,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14704,7,263414634134,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,57597525838,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨4191,9,98500035104,⟨2,[(94,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨11680,9,228298306080,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11232,10,264384620846,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 14),1019325427),((.product 43 25),32730458183),((.product 47 25),2066509353),((.product 43 32),1424382207),((.product 93 25),8683971118),((.product 91 25),5947604655),((.product 61 46),7378967557),((.product 61 16),3695106889),((.product 68 35),7250439304),((.five 5602888828),3048780),((.product 94 89),8427637589),((.product 94 91),6030786535),((.product 84 61),43927743061),((.product 92 62),75827651648),((.product 90 62),80621353761),((.product 97 61),76401811451),((.product 97 95),3504603922),((.product 90 74),31974414841),((.product 82 46),9559850988),((.product 82 23),1430519436),((.product 50 4),34146341489),((.product 94 5),115140226337),((.product 50 5),112462216),((.product 79 69),28115551),((.product 74 5),112462206),((.product 53 6),98500035139),((.product 68 8),683593167917),((.product 82 8),125783369809),((.product 77 6),72476277505),((.product 97 9),4878048762),((.product 97 8),183362620357),((.product 96 6),65502214088),((.product 92 79),36063822311),((.product 93 5),189882617615),((.product 41 5),5623111),((.product 83 83),28115554),((.product 83 58),28115555),((.product 82 70),16740001408),((.product 82 72),31284177955),((.product 97 4),22259084907),((.product 95 82),20449848877),((.product 82 65),67311450056),((.product 82 53),16768116961),((.product 91 4),28916848249),((.product 93 4),38588599191),((.product 94 82),21747381708),((.product 97 3),7009207845),((.product 74 74),34146341468),((.product 74 62),43902439031),((.product 61 55),18475534446),((.product 97 96),5943628308),((.product 96 90),42173332),((.product 61 54),18475534446),((.product 62 50),63414634168),((.product 93 38),4477402123),((.product 97 47),17264637661),((.product 97 48),2369016672),((.product 97 43),13301187876),((.product 97 28),993603711),((.product 91 43),30771310088),((.product 93 43),14704515558),((.product 93 44),4059323821),((.product 68 26),7250439305),((.product 61 26),10585988414),((.product 61 25),33793290421),((.product 47 47),2445603430),((.product 48 47),10121598),((.product 47 43),27560875196),((.product 43 43),6933729629),((.product 32 25),2925881372),((.product 25 14),2883113597)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨1933,1,43505481005,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1997,1,34872897373,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,370270270270,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,102702702703,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11680,9,279784067284,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11744,9,153999716500,⟨2,[(93,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,10,14864864865,⟨2,[(90,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 25),30493101493),((.product 43 32),14513513514),((.product 47 32),4648648649),((.product 91 26),5852627103),((.product 97 14),405405405),((.product 97 17),3185598186),((.product 61 28),27270837271),((.product 61 48),4304479304),((.product 98 43),31351351351),((.five 5602888828),3409327),((.five 2026489427),137970),((.five 5602835703),371622),((.product 94 92),8932030807),((.product 94 90),43074324324),((.product 99 94),6608509734),((.product 90 62),125128756379),((.product 99 62),106756756757),((.product 97 94),13175675676),((.product 97 86),14527027027),((.product 98 97),3184653185),((.product 96 68),31081081081),((.product 97 69),26647845398),((.product 93 74),20270270270),((.product 26 3),16216216216),((.product 94 3),2406208656),((.product 82 47),42972972973),((.product 82 35),20283500283),((.product 90 82),2777121527),((.product 79 61),73747873748),((.product 68 5),62162162162),((.product 95 5),7432432432),((.product 98 6),32598988849),((.product 95 6),53712672463),((.product 55 6),97372897373),((.product 61 7),14255339255),((.product 68 8),524324324324),((.product 82 10),89716027216),((.product 77 74),62162162162),((.product 97 8),193918918919),((.product 99 8),102702702703),((.product 81 6),10376110377),((.product 96 6),111870393120),((.product 99 6),58728264978),((.product 41 6),9698072198),((.product 97 5),17312417312),((.product 93 79),67710498961),((.product 93 5),142424636174),((.product 97 4),17855792856),((.product 83 62),20270270270),((.product 98 82),51351351351),((.product 71 69),4812417312),((.product 75 62),35135135135),((.product 97 96),9797297297),((.product 97 91),15853572104),((.product 96 90),3716216216),((.product 69 62),35135135135),((.product 94 68),86782980533),((.product 98 94),31081081081),((.product 61 51),7432432432),((.product 86 61),47635135135),((.product 94 61),86132111132),((.product 91 38),2567567568),((.product 97 48),6267246267),((.product 97 43),9736344736),((.product 99 43),8108108108),((.product 91 43),48674399924),((.product 93 44),1351351351),((.product 69 26),16216216216),((.product 98 26),20000000000),((.product 61 18),19054054054),((.product 61 26),15830655831),((.product 47 43),22429786430),((.product 32 25),837837838),((.product 25 25),7077112077)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d7:H14Detailed.Data:=⟨[⟨1933,1,23061594202,⟨2,[(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1997,1,86721014494,⟨2,[(95,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,251811594202,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,122445652175,⟨2,[(94,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11680,9,170072463763,⟨2,[(92,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨4191,10,59438405796,⟨2,[(94,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨11232,10,286449275367,⟨2,[(91,1)]⟩,⟨2,[(94,1)]⟩⟩],[((.product 43 25),18843478261),((.product 98 14),2789855073),((.product 91 26),6702898551),((.product 97 25),11132763975),((.product 97 26),6509575569),((.product 97 32),1558747412),((.product 86 43),17391304348),((.product 61 37),8405797102),((.five 5602888828),3396739),((.product 94 92),8278985507),((.product 94 90),10416666667),((.product 88 61),52210144931),((.product 92 62),63876811593),((.product 91 62),26086956522),((.product 97 69),9670031056),((.product 93 74),8550724638),((.product 97 72),9670031055),((.product 14 2),5579710145),((.product 50 3),13768115942),((.product 82 48),1478260870),((.product 83 48),144927536),((.product 82 37),2594202898),((.product 82 35),20753623188),((.product 97 83),2785973083),((.product 82 3),40869565215),((.product 94 5),129456521739),((.product 79 61),28985507247),((.product 18 6),29456521739),((.product 94 6),30063405793),((.product 53 6),136576086958),((.product 62 6),64003623185),((.product 75 6),44184782606),((.product 61 7),32826086954),((.product 68 8),638478260863),((.product 77 6),34927536232),((.product 97 9),2608695652),((.product 77 75),1),((.product 97 8),92875258802),((.product 98 8),2),((.product 98 6),68849637682),((.product 91 6),21793478261),((.product 36 6),5452898551),((.product 96 79),6884057971),((.product 93 5),185688405795),((.product 83 83),13043478260),((.product 97 4),46308229817),((.product 82 51),83188405797),((.product 86 82),17463768117),((.product 91 4),63043478261),((.product 93 4),61376811595),((.product 94 82),68768115939),((.product 82 18),12565217391),((.product 82 26),16420289855),((.product 61 58),8550724638),((.product 43 2),29057971014),((.product 74 74),42028985507),((.product 74 62),52898550724),((.product 75 50),14130434781),((.product 97 97),10418607660),((.product 98 97),4835015528),((.product 96 90),3442028985),((.product 68 62),34927536233),((.product 62 61),60869565220),((.product 62 50),52898550723),((.product 94 68),17463768114),((.product 86 61),17101449277),((.product 97 35),1495082816),((.product 97 47),20909679089),((.product 98 47),14601449275),((.product 93 48),7137681159),((.product 93 43),3840579710),((.product 61 15),1565217391),((.product 47 47),2104347826),((.product 47 43),17637681159),((.product 33 25),28985507),((.product 25 25),6602898551)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 10389 (.cut 11461 (.normal d0) (.cut 10485 (.normal d1) (.cut 5962 (.normal d2) (.normal d3)))) (.cut 10405 (.normal d4) (.cut 179 (.cut 675 (.normal d5) (.normal d6)) (.normal d7))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 10389)).push (cutRow 11461))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (cutRow 10389)).push (flip (cutRow 11461))).push (cutRow 10485))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 10389)).push (flip (cutRow 11461))).push (flip (cutRow 10485))).push (cutRow 5962))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (cutRow 10389)).push (flip (cutRow 11461))).push (flip (cutRow 10485))).push (flip (cutRow 5962)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 63 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 63 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((base.push (flip (cutRow 10389))).push (cutRow 10405))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 53 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 53 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((base.push (flip (cutRow 10389))).push (flip (cutRow 10405))).push (cutRow 179)).push (cutRow 675))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 63 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 63 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((base.push (flip (cutRow 10389))).push (flip (cutRow 10405))).push (cutRow 179)).push (flip (cutRow 675)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 63 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 63 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=(((base.push (flip (cutRow 10389))).push (flip (cutRow 10405))).push (flip (cutRow 179)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 63 z7 d7=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d7)=true:=decide_eq_true (H14Rich.validSound 63 z7 d7 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,p3⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩),p7⟩)⟩)⟩)
end H14Root10400.C048

namespace H14Root10400.C049
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(1,16383,-2,1887)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1887,7,27716535,⟨2,[(96,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14368,7,50078740,⟨5,[(47,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14704,7,102047244,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11232,10,318110236,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1887,12,72755906,⟨2,[(96,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,12,149291339,⟨5,[(43,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨12193,6,178582677,⟨2,[(97,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨94,12,41889764,⟨2,[(96,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨1630,12,59527559,⟨2,[(96,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 61 22),28094488),((.five 2026489429),496),((.product 95 91),19842520),((.product 90 61),29606299),((.product 91 61),21102362),((.product 84 74),1889764),((.product 93 74),20000000),((.product 75 0),19527559),((.product 58 44),23811024),((.product 58 43),7433071),((.product 58 47),7811024),((.product 58 0),22047244),((.product 84 82),81574803),((.product 93 82),18740157),((.product 91 82),18740157),((.product 97 4),61259843),((.product 74 4),39370079),((.product 79 71),2204724),((.product 79 74),39370079),((.product 82 79),6299213),((.product 72 6),202204724),((.product 25 8),4598425),((.product 96 8),62677165),((.product 68 8),125039370),((.product 77 0),198425197),((.product 97 8),225669291),((.product 70 8),63622047),((.product 82 8),201259843),((.product 61 12),17637795),((.product 79 9),335748031),((.product 77 74),2519685),((.product 95 77),2204724),((.product 91 8),19527559),((.product 94 8),9133858),((.product 35 8),88440945),((.product 38 8),16000000),((.product 34 8),81511811),((.product 93 79),20944882),((.product 83 82),36850394),((.product 82 73),43149606),((.product 82 72),43149606),((.product 82 71),35275591),((.product 91 4),19527559),((.product 96 82),15905512),((.product 35 4),15748031),((.product 34 4),503937),((.product 47 4),26267717),((.product 43 4),17637795),((.product 76 74),38425197),((.product 76 62),38110236),((.product 95 73),18740157),((.product 71 70),314961),((.product 62 57),41259843),((.product 62 52),37480315),((.product 95 70),2204724),((.product 74 72),38425197),((.product 97 72),9763780),((.product 74 54),944882),((.product 71 69),2204724),((.product 75 62),45354331),((.product 72 62),71496063),((.product 95 72),28503937),((.product 71 61),37480315),((.product 95 71),1102362),((.product 97 54),128976378),((.product 62 54),2204724),((.product 91 0),50708661),((.product 95 50),18740157),((.product 96 95),1102362),((.product 61 26),755906),((.product 61 25),22803150)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨1887,7,33600000,⟨2,[(96,1)]⟩,⟨5,[(47,1)]⟩⟩,⟨14704,7,218778947,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,37389474,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,177347368,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1887,12,29810526,⟨2,[(96,1)]⟩,⟨5,[(43,1)]⟩⟩,⟨10400,12,120421053,⟨5,[(43,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨12192,0,382652632,⟨2,[(94,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 43 25),4432453),((.product 94 25),4168421),((.product 61 44),11670607),((.product 61 43),10175547),((.product 61 20),3129717),((.product 61 37),8540891),((.product 61 19),8540891),((.five 5602888828),3206),((.product 92 61),29176518),((.product 94 61),4549798),((.product 84 61),30437247),((.product 93 62),13515789),((.product 91 62),13515789),((.product 94 54),26147368),((.product 93 71),15410526),((.product 91 71),15410526),((.product 97 71),3789474),((.product 95 2),18694737),((.product 82 24),6449879),((.product 82 48),2096842),((.product 82 37),429474),((.product 82 36),429474),((.product 82 38),6720000),((.product 82 35),14353360),((.product 68 4),67200000),((.product 79 71),37389474),((.product 82 78),47825101),((.product 54 6),26021053),((.product 72 6),63410526),((.product 32 8),22938947),((.product 96 8),23494737),((.product 94 77),191326316),((.product 68 8),328589474),((.product 69 8),134147368),((.product 71 8),299621053),((.product 83 8),134147368),((.product 79 9),125052632),((.product 82 56),32249393),((.product 77 74),67200000),((.product 77 62),70989474),((.product 94 8),177094737),((.product 34 8),26829474),((.product 91 6),17810526),((.product 93 79),27031579),((.product 93 5),190442105),((.product 82 70),23912551),((.product 82 62),83601619),((.product 94 4),50400000),((.product 82 33),4782510),((.product 82 49),3564049),((.product 71 70),29810526),((.product 74 74),33600000),((.product 71 69),37389474),((.product 74 62),74778947),((.product 71 61),70731984),((.product 97 94),3726316),((.product 68 62),70989474),((.product 96 62),54189474),((.product 94 93),13073684),((.product 96 95),16800000),((.product 61 26),7731498),((.product 61 25),18339109),((.product 61 14),6720000),((.product 47 47),4578073)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 12193 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 12193))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 12193)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C049

namespace H14Root10400.C050
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(1,16383,-2,11955)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨10656,12,500000000,⟨2,[(85,1)]⟩,⟨4,[(52,2),(61,2),(84,1),(97,1)]⟩⟩,⟨1886,0,448863004,⟨2,[(98,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1631,12,51136996,⟨4,[(52,2),(61,2),(84,1),(97,1)]⟩,⟨2,[(85,1)]⟩⟩],[((.product 97 28),1210384),((.product 96 50),64793383),((.product 91 61),5141090),((.product 97 89),784315),((.product 97 85),159166183),((.product 97 87),3482029),((.product 96 68),306320693),((.product 84 68),108747200),((.product 93 62),10282180),((.product 91 62),5141090),((.product 91 68),13646822),((.product 91 71),39215320),((.product 70 45),13246751),((.product 88 52),139234188),((.product 89 70),1568630),((.product 85 70),154226606),((.product 94 70),19399190),((.product 76 39),5936274),((.product 76 38),8582250),((.product 88 73),16300624),((.product 93 73),32505600),((.product 87 73),31250000),((.product 92 76),44645528),((.product 91 76),37935808),((.product 87 76),37864941),((.product 61 4),10008278),((.product 76 5),29681370),((.product 97 6),127504678),((.product 76 6),265523700),((.product 97 80),42306060),((.product 82 80),62500000),((.product 77 42),3070481),((.product 77 45),14505308),((.product 77 40),21505015),((.product 77 38),17219455),((.product 85 77),86998108),((.product 94 77),84580817),((.product 91 77),5141090),((.product 87 77),30359168),((.product 82 8),437500000),((.product 94 10),5070223),((.product 77 77),45365933),((.product 77 70),57288044),((.product 95 77),51814359),((.product 77 33),3070481),((.product 77 32),11374134),((.product 82 70),13277707),((.product 82 61),128733757),((.product 94 4),244858910),((.product 96 4),20564359),((.product 76 76),32818630),((.product 97 73),1568630),((.product 76 32),14518524),((.product 76 25),13874204),((.product 74 70),76374204),((.product 68 58),13874204),((.product 70 65),59362740),((.product 68 52),268631396),((.product 70 33),627452),((.product 97 74),24839833),((.product 95 74),40854816),((.product 98 93),2570545),((.product 98 96),4757193),((.product 97 69),1568630),((.product 97 68),143146634),((.product 97 65),14440267),((.product 68 61),227776580),((.product 62 61),40854816),((.product 61 61),14637215),((.product 95 50),12007325),((.product 94 91),819748),((.product 96 94),53264733),((.product 96 85),15805210),((.product 96 38),10748682),((.product 96 47),15862381),((.product 96 43),52700844),((.product 61 25),8317653),((.product 61 49),654842)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4127,6,355846902362166500,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14704,7,237294021942820400,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10931,8,82496529756123800,⟨2,[(97,1)]⟩,⟨2,[(57,2),(98,1)]⟩⟩,⟨4127,9,147349586259713600,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩],[((.product 47 26),2900366458893984),((.product 91 32),1697078842417000),((.product 61 24),12321961088099000),((.product 86 41),12148132828816490),((.product 97 48),12053717400855370),((.product 97 40),8662191970248280),((.product 62 43),13025010499218060),((.product 62 21),1697838798093300),((.product 98 44),8025191930911680),((.product 98 42),1005989126795140),((.product 98 48),14206417740455530),((.product 98 40),2417124030937260),((.product 61 35),18795020347064720),((.product 97 39),467842141831550),((.product 97 36),6403101470589920),((.product 68 36),5182086826677120),((.product 95 88),55296518703214100),((.product 88 61),31038047499101450),((.product 87 50),24542060186739100),((.product 93 68),35461936123127300),((.product 98 88),49070393336923475),((.product 98 0),78217865178798500),((.product 96 63),123793808333765850),((.product 94 72),17260066177440700),((.product 70 48),20679673737774900),((.product 70 21),8992442078997120),((.product 52 39),1686129285380500),((.product 70 19),23584159900335000),((.product 70 35),22374708786467020),((.product 94 57),133574573663795300),((.product 90 58),20937965823334500),((.product 82 41),16544071861006220),((.product 82 47),13584402038106540),((.product 82 36),6461313372823780),((.product 82 35),22510729748770260),((.product 76 4),17290371308714200),((.product 79 50),28894151741063600),((.product 78 61),14238294203848800),((.product 79 52),3305533449800600),((.product 79 57),128054507679411800),((.product 97 6),43260140251611550),((.product 82 7),44631638553318600),((.product 77 44),16209692668395760),((.product 77 21),13739389499246680),((.product 77 27),12364657734859120),((.product 91 56),20937965823334500),((.product 88 77),65243135597757500),((.product 74 11),95238071996524000),((.product 96 13),5962421919530150),((.product 98 56),78124620216207700),((.product 77 26),31206180447925420),((.product 77 14),13471710409948240),((.product 80 0),107787587229696200),((.product 91 80),3616930226626150),((.product 87 78),3325903624234300),((.product 91 5),58044927145286300),((.product 82 52),77879762199422800),((.product 82 30),2955621066107160),((.product 82 25),2008528978611420),((.product 76 70),8577325924637300),((.product 76 52),14948257067017700),((.product 76 75),40432864946186100),((.product 95 73),4342489113580200),((.product 70 70),63353881417372800),((.product 68 57),4537784378100200),((.product 70 29),11419397687919920),((.product 52 25),6651539380453500),((.product 97 71),7342594487968800),((.product 95 75),21567211102142450),((.product 93 1),23927229281353550),((.product 74 50),72317331335752300),((.product 91 0),67462043516312550),((.product 93 0),62894791846934700),((.product 89 0),25108156707911250),((.product 97 86),12956934471084750),((.product 94 91),71743352570646300),((.product 91 85),14884903714788175),((.product 96 93),40870775221416925),((.product 96 96),53385444727338175),((.product 96 35),14295463509202280),((.product 96 38),1266865092720040),((.product 94 39),5393406075224350),((.product 94 22),535654204849000),((.product 91 37),4785445856270710),((.product 96 40),2973097421462040),((.product 93 42),656572180663810),((.product 93 44),2209022291397750),((.product 98 32),10155871982127880),((.product 98 29),8078744466970380),((.product 98 14),3938306812348700),((.product 97 32),12831542802774120),((.product 61 18),12321961088099000),((.product 61 29),2006675297984120),((.product 86 25),8068299644276560),((.product 61 14),8426228284279160),((.product 34 16),5224646732054496),((.product 43 16),4533528528017400),((.product 45 41),41218337247700),((.product 32 25),7167197865887192),((.product 25 25),5539140357379072)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 1886 (.normal d0) (.normal d1))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 1886))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(base.push (flip (cutRow 1886)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 83 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 83 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩)
end H14Root10400.C050

namespace H14Root10400.C051
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(1,16383,-2,10931)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4127,6,202145394,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11744,9,107106617,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11232,10,27759658,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10931,10,64751395,⟨2,[(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨1357,12,19216134,⟨2,[(61,2),(93,1),(97,1),(98,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10656,12,579020802,⟨2,[(85,1)]⟩,⟨4,[(52,2),(61,2),(93,1),(98,1)]⟩⟩],[((.product 96 25),6467128),((.product 61 40),22327399),((.product 98 43),16292944),((.product 98 47),22940676),((.product 98 34),7648980),((.product 62 43),25974850),((.product 98 38),6548972),((.product 94 61),33502671),((.product 98 96),21564561),((.product 98 92),2459655),((.product 96 68),40814127),((.product 93 68),13729464),((.product 91 62),17059868),((.product 94 54),2853881),((.product 26 1),3843227),((.product 91 71),9608067),((.product 96 74),37533036),((.product 57 47),115967),((.product 58 43),30956983),((.product 58 47),25624641),((.product 58 40),400449),((.product 94 52),4928306),((.product 93 52),76922522),((.product 94 58),91969933),((.product 93 58),30546888),((.product 93 70),47857314),((.product 91 58),39023641),((.product 91 70),13356617),((.product 70 1),38522867),((.product 73 44),12881423),((.product 73 43),19377007),((.product 73 47),57148293),((.product 73 38),21135029),((.product 94 73),11456295),((.product 93 73),22982865),((.product 91 73),18065521),((.product 93 83),43007598),((.product 82 0),22051895),((.product 98 5),12976067),((.product 80 70),53784337),((.product 82 80),53784337),((.product 32 8),26219468),((.product 61 8),377011121),((.product 70 8),299058390),((.product 82 8),318823839),((.product 95 9),24321043),((.product 98 9),74425481),((.product 98 13),693085),((.product 96 9),82039034),((.product 77 77),80497572),((.product 77 70),14466248),((.product 77 71),64751395),((.product 77 68),12246986),((.product 77 62),90682998),((.product 93 8),92963233),((.product 77 50),52595008),((.product 94 8),15909558),((.product 82 82),21349750),((.product 83 58),64407117),((.product 83 52),344278),((.product 83 61),141854051),((.product 83 50),22051895),((.product 76 73),40525114),((.product 98 76),46640639),((.product 61 59),24057670),((.product 73 32),12950279),((.product 73 25),11981259),((.product 70 52),99959512),((.product 74 58),186220072),((.product 68 58),106773453),((.product 98 67),50395919),((.product 70 50),156306625),((.product 58 14),208137),((.product 71 54),64407117),((.product 94 1),2681742),((.product 71 61),96555537),((.product 68 61),7595386),((.product 98 98),13189041),((.product 86 61),70927026),((.product 96 88),57437970),((.product 50 50),30609074),((.product 96 94),9548330),((.product 96 27),24963133),((.product 93 19),731),((.product 96 34),27149231),((.product 96 40),5055748),((.product 96 47),28149809),((.product 96 48),2239617),((.product 93 44),4920266),((.product 62 33),12881423),((.product 98 33),2456596),((.product 61 26),9040128),((.product 98 25),3218885),((.product 61 14),9087514)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C051

namespace H14Root10400.C052
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(1,16383,-2,11187)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4127,6,2736885372360450,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14704,7,2762419473075400,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11744,9,1439215972913350,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10675,9,1870072214367350,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10929,1,1479401182510650,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10803,7,119745790449150,⟨2,[(99,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨5444,3,4817187818045100,⟨2,[(98,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨5188,3,1071696289693450,⟨2,[(98,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨5448,2,1050255038322400,⟨2,[(98,1)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 43 25),707642082557502),((.product 47 25),268105162431736),((.product 98 17),134728681796715),((.product 93 26),97988331933785),((.product 87 26),144510759774735),((.product 86 46),8244369490),((.product 95 40),11825695924010),((.product 61 40),650266942805760),((.product 99 46),857763071145575),((.product 99 45),507351682728835),((.product 99 43),466797478471005),((.product 61 31),69492273610910),((.product 86 21),62711395378320),((.product 50 27),17746187789050),((.product 61 38),752261488020940),((.product 99 36),571805562569605),((.product 99 35),556103110205855),((.product 99 85),157998874113150),((.product 86 0),62604218574950),((.product 75 35),38209323063320),((.product 87 71),1367390156415125),((.product 93 74),1049970303582850),((.product 96 55),741352340446750),((.product 97 71),500900164293875),((.product 99 1),5279300038479600),((.product 58 46),181336049991780),((.product 58 20),163614595311200),((.product 57 21),564530181353130),((.product 70 36),41240388783470),((.product 85 58),1922771342532525),((.product 84 58),1132269860735075),((.product 58 2),906680249958900),((.product 96 73),6857744729818800),((.product 82 44),165998584308920),((.product 82 47),460737680180380),((.product 82 22),519708136341830),((.product 82 21),368986007542230),((.product 82 16),1522668970836340),((.product 52 4),2395929681696750),((.product 58 5),692782095711200),((.product 80 61),3211276751847050),((.product 77 21),1503306618320150),((.product 58 8),1813708781083100),((.product 95 9),977500866768525),((.product 14 11),58281332462030),((.product 70 13),41221847450),((.product 96 13),2261638897374625),((.product 96 11),431116866761625),((.product 16 11),302985322826930),((.product 77 72),430780650779000),((.product 98 8),294266693273075),((.product 31 8),54954107615720),((.product 80 0),302458211551150),((.product 98 81),2898159397282875),((.product 82 59),490877433765150),((.product 83 75),125362377545100),((.product 82 75),1843751331390700),((.product 97 4),184863038626900),((.product 27 4),54268327380170),((.product 96 3),1458173132219825),((.product 68 52),401141911936400),((.product 86 52),74290602537350),((.product 58 32),181327805622290),((.product 52 17),138803188306370),((.product 70 25),379763599181240),((.product 72 69),125774596019600),((.product 72 61),4753999922815000),((.product 72 26),18261069795560),((.product 72 29),19851510232800),((.product 91 0),94194880794575),((.product 98 90),262058232913550),((.product 95 86),72800138268225),((.product 84 35),17520417044120),((.product 93 31),75223395298620),((.product 96 31),95947175286725),((.product 98 37),495463725330355),((.product 98 43),1434324597585510),((.product 98 28),259272220763405),((.product 87 48),92188690199860),((.product 93 47),623348341932750),((.product 96 47),262498202895435),((.product 91 20),39094181941170),((.product 93 41),24983570716160),((.product 93 45),146776663033795),((.product 96 43),1388557621734025),((.product 96 45),1373174860846805),((.product 61 26),1204158710378170),((.product 39 22),23028494488760),((.product 46 39),13190991184),((.product 34 31),1648873898),((.product 43 34),263668871951104)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 77 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 77 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C052

namespace H14Root10400.C053
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(-1,16383,2,11187),(1,16383,-2,11699)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨11232,10,174499306,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11699,9,45806068,⟨2,[(100,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨95,12,476502082,⟨2,[(50,2),(88,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1631,11,303192544,⟨4,[(52,2),(61,2),(91,1),(100,1)]⟩,⟨2,[(77,2),(96,1)]⟩⟩],[((.product 96 49),19472701),((.product 96 29),57960779),((.product 91 29),34409349),((.product 91 26),47792728),((.product 50 20),1229136),((.product 61 24),56347242),((.product 100 44),13160571),((.product 100 24),29979250),((.product 61 38),87770310),((.product 100 35),73707551),((.product 92 61),148333747),((.product 100 96),7875630),((.product 100 91),128003582),((.product 97 61),14581819),((.product 100 98),123718528),((.product 54 0),84473528),((.product 94 72),41939322),((.product 98 71),41171735),((.product 52 46),23618976),((.product 52 23),15500126),((.product 70 24),12435974),((.product 70 41),2408875),((.product 70 37),450718),((.product 52 22),10257191),((.product 70 22),17268255),((.product 70 16),59990764),((.product 52 38),67411491),((.product 91 52),35136443),((.product 89 70),26373191),((.product 58 0),48780488),((.product 73 0),136377892),((.product 76 0),221147390),((.product 73 1),25080868),((.product 76 1),190512523),((.product 82 47),20864730),((.product 82 35),49690165),((.product 84 82),33473098),((.product 97 82),105364298),((.product 82 0),32999537),((.product 82 4),233489786),((.product 61 5),343836115),((.product 79 69),59488400),((.product 79 52),137039833),((.product 79 76),19829467),((.product 58 6),69828098),((.product 80 70),130848135),((.product 77 45),16680822),((.product 77 23),5415536),((.product 92 77),82474429),((.product 77 8),22338550),((.product 52 13),74033380),((.product 98 8),63328660),((.product 100 77),141404591),((.product 95 77),133741382),((.product 94 8),70605950),((.product 77 18),1348404),((.product 91 60),126172371),((.product 82 65),62487607),((.product 86 82),3965893),((.product 82 50),124326029),((.product 82 26),36297012),((.product 73 73),41716240),((.product 76 62),59046509),((.product 73 62),70987704),((.product 54 52),52271744),((.product 96 2),269523111),((.product 61 52),232850922),((.product 70 25),28104528),((.product 70 14),12717277),((.product 72 62),1189768),((.product 84 1),242016480),((.product 63 61),109522425),((.product 95 69),62959283),((.product 91 0),235049080),((.product 62 61),141238360),((.product 95 62),99914193),((.product 98 89),13583185),((.product 96 93),26545513),((.product 96 94),16363518),((.product 96 35),9587375),((.product 91 38),80734410),((.product 96 38),126811408),((.product 97 16),13864803),((.product 96 22),72924401),((.product 98 45),1353876),((.product 91 37),21568766),((.product 91 48),6081452),((.product 91 45),27711768),((.product 96 24),9307370),((.product 96 42),20570743),((.product 100 29),44252218),((.product 61 33),26045237),((.product 61 15),41980855),((.product 95 14),29995228),((.product 100 49),7709236),((.square #[-6,12,-1,3,3,-4,2,-4,-4,-7,5,-4,-6,11]),264393)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 54 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 54 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C053

namespace H14Root10400.C054
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(-1,16383,2,11187),(-1,16383,2,11699),(1,16383,-2,11443)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4127,6,126341463,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14704,7,116754172,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,9,102932616,⟨2,[(95,1)]⟩,⟨2,[(93,1)]⟩⟩,⟨11232,10,194076755,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨10419,9,32309895,⟨2,[(101,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨10656,12,427585099,⟨2,[(85,1)]⟩,⟨4,[(52,2),(61,2),(91,1),(101,1)]⟩⟩],[((.product 96 14),8666405),((.product 91 25),6475066),((.product 91 33),17204804),((.product 101 48),19739673),((.product 61 31),20097814),((.product 61 19),4262278),((.product 61 27),26166736),((.product 101 38),8935907),((.product 101 35),9997770),((.product 96 61),74951085),((.product 84 61),62775691),((.product 101 100),1968885),((.product 101 97),10326227),((.product 101 98),11618716),((.product 87 62),7056193),((.product 96 66),20213958),((.product 96 69),53343107),((.product 94 54),47900117),((.product 98 62),34492527),((.product 54 0),141942374),((.product 91 74),50304054),((.product 101 1),35569869),((.product 72 0),40778424),((.product 58 44),23094699),((.product 70 43),52927482),((.product 58 48),13449461),((.product 58 47),17419083),((.product 70 47),17290543),((.product 70 37),8820003),((.product 52 34),2396072),((.product 70 34),7414689),((.product 94 52),83902234),((.product 94 58),20918495),((.product 98 70),8444597),((.product 73 43),17056147),((.product 73 47),40003403),((.product 73 40),33359010),((.product 91 82),52710124),((.product 50 8),20441599),((.product 68 8),385760579),((.product 74 8),49548684),((.product 73 9),132679921),((.product 50 10),157461793),((.product 68 10),73773161),((.product 69 10),29004517),((.product 82 10),141157901),((.product 50 11),68241958),((.product 74 11),20004064),((.product 94 11),49379274),((.product 96 10),115899575),((.product 77 77),92563100),((.product 77 68),129636543),((.product 47 8),60697425),((.product 43 8),42989950),((.product 99 79),2394053),((.product 91 78),39093254),((.product 84 79),3283925),((.product 82 82),79378281),((.product 83 52),20953938),((.product 82 71),49908557),((.product 82 62),3486276),((.product 101 82),33138404),((.product 83 61),120179435),((.product 76 70),58604527),((.product 74 73),3752239),((.product 95 76),115478687),((.product 73 61),178924413),((.product 73 32),750448),((.product 74 58),101163950),((.product 74 52),13256421),((.product 68 52),44423678),((.product 95 70),5424837),((.product 70 50),34691693),((.product 52 50),19940793),((.product 75 62),40778424),((.product 91 1),17849090),((.product 69 62),141942374),((.product 101 54),19299662),((.product 101 68),23347325),((.product 54 50),62007610),((.product 101 50),51565085),((.product 100 94),5846215),((.product 96 87),38087230),((.product 61 61),80861448),((.product 96 94),96078254),((.product 96 27),5822281),((.product 96 38),23460170),((.product 91 37),19366649),((.product 96 37),11712624),((.product 91 40),7011030),((.product 96 47),8931345),((.product 91 48),14204024),((.product 96 44),9470450),((.product 101 33),13305536),((.product 61 33),22044801)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C054

namespace H14Root10400.C055
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(-1,16383,2,11187),(-1,16383,2,11699),(-1,16383,2,11443),(1,16383,-2,12211)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4127,6,21334359235480,⟨2,[(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨14704,7,324996798519080,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11232,10,194499938112760,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨3251,13,98496986445740,⟨2,[(102,1)]⟩,⟨2,[(101,1)]⟩⟩,⟨10163,11,171918561487920,⟨2,[(102,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨5452,9,5760455801100,⟨2,[(98,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨4428,9,316543402203340,⟨2,[(97,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨4936,2,218527237862880,⟨2,[(101,1)]⟩,⟨2,[(102,1)]⟩⟩],[((.product 47 14),4659720956684),((.product 96 14),1904586201796),((.product 96 15),22397006467442),((.product 91 32),29272651600274),((.product 100 26),9262274480618),((.product 61 23),32847547726932),((.product 102 45),4615733640284),((.product 102 48),11662837391118),((.product 61 16),61022066461104),((.product 102 22),44892554945256),((.product 95 36),50881999202950),((.product 61 38),42743129727748),((.product 61 27),29301962751220),((.product 102 19),171204622410194),((.product 102 35),28715424176752),((.product 96 61),55619314606980),((.product 88 86),83432306681760),((.product 102 89),70965958114950),((.product 100 53),40520117345910),((.product 99 68),155557275671610),((.product 101 74),88231982629070),((.product 102 1),317634590884520),((.product 52 20),36810430284708),((.product 58 46),16827276905848),((.product 70 24),25066292404128),((.product 90 52),97741621883070),((.product 84 52),55783665696680),((.product 87 52),151975153094490),((.product 84 57),121966868560080),((.product 88 57),61434233774960),((.product 92 70),71614881001520),((.product 87 58),129496810193790),((.product 81 72),42068192264620),((.product 72 60),103506498216780),((.product 64 57),185113185082040),((.product 77 41),42404834619448),((.product 77 4),186073122971080),((.product 56 9),113403106826500),((.product 25 10),17647337937536),((.product 82 10),43705509635580),((.product 25 11),162618869955692),((.product 53 11),42068192264620),((.product 71 11),78362014730300),((.product 34 11),50818473072372),((.product 22 10),43303651040856),((.product 85 8),266157160697910),((.product 80 0),289785661621200),((.product 84 7),70896269957550),((.product 96 7),114605110140250),((.product 80 37),43559708579236),((.product 40 4),4672071133880),((.product 82 15),3874022737508),((.product 70 66),42068192264620),((.product 97 2),123865078725710),((.product 95 58),51790158828380),((.product 95 67),108754505120620),((.product 86 52),21847339019580),((.product 52 26),5265884771764),((.product 58 25),64067779023124),((.product 86 72),21034096132310),((.product 95 66),84025712210590),((.product 97 91),124466871478735),((.product 92 91),11793447596695),((.product 93 92),21841796014180),((.product 96 94),63138371835275),((.product 96 85),37244634638965),((.product 99 36),11794045445676),((.product 101 19),35790954408928),((.product 98 39),26048866866282),((.product 100 39),23381251133444),((.product 88 35),37938161154966),((.product 88 36),42979435118990),((.product 96 19),45987094992002),((.product 16 0),61103360240820),((.product 21 0),42403137975960),((.product 100 31),15427222461184),((.product 98 41),9060884248770),((.product 97 41),14909927659534),((.product 99 20),5072482397452),((.product 97 43),52933837201492),((.product 96 37),26509473727050),((.product 87 47),4696944729034),((.product 91 47),7087210649022),((.product 87 45),17082909560584),((.product 84 42),19212290523098),((.product 96 28),23063252205874),((.product 61 29),16207617009912),((.product 102 15),24645640461042),((.product 86 25),51753249108390)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 74 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 74 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C055

namespace H14Root10400.C056
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(-1,16383,2,11187),(-1,16383,2,11699),(-1,16383,2,11443),(-1,16383,2,12211),(1,16383,-2,12195)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1551,7,29193380424175700,⟨5,[(25,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14704,7,44662690149509000,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,10,23122948130215900,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨12195,12,8118368791218000,⟨2,[(103,1)]⟩,⟨5,[(16,1)]⟩⟩,⟨5196,4,2987329902983900,⟨2,[(98,1)]⟩,⟨2,[(103,1)]⟩⟩,⟨4124,6,197208012983848600,⟨2,[(95,1)]⟩,⟨2,[(103,1)]⟩⟩],[((.product 41 25),625195842357628),((.product 45 26),278255317576664),((.product 97 25),21663449374500),((.product 25 0),2116906701773540),((.product 84 26),1746009447944050),((.product 96 18),1388142841831770),((.product 61 28),5191753311145400),((.product 61 46),1790786291660380),((.product 103 48),622135236578180),((.product 86 34),1727903342136070),((.product 95 21),1595904113271160),((.product 103 34),12019232986443300),((.product 103 36),1310806710684360),((.product 96 50),12489790046607450),((.product 84 50),19542201738650050),((.product 101 86),2238482864575475),((.product 103 97),235272808674675),((.product 93 62),8230621430320400),((.product 86 0),11177760136556600),((.product 100 65),3757983064599600),((.product 91 71),561844669797750),((.product 102 74),2124841954654550),((.product 70 46),727286473720640),((.product 70 41),3550452318401040),((.product 70 37),9832541250387500),((.product 52 16),4138329735508040),((.product 58 22),1586834684482860),((.product 70 22),3156556044045420),((.product 52 36),1142941846076460),((.product 58 38),1153845279983040),((.product 96 70),25249130263476300),((.product 85 58),17437016516773650),((.product 97 58),3334165763125700),((.product 82 42),5799754642995850),((.product 82 20),1236018521497050),((.product 82 36),6374292837673370),((.product 82 35),3803918016962570),((.product 92 82),13916437956563450),((.product 87 82),13992333466000550),((.product 87 83),7070225344230200),((.product 70 5),21809320240692900),((.product 95 6),5839778071567150),((.product 61 7),13828520417823700),((.product 80 61),6788739528739700),((.product 52 7),8284497809251100),((.product 77 42),821932107849540),((.product 77 24),642333597436840),((.product 77 20),7614221907217060),((.product 77 35),2646198100232680),((.product 88 77),16715207919233400),((.product 97 77),909747985463600),((.product 70 8),43680986897658100),((.product 73 8),11500133100491300),((.product 32 10),3329683453068140),((.product 54 11),7734671288309800),((.product 98 10),10632966911751900),((.product 83 77),28726579369961700),((.product 101 8),3201468513710250),((.product 77 14),3615852309119700),((.product 82 70),35749095959447600),((.product 82 52),13221225502775250),((.product 82 18),3855293638553070),((.product 82 29),470206652920390),((.product 76 75),14188801085177800),((.product 98 3),4258891701228750),((.product 76 61),11637541297555200),((.product 70 63),14375975489877700),((.product 68 58),5956400804615100),((.product 103 57),12786247598691900),((.product 96 2),92990449333000950),((.product 52 26),360613797442420),((.product 52 25),5680139589986120),((.product 52 49),896997957199120),((.product 103 50),14299939688664700),((.product 98 93),3158045879439375),((.product 91 91),921726696578975),((.product 100 38),639227678960370),((.product 41 0),4790881601531740),((.product 43 0),8672289369755840),((.product 96 31),3538238451232990),((.product 91 34),3121497900921130),((.product 101 43),2955827952141910),((.product 98 43),2721982434160920),((.product 101 28),382905934288330),((.product 91 43),515851884138970),((.product 86 26),2235552027311320),((.product 103 17),3008909582401820),((.product 86 14),3130945173141510),((.product 34 16),2946330216691292),((.product 43 22),959972449802904),((.product 45 43),5007850400917816),((.product 25 14),417013118031984)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.normal d0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=base
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 81 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 81 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=p0
end H14Root10400.C056

namespace H14Root10400.C057
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(1,16383,-2,4127),(-1,16383,2,1887),(-1,16383,2,11955),(-1,16383,2,10931),(-1,16383,2,11187),(-1,16383,2,11699),(-1,16383,2,11443),(-1,16383,2,12211),(-1,16383,2,12195)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨3780,3,35527348,⟨30,[(25,2),(61,10),(70,30),(91,5),(93,5),(96,10),(105,10)]⟩,⟨2,[(104,1)]⟩⟩,⟨4036,3,94346551,⟨4,[(61,2),(70,4),(91,1),(93,1),(96,1),(105,1)]⟩,⟨2,[(104,1)]⟩⟩,⟨12595,3,117053502,⟨2,[(104,1)]⟩,⟨30,[(25,2),(61,10),(70,30),(91,5),(93,5),(96,10),(105,10)]⟩⟩,⟨14704,7,65753131,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11232,10,275663543,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11185,1,103678450,⟨2,[(105,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4188,1,200633888,⟨2,[(103,1)]⟩,⟨2,[(105,1)]⟩⟩,⟨4126,6,107343586,⟨2,[(95,1)]⟩,⟨2,[(105,1)]⟩⟩],[((.product 93 25),1639139),((.product 93 26),1885502),((.product 96 18),7200153),((.product 61 42),9566627),((.product 61 47),12302568),((.product 86 43),3589505),((.product 61 23),6393359),((.product 104 43),7332619),((.product 104 41),4355033),((.product 61 21),16448827),((.product 61 39),5149114),((.product 61 19),6768621),((.product 61 35),45029236),((.product 104 39),899438),((.product 84 50),73941844),((.product 90 61),31532910),((.product 87 50),3815770),((.product 91 86),7392746),((.product 104 98),13136176),((.product 91 69),1839915),((.product 104 0),20367829),((.product 105 96),4035702),((.product 72 43),306985),((.product 72 39),2520032),((.product 72 35),6754093),((.product 96 71),7527676),((.product 58 44),2415195),((.product 70 43),13537323),((.product 58 35),2062819),((.product 93 70),11767758),((.product 82 0),25156591),((.product 79 69),28562221),((.product 79 70),10802711),((.product 82 78),17655009),((.product 80 61),34596911),((.product 95 8),139124758),((.product 77 0),68805529),((.product 105 8),141766603),((.product 82 8),145504749),((.product 82 9),21327619),((.product 50 10),15898486),((.product 96 13),85111831),((.product 91 11),7694783),((.product 79 9),87445633),((.product 87 9),69529755),((.product 91 9),463010),((.product 77 77),66168918),((.product 82 77),61620287),((.product 98 8),28880168),((.product 87 8),50321264),((.product 96 8),5622378),((.product 38 8),27871464),((.product 34 8),54445683),((.product 47 8),27177028),((.product 48 8),13215356),((.product 103 79),1553275),((.product 99 79),20470096),((.product 93 79),45635016),((.product 82 73),28109566),((.product 83 52),18090348),((.product 104 82),52283272),((.product 73 73),16473667),((.product 70 70),95463172),((.product 74 58),2814133),((.product 71 70),112090466),((.product 105 70),11473700),((.product 105 58),15796757),((.product 70 69),37781890),((.product 96 2),105964481),((.product 70 25),726424),((.product 58 25),29644684),((.product 72 72),7891473),((.product 105 72),15566679),((.product 105 69),17602967),((.product 105 54),20462987),((.product 69 69),649064),((.product 96 0),67146461),((.square #[1,1,-9,1,-5,-7,12,1,-2,-2,-2,-5,6,0]),132561),((.product 103 93),23823802),((.product 104 95),12024112),((.product 95 95),5459355),((.product 96 91),57257221),((.product 91 36),1253294),((.product 91 16),7991566),((.product 96 21),3886619),((.product 91 47),9584349),((.product 93 47),3085693),((.product 91 41),7103555),((.product 93 41),2416511),((.product 96 41),3844294),((.product 96 24),2157139),((.product 61 18),37577552),((.product 61 26),4913870),((.product 104 14),249344),((.product 86 25),8711098),((.square #[-7,10,-5,-6,7,0,-1,12,-7,-2,4,-6,5,-6]),25723)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨12339,3,62090091,⟨2,[(104,1)]⟩,⟨2,[(70,2),(94,1)]⟩⟩,⟨14704,7,201086548,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4127,10,435600,⟨2,[(95,1)]⟩,⟨2,[(91,1)]⟩⟩,⟨11232,10,406835716,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1119,12,517533,⟨2,[(50,2),(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨1375,9,329034512,⟨2,[(50,2),(93,1)]⟩,⟨2,[(96,1)]⟩⟩],[((.product 93 14),5393209),((.product 91 14),4268799),((.product 93 32),169273),((.product 61 41),6080742),((.product 61 34),3270560),((.product 61 38),22730185),((.product 95 91),51282489),((.product 96 61),106207994),((.product 94 61),122790219),((.product 93 61),6957790),((.product 91 61),5704687),((.product 104 96),10607346),((.product 104 94),10196575),((.product 101 61),4738136),((.product 104 98),898214),((.product 96 68),22237536),((.product 96 69),29084674),((.product 94 54),92903792),((.product 94 69),51441612),((.product 105 62),23602101),((.product 105 68),2887657),((.product 72 47),3416007),((.product 96 71),29973728),((.product 93 74),334901),((.product 94 72),28416034),((.product 104 1),1467456),((.product 69 1),1146157),((.product 105 71),36612210),((.product 88 82),12328452),((.product 93 82),20617533),((.product 96 83),8006852),((.product 105 82),721238),((.product 79 50),144631277),((.product 95 79),46621408),((.product 79 69),1848720),((.product 79 58),4273993),((.product 79 73),75173461),((.product 82 79),3524879),((.product 104 6),31763004),((.product 72 6),85179622),((.product 14 8),55144430),((.product 50 8),97798729),((.product 68 8),360703823),((.product 69 8),71383496),((.product 82 8),215206077),((.product 104 77),30331212),((.product 61 56),607185),((.product 91 8),164120),((.product 94 8),141513272),((.product 48 8),12508652),((.product 77 49),1972887),((.product 105 79),10379054),((.product 93 79),196742863),((.product 82 73),73712966),((.product 83 70),38686347),((.product 83 58),8606104),((.product 82 70),4877881),((.product 82 54),14846512),((.product 104 82),27966052),((.product 76 58),12148112),((.product 76 54),1208465),((.product 73 62),10682456),((.product 73 50),23487661),((.product 70 70),7924440),((.product 70 69),2354259),((.product 68 58),14517903),((.product 104 52),4600891),((.product 74 54),29520391),((.product 71 69),65254178),((.product 104 71),6987004),((.product 91 1),24276014),((.product 93 1),11488787),((.product 72 50),37157595),((.product 72 14),883965),((.product 105 94),29348605),((.product 69 62),28870655),((.product 68 54),20510771),((.product 104 68),16697621),((.product 54 50),97788058),((.product 101 93),708060),((.product 98 93),765951),((.product 94 91),67351243),((.product 94 93),40121732),((.product 96 91),50829559),((.product 96 93),29246872),((.product 96 94),46347700),((.product 96 96),80452514),((.product 91 35),125771),((.product 93 40),1410487),((.product 91 47),4515311),((.product 91 41),694206),((.product 69 32),4385653),((.product 61 33),2843437),((.product 61 32),4868361),((.product 61 26),16021206),((.product 69 14),12684734),((.product 61 25),1642672),((.square #[6,9,-2,-3,1,1,4,-5,-12,0,1,10,-7,5]),104183),((.square #[8,-2,1,6,3,4,-11,-2,-12,5,9,-1,-4,0]),11362)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨11232,10,215038651,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1119,12,230677892,⟨2,[(50,2),(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨863,10,377719859,⟨2,[(50,2),(88,1),(108,1),(109,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨11168,12,176563598,⟨2,[(90,1)]⟩,⟨2,[(50,2),(93,1)]⟩⟩],[((.product 96 25),10350929),((.product 108 15),71302660),((.product 95 23),16001019),((.product 109 45),67804152),((.product 50 34),2947824),((.product 95 16),38939640),((.product 109 34),44047251),((.product 69 47),37069571),((.product 50 39),737878),((.product 95 87),90509670),((.product 105 61),5579635),((.product 109 88),93484750),((.product 104 53),57436118),((.product 109 104),254419379),((.product 92 69),35224877),((.product 50 0),38044870),((.product 98 62),74622277),((.product 92 72),3996838),((.product 92 75),14537948),((.product 98 71),527056),((.product 104 63),32244943),((.product 58 41),4807818),((.product 70 41),52881237),((.product 58 47),49830271),((.product 93 52),322375768),((.product 104 70),151945357),((.product 73 43),15127798),((.product 107 73),27319044),((.product 82 43),79493685),((.product 82 48),72795400),((.product 87 82),207889284),((.product 70 5),33380183),((.product 79 73),9750527),((.product 79 76),23629656),((.product 109 6),436193296),((.product 70 6),91531975),((.product 76 6),146170063),((.product 82 7),88109375),((.product 77 42),14620330),((.product 77 47),139487026),((.product 93 56),162928307),((.product 68 8),171029515),((.product 77 2),295239197),((.product 25 9),29281767),((.product 26 9),61947244),((.product 109 9),179031239),((.product 59 9),45921743),((.product 83 10),7378777),((.product 77 10),264924831),((.product 104 12),19439863),((.product 106 9),272364155),((.product 87 9),295733501),((.product 93 9),287506478),((.product 77 56),52178231),((.product 77 67),70597422),((.product 77 68),41988756),((.product 106 8),32765549),((.product 77 17),34573045),((.product 93 7),262632903),((.product 108 6),82738753),((.product 108 81),62333604),((.product 109 83),259202287),((.product 95 82),161845628),((.product 82 17),66114190),((.product 82 14),20551368),((.product 76 71),78970485),((.product 73 68),186489810),((.product 73 14),28002912),((.product 71 70),35839775),((.product 68 58),143359100),((.product 75 71),43130710),((.product 74 72),27319044),((.product 72 68),70449754),((.product 104 1),106384086),((.product 72 61),16690091),((.product 71 61),34785664),((.product 61 54),16690091),((.product 62 61),73085032),((.product 108 104),41997659),((.product 108 107),112675950),((.product 108 97),43801922),((.product 104 87),88620772),((.product 107 93),18625607),((.product 98 96),9253471),((.product 95 86),59372558),((.product 61 61),69219958),((.product 96 38),8977838),((.product 104 47),52613246),((.product 108 41),5526069),((.product 96 23),11086023),((.product 93 48),16250552),((.product 96 45),1697858),((.product 109 33),40398805),((.product 50 26),36280794),((.product 109 15),78426796),((.product 109 14),36157509),((.product 50 14),47527680)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14704,7,26611649,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11744,9,442960441,⟨2,[(93,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨11232,10,45211814,⟨2,[(91,1)]⟩,⟨2,[(95,1)]⟩⟩,⟨1375,9,156136925,⟨2,[(50,2),(93,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1119,12,15777361,⟨2,[(50,2),(93,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨14496,9,168279581,⟨2,[(96,1)]⟩,⟨2,[(50,2),(93,1)]⟩⟩,⟨95,12,19926823,⟨2,[(50,2),(91,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨11168,12,125095407,⟨2,[(90,1)]⟩,⟨2,[(50,2),(93,1)]⟩⟩],[((.product 93 25),8265146),((.product 61 36),5173579),((.product 61 35),20764285),((.product 96 61),106736025),((.product 92 61),71848223),((.product 100 61),12933947),((.product 96 62),23223846),((.product 91 62),46450877),((.product 94 54),90359097),((.product 91 54),318910),((.product 96 71),7654477),((.product 91 71),45768222),((.product 90 72),21255110),((.product 94 72),25437004),((.product 94 58),15189520),((.product 54 2),4623941),((.product 72 2),10052895),((.product 58 2),4623941),((.product 94 73),25437004),((.product 73 2),10052895),((.product 82 36),2217119),((.product 96 82),98031012),((.product 88 82),94611186),((.product 93 83),49173832),((.product 61 4),55726386),((.product 87 82),18324941),((.product 79 50),23561527),((.product 79 54),14676835),((.product 79 72),20494968),((.product 82 78),36649882),((.product 83 79),35171803),((.product 54 6),56178789),((.product 72 6),149330888),((.product 80 61),29350176),((.product 50 8),102061448),((.product 91 77),5332844),((.product 61 8),37789777),((.product 86 8),58684720),((.product 68 8),289929098),((.product 69 8),115211334),((.product 71 8),99889126),((.product 82 8),45378932),((.product 83 8),199567076),((.product 93 9),12349426),((.product 82 77),10962977),((.product 77 62),68628732),((.product 104 8),58684720),((.product 61 56),34523801),((.product 94 8),145675118),((.product 93 78),20936200),((.product 93 79),222288196),((.product 82 76),24208825),((.product 83 73),20494968),((.product 82 58),57665754),((.product 82 72),33618198),((.product 82 69),47612860),((.product 83 61),86259587),((.product 95 83),38182644),((.product 93 4),9176650),((.product 73 71),13416891),((.product 76 62),10507825),((.product 73 50),51991268),((.product 71 58),52302774),((.product 70 62),43964754),((.product 58 50),43901816),((.product 96 2),47974012),((.product 72 71),13416891),((.product 74 54),12518730),((.product 71 54),15054315),((.product 75 62),10507825),((.product 72 50),51991268),((.product 69 62),24663978),((.product 54 50),152368570),((.product 62 61),66804762),((.product 104 91),2666422),((.product 105 91),7961133),((.product 91 91),18019507),((.product 93 93),10864516),((.product 94 91),6967546),((.product 96 91),38789699),((.product 96 93),10214367),((.product 50 50),18341157),((.product 96 96),76518837),((.product 93 34),4187240),((.product 93 43),3006620),((.product 61 33),2669833),((.product 61 32),3200203)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 12595 (.cut 12209 (.normal d0) (.normal d1)) (.cut 14643 (.void [(11,2),(104,1),(105,1)]) (.cut 13107 (.void [(104,1),(106,1)]) (.cut 13619 (.void [(91,1),(95,1),(104,1),(107,1)]) (.cut 10403 (.void [(77,2),(82,2),(104,1),(108,1)]) (.cut 10915 (.normal d2) (.normal d3)))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=((base.push (cutRow 12595)).push (cutRow 12209))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (cutRow 12595)).push (flip (cutRow 12209)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((base.push (flip (cutRow 12595))).push (cutRow 14643))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.void [(11,2),(104,1),(105,1)])=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=(((base.push (flip (cutRow 12595))).push (flip (cutRow 14643))).push (cutRow 13107))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.void [(104,1),(106,1)])=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 12595))).push (flip (cutRow 14643))).push (flip (cutRow 13107))).push (cutRow 13619))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.void [(91,1),(95,1),(104,1),(107,1)])=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((((base.push (flip (cutRow 12595))).push (flip (cutRow 14643))).push (flip (cutRow 13107))).push (flip (cutRow 13619))).push (cutRow 10403))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.void [(77,2),(82,2),(104,1),(108,1)])=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((((base.push (flip (cutRow 12595))).push (flip (cutRow 14643))).push (flip (cutRow 13107))).push (flip (cutRow 13619))).push (flip (cutRow 10403))).push (cutRow 10915))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 54 z6 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 54 z6 d2 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z7:Rows:=((((((base.push (flip (cutRow 12595))).push (flip (cutRow 14643))).push (flip (cutRow 13107))).push (flip (cutRow 13619))).push (flip (cutRow 10403))).push (flip (cutRow 10915)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t7:H14Rich.valid 53 z7 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p7 : pass z7 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z7 d3 t7)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,p1⟩),(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨p5,(Bool.and_eq_true_iff.mpr ⟨p6,p7⟩)⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C057

namespace H14Root10400.C058
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(-1,16383,2,4127),(1,16383,-2,14426)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨1925,5,53035589672,⟨20,[(26,2),(68,10),(77,10),(95,5)]⟩,⟨2,[(96,1)]⟩⟩,⟨1989,5,134961618981,⟨2,[(68,2),(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14426,5,86950453594,⟨2,[(96,1)]⟩,⟨20,[(26,2),(68,10),(77,10),(95,5)]⟩⟩,⟨1631,12,87090020935,⟨2,[(97,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,387578506629,⟨2,[(85,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨10720,12,203907885555,⟨2,[(88,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨11232,12,46475924634,⟨2,[(91,1)]⟩,⟨2,[(97,1)]⟩⟩],[((.product 43 18),1423586881),((.product 54 43),17641311933),((.product 54 38),7815771110),((.five 2253787138),6978),((.product 88 62),23656664341),((.product 93 62),32519190509),((.product 91 62),19748778786),((.product 87 62),8304256804),((.product 54 0),46475924634),((.product 71 41),33914863922),((.product 74 37),2958827634),((.product 72 43),13956734124),((.product 71 39),9658060014),((.product 93 71),25680390789),((.product 95 74),39846475925),((.product 58 41),12142358688),((.product 88 58),3419399860),((.product 93 58),45219818562),((.product 91 58),21981856246),((.product 96 76),43475226797),((.product 25 4),10300069784),((.product 26 4),12393579902),((.product 96 82),43614794138),((.product 54 6),24982554082),((.product 72 6),146406140963),((.product 80 61),139567341),((.product 80 62),39357990230),((.product 80 58),29309141661),((.product 82 80),36845778088),((.product 25 8),45052337753),((.product 77 22),139567341),((.product 97 8),139846475925),((.product 68 8),392044661549),((.product 82 8),288206559665),((.product 61 9),46475924634),((.product 69 9),46475924634),((.product 71 10),131053733426),((.product 80 9),9769713886),((.product 96 9),46615491975),((.product 96 8),39497557572),((.product 87 8),87997208653),((.product 95 8),120376831821),((.product 92 8),21493370551),((.product 38 8),28611304955),((.product 21 8),4549895325),((.product 40 8),1032798325),((.product 43 8),32240055827),((.product 82 82),41451500349),((.product 82 58),57920446615),((.product 82 75),13956734124),((.product 82 69),36706210747),((.product 82 54),76064200976),((.product 82 61),156454989533),((.product 95 4),3698534543),((.product 35 4),20879274250),((.product 43 4),12421493371),((.product 76 71),34333565946),((.product 70 58),46475924634),((.product 68 58),43963712491),((.product 62 52),25540823447),((.product 74 72),14794138172),((.product 75 61),13956734124),((.product 97 71),68108862526),((.product 74 33),6643405443),((.product 96 0),23377529658),((.product 86 62),19748778786),((.product 62 61),103698534543),((.product 61 61),78297278437),((.product 96 35),879274250),((.product 96 38),13956734),((.product 96 43),5177948360),((.product 54 25),5108164689),((.product 43 35),279134682)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4001,2,200816812054,⟨2,[(69,2),(94,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1989,5,86732751783,⟨2,[(68,2),(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨14640,7,64254482127,⟨2,[(87,1)]⟩,⟨2,[(61,2),(88,1)]⟩⟩,⟨1631,12,103283108650,⟨2,[(50,2),(95,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,239185442609,⟨2,[(85,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨10720,12,117791513119,⟨2,[(88,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨11168,12,144236522528,⟨2,[(90,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨12256,12,43699367139,⟨2,[(95,1)]⟩,⟨5,[(14,1)]⟩⟩],[((.product 97 14),2056957597),((.product 98 25),5138778747),((.product 96 25),28125732768),((.product 61 41),132325730),((.product 61 21),7533174729),((.product 54 47),11110229976),((.five 2253787138),71922),((.five 2247927763),2008570),((.product 95 50),9806487226),((.product 93 61),84114731537),((.product 97 68),51862356361),((.product 93 62),67983704180),((.product 95 62),24061202591),((.product 95 54),27964695004),((.product 99 62),13869944489),((.product 99 69),23568596352),((.product 54 0),86982631278),((.product 96 51),6280485231),((.product 96 62),17956270534),((.product 72 43),1053909907),((.product 72 47),3219666931),((.product 97 71),44276173594),((.product 93 71),10267916848),((.product 91 71),133090839826),((.product 97 74),10284787983),((.product 93 72),20159498373),((.product 97 75),4504361618),((.product 96 71),56494201171),((.product 58 41),49260126575),((.product 58 34),10165881420),((.product 97 58),1136275278),((.product 96 58),110393833981),((.product 93 73),15655136753),((.product 96 73),1515315087),((.product 97 82),56926109069),((.product 61 4),33663292438),((.product 99 82),8049167327),((.product 50 6),104921397593),((.product 72 6),186502775575),((.product 25 8),18409323443),((.product 97 77),36852404721),((.product 93 77),4729983984),((.product 86 8),4504361618),((.product 68 8),490154716923),((.product 77 0),12441728476),((.product 82 8),9960970907),((.product 69 9),93548693083),((.product 58 9),76431403661),((.product 73 9),9008723235),((.product 96 11),18206883071),((.product 96 9),129312264958),((.product 77 71),26399682786),((.product 87 8),80856463123),((.product 95 8),9578765686),((.product 94 8),88592386995),((.product 38 8),20287851223),((.product 47 8),54102190918),((.product 82 82),63901665345),((.product 82 58),235122918320),((.product 82 69),62601110240),((.product 98 4),4504361618),((.product 82 61),54792959210),((.product 82 50),103917525783),((.product 73 61),53912705449),((.product 70 58),53270513598),((.product 58 32),18080888184),((.product 58 25),2799085693),((.product 58 14),6458490769),((.product 75 69),26126012656),((.product 71 69),24230691484),((.product 75 62),17204677271),((.product 72 62),1526488470),((.product 72 61),151975089800),((.product 72 33),4202236009),((.product 72 32),1801744647),((.product 96 96),19748659971),((.product 98 96),2382585072),((.product 96 94),9329491510),((.product 69 69),30019903284),((.product 62 50),69333240029),((.product 61 61),119693365054),((.product 95 93),11784298176),((.product 97 95),14169621060),((.product 97 94),42375176873),((.product 97 92),7504975822),((.product 95 27),1617514889),((.product 96 22),4608507320),((.product 96 47),28808137688),((.product 96 46),1008885394),((.product 95 22),23558901276),((.product 95 47),10943057954),((.product 95 42),1231484505),((.product 61 26),53238077468)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨4001,2,42497812,⟨2,[(69,2),(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1631,7,142913232,⟨2,[(50,2),(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨14624,7,105749941,⟨2,[(87,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨14640,7,122432808,⟨2,[(87,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨607,12,27346573,⟨2,[(50,2),(91,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1631,12,219433695,⟨2,[(50,2),(95,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,150661040,⟨2,[(85,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨11168,12,64732664,⟨2,[(90,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨12192,12,124232235,⟨2,[(94,1)]⟩,⟨2,[(50,2),(91,1)]⟩⟩],[((.product 98 14),24104458),((.product 84 33),4763361),((.product 95 33),7142970),((.product 99 43),9658387),((.product 99 41),10236134),((.product 99 20),7636988),((.product 99 23),1933793),((.product 69 24),5935022),((.product 69 43),5617530),((.product 69 47),38256504),((.product 69 40),13911111),((.product 69 21),1590990),((.product 54 16),10590331),((.product 99 35),5204856),((.product 69 19),7400399),((.product 69 35),4225680),((.product 84 61),47925821),((.product 95 61),49697000),((.product 99 89),23680443),((.product 99 95),1009815),((.product 72 41),13036812),((.product 72 16),2685191),((.product 75 35),5135818),((.product 97 63),3282503),((.product 90 72),16018210),((.product 98 74),25930884),((.product 70 48),9041438),((.product 70 47),16639981),((.product 70 35),22829359),((.product 93 58),44682517),((.product 97 76),52754129),((.product 88 82),43187433),((.product 91 82),5298812),((.product 99 4),25775108),((.product 74 4),6331653),((.product 54 6),145637864),((.product 72 6),102685771),((.product 29 8),8014351),((.product 98 77),50227214),((.product 75 8),47695077),((.product 47 11),22906694),((.product 88 9),52581186),((.product 93 8),33048203),((.product 94 8),81485229),((.product 38 8),28019391),((.product 34 8),36448843),((.product 47 8),16158833),((.product 82 58),59740351),((.product 98 4),66332819),((.product 76 58),58605056),((.product 76 61),45345763),((.product 67 58),23337290),((.product 58 50),7362558),((.product 70 32),7571923),((.product 70 26),2583601),((.product 58 29),3728515),((.product 58 25),2805559),((.product 71 54),1245112),((.product 75 25),3926085),((.product 98 96),7850287),((.product 96 95),13952333),((.product 96 92),4372329),((.product 54 54),2714203),((.product 91 0),14476209),((.product 97 0),19158004),((.product 98 98),3775593),((.product 98 95),56130543),((.product 98 88),12555418),((.product 61 53),40893251),((.product 97 87),43633711),((.product 97 94),8564542),((.product 97 90),41495171),((.product 97 92),16519144),((.product 96 27),1954772),((.product 96 21),1196107),((.product 96 23),6044664),((.product 96 47),30112732),((.product 95 21),14972374),((.product 95 34),6731955),((.product 97 34),3785962),((.product 98 43),17773345),((.product 95 20),23712918),((.product 93 44),348333),((.product 97 28),279136),((.product 54 32),2286899),((.product 50 26),3756341),((.product 69 17),418246),((.product 99 15),1766151),((.product 99 25),10269691),((.product 61 25),14151078),((.product 50 14),6263001)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨4001,2,122527845,⟨2,[(69,2),(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1631,7,15041824,⟨2,[(50,2),(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨95,12,177142833,⟨2,[(50,2),(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨1631,12,249432792,⟨2,[(50,2),(95,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,103671657,⟨2,[(85,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨10720,12,279419994,⟨2,[(88,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨12256,12,52763056,⟨2,[(95,1)]⟩,⟨5,[(14,1)]⟩⟩],[((.product 95 26),34113593),((.product 91 32),3743755),((.product 96 25),7897350),((.product 96 32),5703711),((.product 50 47),19847517),((.product 69 43),12643112),((.product 69 47),15140430),((.five 2246724645),3000),((.product 97 50),757128),((.product 98 94),26341203),((.product 97 68),6235369),((.product 97 66),2422478),((.product 61 0),45642318),((.product 100 62),74710894),((.product 99 93),8004529),((.product 99 95),5973565),((.product 96 62),107645115),((.product 72 43),18813045),((.product 72 34),6476061),((.product 93 71),1438753),((.product 91 71),7136075),((.product 95 71),53134015),((.product 93 74),18422412),((.product 72 0),55513314),((.product 70 43),14155776),((.product 70 47),297137),((.product 70 37),23333511),((.product 70 38),1004807),((.product 70 35),1070585),((.product 92 58),16009058),((.product 94 58),10941069),((.product 58 1),35240503),((.product 95 76),40736464),((.product 98 3),7808699),((.product 84 82),56350493),((.product 100 82),40000000),((.product 98 6),51381343),((.product 54 6),141105771),((.product 69 6),121205601),((.product 32 8),38848643),((.product 77 47),6313555),((.product 98 8),59809357),((.product 82 8),110537354),((.product 14 9),20820689),((.product 70 10),7083109),((.product 32 11),13541401),((.product 96 13),7544302),((.product 78 9),21454114),((.product 61 56),10673416),((.product 94 8),70433268),((.product 97 64),82127707),((.product 83 58),23515135),((.product 82 54),30839266),((.product 98 83),13882119),((.product 98 82),40318827),((.product 82 61),79197581),((.product 98 59),19000882),((.product 68 58),127880814),((.product 98 58),14628427),((.product 70 33),6576264),((.product 70 26),12377723),((.product 58 26),20493579),((.product 70 17),5518005),((.product 70 25),7413665),((.product 74 72),79197581),((.product 98 71),45544918),((.product 96 96),17568154),((.product 99 61),32756827),((.product 95 0),9721972),((.product 91 0),20632951),((.product 93 0),56822867),((.product 62 50),281831395),((.product 98 98),3679492),((.product 98 51),3833200),((.product 95 94),16184559),((.product 97 85),12601835),((.product 97 97),3587367),((.product 95 38),1291720),((.product 96 21),4363035),((.product 96 22),8915749),((.product 96 37),6358584),((.product 96 40),6243357),((.product 96 47),18664227),((.product 95 22),9462708),((.product 95 37),7739646),((.product 97 37),8624915),((.product 97 48),151112),((.product 99 33),2955192),((.product 69 33),7558382),((.product 98 26),23512468),((.product 61 25),18576301)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨4001,2,138708969,⟨2,[(69,2),(95,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1631,7,184368347,⟨2,[(50,2),(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨1631,11,18134238,⟨2,[(50,2),(95,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨95,12,171407951,⟨2,[(50,2),(95,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨607,12,29510419,⟨2,[(50,2),(95,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1119,12,100713574,⟨2,[(50,2),(95,1)]⟩,⟨2,[(90,1)]⟩⟩,⟨10656,12,343590591,⟨2,[(85,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨11168,12,13565911,⟨2,[(90,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩],[((.product 97 32),14678264),((.product 91 26),887497),((.product 61 37),10186025),((.product 100 41),3967583),((.product 100 34),5389933),((.product 100 22),12190781),((.product 54 47),11673114),((.product 100 39),1854946),((.product 100 38),6247442),((.product 100 27),4056389),((.product 95 50),3422964),((.product 97 61),9059600),((.product 100 0),14738258),((.product 69 0),54050131),((.product 100 96),24778229),((.product 99 88),21183409),((.product 96 62),9774584),((.product 72 47),2788767),((.product 72 40),1903141),((.product 97 71),18348016),((.product 97 74),18965483),((.product 94 72),42929153),((.product 72 0),85865158),((.product 70 41),2272127),((.product 70 23),801277),((.product 70 37),5878044),((.product 58 21),18202528),((.product 58 16),21631368),((.product 70 16),12891798),((.product 94 58),4507401),((.product 87 58),40739327),((.product 87 70),41814154),((.product 99 2),846015),((.product 96 82),67143534),((.product 73 4),10383982),((.product 98 6),16965165),((.product 54 6),163416035),((.product 97 77),34795709),((.product 68 8),114329286),((.product 98 9),42972212),((.product 69 9),71383229),((.product 14 10),1062294),((.product 100 10),51634836),((.product 99 10),39099483),((.product 57 10),25421704),((.product 82 10),68008184),((.product 100 12),17474257),((.product 72 13),8769813),((.product 95 13),8808506),((.product 82 77),38872527),((.product 77 73),35846400),((.product 94 8),32768438),((.product 38 8),28974951),((.product 96 6),47202994),((.product 84 6),32076712),((.product 97 64),30581315),((.product 82 75),13184694),((.product 99 82),19192650),((.product 82 69),57545912),((.product 98 82),69995930),((.product 95 4),35407847),((.product 99 76),13680697),((.product 76 61),6595772),((.product 70 30),8478268),((.product 70 32),2956558),((.product 70 26),1821912),((.product 70 17),2674054),((.product 58 25),5578436),((.product 99 75),8998988),((.product 72 68),25645608),((.product 99 98),4599294),((.product 98 62),32760741),((.product 98 61),45619143),((.product 97 87),44446416),((.product 95 94),35865131),((.product 97 93),15504836),((.product 97 94),18275314),((.product 95 35),8806071),((.product 96 21),10882302),((.product 96 47),16119235),((.product 95 22),621689),((.product 95 40),13017384),((.product 84 47),20556421),((.product 84 43),2603957),((.product 69 33),6275545),((.product 100 26),3163502),((.product 98 26),6786979),((.product 50 26),4163903),((.product 100 25),166461),((.product 50 14),20072404)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨4001,2,151885958312,⟨2,[(69,2),(94,1)]⟩,⟨2,[(96,1)]⟩⟩,⟨1925,5,89196021818,⟨20,[(26,2),(68,10),(77,10),(94,5)]⟩,⟨2,[(96,1)]⟩⟩,⟨1631,7,115060328804,⟨2,[(50,2),(95,1)]⟩,⟨2,[(87,1)]⟩⟩,⟨95,12,147961662558,⟨2,[(50,2),(84,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨607,12,40511111863,⟨2,[(50,2),(95,1)]⟩,⟨2,[(92,1)]⟩⟩,⟨1567,12,33008623533,⟨30,[(14,6),(25,2),(47,2),(62,10),(71,10),(94,5),(95,10)]⟩,⟨2,[(88,1)]⟩⟩,⟨1631,12,44195441604,⟨2,[(50,2),(95,1)]⟩,⟨2,[(85,1)]⟩⟩,⟨10656,12,242366470152,⟨2,[(85,1)]⟩,⟨2,[(50,2),(95,1)]⟩⟩,⟨11232,12,135814381367,⟨2,[(91,1)]⟩,⟨30,[(14,6),(25,2),(47,2),(62,10),(71,10),(94,5),(95,10)]⟩⟩],[((.product 22 14),47507490),((.product 96 25),917187592),((.product 96 32),4890732590),((.product 99 29),527344126),((.product 99 26),7892096489),((.product 61 47),18731554277),((.product 98 46),219476078),((.product 98 37),6857388718),((.product 69 43),29581820483),((.product 69 40),2960449390),((.product 61 39),9849042299),((.product 69 39),10648447347),((.five 2246724645),104157),((.five 2026520692),2395843),((.product 97 51),10586399082),((.product 98 94),23927250174),((.product 84 68),29206422529),((.product 88 62),32277565543),((.product 94 54),24837578097),((.product 98 0),32632703988),((.product 54 0),70556922201),((.product 69 0),1912745885),((.product 99 61),38668710955),((.product 75 43),26558733292),((.product 72 35),14052492912),((.product 91 71),19593777477),((.product 50 1),20158793768),((.product 69 1),55359231441),((.product 70 47),6094660162),((.product 58 40),4078186498),((.product 94 58),56433852355),((.product 70 0),79711594086),((.product 96 57),63953456242),((.product 26 4),25701738979),((.product 88 82),93639439834),((.product 99 83),19620864584),((.product 50 6),31174526468),((.product 54 6),16803996725),((.product 80 58),22164630553),((.product 32 8),39011094882),((.product 98 8),48466409196),((.product 32 9),7457092526),((.product 98 9),11355799580),((.product 33 10),8661523678),((.product 50 13),31005934284),((.product 47 10),8886431903),((.product 99 9),51395786295),((.product 99 8),84212551322),((.product 90 8),12065439484),((.product 40 8),5503889874),((.product 47 8),19916109371),((.product 43 8),21095655613),((.product 96 6),45538065626),((.product 82 73),36297006965),((.product 82 54),19715626634),((.product 98 82),49790900170),((.product 76 58),53607038439),((.product 73 57),43655485544),((.product 58 52),26945571547),((.product 57 50),11592653385),((.product 74 72),26681404424),((.product 98 71),30687694957),((.product 75 32),9388773796),((.product 96 96),21237371340),((.product 96 95),2870412836),((.product 98 69),15538955212),((.product 91 0),42799393262),((.product 62 50),85202712592),((.product 98 61),27083451716),((.product 95 93),14642134180),((.product 95 94),23773291342),((.product 97 91),20245306047),((.product 97 94),44618377172),((.product 99 36),2491840164),((.product 96 38),4295742713),((.product 96 19),62909132),((.product 91 35),4316900132),((.product 93 27),1301181005),((.product 95 38),15110539229),((.product 97 38),12967047926),((.product 99 47),529198357),((.product 99 41),5096150214),((.product 96 43),13810637962),((.product 93 21),582254536),((.product 95 34),7306303335),((.product 97 34),521459200),((.product 97 23),710637701),((.product 97 47),949513532),((.product 97 48),7609191577),((.product 95 43),15659658813),((.product 97 45),521459199),((.product 98 29),84670506),((.product 61 18),19462303611),((.product 61 25),24590208416)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 3679 (.normal d0) (.cut 220 (.cut 124 (.normal d1) (.normal d2)) (.cut 681 (.cut 124 (.normal d3) (.normal d4)) (.normal d5))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 3679))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 63 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 63 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=(((base.push (flip (cutRow 3679))).push (cutRow 220)).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 63 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 63 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 3679))).push (cutRow 220)).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 52 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 52 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 3679))).push (flip (cutRow 220))).push (cutRow 681)).push (cutRow 124))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=((((base.push (flip (cutRow 3679))).push (flip (cutRow 220))).push (cutRow 681)).push (flip (cutRow 124)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 52 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 52 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=(((base.push (flip (cutRow 3679))).push (flip (cutRow 220))).push (flip (cutRow 681)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 62 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 62 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p3,p4⟩),p5⟩)⟩)⟩)
end H14Root10400.C058

namespace H14Root10400.C059
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(-1,16383,2,4127),(-1,16383,2,14426),(1,16383,-2,14642)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨4186,2,132702112,⟨2,[(79,2),(100,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨11937,2,4806992,⟨2,[(98,1)]⟩,⟨2,[(79,2),(100,1)]⟩⟩,⟨12193,2,135615441,⟨2,[(98,1)]⟩,⟨2,[(79,2),(100,1)]⟩⟩,⟨1989,3,26656956,⟨2,[(58,2),(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨4037,3,172760379,⟨2,[(70,2),(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14642,3,11653314,⟨2,[(97,1)]⟩,⟨2,[(70,2),(98,1)]⟩⟩,⟨14704,7,397086672,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨3781,13,118718135,⟨2,[(70,2),(98,1)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 43 25),1421704),((.product 41 25),12573926),((.product 34 25),1345958),((.product 95 25),36489439),((.product 61 43),39329934),((.product 96 43),24297160),((.product 61 38),11828114),((.product 61 35),26190823),((.five 5602888828),841),((.product 95 62),129133285),((.product 99 61),20320466),((.product 84 71),81354698),((.product 87 71),6919155),((.product 97 71),16824472),((.product 99 74),29570284),((.product 58 44),11158048),((.product 32 4),8681719),((.product 82 0),33648944),((.product 99 82),29570284),((.product 71 4),107210488),((.product 79 57),11653314),((.product 61 6),5826657),((.product 100 6),122505462),((.product 77 47),3029862),((.product 94 77),138892935),((.product 50 8),191697014),((.product 77 0),67297888),((.product 74 8),77785870),((.product 82 8),315950473),((.product 50 11),118718135),((.product 98 11),33648944),((.product 38 10),6030590),((.product 43 10),9788784),((.product 38 9),6030590),((.product 44 9),14595776),((.product 77 77),172760379),((.product 82 77),201019665),((.product 77 74),162126730),((.product 94 8),49235251),((.product 97 6),60524399),((.product 79 0),72978878),((.product 82 82),59140568),((.product 44 4),11828114),((.product 71 52),33648944),((.product 70 62),129351784),((.product 98 62),1675164),((.product 100 62),46176256),((.product 95 35),15265841),((.product 88 35),20670066),((.product 95 47),1529497),((.product 95 41),13197378),((.product 91 43),7982520),((.product 88 43),44894392),((.product 84 43),5491624),((.product 95 45),7356154),((.product 96 26),2257830),((.product 96 25),3015295),((.product 61 32),36649672),((.product 50 26),8681719),((.product 61 25),55761107),((.product 43 34),3152221),((.product 25 14),2365623)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨4410,0,26341463,⟨2,[(99,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨4186,2,175843177,⟨2,[(71,2),(91,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4442,2,89522677,⟨2,[(71,2),(91,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨11425,2,131137295,⟨2,[(98,1)]⟩,⟨2,[(71,2),(91,1)]⟩⟩,⟨12193,2,38618803,⟨2,[(98,1)]⟩,⟨2,[(71,2),(91,1)]⟩⟩,⟨1989,3,79928814,⟨4,[(62,2),(68,2),(91,1),(93,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨4037,3,89827283,⟨2,[(68,2),(95,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14642,3,55609756,⟨2,[(97,1)]⟩,⟨6,[(62,2),(68,2),(78,2),(91,1),(93,1),(96,1)]⟩⟩,⟨14704,7,195121951,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨12256,12,118048780,⟨2,[(95,1)]⟩,⟨5,[(14,1)]⟩⟩],[((.product 93 25),215511),((.product 95 25),6614441),((.product 91 26),800404),((.product 95 26),31195902),((.product 97 25),1058398),((.product 61 43),48338600),((.product 61 41),37315881),((.product 50 47),26685749),((.product 61 47),12071239),((.product 86 43),868534),((.product 96 43),20970008),((.product 96 41),127451),((.product 61 38),14081763),((.product 61 27),4897698),((.five 5602888828),268),((.product 93 62),5872124),((.product 98 95),29512195),((.product 99 98),14390244),((.product 75 43),8435584),((.product 72 38),1754551),((.product 93 71),29776927),((.product 95 71),65426142),((.product 14 4),18147888),((.product 32 4),7743552),((.product 87 82),40000000),((.product 99 82),14783595),((.product 98 4),64728600),((.product 79 57),51707317),((.product 79 76),30243902),((.product 82 78),28292683),((.product 77 47),19795571),((.product 68 8),132776176),((.product 98 8),8663777),((.product 57 8),17327555),((.product 98 11),66093145),((.product 100 11),45853659),((.product 43 11),19384750),((.product 100 9),54817211),((.product 88 9),51647029),((.product 19 9),317018),((.product 21 9),317018),((.product 46 9),748041),((.product 77 77),89827283),((.product 77 74),38717762),((.product 47 8),59545808),((.product 99 80),45216405),((.product 101 79),3414634),((.product 100 4),64728600),((.product 35 4),9285902),((.product 37 4),11877795),((.product 76 74),3902439),((.product 71 58),57560976),((.product 70 62),53658537),((.product 75 74),86836999),((.product 72 62),66911486),((.product 75 26),4959166),((.product 72 25),4362894),((.product 98 96),13414634),((.product 101 91),27804878),((.product 100 95),29512195),((.product 86 61),29654433),((.product 91 38),374020),((.product 97 47),9170732),((.product 97 43),24999897),((.product 95 47),2724951),((.product 84 47),2543341),((.product 93 41),12739709),((.product 91 43),9809187),((.product 88 43),20406681),((.product 96 25),960837),((.product 50 26),38756988),((.product 61 25),17090233),((.product 50 25),27931675)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨4410,0,45294103,⟨2,[(99,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨4186,2,124412317,⟨2,[(71,2),(101,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4442,2,178903520,⟨2,[(71,2),(101,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨12193,2,41209865,⟨2,[(98,1)]⟩,⟨2,[(71,2),(101,1)]⟩⟩,⟨4037,3,122558482,⟨2,[(70,2),(98,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14642,3,80505312,⟨2,[(97,1)]⟩,⟨30,[(18,2),(62,10),(70,10),(77,10),(100,5),(101,5)]⟩⟩,⟨14704,7,246882939,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨3781,13,160233463,⟨2,[(70,2),(98,1)]⟩,⟨2,[(99,1)]⟩⟩],[((.product 43 25),18546754),((.product 43 26),3038941),((.product 91 26),6517915),((.product 95 26),14883908),((.product 97 25),10576503),((.product 97 26),1129191),((.product 61 41),9900699),((.product 62 34),7002104),((.product 96 43),6895339),((.product 101 43),20905925),((.product 101 47),3016863),((.product 101 37),2117548),((.product 62 39),637580),((.five 5324061640),657),((.five 5225232265),941),((.five 2246723385),850),((.product 94 61),66196031),((.product 95 61),53177003),((.product 100 61),14454369),((.product 101 100),10302466),((.product 99 98),10302466),((.product 99 71),25450647),((.product 99 74),45140543),((.product 101 1),31412428),((.product 100 52),20604933),((.product 100 73),26990700),((.product 50 4),201235453),((.product 99 82),66247541),((.product 71 4),83368679),((.product 74 4),201235452),((.product 101 6),91520866),((.product 80 71),15523804),((.product 77 41),24511696),((.product 77 47),29787692),((.product 77 38),10412106),((.product 77 35),6726541),((.product 99 77),19010982),((.product 98 8),142192436),((.product 52 8),211530051),((.product 82 8),271138155),((.product 101 9),20604933),((.product 82 9),21194989),((.product 82 10),51363624),((.product 50 11),122580985),((.product 74 11),70520455),((.product 43 10),25708338),((.product 82 77),23146021),((.product 100 8),45696505),((.product 94 8),23714454),((.product 82 82),35558193),((.product 100 4),41504474),((.product 95 4),13555699),((.product 101 76),20899541),((.product 71 57),20034389),((.product 72 62),91285216),((.product 100 1),15304074),((.product 101 62),32589577),((.product 96 68),19010982),((.product 98 61),50143619),((.product 96 50),1593950),((.product 95 38),3361343),((.product 91 38),4179908),((.product 97 47),10576503),((.product 97 43),4778924),((.product 95 41),32524243),((.product 91 43),2488343),((.product 95 45),15899284),((.product 96 25),10883758),((.product 61 26),28849277),((.product 61 14),40247090),((.product 43 36),10328557),((.product 43 34),4382408),((.product 43 43),7741575),((.product 25 25),403572)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨4186,2,23998823800,⟨2,[(71,2),(93,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4442,2,18604977000,⟨2,[(71,2),(93,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4954,2,7074120300,⟨2,[(71,2),(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨11425,2,341075400,⟨2,[(98,1)]⟩,⟨2,[(71,2),(95,1)]⟩⟩,⟨12193,2,10501621800,⟨2,[(98,1)]⟩,⟨2,[(71,2),(93,1)]⟩⟩,⟨1989,3,3240693000,⟨30,[(41,2),(62,10),(69,10),(70,10),(77,10),(95,5),(99,5)]⟩,⟨2,[(97,1)]⟩⟩,⟨14642,3,8287130000,⟨2,[(97,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨14704,7,13765910600,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩],[((.product 43 14),1436530328),((.product 43 25),2102792074),((.product 22 17),79348),((.product 43 26),798422184),((.product 36 26),107929208),((.product 94 25),211693180),((.product 97 25),774466720),((.product 99 42),573580090),((.product 99 45),512923560),((.product 99 43),1206920675),((.product 99 34),174834170),((.product 99 22),129801240),((.product 99 16),9987890),((.product 95 62),2288360250),((.product 61 0),3808929900),((.product 96 88),5471842725),((.product 96 95),5017121150),((.product 99 93),2659703100),((.product 99 95),794523425),((.product 71 34),831423120),((.product 70 43),1541805920),((.product 70 40),727616140),((.product 70 38),972112300),((.product 58 35),471476080),((.product 97 82),3872333600),((.product 98 4),6463242950),((.product 74 4),4507865100),((.product 70 4),4622657000),((.product 73 4),7644788300),((.product 96 79),158739800),((.product 72 6),8484091300),((.product 75 6),14276551300),((.product 77 40),727616140),((.product 68 8),27590930000),((.product 77 0),290724800),((.product 96 8),4398788050),((.product 71 8),16446922700),((.product 56 4),840266300),((.product 82 8),35749642600),((.product 49 9),67018920),((.product 71 9),1244918000),((.product 76 9),5146315900),((.product 77 9),806616800),((.product 96 10),2138227500),((.product 74 10),6361490700),((.product 76 10),4649049300),((.product 96 11),232770700),((.product 47 10),1868380560),((.product 48 9),1769720720),((.product 77 74),7466197600),((.product 99 56),6802786200),((.product 95 8),12135853750),((.product 80 0),174816600),((.product 95 6),11477550350),((.product 64 4),4540727700),((.product 82 50),13134618850),((.product 99 67),4325576700),((.product 69 58),465541400),((.product 62 58),3317614400),((.product 58 50),1983700),((.product 75 74),7644788300),((.product 96 72),4093625550),((.product 74 54),367646200),((.product 95 1),156274100),((.product 63 61),3891727700),((.product 74 50),12152653400),((.product 97 0),1570407050),((.product 96 50),16001287275),((.product 91 0),3359527050),((.product 97 43),369360350),((.product 95 40),797458180),((.product 88 47),1839544050),((.product 95 45),1084269720),((.product 99 25),1613580130),((.product 96 25),681919820),((.product 99 14),1952807705),((.product 36 22),19890664),((.product 44 35),12699184),((.product 41 38),80680836),((.product 43 39),963582740),((.product 23 22),79348),((.product 44 22),404100),((.product 43 41),422102808),((.product 25 25),214652712),((.product 25 14),705699358)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14704,7,317538461538,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨12192,0,539692307692,⟨2,[(94,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨12256,0,65230769231,⟨2,[(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4126,0,77538461538,⟨2,[(98,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 14),707692308),((.product 43 25),10931906355),((.product 95 25),879598662),((.product 95 26),39002006689),((.product 50 47),11476923077),((.five 5602888828),4461538),((.product 92 61),3836120401),((.product 90 61),30919732441),((.product 84 61),76765886288),((.product 61 0),5525083612),((.product 98 71),28000000000),((.product 61 2),5525083612),((.product 82 35),31494314381),((.product 50 4),5538461538),((.product 84 82),47394648830),((.product 93 83),8474916388),((.product 68 4),72000000000),((.product 74 4),3204013378),((.product 61 60),54167224080),((.product 96 6),10769230769),((.product 80 74),2334448161),((.product 14 8),11200000000),((.product 25 8),33290969900),((.product 32 8),122385284281),((.product 94 77),155377926422),((.product 68 8),254535117057),((.product 71 8),449846153846),((.product 77 4),16000000000),((.product 77 6),188936454849),((.product 79 9),48280936455),((.product 77 74),53665551839),((.product 77 62),59692307692),((.product 95 8),249056856188),((.product 38 8),7507692308),((.product 47 8),7769899666),((.product 95 5),146903010034),((.product 83 82),33899665552),((.product 82 52),16949832776),((.product 82 72),16949832776),((.product 83 71),56000000000),((.product 82 54),16949832776),((.product 82 26),43161204013),((.product 71 71),3692307692),((.product 71 69),56000000000),((.product 74 62),63384615385),((.product 63 61),124321070234),((.product 68 62),59692307692),((.product 95 35),17894314381),((.product 95 47),10278929766),((.product 95 42),21662876254),((.product 95 46),7753846154),((.product 50 26),41476923077),((.product 47 47),5566555184),((.product 25 14),3101538462)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 12193 (.cut 4410 (.cut 4411 (.normal d0) (.cut 4638 (.normal d1) (.normal d2))) (.normal d3)) (.normal d4))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(((base.push (cutRow 12193)).push (cutRow 4410)).push (cutRow 4411))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((((base.push (cutRow 12193)).push (cutRow 4410)).push (flip (cutRow 4411))).push (cutRow 4638))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 52 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 52 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=((((base.push (cutRow 12193)).push (cutRow 4410)).push (flip (cutRow 4411))).push (flip (cutRow 4638)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((base.push (cutRow 12193)).push (flip (cutRow 4410)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 60 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 60 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(base.push (flip (cutRow 12193)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,p2⟩)⟩),p3⟩),p4⟩)
end H14Root10400.C059

namespace H14Root10400.C060
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416),(-1,16383,2,5919),(1,16383,-2,10656),(1,16383,-2,2103),(1,16383,-2,14704),(-1,16383,2,5663),(-1,16383,2,4671),(-1,16383,2,5215),(-1,16383,2,5151),(-1,16383,2,4703),(-1,16383,2,4639),(-1,16383,2,4191),(-1,16383,2,4127),(-1,16383,2,14426),(-1,16383,2,14642)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d0:H14Detailed.Data:=⟨[⟨14704,7,323479283,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10976,0,2987560,⟨2,[(91,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨12256,0,58752081,⟨2,[(95,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨11936,0,299040063,⟨2,[(94,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨11168,0,254001371,⟨2,[(90,1)]⟩,⟨2,[(98,1)]⟩⟩,⟨4126,0,61739641,⟨2,[(98,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 25),437261),((.product 48 25),712900),((.product 43 32),1287100),((.product 95 25),26337056),((.product 95 26),21576550),((.product 50 44),4554805),((.product 50 48),19700264),((.product 61 34),20740523),((.product 61 35),43455774),((.five 5602888828),5000),((.product 95 61),12371437),((.product 87 62),14582721),((.product 98 62),18116368),((.product 82 47),5395239),((.product 82 39),1845431),((.product 82 35),5833088),((.product 61 4),84410814),((.product 62 4),21848369),((.product 68 4),61739641),((.product 82 1),19952983),((.product 79 69),28210403),((.product 82 64),47487511),((.product 96 6),7390538),((.product 80 62),10725830),((.product 32 8),10725830),((.product 94 77),100000000),((.product 68 8),197384661),((.product 82 8),131531002),((.product 77 10),254001371),((.product 95 11),175026937),((.product 91 11),1493780),((.product 79 9),30541679),((.product 77 74),61739641),((.product 77 61),196679401),((.product 80 6),78724655),((.product 94 80),30869821),((.product 84 6),94103242),((.product 79 78),28210403),((.product 95 79),90013713),((.product 88 79),39646390),((.product 93 5),149520031),((.product 83 82),44357919),((.product 83 58),28210403),((.product 83 71),38936233),((.product 86 82),5362915),((.product 82 18),5642081),((.product 71 70),36232736),((.product 72 71),25506906),((.product 97 71),12753453),((.product 71 69),36232736),((.product 71 50),38260359),((.product 96 62),7390538),((.product 96 61),14994123),((.product 62 54),36232736),((.product 95 35),7449309),((.product 68 26),4290332),((.product 61 33),20740523),((.product 50 26),38862768),((.product 47 43),1084925),((.product 47 44),368498),((.product 25 25),6993241),((.product 25 14),7376433)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d1:H14Detailed.Data:=⟨[⟨14640,1,200000000,⟨2,[(87,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14704,7,200000000,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11232,0,344117647,⟨2,[(91,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨12256,0,7352941,⟨2,[(95,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨10976,0,48529412,⟨2,[(91,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨10913,6,100000000,⟨2,[(98,1)]⟩,⟨2,[(99,1)]⟩⟩,⟨4126,0,100000000,⟨2,[(99,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 14),4000000),((.product 43 25),22176471),((.product 47 14),1529412),((.product 47 25),1235294),((.product 91 25),3088235),((.product 95 26),21470588),((.product 50 48),12352941),((.product 61 16),12352941),((.product 61 36),12352941),((.product 61 27),20000000),((.five 5602888828),2500),((.product 92 61),38235294),((.product 84 61),34558824),((.product 87 61),34558824),((.product 91 62),8088235),((.product 99 72),39705882),((.product 99 58),735294),((.product 99 70),49264706),((.product 82 44),26176471),((.product 90 82),8088235),((.product 94 82),57352941),((.product 61 4),61764706),((.product 68 4),100000000),((.product 97 6),200000000),((.product 72 6),138235294),((.product 75 6),182352941),((.product 26 8),12941176),((.product 68 8),583823529),((.product 99 77),99264706),((.product 71 8),467647059),((.product 70 8),19117647),((.product 77 4),38235294),((.product 98 10),18382353),((.product 79 9),367647059),((.product 99 9),30882353),((.product 95 8),292647059),((.product 48 8),3235294),((.product 78 4),61764706),((.product 87 5),34558824),((.product 91 78),197794118),((.product 84 79),66176471),((.product 93 5),34558824),((.product 82 82),200000000),((.product 99 4),58823529),((.product 95 4),42647059),((.product 98 75),89705882),((.product 98 96),25000000),((.product 98 97),25000000),((.product 98 50),30882353),((.product 91 35),1617647),((.product 95 38),1470588),((.product 95 41),10441176),((.product 95 43),23970588),((.product 91 44),3382353),((.product 50 26),40000000),((.product 50 25),20000000),((.product 47 43),32000000),((.product 43 43),19058824)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d2:H14Detailed.Data:=⟨[⟨14640,1,142105263,⟨2,[(87,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14704,7,263157895,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨3781,13,63157895,⟨2,[(68,2),(95,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨11744,2,283916160,⟨2,[(93,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨11488,2,5851890,⟨2,[(93,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨12000,2,220758265,⟨2,[(95,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨4155,2,21052632,⟨2,[(100,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 14),8760419),((.product 43 25),22781242),((.product 47 25),2997002),((.product 36 25),364851),((.product 95 25),13786285),((.product 25 0),349696),((.product 93 26),292595),((.product 95 26),18121644),((.product 50 41),12631579),((.product 50 48),4210526),((.product 61 21),585189),((.product 61 38),2369102),((.product 61 27),37209518),((.product 50 35),14600698),((.product 100 35),2280111),((.five 2026489427),3026),((.product 84 71),10526316),((.product 71 0),31578947),((.product 82 35),12616861),((.product 93 82),1462973),((.product 95 82),80081905),((.product 78 61),77436698),((.product 97 79),10526316),((.product 100 6),222365695),((.product 96 6),11844831),((.product 99 6),48681485),((.product 72 6),100000000),((.product 70 6),180172531),((.product 80 61),12711576),((.product 92 77),111138897),((.product 50 8),196098286),((.product 62 8),63305078),((.product 68 8),336253373),((.product 71 8),299558451),((.product 74 9),21052632),((.product 74 10),21052632),((.product 78 9),67490256),((.product 77 74),63157895),((.product 95 8),79563357),((.product 94 8),170357600),((.product 87 6),19807708),((.product 22 6),39752787),((.product 79 79),21052632),((.product 88 79),60526316),((.product 83 82),131578947),((.product 82 50),73003489),((.product 82 26),12616861),((.product 61 52),33420780),((.product 100 71),4388918),((.product 96 62),15789474),((.product 96 61),10892911),((.product 68 61),153306168),((.product 95 35),14963749),((.product 93 35),3450489),((.product 44 0),4210526),((.product 95 41),37245905),((.product 94 45),2105263),((.product 95 42),2105263),((.product 96 25),1896072),((.product 97 25),1086974),((.product 50 26),18811224),((.product 61 15),7619041),((.product 61 14),9419445),((.product 43 36),69939),((.product 47 47),1681267),((.product 47 43),18346889),((.product 26 25),153616)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d3:H14Detailed.Data:=⟨[⟨14640,1,216573790,⟨2,[(87,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14704,7,188841488,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨4037,13,95025997,⟨2,[(68,2),(95,1)]⟩,⟨2,[(101,1)]⟩⟩,⟨11744,2,27969604,⟨2,[(93,1)]⟩,⟨2,[(101,1)]⟩⟩,⟨12256,2,233158246,⟨2,[(95,1)]⟩,⟨2,[(101,1)]⟩⟩,⟨4667,8,27969604,⟨2,[(101,1)]⟩,⟨2,[(100,1)]⟩⟩,⟨4123,2,210461272,⟨2,[(101,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 25),2179696),((.product 47 25),5242114),((.product 34 25),462072),((.product 100 14),14573990),((.product 93 26),1155179),((.product 61 44),380683),((.product 61 20),512332),((.product 61 22),11057526),((.product 96 43),4260099),((.product 99 41),3354719),((.product 101 35),11901880),((.five 2026489427),4264),((.product 92 61),7056726),((.product 94 61),99092288),((.product 100 50),9808109),((.product 93 62),21079856),((.product 95 62),13161578),((.product 99 85),28751000),((.product 99 95),30361119),((.product 100 99),2342021),((.product 32 4),2843954),((.product 82 44),4646847),((.product 82 48),30706306),((.product 50 4),175250467),((.product 100 83),28068258),((.product 68 4),18680676),((.product 74 4),166362818),((.product 101 79),32676310),((.product 97 79),13984802),((.product 97 6),25041828),((.product 96 6),31894414),((.product 99 6),98581023),((.product 75 6),192685975),((.product 58 6),15607586),((.product 80 68),2310359),((.product 80 74),8887648),((.product 94 77),49823357),((.product 68 8),494347920),((.product 74 8),41830423),((.product 71 9),8094921),((.product 74 10),8094921),((.product 95 11),170563925),((.product 79 9),225063325),((.product 100 9),4684042),((.product 77 77),51401147),((.product 77 74),69948007),((.product 77 68),49090788),((.product 95 8),3052926),((.product 77 50),43624850),((.product 80 79),13879983),((.product 95 80),1155179),((.product 100 79),4608052),((.product 93 78),4047460),((.product 98 82),11084522),((.product 99 82),6901580),((.product 95 4),118060259),((.product 44 4),6043694),((.product 70 62),53711505),((.product 71 71),46001866),((.product 99 74),5022080),((.product 96 62),5820557),((.product 99 50),41056109),((.product 101 68),1907496),((.product 62 50),26323157),((.product 101 61),16440808),((.product 100 95),42785295),((.product 100 38),14922727),((.product 100 34),3733769),((.product 99 32),4742718),((.product 99 25),2339921),((.product 101 32),1964271),((.product 61 18),20321557),((.product 61 32),6876683),((.product 61 14),33272564),((.product 47 43),7489148),((.product 43 43),10104906)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d4:H14Detailed.Data:=⟨[⟨14704,7,28493894166,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨11168,0,158887381276,⟨2,[(90,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨11232,0,213704206241,⟨2,[(91,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨12256,0,94029850746,⟨2,[(95,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨10913,8,197829036635,⟨2,[(98,1)]⟩,⟨2,[(102,1)]⟩⟩,⟨4190,0,132700135681,⟨2,[(102,1)]⟩,⟨2,[(94,1)]⟩⟩,⟨5214,8,174355495251,⟨2,[(102,1)]⟩,⟨2,[(98,1)]⟩⟩],[((.product 47 25),10621981004),((.product 95 26),25006784260),((.product 50 43),9978968792),((.product 61 41),2593622796),((.product 61 37),8501356852),((.product 61 22),2269335142),((.product 68 43),25827679781),((.product 68 47),14443690638),((.product 99 47),33853459973),((.product 61 39),8501356852),((.product 68 39),1),((.product 68 38),17503392129),((.product 68 35),14443690638),((.product 99 38),11078697422),((.five 5322888515),6492537),((.five 5602888828),2937585),((.product 85 61),62025101764),((.product 91 61),42593283582),((.product 95 61),64994911805),((.product 99 95),120759837177),((.product 102 61),43093622795),((.product 101 99),20624151967),((.product 102 68),206275440978),((.product 102 97),1),((.product 102 99),2985074627),((.product 91 71),40162822252),((.product 92 74),42876526459),((.product 102 71),93147896879),((.product 82 37),34620759836),((.product 82 36),28141112619),((.product 82 38),1350746269),((.product 82 35),7685888738),((.product 50 4),45183175043),((.product 88 82),88142808684),((.product 71 4),140705563094),((.product 82 3),32398236100),((.product 61 6),20773405699),((.product 69 6),307055630937),((.product 96 6),57191316146),((.product 75 6),307055630936),((.product 91 77),285210312076),((.product 74 9),88602442334),((.product 101 10),99321573946),((.product 101 9),146336499324),((.product 77 74),87516960651),((.product 77 62),45183175034),((.product 95 8),13975576662),((.product 101 7),92944369064),((.product 102 79),5970149256),((.product 95 81),47014925375),((.product 82 54),45183175033),((.product 95 4),63636363636),((.product 82 14),16547489825),((.product 82 49),16858208955),((.product 74 74),45183175034),((.product 99 74),229816824966),((.product 74 62),2849389417),((.product 99 99),49559023067),((.product 99 69),134192672993),((.product 102 91),49457259159),((.product 98 50),19063772049),((.product 99 50),91791044776),((.product 96 61),29097693351),((.product 68 62),117401628224),((.product 100 95),39586160109),((.product 95 47),2724219810),((.product 95 43),25498303935),((.product 95 44),4029850746),((.product 99 32),53982360923),((.product 61 33),17037313433),((.product 50 26),33270013569),((.product 50 25),32734735414),((.product 47 43),20894436906),((.product 25 25),3300407056)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d5:H14Detailed.Data:=⟨[⟨14640,1,290943963,⟨2,[(87,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14704,7,65035308,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10977,8,211956438,⟨2,[(99,1)]⟩,⟨2,[(103,1)]⟩⟩,⟨11232,0,242473054,⟨2,[(91,1)]⟩,⟨2,[(103,1)]⟩⟩,⟨4126,0,189591237,⟨2,[(103,1)]⟩,⟨2,[(95,1)]⟩⟩],[((.product 43 25),3310966),((.product 39 25),187676),((.product 61 41),452494),((.product 86 43),2781748),((.product 86 47),695437),((.product 99 47),6558677),((.product 99 38),32233996),((.five 5602888828),833),((.five 2026489427),4657),((.product 85 61),135563970),((.product 94 61),1131236),((.product 88 61),6133116),((.product 87 61),45038200),((.product 100 61),10392661),((.product 101 86),8034481),((.product 103 50),126302545),((.product 99 93),51365874),((.product 99 95),126032467),((.product 98 95),3477185),((.product 101 99),1356029),((.product 103 68),73360986),((.product 75 47),1390874),((.product 84 74),74837133),((.product 87 74),17696014),((.product 101 74),54873334),((.product 103 75),65329486),((.product 101 57),2160223),((.product 103 70),3246471),((.product 82 44),24793957),((.product 82 47),42550894),((.product 82 38),13851602),((.product 50 4),4524944),((.product 95 82),4529152),((.product 95 83),45533395),((.product 71 4),187969337),((.product 74 4),4524944),((.product 97 79),13908738),((.product 99 79),48862911),((.product 79 70),6954369),((.product 95 77),22161135),((.product 70 8),205463496),((.product 62 9),6954369),((.product 77 10),454429492),((.product 95 11),202791139),((.product 101 10),198449655),((.product 79 9),6954369),((.product 101 9),47413358),((.product 102 77),6954369),((.product 101 80),8991495),((.product 95 81),2262472),((.product 99 82),193418862),((.product 83 61),51835379),((.product 83 50),95591734),((.product 82 50),9058303),((.product 76 71),29106981),((.product 71 58),70736638),((.product 70 62),6954369),((.product 62 58),52827119),((.product 75 71),54670725),((.product 72 71),16162472),((.product 74 71),8910985),((.product 102 75),94795619),((.product 102 72),39421182),((.product 72 62),13908738),((.product 99 99),10127559),((.product 102 97),27489288),((.product 96 62),9204003),((.product 99 61),18164615),((.product 96 61),50471811),((.product 101 0),66959505),((.product 101 101),8034481),((.product 101 93),108997901),((.product 86 61),4608421),((.product 101 47),16535503),((.product 101 41),2110930),((.product 99 32),58408216),((.product 99 14),53828558),((.product 96 25),8304290),((.product 61 25),19316037),((.product 43 39),925023),((.product 47 43),13995420)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def d6:H14Detailed.Data:=⟨[⟨14640,1,232432432,⟨2,[(87,1)]⟩,⟨2,[(97,1)]⟩⟩,⟨14704,7,216216216,⟨2,[(87,1)]⟩,⟨5,[(25,1)]⟩⟩,⟨10465,2,287948604,⟨2,[(99,1)]⟩,⟨2,[(71,2),(94,1)]⟩⟩,⟨10977,2,131701374,⟨2,[(99,1)]⟩,⟨2,[(71,2),(93,1)]⟩⟩,⟨11488,2,131701374,⟨2,[(93,1)]⟩,⟨2,[(71,2),(102,1)]⟩⟩],[((.product 43 25),13586176),((.product 25 16),176783),((.product 50 41),8892335),((.product 61 20),41621622),((.product 61 23),6196278),((.product 97 43),36621622),((.product 103 43),30158396),((.product 103 20),269163),((.product 103 47),6165264),((.product 97 35),11351351),((.product 103 39),3637572),((.five 2345552760),5405),((.product 85 61),18520160),((.product 92 61),14028578),((.product 100 50),7399202),((.product 95 62),35400975),((.product 103 93),672907),((.product 72 35),25945946),((.product 84 71),86004652),((.product 101 74),16216216),((.product 101 58),8108108),((.product 82 44),23783784),((.product 82 47),23783784),((.product 93 82),1351351),((.product 95 83),32698272),((.product 101 82),8108108),((.product 83 0),2702703),((.product 103 4),78494683),((.product 71 4),146178556),((.product 50 5),162394772),((.product 50 6),21455472),((.product 97 6),54054054),((.product 103 6),39078423),((.product 72 6),113513514),((.product 75 6),210810811),((.product 14 8),8108108),((.product 50 8),389200266),((.product 84 77),51351351),((.product 88 77),28134692),((.product 95 77),196189632),((.product 77 4),44461675),((.product 82 8),202702703),((.product 25 9),1351351),((.product 61 9),102270713),((.product 101 9),10079752),((.product 101 8),44971201),((.product 95 8),342955250),((.product 79 0),285245902),((.product 95 5),37306159),((.product 101 4),79120514),((.product 83 50),13480284),((.product 76 71),16216216),((.product 103 57),18187860),((.product 99 71),18049402),((.product 75 62),2702703),((.product 72 62),110810811),((.product 75 61),35400975),((.product 103 96),14064577),((.product 97 62),56756757),((.product 99 50),8745016),((.product 101 0),10079752),((.product 66 61),44461675),((.product 101 84),34271156),((.product 95 35),3982056),((.product 95 43),25001108),((.product 95 44),5066460),((.product 50 26),3236597),((.product 43 36),14270270),((.product 43 16),93487),((.product 47 43),10756757),((.product 43 43),20469207),((.product 25 25),4431103)]⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def tree:Chart:=(.cut 5470 (.normal d0) (.cut 5406 (.normal d1) (.cut 4923 (.normal d2) (.cut 4667 (.normal d3) (.cut 5214 (.normal d4) (.cut 5150 (.normal d5) (.normal d6)))))))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z0:Rows:=(base.push (cutRow 5470))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t0:H14Rich.valid 53 z0 d0=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p0 : pass z0 (.normal d0)=true:=decide_eq_true (H14Rich.validSound 53 z0 d0 t0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z1:Rows:=((base.push (flip (cutRow 5470))).push (cutRow 5406))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t1:H14Rich.valid 53 z1 d1=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p1 : pass z1 (.normal d1)=true:=decide_eq_true (H14Rich.validSound 53 z1 d1 t1)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z2:Rows:=(((base.push (flip (cutRow 5470))).push (flip (cutRow 5406))).push (cutRow 4923))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t2:H14Rich.valid 53 z2 d2=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p2 : pass z2 (.normal d2)=true:=decide_eq_true (H14Rich.validSound 53 z2 d2 t2)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z3:Rows:=((((base.push (flip (cutRow 5470))).push (flip (cutRow 5406))).push (flip (cutRow 4923))).push (cutRow 4667))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t3:H14Rich.valid 53 z3 d3=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p3 : pass z3 (.normal d3)=true:=decide_eq_true (H14Rich.validSound 53 z3 d3 t3)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z4:Rows:=(((((base.push (flip (cutRow 5470))).push (flip (cutRow 5406))).push (flip (cutRow 4923))).push (flip (cutRow 4667))).push (cutRow 5214))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t4:H14Rich.valid 63 z4 d4=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p4 : pass z4 (.normal d4)=true:=decide_eq_true (H14Rich.validSound 63 z4 d4 t4)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z5:Rows:=((((((base.push (flip (cutRow 5470))).push (flip (cutRow 5406))).push (flip (cutRow 4923))).push (flip (cutRow 4667))).push (flip (cutRow 5214))).push (cutRow 5150))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t5:H14Rich.valid 53 z5 d5=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p5 : pass z5 (.normal d5)=true:=decide_eq_true (H14Rich.validSound 53 z5 d5 t5)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private def z6:Rows:=((((((base.push (flip (cutRow 5470))).push (flip (cutRow 5406))).push (flip (cutRow 4923))).push (flip (cutRow 4667))).push (flip (cutRow 5214))).push (flip (cutRow 5150)))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem t6:H14Rich.valid 53 z6 d6=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
private theorem p6 : pass z6 (.normal d6)=true:=decide_eq_true (H14Rich.validSound 53 z6 d6 t6)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem checked : pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨p0,(Bool.and_eq_true_iff.mpr ⟨p1,(Bool.and_eq_true_iff.mpr ⟨p2,(Bool.and_eq_true_iff.mpr ⟨p3,(Bool.and_eq_true_iff.mpr ⟨p4,(Bool.and_eq_true_iff.mpr ⟨p5,p6⟩)⟩)⟩)⟩)⟩)⟩)
end H14Root10400.C060

namespace H14ResourceBA147
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed
private def base:Rows:=((((#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(1,512,0,0),(1,1024,0,0),(1,2048,0,0),(1,4096,0,0),(1,8192,0,0),(2,16383,-5,31),(2,16383,-5,51),(2,16383,-5,92),(2,16383,-5,547),(2,16383,-5,673),(2,16383,-5,802),(2,16383,-5,928),(2,16383,-5,1100),(2,16383,-5,1220),(2,16383,-5,1352),(2,16383,-5,1472),(2,16383,-5,1551),(2,16383,-5,1669),(2,16383,-5,1802),(2,16383,-5,1920),(2,16383,-5,2069),(2,16383,-5,2097),(2,16383,-5,2132),(2,16383,-5,2181),(2,16383,-5,2209),(2,16383,-5,2244),(2,16383,-5,4122),(2,16383,-5,4146),(2,16383,-5,4184),(2,16383,-5,4362),(2,16383,-5,4386),(2,16383,-5,4424),(2,16383,-5,8608),(2,16383,-5,8640),(2,16383,-5,10400),(2,16383,-5,10432),(2,16383,-5,12576),(2,16383,-5,12608),(2,16383,-5,14384),(2,16383,-5,14416),(25,10400,-9,16383),(1,10400,-1,31),(1,10400,-1,51),(1,10400,-1,92),(1,10400,-1,547),(1,10400,-1,673),(1,10400,-1,802),(1,10400,-1,928),(1,10400,-1,1100),(1,10400,-1,1220),(1,10400,-1,1352),(1,10400,-1,1472),(1,10400,-1,1551),(1,10400,-1,1669),(1,10400,-1,1802),(1,10400,-1,1920),(1,10400,-1,2069),(1,10400,-1,2097),(1,10400,-1,2132),(1,10400,-1,2181),(1,10400,-1,2209),(1,10400,-1,2244),(1,10400,-1,4122),(1,10400,-1,4146),(1,10400,-1,4184),(1,10400,-1,4362),(1,10400,-1,4386),(1,10400,-1,4424),(1,10400,-1,8608),(1,10400,-1,8640),(1,10400,-1,10432),(1,10400,-1,12576),(1,10400,-1,12608),(1,10400,-1,14384),(1,10400,-1,14416)]).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Detailed.cutRow 2103)).push (H14Detailed.cutRow 14704)
set_option maxRecDepth 16384 in
private def tree:Chart:=(Chart.cut 5663 H14Root10400.C032.tree (Chart.cut 4671 (Chart.cut 14154 H14Root10400.C033.tree H14Root10400.C034.tree) (Chart.cut 5215 (Chart.cut 14390 (Chart.cut 14532 H14Root10400.C035.tree (Chart.cut 11493 H14Root10400.C036.tree H14Root10400.C037.tree)) (Chart.cut 14386 (Chart.cut 10452 H14Root10400.C038.tree H14Root10400.C039.tree) H14Root10400.C040.tree)) (Chart.cut 5151 (Chart.cut 1631 H14Root10400.C041.tree (Chart.cut 14387 H14Root10400.C042.tree H14Root10400.C043.tree)) (Chart.cut 4703 H14Root10400.C044.tree (Chart.cut 4639 (Chart.cut 1887 H14Root10400.C045.tree H14Root10400.C046.tree) (Chart.cut 4191 (Chart.cut 14386 H14Root10400.C047.tree H14Root10400.C048.tree) (Chart.cut 4127 (Chart.cut 1887 H14Root10400.C049.tree (Chart.cut 11955 H14Root10400.C050.tree (Chart.cut 10931 H14Root10400.C051.tree (Chart.cut 11187 H14Root10400.C052.tree (Chart.cut 11699 H14Root10400.C053.tree (Chart.cut 11443 H14Root10400.C054.tree (Chart.cut 12211 H14Root10400.C055.tree (Chart.cut 12195 H14Root10400.C056.tree H14Root10400.C057.tree)))))))) (Chart.cut 14426 H14Root10400.C058.tree (Chart.cut 14642 H14Root10400.C059.tree H14Root10400.C060.tree))))))))))
set_option maxRecDepth 16384 in
theorem checked:pass base tree=true:=(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C032.checked,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C033.checked,H14Root10400.C034.checked⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C035.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C036.checked,H14Root10400.C037.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C038.checked,H14Root10400.C039.checked⟩),H14Root10400.C040.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C041.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C042.checked,H14Root10400.C043.checked⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C044.checked,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C045.checked,H14Root10400.C046.checked⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C047.checked,H14Root10400.C048.checked⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C049.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C050.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C051.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C052.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C053.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C054.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C055.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C056.checked,H14Root10400.C057.checked⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C058.checked,(Bool.and_eq_true_iff.mpr ⟨H14Root10400.C059.checked,H14Root10400.C060.checked⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end H14ResourceBA147

namespace Actual
open _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Moment _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Packet _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14Detailed _root_.OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.H14ProfileBridge42
lemma baseEq:H14ResourceBA147.base=((((baseOf 10400).push (H14Packet.flip (H14Detailed.cutRow 5919))).push (H14Detailed.cutRow 10656)).push (H14Detailed.cutRow 2103)).push (H14Detailed.cutRow 14704):=by decide +kernel
lemma massSide(s:Mask)(p:Bool)(w:Wt 14)(h:side s.val p w):0< lval (vec (if p then cutRow s else flip (cutRow s))) w:=by
 cases p
 · change totalW w<2*HostPhysical29.mass s.val w at h
   change 0< lval (vec (flip (cutRow s))) w
   rw[flipVal];unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
 · change 2*HostPhysical29.mass s.val w<totalW w at h
   change 0< lval (vec (cutRow s)) w
   unfold cutRow;rw[valDesc,massAll];norm_num;linarith only[h]
theorem closed:∀w:Wt 14,Region 10400 w→side 5919 false w→side 10656 true w→side 2103 true w→side 14704 true w→ErdosPhysicalShrink25.Sol (mat false) w:=by
 intro w h h0 h1 h2 h3
 apply convert
 apply H14Detailed.chartSound H14ResourceBA147.tree H14ResourceBA147.base H14ResourceBA147.checked w h.1.1
 · rw[baseEq];exact pushStrict (pushStrict (pushStrict (pushStrict (strictBase 10400 w h) _ (massSide ⟨5919,by decide⟩ false w h0)) _ (massSide ⟨10656,by decide⟩ true w h1)) _ (massSide ⟨2103,by decide⟩ true w h2)) _ (massSide ⟨14704,by decide⟩ true w h3)
 · exact noHalf 10400 w h
 · exact far 10400 w h
end Actual
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1.H1:=OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1_H1_R1_H3_R1_H1.Actual.closed
